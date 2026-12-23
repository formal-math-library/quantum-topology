import Canon.HigherCat.KMonoidal
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.HybridDiscrete
import Canon.Lemmas.HigherCat.LineNerve
import Canon.Lemmas.HigherCat.MonoidNerveComplete
import Canon.Lemmas.HigherCat.ZeroLineSquareComplete

/-!
# The double nerve of graded lines is a delooping

The lines graded by a monoid `A`, over the field with two elements, form a monoidal category in
which only identities are invertible. Its double nerve `HigherCat.lineNerve A` is therefore a
1-monoidal complete 1-fold Segal space in delooped form, whatever the invertible elements of `A`
are. Reversing all maps, transposition of linear maps, is an involution of its rows.

## Main definitions and results

* `HigherCat.LineCell.reverse`: a chain of maps read backwards, each map transposed.
* `HigherCat.lineNerveSet A`: the double nerve as a bisimplicial set.
* `HigherCat.isKMonoidal_one_lineNerveSet_comp_discrete`: it is a delooping.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

variable {A : Type u} [Monoid A]

namespace LineCell

variable {k l : ℕ}

/-- A chain of maps between tuples of lines read backwards, each map replaced by its transpose:
the scalars are unchanged. -/
def reverse (c : LineCell A k l) : LineCell A k l where
  obj p q i := c.obj p q i.rev
  coeff p q i j := c.coeff p q j.rev i.rev
  obj_of_le p q _ h := c.obj_of_le p q _ h
  obj_mul_obj p q r _ h h' := c.obj_mul_obj p q r _ h h'
  coeff_of_le_left p q _ _ h := c.coeff_of_le_left p q _ _ h
  coeff_of_le_right p q _ _ h := c.coeff_of_le_right p q _ _ (Fin.rev_le_rev.2 h)
  coeff_and_left p q r _ _ h h' := c.coeff_and_left p q r _ _ h h'
  coeff_and_right p q i j m hij hjm := by
    rw [Bool.and_comm]
    exact c.coeff_and_right p q _ _ _ (Fin.rev_le_rev.2 hjm) (Fin.rev_le_rev.2 hij)
  obj_eq_of_coeff p q _ _ hij h := (c.obj_eq_of_coeff p q _ _ (Fin.rev_le_rev.2 hij) h).symm

/-- Reading backwards twice gives the chain back. -/
theorem reverse_reverse (c : LineCell A k l) : c.reverse.reverse = c := by
  ext <;> simp [reverse]

/-- The degrees of the entries of one tuple of a chain, as a chain in the monoid. -/
def row (c : LineCell A k l) (i : Fin (l + 1)) : MonoidChain A k :=
  ⟨fun p q => c.obj p q i, fun p q h => c.obj_of_le p q i h,
    fun p q r h h' => c.obj_mul_obj p q r i h h'⟩

/-- Two chains with the same tuples and the same consecutive maps are equal. -/
theorem ext_steps_right {c c' : LineCell A k l} (ho : c.obj = c'.obj)
    (hs : ∀ p q (m : Fin l), c.coeff p q m.castSucc m.succ = c'.coeff p q m.castSucc m.succ) :
    c = c' := by
  refine LineCell.ext ho (funext fun p => funext fun q => funext fun i => funext fun j => ?_)
  induction j using Fin.induction with
  | zero => rw [c.coeff_of_le_right p q i 0 (Fin.zero_le i),
      c'.coeff_of_le_right p q i 0 (Fin.zero_le i)]
  | succ j ih =>
    by_cases hij : i ≤ j.castSucc
    · rw [← c.coeff_and_right p q i _ _ hij (Fin.castSucc_le_succ j),
        ← c'.coeff_and_right p q i _ _ hij (Fin.castSucc_le_succ j), ih, hs]
    · have hji : j.succ ≤ i := Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hij)
      rw [c.coeff_of_le_right p q i _ hji, c'.coeff_of_le_right p q i _ hji]

/-- Two chains with the same components are equal. -/
theorem ext_steps_left {c c' : LineCell A k l}
    (ho : ∀ (m : Fin k) i, c.obj m.castSucc m.succ i = c'.obj m.castSucc m.succ i)
    (hs : ∀ (m : Fin k) i j,
      c.coeff m.castSucc m.succ i j = c'.coeff m.castSucc m.succ i j) :
    c = c' := by
  refine LineCell.ext ?_ (funext fun p => funext fun q => funext fun i => funext fun j => ?_)
  · funext p q i
    exact congrArg (fun m : MonoidChain A k => m.1 p q)
      (MonoidChain.ext_of_steps (m := c.row i) (m' := c'.row i) fun m => ho m i)
  · induction q using Fin.induction with
    | zero => rw [c.coeff_of_le_left p 0 i j (Fin.zero_le p),
        c'.coeff_of_le_left p 0 i j (Fin.zero_le p)]
    | succ q ih =>
      by_cases hpq : p ≤ q.castSucc
      · rw [← c.coeff_and_left p _ _ i j hpq (Fin.castSucc_le_succ q),
          ← c'.coeff_and_left p _ _ i j hpq (Fin.castSucc_le_succ q), ih, hs]
      · have hqp : q.succ ≤ p := Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hpq)
        rw [c.coeff_of_le_left p _ i j hqp, c'.coeff_of_le_left p _ i j hqp]

/-- For monotone conditions on steps, holding between `a` and `b` and between `b` and `c` is
holding between `a` and `c`. -/
theorem forall_steps_and {n : ℕ} (P : Fin n → Prop) {a b c : Fin (n + 1)} (hab : a ≤ b)
    (hbc : b ≤ c) :
    ((∀ m : Fin n, a ≤ m.castSucc → m.succ ≤ b → P m) ∧
        ∀ m : Fin n, b ≤ m.castSucc → m.succ ≤ c → P m) ↔
      ∀ m : Fin n, a ≤ m.castSucc → m.succ ≤ c → P m := by
  refine ⟨fun h m hm hm' => ?_, fun h => ⟨fun m hm hm' => h m hm (hm'.trans hbc),
    fun m hm hm' => h m (hab.trans hm) hm'⟩⟩
  by_cases hb : b ≤ m.castSucc
  · exact h.2 m hb hm'
  · exact h.1 m hm (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hb))

/-- No step lies between a vertex and an earlier one. -/
theorem not_step_of_le {n : ℕ} {a b : Fin (n + 1)} (h : b ≤ a) (m : Fin n)
    (ha : a ≤ m.castSucc) (hb : m.succ ≤ b) : False :=
  absurd ((hb.trans h).trans ha) (not_le.2 Fin.castSucc_lt_succ)

/-- A function with equal values at the ends of every step between `a` and `b` has equal values
at `a` and `b`. -/
theorem eq_of_forall_steps {n : ℕ} {β : Type u} (f : Fin (n + 1) → β) {a b : Fin (n + 1)}
    (hab : a ≤ b) (h : ∀ m : Fin n, a ≤ m.castSucc → m.succ ≤ b → f m.castSucc = f m.succ) :
    f a = f b := by
  induction b using Fin.induction with
  | zero => rw [Fin.le_zero_iff.1 hab]
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · have hab' : a ≤ b.castSucc := Fin.le_castSucc_iff.2 hlt
      exact (ih hab' fun m hm hm' => h m hm (hm'.trans (Fin.castSucc_le_succ b))).trans
        (h b hab' le_rfl)

/-- The chain with given tuples and given consecutive maps. -/
def ofRight (v : Fin (l + 1) → LineCell A k 0) (e : Fin l → LineCell A k 1)
    (hs : ∀ (m : Fin l) p q, (e m).obj p q 0 = (v m.castSucc).obj p q 0)
    (ht : ∀ (m : Fin l) p q, (e m).obj p q 1 = (v m.succ).obj p q 0) : LineCell A k l where
  obj p q i := (v i).obj p q 0
  coeff p q i j :=
    decide (∀ m : Fin l, i ≤ m.castSucc → m.succ ≤ j → (e m).coeff p q 0 1 = true)
  obj_of_le p q i h := (v i).obj_of_le p q 0 h
  obj_mul_obj p q r i h h' := (v i).obj_mul_obj p q r 0 h h'
  coeff_of_le_left p q i j h := decide_eq_true fun m _ _ => (e m).coeff_of_le_left p q 0 1 h
  coeff_of_le_right p q i j h := decide_eq_true fun m hm hm' => (not_step_of_le h m hm hm').elim
  coeff_and_left p q r i j h h' := by
    rw [← Bool.decide_and]
    refine decide_eq_decide.2 ⟨fun hh m hm hm' => ?_, fun hh => ⟨fun m hm hm' => ?_,
      fun m hm hm' => ?_⟩⟩
    · rw [← (e m).coeff_and_left p q r 0 1 h h', hh.1 m hm hm', hh.2 m hm hm', Bool.and_self]
    · have h1 := hh m hm hm'
      rw [← (e m).coeff_and_left p q r 0 1 h h', Bool.and_eq_true] at h1
      exact h1.1
    · have h1 := hh m hm hm'
      rw [← (e m).coeff_and_left p q r 0 1 h h', Bool.and_eq_true] at h1
      exact h1.2
  coeff_and_right p q i j m h h' := by
    rw [← Bool.decide_and]
    exact decide_eq_decide.2 (forall_steps_and _ h h')
  obj_eq_of_coeff p q i j hij h := eq_of_forall_steps (fun a => (v a).obj p q 0) hij fun m hm hm' =>
    (hs m p q).symm.trans (((e m).obj_eq_of_coeff p q 0 1 (by decide)
      (of_decide_eq_true h m hm hm')).trans (ht m p q))

/-- The chain with given components. -/
def ofLeft (e : Fin k → LineCell A 1 l) : LineCell A k l where
  obj p q i := (MonoidChain.ofList (List.ofFn fun m => (e m).obj 0 1 i) k).1 p q
  coeff p q i j :=
    decide (∀ m : Fin k, p ≤ m.castSucc → m.succ ≤ q → (e m).coeff 0 1 i j = true)
  obj_of_le p q _ h := (MonoidChain.ofList _ k).2.1 p q h
  obj_mul_obj p q r _ h h' := (MonoidChain.ofList _ k).2.2 p q r h h'
  coeff_of_le_left p q i j h := decide_eq_true fun m hm hm' => (not_step_of_le h m hm hm').elim
  coeff_of_le_right p q i j h := decide_eq_true fun m _ _ => (e m).coeff_of_le_right 0 1 i j h
  coeff_and_left p q r i j h h' := by
    rw [← Bool.decide_and]
    exact decide_eq_decide.2 (forall_steps_and _ h h')
  coeff_and_right p q i j m h h' := by
    rw [← Bool.decide_and]
    refine decide_eq_decide.2 ⟨fun hh a ha ha' => ?_, fun hh => ⟨fun a ha ha' => ?_,
      fun a ha ha' => ?_⟩⟩
    · rw [← (e a).coeff_and_right 0 1 i j m h h', hh.1 a ha ha', hh.2 a ha ha', Bool.and_self]
    · have h1 := hh a ha ha'
      rw [← (e a).coeff_and_right 0 1 i j m h h', Bool.and_eq_true] at h1
      exact h1.1
    · have h1 := hh a ha ha'
      rw [← (e a).coeff_and_right 0 1 i j m h h', Bool.and_eq_true] at h1
      exact h1.2
  obj_eq_of_coeff p q i j hij h := by
    have key : ∀ a, (MonoidChain.ofList (List.ofFn fun m => (e m).obj 0 1 a) k).1 p p = 1 :=
      fun a => (MonoidChain.ofList _ k).2.1 p p le_rfl
    induction q using Fin.induction with
    | zero =>
      rw [(MonoidChain.ofList _ k).2.1 p 0 (Fin.zero_le p),
        (MonoidChain.ofList _ k).2.1 p 0 (Fin.zero_le p)]
    | succ q ih =>
      by_cases hpq : p ≤ q.castSucc
      · rw [← (MonoidChain.ofList _ k).2.2 p q.castSucc q.succ hpq (Fin.castSucc_le_succ q),
          ← (MonoidChain.ofList _ k).2.2 p q.castSucc q.succ hpq (Fin.castSucc_le_succ q),
          MonoidChain.ofList_ofFn_apply_succ, MonoidChain.ofList_ofFn_apply_succ,
          ih (decide_eq_true fun m hm hm' =>
            of_decide_eq_true h m hm (hm'.trans (Fin.castSucc_le_succ q))),
          (e q).obj_eq_of_coeff 0 1 i j hij (of_decide_eq_true h q hpq le_rfl)]
      · have hqp : q.succ ≤ p := Fin.castSucc_lt_iff_succ_le.1 (not_le.1 hpq)
        rw [(MonoidChain.ofList _ k).2.1 p _ hqp, (MonoidChain.ofList _ k).2.1 p _ hqp]

end LineCell

/-- The nerve of the category of `k`-tuples of graded lines is strict Segal: a chain of maps is
determined by its tuples and consecutive maps, which may be any composable ones. -/
instance lineRow.isStrictSegal (k : ℕ) : (lineRow A k).IsStrictSegal where
  segal n := by
    constructor
    · intro c c' h
      refine LineCell.ext_steps_right (c := (show LineCell A k n from c))
        (c' := (show LineCell A k n from c')) ?_ fun p q m => ?_
      · funext p q i
        exact congrArg (fun t => (show LineCell A k 0 from t.vertex i).obj p q 0) h
      · exact congrArg (fun t => (show LineCell A k 1 from t.arrow m).coeff p q 0 1) h
    · intro p
      let v : Fin (n + 1) → LineCell A k 0 := fun a => p.vertex a
      let e : Fin n → LineCell A k 1 := fun m => p.arrow m
      have hs : ∀ (m : Fin n) a b, (e m).obj a b 0 = (v m.castSucc).obj a b 0 := fun m a b =>
        congrArg (fun w => (show LineCell A k 0 from w).obj a b 0) (p.arrow_src m)
      have ht : ∀ (m : Fin n) a b, (e m).obj a b 1 = (v m.succ).obj a b 0 := fun m a b =>
        congrArg (fun w => (show LineCell A k 0 from w).obj a b 0) (p.arrow_tgt m)
      refine ⟨LineCell.ofRight v e hs ht, SSet.Path.ext (funext fun a => ?_) (funext fun m => ?_)⟩
      · refine LineCell.ext_steps_right (c := (show LineCell A k 0 from
          ((lineRow A k).spine n (LineCell.ofRight v e hs ht)).vertex a)) (c' := v a) ?_
          fun _ _ m => m.elim0
        funext P Q i
        obtain rfl : i = 0 := Fin.fin_one_eq_zero i
        rfl
      · refine LineCell.ext_steps_right (c := (show LineCell A k 1 from
          ((lineRow A k).spine n (LineCell.ofRight v e hs ht)).arrow m)) (c' := e m) ?_
          fun P Q a => ?_
        · funext P Q i
          fin_cases i
          · exact (hs m P Q).symm
          · exact (ht m P Q).symm
        · obtain rfl : a = 0 := Fin.fin_one_eq_zero a
          change decide (∀ a : Fin n, m.castSucc ≤ a.castSucc → a.succ ≤ m.succ →
            (e a).coeff P Q 0 1 = true) = (e m).coeff P Q 0 1
          rw [Bool.eq_iff_iff, decide_eq_true_eq]
          exact ⟨fun hh => hh m le_rfl le_rfl, fun hh a ha ha' =>
            le_antisymm (Fin.castSucc_le_castSucc_iff.1 ha) (Fin.succ_le_succ_iff.1 ha') ▸ hh⟩

variable (A)

/-- The first direction of the double nerve of graded lines at the level `l` of the second. -/
def lineColumn (l : ℕ) : SSet.{u} where
  obj k := LineCell A k.unop.len l
  map θ := ↾fun c => c.reindex θ.unop.toOrderHom OrderHom.id
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The first direction is strict Segal: a chain of maps between tuples is the tuple of its
components. -/
instance lineColumn.isStrictSegal (l : ℕ) : (lineColumn A l).IsStrictSegal where
  segal n := by
    constructor
    · intro c c' h
      refine LineCell.ext_steps_left (c := (show LineCell A n l from c))
        (c' := (show LineCell A n l from c')) (fun m i => ?_) (fun m i j => ?_)
      · exact congrArg (fun t => (show LineCell A 1 l from t.arrow m).obj 0 1 i) h
      · exact congrArg (fun t => (show LineCell A 1 l from t.arrow m).coeff 0 1 i j) h
    · intro p
      let e : Fin n → LineCell A 1 l := fun m => p.arrow m
      refine ⟨LineCell.ofLeft e, SSet.Path.ext (funext fun a => ?_) (funext fun m => ?_)⟩
      · exact LineCell.ext_steps_left (c := (show LineCell A 0 l from
          ((lineColumn A l).spine n (LineCell.ofLeft e)).vertex a))
          (c' := (show LineCell A 0 l from p.vertex a)) (fun m => m.elim0) (fun m => m.elim0)
      · refine LineCell.ext_steps_left (c := (show LineCell A 1 l from
          ((lineColumn A l).spine n (LineCell.ofLeft e)).arrow m)) (c' := e m) (fun a i => ?_)
          (fun a i j => ?_) <;> obtain rfl : a = 0 := Fin.fin_one_eq_zero a
        · exact MonoidChain.ofList_ofFn_apply_succ (fun m => (e m).obj 0 1 i) m
        · change decide (∀ a : Fin n, m.castSucc ≤ a.castSucc → a.succ ≤ m.succ →
            (e a).coeff 0 1 i j = true) = (e m).coeff 0 1 i j
          rw [Bool.eq_iff_iff, decide_eq_true_eq]
          exact ⟨fun hh => hh m le_rfl le_rfl, fun hh a ha ha' =>
            le_antisymm (Fin.castSucc_le_castSucc_iff.1 ha) (Fin.succ_le_succ_iff.1 ha') ▸ hh⟩

/-- The nerve of the category of tuples of graded lines is complete: a map with an inverse has
the scalar `1`, so it is an identity. -/
theorem isCompleteSegalSpace_lineRow (k : ℕ) : IsCompleteSegalSpace (lineRow A k ⋙ discrete) := by
  refine isCompleteSegalSpace_comp_discrete_of_forall_δ_δ _ fun t _ ⟨v, hv⟩ _ _ =>
    ⟨(lineRow A k).δ 1 ((lineRow A k).δ 2 t), ?_⟩
  have h1 : ∀ p q, (show LineCell A k 2 from t).coeff p q 0 1 = true := by
    intro p q
    have h02 : (show LineCell A k 2 from t).coeff p q 0 2 = true :=
      (congrArg (fun z : (lineRow A k) _⦋1⦌ => (show LineCell A k 1 from z).coeff p q 0 1)
        hv).symm.trans ((show LineCell A k 0 from v).coeff_of_le_right p q 0 0 le_rfl)
    rw [← (show LineCell A k 2 from t).coeff_and_right p q 0 1 2 (by decide) (by decide),
      Bool.and_eq_true] at h02
    exact h02.1
  refine LineCell.ext_steps_right (c := (show LineCell A k 1 from
    (lineRow A k).σ 0 ((lineRow A k).δ 1 ((lineRow A k).δ 2 t))))
    (c' := (show LineCell A k 1 from (lineRow A k).δ 2 t)) ?_ fun p q m => ?_
  · funext p q i
    fin_cases i
    · rfl
    · exact (show LineCell A k 2 from t).obj_eq_of_coeff p q 0 1 (by decide) (h1 p q)
  · obtain rfl : m = 0 := Fin.fin_one_eq_zero m
    exact ((show LineCell A k 2 from t).coeff_of_le_right p q 0 0 le_rfl).trans (h1 p q).symm

/-- The double nerve of graded lines as a bisimplicial set. -/
def lineNerveSet : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u where
  obj k := LineCell A (k.unop 0).len (k.unop 1).len
  map f := ↾fun c => c.reindex (f.unop 0).toOrderHom (f.unop 1).toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The double nerve of graded lines, regarded as a 2-uple simplicial space, is the bisimplicial
set of chains with discrete levels. -/
def ofBisimplicialLineNerveIso :
    NUpleSimplicialSpace.ofBisimplicial (0 : Fin 2) 1 (lineNerve A) ≅
      lineNerveSet A ⋙ discrete :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro k k' f
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    rfl)

/-- A level whose first index is `0` has at most one element. -/
theorem lineNerveSet_subsingleton (k : Fin 2 → SimplexCategory) (h : (k 0).len = 0) :
    Subsingleton ((lineNerveSet A).obj (op k)) :=
  ⟨fun (_ _ : LineCell A (k 0).len (k 1).len) => LineCell.ext_steps_left
    (fun m => Fin.elim0 (h ▸ m)) (fun m => Fin.elim0 (h ▸ m))⟩

/-- **The double nerve of the lines graded by a monoid is a delooping**: a 2-fold Segal space
with one object, complete in its second direction. -/
theorem isKMonoidal_one_lineNerveSet_comp_discrete :
    IsKMonoidal 1 0 (lineNerveSet A ⋙ discrete) := by
  have hsub : ∀ k l : Fin 2 → SimplexCategory,
      Subsingleton ((lineNerveSet A).obj (op ((freezeFunctor (0 : Fin 2) k).obj l))) :=
    fun k l => lineNerveSet_subsingleton A _ rfl
  have hne : ∀ k : Fin 2 → SimplexCategory, Nonempty ((lineNerveSet A).obj (op k)) := fun k =>
    ⟨(lineNerveSet A).map (toZero k).op (lineNerve.point (MonoidChain.ofList ([] : List A) 0) :)⟩
  have hbij : ∀ k l : Fin 2 → SimplexCategory, Function.Bijective
      ((lineNerveSet A).map ((freezeFunctor (0 : Fin 2) k).map (toZero l)).op) := fun k l =>
    ⟨fun a b _ => (hsub k _).elim a b, fun b =>
      ⟨(hne _).some, (hsub k l).elim _ b⟩⟩
  refine ⟨⟨(isNFoldSegal_comp_discrete_iff _).2 ⟨fun i k => ?_, fun i k l => ?_⟩,
    fun _ => discrete_kanComplex _, fun i hi => ?_, fun j hj => ?_⟩, fun j hj i hi k => ?_⟩
  · fin_cases i
    · exact lineColumn.isStrictSegal A (k 1).len
    · exact lineRow.isStrictSegal (A := A) (k 0).len
  · fin_cases i
    · exact hbij k l
    · exact (Function.bijective_id :
        Function.Bijective (id : LineCell A (k 0).len 0 → _))
  · obtain rfl : i = 1 := by
      fin_cases i
      · exact absurd hi (by decide)
      · rfl
    exact (satisfiesCSS_comp_discrete_iff _ 1).2 fun k =>
      isCompleteSegalSpace_lineRow A (zeroAfter (1 : Fin 2) k 0).len
  · obtain rfl : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd hj (by decide)
    exact (satisfiesSC_iff_isWeakEquivalence _ 0).2 fun k =>
      ⟨⟨_, 𝟙 _, isWeakEquivalence_id _⟩, fun x =>
        (isWeakEquivalence_discrete_map_iff _).2 (hbij k x)⟩
  · obtain rfl : j = 0 := by omega
    obtain rfl : i = 0 := Fin.ext hi
    have hs := hsub (fun _ => ⦋1⦌) k
    exact (isWeakEquivalence_toUnit_discrete_iff _).2
      ⟨⟨⟨(hne _).some⟩, fun b => hs.elim _ _⟩⟩

end HigherCat
