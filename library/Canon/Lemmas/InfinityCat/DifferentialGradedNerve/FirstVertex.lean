import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.BoundaryFilling
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Values

/-!
# Simplices with given face opposite the first vertex

The equations on the chains that start at the first vertex of a simplex are linear in the values
there, the other values being fixed.  So a zero can be put on those chains, and two simplices
with the same face opposite the first vertex can be subtracted there.

## Main definitions and results

* `InfinityCat.DGNerve.Simplex.consZero`: a new first vertex with zero values.
* `InfinityCat.DGNerve.Simplex.firstSub`: the difference on the chains from the first vertex.
-/

universe w v u

open CategoryTheory

noncomputable section

namespace InfinityCat.DGNerve

open EnrichedDGCategory

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C] {n l : ℕ}

/-- The differences of corresponding morphisms correspond. -/
theorem sub_heq {U U' V V' : C} (hU : U = U') (hV : V = V') {p : ℤ}
    {u₁ u₂ : (hom (k := k) U V).X p} {u₁' u₂' : (hom (k := k) U' V').X p} (h₁ : HEq u₁ u₁')
    (h₂ : HEq u₂ u₂') : HEq (u₁ - u₂) (u₁' - u₂') := by
  subst hU hV
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  rfl

/-- The negatives of corresponding morphisms correspond. -/
theorem neg_heq {U U' V V' : C} (hU : U = U') (hV : V = V') {p : ℤ}
    {u : (hom (k := k) U V).X p} {u' : (hom (k := k) U' V').X p} (hu : HEq u u') :
    HEq (-u) (-u') := by
  subst hU hV
  obtain rfl := eq_of_heq hu
  rfl

namespace Simplex

/-- Simplices of dimension `0` with the same vertex are equal. -/
theorem ext_point {x y : Simplex k C 0} (h : x.obj 0 = y.obj 0) : x = y := by
  have hobj : x.obj = y.obj := funext fun i => by
    obtain rfl : i = 0 := Fin.ext (by omega)
    exact h
  refine ext_of_forall hobj fun m i j c hc => ?_
  obtain rfl : j = i := Fin.ext (by omega)
  cases m with
  | zero =>
    rw [x.f_self, y.f_self]
    rw [congrFun hobj j]
  | succ m =>
    have hn : ¬ IsStrictChain j j c := fun hs => hs.lt.ne rfl
    rw [x.f_eq_zero m j j c hc hn, y.f_eq_zero m j j c hc hn]
    exact zero_heq (congrFun hobj j) (congrFun hobj j) rfl

/-- The vertices after prepending one. -/
def consObj (a : C) (τ : Simplex k C n) : Fin (n + 2) → C :=
  Fin.cases a τ.obj

/-- A map of the vertices after the first, in those of the face. -/
def dropFirst (i : Fin (n + 2)) : Fin (n + 1) :=
  Fin.predAbove 0 i

@[simp]
theorem dropFirst_succ (i : Fin (n + 1)) : dropFirst i.succ = i :=
  Fin.predAbove_zero_succ

/-- A chain from a later vertex lies among the vertices after the first. -/
theorem succ_dropFirst {m : ℕ} {i : Fin (n + 1)} {j : Fin (n + 2)} {c : Fin m → Fin (n + 2)}
    (h : IsChain i.succ j c) (t : Fin m) : (dropFirst (c t)).succ = c t := by
  obtain ⟨e, he⟩ := (c t).eq_succ_of_ne_zero
    (Fin.pos_iff_ne_zero.1 ((Fin.succ_pos i).trans_le (h.left_le t)))
  rw [he, dropFirst_succ]

/-- A chain among the vertices after the first is one in the face. -/
theorem isChain_dropFirst {m : ℕ} {i j : Fin (n + 1)} {c : Fin m → Fin (n + 2)}
    (h : IsChain i.succ j.succ c) : IsChain i j (dropFirst ∘ c) where
  le := Fin.succ_le_succ_iff.1 h.le
  mono s t hst := Fin.succ_le_succ_iff.1
    (by simp only [Function.comp_apply, succ_dropFirst h]; exact h.mono hst)
  left_le t := Fin.succ_le_succ_iff.1
    (by simp only [Function.comp_apply, succ_dropFirst h]; exact h.left_le t)
  le_right t := Fin.succ_le_succ_iff.1
    (by simp only [Function.comp_apply, succ_dropFirst h]; exact h.le_right t)

/-- The values after prepending a vertex: zero on the chains from it. -/
def consValue (a : C) (τ : Simplex k C n) (m : ℕ) (i j : Fin (n + 2))
    (c : Fin m → Fin (n + 2)) : (hom (k := k) (consObj a τ i) (consObj a τ j)).X (m : ℤ) :=
  Fin.cases (motive := fun i => (hom (k := k) (consObj a τ i) (consObj a τ j)).X (m : ℤ))
    (Fin.cases (motive := fun j => (hom (k := k) a (consObj a τ j)).X (m : ℤ))
      (match m with
        | 0 => EnrichedDGCategory.id (k := k) a
        | _ + 1 => 0) (fun _ => 0) j)
    (fun i' => Fin.cases (motive := fun j => (hom (k := k) (τ.obj i') (consObj a τ j)).X (m : ℤ))
      0 (fun j' => τ.rawValue m i' j' (dropFirst ∘ c)) j) i

/-- A new first vertex, with zero on the chains from it. -/
def consZero (a : C) (τ : Simplex k C n) : Simplex k C (n + 1) where
  obj := consObj a τ
  f m i j c _ := consValue a τ m i j c
  f_self i c h := by
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      refine (rawValue_eq τ ?_).trans (τ.f_self i _ _)
      exact ⟨le_rfl, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  f_eq_zero m i j c h hn := by
    induction i using Fin.cases with
    | zero => induction j using Fin.cases <;> rfl
    | succ i =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j =>
        have hc := succ_dropFirst h
        have h' := isChain_dropFirst h
        refine (rawValue_eq τ h').trans (τ.f_eq_zero m i j _ h' fun hs => hn ?_)
        refine ⟨Fin.succ_lt_succ_iff.2 hs.lt, fun s t hst => ?_, fun t => ?_, fun t => ?_⟩
        · rw [← hc s, ← hc t]; exact Fin.succ_lt_succ_iff.2 (hs.strictMono hst)
        · rw [← hc t]; exact Fin.succ_lt_succ_iff.2 (hs.left_lt t)
        · rw [← hc t]; exact Fin.succ_lt_succ_iff.2 (hs.lt_right t)
  d_f_zero i j c h hs := by
    induction j using Fin.cases with
    | zero => exact absurd hs.lt (not_lt_of_ge (Fin.zero_le i))
    | succ j =>
      induction i using Fin.cases with
      | zero => exact map_zero _
      | succ i =>
        have h' : IsChain i j (dropFirst ∘ c) :=
          ⟨Fin.succ_le_succ_iff.1 h.le, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
        exact (congrArg _ (rawValue_eq τ h')).trans (τ.d_f_zero' i j _ h')
  d_f_succ m i j c h hs := by
    induction j using Fin.cases with
    | zero => exact absurd hs.lt (not_lt_of_ge (Fin.zero_le i))
    | succ j =>
      choose e he using fun t => (c t).eq_succ_of_ne_zero
        (Fin.pos_iff_ne_zero.1 (lt_of_le_of_lt (Fin.zero_le i) (hs.left_lt t)))
      obtain rfl : c = Fin.succ ∘ e := funext he
      induction i using Fin.cases with
      | zero =>
        refine (map_zero _).trans (Finset.sum_eq_zero fun t _ => ?_).symm
        refine (congrArg _ (sub_eq_zero.2 ?_)).trans (smul_zero _)
        exact (map_zero _).symm
      | succ i =>
        have h' : IsChain i j e := ⟨Fin.succ_le_succ_iff.1 h.le,
          fun s t hst => Fin.succ_le_succ_iff.1 (h.mono hst),
          fun t => Fin.succ_le_succ_iff.1 (h.left_le t),
          fun t => Fin.succ_le_succ_iff.1 (h.le_right t)⟩
        exact (boundaryEq_pullback (X := consObj a τ) (g := consValue a τ) (f := τ.rawValue)
          Fin.succ (fun _ => rfl) (S := fun _ => True) (fun m' i' j' c' _ _ => heq_of_eq (by
            show τ.rawValue m' i' j' (dropFirst ∘ Fin.succ ∘ c') = _
            rw [show dropFirst ∘ Fin.succ ∘ c' = c' from funext fun t => dropFirst_succ (c' t)]))
          h' trivial fun _ => trivial).2 (τ.boundaryEq_rawValue h')

/-- The new vertex. -/
@[simp]
theorem consZero_obj_zero (a : C) (τ : Simplex k C n) : (consZero a τ).obj 0 = a :=
  rfl

/-- The old vertices. -/
@[simp]
theorem consZero_obj_succ (a : C) (τ : Simplex k C n) (i : Fin (n + 1)) :
    (consZero a τ).obj i.succ = τ.obj i :=
  rfl

/-- The values on chains from the new vertex. -/
theorem consZero_f_first (a : C) (τ : Simplex k C n) {m : ℕ} (j : Fin (n + 1))
    (c : Fin m → Fin (n + 2)) (h : IsChain 0 j.succ c) :
    (consZero a τ).f m 0 j.succ c h = 0 :=
  rfl

/-- A restriction that keeps only the first vertex first commutes with prepending one. -/
theorem map_consZero (a : C) (τ : Simplex k C n) (α : Fin (l + 1) →o Fin (n + 1))
    (β : Fin (l + 2) →o Fin (n + 2)) (h₀ : β 0 = 0) (hs : ∀ i, β i.succ = (α i).succ) :
    (consZero a τ).map β = consZero a (τ.map α) := by
  have hobj : ((consZero a τ).map β).obj = (consZero a (τ.map α)).obj := funext <|
    Fin.cases (congrArg (consObj a τ) h₀) fun i => congrArg (consObj a τ) (hs i)
  refine ext_of_forall hobj fun m i j c hc => ?_
  show HEq (consValue a τ m (β i) (β j) (β ∘ c)) (consValue a (τ.map α) m i j c)
  have key : ∀ (i' j' : Fin (n + 2)) (c' : Fin m → Fin (n + 2)), β i = i' → β j = j' →
      β ∘ c = c' → HEq (consValue a τ m i' j' c') (consValue a (τ.map α) m i j c) := by
    intro i' j' c' hi hj hc'
    induction i using Fin.cases with
    | zero =>
      obtain rfl : i' = 0 := hi.symm.trans h₀
      induction j using Fin.cases with
      | zero =>
        obtain rfl : j' = 0 := hj.symm.trans h₀
        cases m <;> rfl
      | succ j =>
        obtain rfl : j' = (α j).succ := hj.symm.trans (hs j)
        rfl
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hc.le (not_le.2 (Fin.succ_pos i))
      | succ j =>
        obtain rfl : i' = (α i).succ := hi.symm.trans (hs i)
        obtain rfl : j' = (α j).succ := hj.symm.trans (hs j)
        subst hc'
        have hc₁ := succ_dropFirst hc
        have h' := isChain_dropFirst hc
        have e : dropFirst ∘ β ∘ c = α ∘ dropFirst ∘ c := funext fun t => by
          simp only [Function.comp_apply]
          conv_lhs => rw [← hc₁ t, hs, dropFirst_succ]
        show HEq (τ.rawValue m (α i) (α j) (dropFirst ∘ β ∘ c))
          ((τ.map α).rawValue m i j (dropFirst ∘ c))
        rw [rawValue_map τ α h', e]
        exact HEq.refl _
  exact key _ _ _ rfl rfl rfl

/-- The value of a simplex read between the equal vertices of another. -/
theorem castObj_f_heq (y : Simplex k C n) (X : Fin (n + 1) → C) (hX : y.obj = X) {m : ℕ}
    {i j : Fin (n + 1)} {c : Fin m → Fin (n + 1)} (h : IsChain i j c) :
    HEq ((y.castObj X hX).f m i j c h) (y.f m i j c h) :=
  f_heq (castObj_eq y X hX) rfl rfl rfl h h

variable (x y : Simplex k C (n + 1)) (hobj : y.obj = x.obj)
  (htail : x.map (Fin.succAboveOrderEmb 0).toOrderHom = y.map (Fin.succAboveOrderEmb 0).toOrderHom)

include htail in
/-- Off the first vertex the two simplices agree. -/
theorem f_eq_of_tail {m : ℕ} {i j : Fin (n + 2)} {c : Fin m → Fin (n + 2)} (h : IsChain i j c)
    (hi : i ≠ 0) : x.f m i j c h = (y.castObj x.obj hobj).f m i j c h :=
  eq_of_heq (f_eq_of_map_succAbove (x := x) (x' := y.castObj x.obj hobj) 0
    (by rw [castObj_eq]; exact htail) h hi
    (fun e => hi (le_antisymm (e ▸ h.le) (Fin.zero_le i)))
    fun t e => hi (le_antisymm (e ▸ h.left_le t) (Fin.zero_le i)))

/-- The value of the subtrahend, between the vertices of the minuend. -/
abbrev otherValue (m : ℕ) (i j : Fin (n + 2)) (c : Fin m → Fin (n + 2)) (h : IsChain i j c) :
    (hom (k := k) (x.obj i) (x.obj j)).X (m : ℤ) :=
  (y.castObj x.obj hobj).f m i j c h

/-- The values of the difference on the chains from the first vertex. -/
def firstSubValue (m : ℕ) (i j : Fin (n + 2)) (c : Fin m → Fin (n + 2)) (h : IsChain i j c) :
    (hom (k := k) (x.obj i) (x.obj j)).X (m : ℤ) :=
  if i = 0 ∧ j ≠ 0 then x.f m i j c h - otherValue x y hobj m i j c h else x.f m i j c h

include htail in
/-- The difference of two simplices with the same face opposite the first vertex. -/
def firstSub : Simplex k C (n + 1) where
  obj := x.obj
  f := firstSubValue x y hobj
  f_self i c h := by
    rw [firstSubValue, if_neg fun e => e.2 e.1, x.f_self]
  f_eq_zero m i j c h hn := by
    rw [firstSubValue]
    split_ifs
    · rw [x.f_eq_zero m i j c h hn, zero_sub, neg_eq_zero]
      exact (y.castObj x.obj hobj).f_eq_zero m i j c h hn
    · exact x.f_eq_zero m i j c h hn
  d_f_zero i j c h hs := by
    rw [firstSubValue]
    split_ifs
    · rw [map_sub, x.d_f_zero' i j c h, zero_sub, neg_eq_zero]
      exact (y.castObj x.obj hobj).d_f_zero' i j c h
    · exact x.d_f_zero' i j c h
  d_f_succ m i j c h hs := by
    have hne : ∀ t, c t ≠ 0 := fun t e =>
      not_lt_of_ge (Fin.zero_le i) (e ▸ hs.left_lt t)
    by_cases hi : i = 0
    · subst hi
      have hj : j ≠ 0 := fun e => hs.lt.ne e.symm
      simp only [firstSubValue, true_and, if_pos hj, if_pos (hne _),
        if_neg (fun e : c _ = 0 ∧ j ≠ 0 => hne _ e.1), map_sub]
      have hy : ((hom (k := k) (x.obj 0) (x.obj j)).d ((m + 1 : ℕ) : ℤ) (m : ℤ)).hom
          (otherValue x y hobj (m + 1) 0 j c h) = ∑ t : Fin (m + 1),
            ((m + 1 - t : ℕ) : ℤ).negOnePow • (otherValue x y hobj m 0 j (c ∘ t.succAbove)
              (h.delete t) - comp (k := k) ((m - t : ℕ) : ℤ) ((t : ℕ) : ℤ) (m : ℤ) (by omega)
              (otherValue x y hobj (m - t) (c t) j (upperPart c t) (h.upper t))
              (otherValue x y hobj t 0 (c t) (lowerPart c t) (h.lower t))) :=
        (y.castObj x.obj hobj).d_f_succ m 0 j c h hs
      rw [x.d_f_succ m 0 j c h hs, hy, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hu : otherValue x y hobj (m - t) (c t) j (upperPart c t) (h.upper t) =
          x.f (m - t) (c t) j (upperPart c t) (h.upper t) :=
        (f_eq_of_tail x y hobj htail (h.upper t) (hne t)).symm
      rw [← smul_sub, hu]
      congr 1
      abel
    · simp only [firstSubValue, if_neg (fun e : i = 0 ∧ _ => hi e.1),
        if_neg (fun e : c _ = 0 ∧ j ≠ 0 => hne _ e.1)]
      exact x.d_f_succ m i j c h hs

/-- The difference has the vertices of the minuend. -/
@[simp]
theorem firstSub_obj : (firstSub x y hobj htail).obj = x.obj :=
  rfl

/-- The difference on a chain from the first vertex. -/
theorem firstSub_f_first {m : ℕ} {j : Fin (n + 2)} {c : Fin m → Fin (n + 2)} (h : IsChain 0 j c)
    (hj : j ≠ 0) :
    (firstSub x y hobj htail).f m 0 j c h =
      x.f m 0 j c h - otherValue x y hobj m 0 j c h :=
  if_pos ⟨rfl, hj⟩

/-- The difference elsewhere. -/
theorem firstSub_f_rest {m : ℕ} {i j : Fin (n + 2)} {c : Fin m → Fin (n + 2)} (h : IsChain i j c)
    (hi : ¬ (i = 0 ∧ j ≠ 0)) : (firstSub x y hobj htail).f m i j c h = x.f m i j c h :=
  if_neg hi

/-- The face opposite the first vertex of the difference is that of the minuend. -/
theorem map_succAbove_firstSub :
    (firstSub x y hobj htail).map (Fin.succAboveOrderEmb 0).toOrderHom =
      x.map (Fin.succAboveOrderEmb 0).toOrderHom :=
  ext_of_forall rfl fun _ i _ _ _ =>
    heq_of_eq (firstSub_f_rest x y hobj htail _ fun e => Fin.succAbove_ne 0 i e.1)

/-- A restriction that keeps only the first vertex first commutes with the difference. -/
theorem map_firstSub (β : Fin (l + 2) →o Fin (n + 2)) (hβ : ∀ i, β i = 0 ↔ i = 0)
    (hobj' : (y.map β).obj = (x.map β).obj)
    (htail' : (x.map β).map (Fin.succAboveOrderEmb 0).toOrderHom =
      (y.map β).map (Fin.succAboveOrderEmb 0).toOrderHom) :
    (firstSub x y hobj htail).map β = firstSub (x.map β) (y.map β) hobj' htail' := by
  refine ext_of_forall rfl fun m i j c h => heq_of_eq ?_
  show firstSubValue x y hobj m (β i) (β j) (β ∘ c) _ =
    firstSubValue (x.map β) (y.map β) hobj' m i j c h
  simp only [firstSubValue, hβ, ne_eq]
  by_cases hij : i = 0 ∧ ¬ j = 0
  · simp only [if_pos hij]
    refine congrArg (x.f m (β i) (β j) (β ∘ c) _ - ·) (eq_of_heq ?_)
    exact (castObj_f_heq y x.obj hobj _).trans (castObj_f_heq (y.map β) _ hobj' h).symm
  · simp only [if_neg hij]
    rfl

/-- A simplex minus itself has zero on the chains from the first vertex. -/
theorem firstSub_self :
    firstSub x x rfl rfl = consZero (x.obj 0) (x.map (Fin.succAboveOrderEmb 0).toOrderHom) := by
  have hobj' : x.obj = (consZero (x.obj 0) (x.map (Fin.succAboveOrderEmb 0).toOrderHom)).obj :=
    funext <| Fin.cases rfl fun i => congrArg x.obj (congrFun Fin.succAbove_zero i).symm
  refine ext_of_forall hobj' fun m i j c h => ?_
  show HEq (firstSubValue x x rfl m i j c h)
    ((consZero (x.obj 0) (x.map (Fin.succAboveOrderEmb 0).toOrderHom)).f m i j c h)
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero =>
      rw [firstSubValue, if_neg fun e => e.2 rfl]
      cases m with
      | zero => rw [x.f_self]; rfl
      | succ m => rw [x.f_eq_zero m 0 0 c h fun hs => hs.lt.ne rfl]; rfl
    | succ j =>
      rw [firstSubValue, if_pos ⟨rfl, Fin.succ_ne_zero j⟩, consZero_f_first,
        show otherValue x x rfl m 0 j.succ c h = x.f m 0 j.succ c h from
          eq_of_heq (castObj_f_heq x _ rfl h)]
      refine HEq.trans (heq_of_eq (sub_self _)) ?_
      exact zero_heq rfl (congrFun hobj' _) rfl
  | succ i =>
    rw [firstSubValue, if_neg fun e => Fin.succ_ne_zero i e.1]
    have e : (consZero (x.obj 0) (x.map (Fin.succAboveOrderEmb 0).toOrderHom)).map
        (Fin.succAboveOrderEmb 0).toOrderHom = x.map (Fin.succAboveOrderEmb 0).toOrderHom := by
      refine ext_of_forall ?_ fun m' i' j' c' h' => ?_
      · exact funext fun a => (congrFun hobj' _).symm
      · show HEq (consValue (x.obj 0) (x.map (Fin.succAboveOrderEmb 0).toOrderHom) m'
          ((Fin.succAboveOrderEmb (0 : Fin (n + 2))).toOrderHom i')
          ((Fin.succAboveOrderEmb (0 : Fin (n + 2))).toOrderHom j')
          ((Fin.succAboveOrderEmb (0 : Fin (n + 2))).toOrderHom ∘ c')) _
        have key : ∀ (a b : Fin (n + 2)) (d : Fin m' → Fin (n + 2)), a = i'.succ → b = j'.succ →
            d = Fin.succ ∘ c' → HEq (consValue (x.obj 0)
              (x.map (Fin.succAboveOrderEmb 0).toOrderHom) m' a b d)
              ((x.map (Fin.succAboveOrderEmb 0).toOrderHom).f m' i' j' c' h') := by
          rintro a b d rfl rfl rfl
          refine heq_of_eq ?_
          show (x.map _).rawValue m' i' j' (dropFirst ∘ Fin.succ ∘ c') = _
          rw [show dropFirst ∘ Fin.succ ∘ c' = c' from funext fun t => dropFirst_succ (c' t)]
          exact rawValue_eq _ h'
        exact key _ _ _ (congrFun Fin.succAbove_zero i') (congrFun Fin.succAbove_zero j')
          (funext fun t => congrFun Fin.succAbove_zero (c' t))
    exact f_eq_of_map_succAbove 0 e.symm h (Fin.succ_ne_zero i)
      (fun e => not_le.2 (Fin.succ_pos i) (e ▸ h.le)) fun t e =>
        not_le.2 (Fin.succ_pos i) (e ▸ h.left_le t)

/-- A simplex minus one that is zero on the chains from the first vertex is the simplex. -/
theorem firstSub_eq_self
    (hy : ∀ m (j : Fin (n + 1)) c h, y.f m 0 j.succ c h = 0) : firstSub x y hobj htail = x := by
  refine ext_of_forall rfl fun m i j c h => heq_of_eq ?_
  by_cases hij : i = 0 ∧ j ≠ 0
  · obtain ⟨rfl, hj⟩ := hij
    obtain ⟨j, rfl⟩ := j.eq_succ_of_ne_zero hj
    rw [firstSub_f_first _ _ _ _ h hj]
    refine (congrArg (x.f m 0 j.succ c h - ·) ?_).trans (sub_zero _)
    exact eq_of_heq ((castObj_f_heq y _ hobj h).trans
      ((heq_of_eq (hy m j c h)).trans (zero_heq (congrFun hobj _) (congrFun hobj _) rfl)))
  · exact firstSub_f_rest _ _ _ _ h hij

/-- Subtracting the negative gives back the minuend. -/
theorem firstSub_cancel (z : Simplex k C (n + 1))
    (hz : ∀ m (j : Fin (n + 1)) c h, z.f m 0 j.succ c h = 0) (hobj₂ : y.obj = z.obj)
    (htail₂ : z.map (Fin.succAboveOrderEmb 0).toOrderHom =
      y.map (Fin.succAboveOrderEmb 0).toOrderHom)
    (hobj₃ : (firstSub z y hobj₂ htail₂).obj = (firstSub x y hobj htail).obj)
    (htail₃ : (firstSub x y hobj htail).map (Fin.succAboveOrderEmb 0).toOrderHom =
      (firstSub z y hobj₂ htail₂).map (Fin.succAboveOrderEmb 0).toOrderHom) :
    firstSub (firstSub x y hobj htail) (firstSub z y hobj₂ htail₂) hobj₃ htail₃ = x := by
  refine ext_of_forall rfl fun m i j c h => heq_of_eq ?_
  by_cases hij : i = 0 ∧ j ≠ 0
  · obtain ⟨rfl, hj⟩ := hij
    obtain ⟨j, rfl⟩ := j.eq_succ_of_ne_zero hj
    rw [firstSub_f_first _ _ _ _ h hj, firstSub_f_first _ _ _ _ h hj]
    have hzy : otherValue (firstSub x y hobj htail) (firstSub z y hobj₂ htail₂) hobj₃ m 0 j.succ
        c h = -otherValue x y hobj m 0 j.succ c h := by
      have e := (firstSub_f_first z y hobj₂ htail₂ h hj).trans
        ((congrArg (· - otherValue z y hobj₂ m 0 j.succ c h) (hz m j c h)).trans (zero_sub _))
      exact eq_of_heq ((castObj_f_heq _ _ hobj₃ h).trans ((heq_of_eq e).trans
        (neg_heq (congrFun (hobj₂.symm.trans hobj) 0) (congrFun (hobj₂.symm.trans hobj) j.succ)
          ((castObj_f_heq y _ hobj₂ h).trans (castObj_f_heq y _ hobj h).symm))))
    rw [hzy]
    exact (sub_neg_eq_add _ _).trans (sub_add_cancel _ _)
  · rw [firstSub_f_rest _ _ _ _ h hij]
    exact firstSub_f_rest _ _ _ _ h hij

end Simplex

end InfinityCat.DGNerve
