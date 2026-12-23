import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Through
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Values

/-!
# Cocones on a diagram in the differential graded nerve and their universality

A cocone with apex `T` on a diagram assigns to each simplex of the shape a simplex of one
dimension more, ending at `T`.  It is universal for a class of objects if a morphism from `T` to
one of them is the same as a family of morphisms on the legs, one for each simplex of the shape,
vanishing on the degenerate ones.  Then a natural family of simplices on joins with an `n`-simplex
in the class is read through `T` from a single simplex of dimension `n + 1`.

## Main definitions and results

* `InfinityCat.DGNerve.TopCocone`, `InfinityCat.DGNerve.TopCocone.IsUniversal`.
* `InfinityCat.DGNerve.TopCocone.IsUniversal.eq_of_isThrough`: the tail is unique.
* `InfinityCat.DGNerve.TopCocone.IsUniversal.exists_tail`: the tail exists.
-/

universe w v u

open CategoryTheory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat.DGNerve

open EnrichedDGCategory Simplex

variable {k : Type w} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]

/-- Simplices with the same vertices and the same values are equal. -/
theorem Simplex.ext_rawValue {N : ℕ} {x y : Simplex k C N} (hobj : x.obj = y.obj)
    (h : ∀ (m : ℕ) (i j : Fin (N + 1)) (c : Fin m → Fin (N + 1)), IsChain i j c →
      HEq (x.rawValue m i j c) (y.rawValue m i j c)) : x = y := by
  obtain ⟨X, f, h₁, h₂, h₃, h₄⟩ := x
  obtain ⟨Y, f', h₁', h₂', h₃', h₄'⟩ := y
  dsimp only at hobj
  subst hobj
  refine Simplex.ext_of_f rfl (heq_of_eq ?_)
  funext m i j c hc
  exact (rawValue_eq _ hc).symm.trans ((eq_of_heq (h m i j c hc)).trans (rawValue_eq _ hc))

/-- Differentials of corresponding morphisms correspond, and so do their differences. -/
theorem d_sub_heq {U U' V V' : C} (hU : U = U') (hV : V = V') (p p' : ℤ)
    {u : (hom (k := k) U V).X p} {u' : (hom (k := k) U' V').X p}
    {r : (hom (k := k) U V).X p'} {r' : (hom (k := k) U' V').X p'} (hu : HEq u u') (hr : HEq r r') :
    HEq (((hom (k := k) U V).d p p').hom u - r) (((hom (k := k) U' V').d p p').hom u' - r') := by
  subst hU hV
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq hr
  rfl

/-- Differentials of corresponding morphisms correspond. -/
theorem d_heq {U U' V V' : C} (hU : U = U') (hV : V = V') (p p' : ℤ)
    {u : (hom (k := k) U V).X p} {u' : (hom (k := k) U' V').X p} (hu : HEq u u') :
    HEq (((hom (k := k) U V).d p p').hom u) (((hom (k := k) U' V').d p p').hom u') := by
  subst hU hV
  obtain rfl := eq_of_heq hu
  rfl

/-- The full lower part followed by a tuple on the right. -/
def fullTuple (a : ℕ) {m n : ℕ} (d : Fin m → Fin (n + 1)) : Fin (m + a) → Fin (a + n + 1 + 1) :=
  splitChain rfl (fun t : Fin a => joinLeft a n ⟨t + 1, by omega⟩) (joinRight a n ∘ d)

/-- A chain on the left and one on the right make a chain of the join. -/
theorem isChain_join {a n b m L : ℕ} (h : m + b = L) {i : Fin (a + 1)} {e : Fin b → Fin (a + 1)}
    (he : Monotone e) (hie : ∀ t, i ≤ e t) {j : Fin (n + 1)} {d : Fin m → Fin (n + 1)}
    (hd : Monotone d) (hdj : ∀ t, d t ≤ j) :
    IsChain (joinLeft a n i) (joinRight a n j)
      (splitChain h (joinLeft a n ∘ e) (joinRight a n ∘ d)) := by
  have hlr : ∀ (w : Fin (a + 1)) (w' : Fin (n + 1)), joinLeft a n w ≤ joinRight a n w' :=
    fun w w' => Fin.le_def.2 (show (w : ℕ) ≤ a + 1 + w' by omega)
  refine ⟨hlr _ _, fun x y hxy => ?_, fun t => ?_, fun t => ?_⟩
  · have hxy' := Fin.le_def.1 hxy
    unfold splitChain
    split_ifs with hx hy
    · exact (joinLeft a n).monotone (he hxy')
    · exact hlr _ _
    · omega
    · exact (joinRight a n).monotone (hd (Fin.mk_le_mk.2 (by omega)))
  · unfold splitChain
    split_ifs
    · exact (joinLeft a n).monotone (hie _)
    · exact hlr _ _
  · unfold splitChain
    split_ifs
    · exact hlr _ _
    · exact (joinRight a n).monotone (hdj _)

/-- A full tuple is increasing. -/
theorem isChain_fullTuple (a : ℕ) {m n : ℕ} {j : Fin (n + 1)} {d : Fin m → Fin (n + 1)}
    (hd : Monotone d) (hdj : ∀ t, d t ≤ j) :
    IsChain (joinLeft a n 0) (joinRight a n j) (fullTuple a d) :=
  isChain_join rfl (e := fun t : Fin a => ⟨t + 1, by omega⟩)
    (fun _ _ h => Fin.mk_le_mk.2 (Nat.succ_le_succ h)) (fun _ => Fin.zero_le _) hd hdj

/-- A cocone with apex `T`: for each simplex of the shape a simplex of one dimension more with
last vertex `T`, compatible with the faces and degeneracies. -/
structure TopCocone {K : SSet.{max u v}} (q : K ⟶ dgNerve k C) (T : C) where
  /-- The simplex over a simplex of the shape. -/
  simplex {a : ℕ} (κ : K _⦋a⦌) : Simplex k C (a + 1)
  last {a : ℕ} (κ : K _⦋a⦌) : (simplex κ).obj (Fin.last (a + 1)) = T
  map_castSucc {a : ℕ} (κ : K _⦋a⦌) :
    (simplex κ).map Fin.castSuccOrderEmb.toOrderHom = q.app (op ⦋a⦌) κ
  map_extendLast {a b : ℕ} (f : Fin (b + 1) →o Fin (a + 1)) (κ : K _⦋a⦌) :
    (simplex κ).map (extendLast f) =
      simplex (K.map (X := op ⦋a⦌) (Y := op ⦋b⦌) (SimplexCategory.mkHom f).op κ)

/-- The interior entries of the full tuple of a simplex of dimension `a + 1`. -/
def midChain (a : ℕ) : Fin a → Fin (a + 1 + 1) := fun t => ⟨t + 1, by omega⟩

/-- The full tuple is increasing. -/
theorem isChain_midChain (a : ℕ) : IsChain (0 : Fin (a + 1 + 1)) (Fin.last _) (midChain a) :=
  ⟨Fin.zero_le _, fun _ _ h => Fin.mk_le_mk.2 (Nat.succ_le_succ h), fun _ => Fin.zero_le _,
    fun _ => Fin.le_last _⟩

namespace TopCocone

variable {K : SSet.{max u v}} {q : K ⟶ dgNerve k C} {T : C} (c : TopCocone q T)

/-- The leg at a simplex of the shape: the value on its full tuple. -/
def leg {a : ℕ} (κ : K _⦋a⦌) : (hom (k := k) ((c.simplex κ).obj 0) T).X (a : ℤ) :=
  (c.simplex κ).valueAt a rfl (c.last κ) (midChain a)

/-- Morphisms out of the apex into the objects of `P` are the families on the legs that vanish on
degenerate simplices. -/
structure IsUniversal (P : Set C) : Prop where
  eq_zero {V : C} (_ : V ∈ P) (r : ℤ) (ψ : (hom (k := k) T V).X r) :
    (∀ (a : ℕ) (κ : K _⦋a⦌) (n : ℤ) (hn : r + (a : ℤ) = n),
      comp (k := k) r a n hn ψ (c.leg κ) = 0) → ψ = 0
  exists_comp_eq {V : C} (_ : V ∈ P) (r : ℕ)
    (φ : ∀ (a : ℕ) (κ : K _⦋a⦌), (hom (k := k) ((c.simplex κ).obj 0) V).X ((r + a : ℕ) : ℤ)) :
    (∀ (a : ℕ) (κ : K _⦋a⦌), κ ∈ K.degenerate a → φ a κ = 0) →
      ∃ ψ, ∀ (a : ℕ) (κ : K _⦋a⦌),
        comp (k := k) (r : ℤ) a ((r + a : ℕ) : ℤ) (by omega) ψ (c.leg κ) = φ a κ

variable {c} {n : ℕ}

/-- The first vertices of a simplex read through the apex. -/
theorem obj_joinLeft {a : ℕ} {κ : K _⦋a⦌} {z : Simplex k C (a + n + 1)}
    (hl : z.map (joinLeft a n) = q.app (op ⦋a⦌) κ) (i : Fin (a + 1)) :
    z.obj (joinLeft a n i) = (c.simplex κ).obj i.castSucc :=
  congrFun (congrArg Simplex.obj (hl.trans (c.map_castSucc κ).symm)) i

/-- The value on a full tuple of a simplex read through the apex is the composite of the value of
the tail with the leg. -/
theorem valueAt_of_isThrough {a : ℕ} {κ : K _⦋a⦌} {y : Simplex k C (n + 1)}
    {z : Simplex k C (a + n + 1)} (h : IsThrough (c.simplex κ) y z) (hy : y.obj 0 = T) {m : ℕ}
    (j : Fin (n + 1)) (d : Fin m → Fin (n + 1)) (hd : IsStrictChain 0 j.succ (Fin.succ ∘ d))
    {V : C} (hV : y.obj j.succ = V) (hi : z.obj (joinLeft a n 0) = (c.simplex κ).obj 0)
    (hj : z.obj (joinRight a n j) = V) :
    z.valueAt (m + a) hi hj (fullTuple a d) =
      comp (k := k) (m : ℤ) a ((m + a : ℕ) : ℤ) (by omega)
        (y.valueAt m hy hV (Fin.succ ∘ d)) (c.leg κ) := by
  obtain ⟨g, hg, hx, hy', rfl⟩ := h
  let lo : Fin a → Fin (a + 1 + (n + 1) + 1) := inFirst (a + 1) (n + 1) ∘ midChain a
  let up : Fin m → Fin (a + 1 + (n + 1) + 1) := inSecond (a + 1) (n + 1) ∘ (Fin.succ ∘ d)
  have hl : IsStrictChain (inFirst (a + 1) (n + 1) 0) (junction (a + 1) (n + 1)) lo :=
    ⟨Fin.mk_lt_mk.2 (Nat.succ_pos _), fun _ _ e => Fin.mk_lt_mk.2 (Nat.succ_lt_succ e),
      fun _ => Fin.mk_lt_mk.2 (Nat.succ_pos _), fun t => Fin.mk_lt_mk.2 (Nat.succ_lt_succ t.isLt)⟩
  have hm : ∀ {u w : Fin (n + 1 + 1)}, u < w →
      inSecond (a + 1) (n + 1) u < inSecond (a + 1) (n + 1) w := fun e =>
    Fin.mk_lt_mk.2 (Nat.add_lt_add_left e _)
  have hu : IsStrictChain (junction (a + 1) (n + 1)) (inSecond (a + 1) (n + 1) j.succ) up :=
    ⟨hm hd.lt, fun _ _ e => hm (hd.strictMono e), fun t => hm (hd.left_lt t),
      fun t => hm (hd.lt_right t)⟩
  have hch : IsChain (joinLeft a n 0) (joinRight a n j) (fullTuple a d) :=
    isChain_fullTuple a (fun u w e => Fin.succ_le_succ_iff.1 (hd.strictMono.monotone e))
      fun t => Fin.succ_le_succ_iff.1 (hd.lt_right t).le
  have hskip : joinSkip a n ∘ fullTuple a d = splitChain rfl lo up := by
    rw [fullTuple, comp_splitChain]
    exact congrArg₂ (splitChain rfl) (funext fun t => joinSkip_joinLeft _)
      (funext fun t => joinSkip_joinRight _)
  refine eq_of_heq ((valueAt_heq _ hi hj _).trans ((heq_of_eq (rawValue_map g _ hch)).trans ?_))
  refine (rawValue_heq rfl rfl (joinSkip_joinLeft 0) (joinSkip_joinRight j)
    fun t => congrFun hskip t).trans ((heq_of_eq (split_splitChain hg hl rfl hu)).trans ?_)
  subst hy'
  refine comp_heq ?_ ((congrArg (fun x : Simplex k C _ => x.obj (Fin.last _)) hx).trans (c.last κ))
    hV rfl rfl _ _ ?_ ?_
  · exact congrArg (fun x : Simplex k C _ => x.obj 0) hx
  · refine (HEq.trans ?_ (valueAt_heq _ hy hV _).symm)
    exact (heq_of_eq (rawValue_map g (inSecond (a + 1) (n + 1)) hd.isChain)).symm
  · refine (HEq.trans ?_ (valueAt_heq _ rfl (c.last κ) _).symm)
    exact (heq_of_eq (rawValue_map g (inFirst (a + 1) (n + 1)) (isChain_midChain a))).symm.trans
      (rawValue_heq hx rfl rfl rfl fun _ => rfl)

variable {P : Set C}

/-- The tail of a family read through a universal apex is unique. -/
theorem IsUniversal.eq_of_isThrough (hc : c.IsUniversal P) {y y' : Simplex k C (n + 1)}
    (hy : y.obj 0 = T) (hy' : y'.obj 0 = T)
    (e : y.map (Fin.succOrderEmb _).toOrderHom = y'.map (Fin.succOrderEmb _).toOrderHom)
    (hP : ∀ j : Fin (n + 1), y.obj j.succ ∈ P)
    (z : ∀ a, K _⦋a⦌ → Simplex k C (a + n + 1))
    (h : ∀ a κ, IsThrough (c.simplex κ) y (z a κ))
    (h' : ∀ a κ, IsThrough (c.simplex κ) y' (z a κ)) : y = y' := by
  have hobj : y.obj = y'.obj := funext (Fin.cases (hy.trans hy'.symm) fun j =>
    congrFun (congrArg Simplex.obj e) j)
  refine Simplex.ext_rawValue hobj fun m i j d hch => ?_
  by_cases hs : IsStrictChain i j d
  swap
  · rcases eq_or_ne i j with rfl | hij
    · cases m with
      | zero =>
        rw [rawValue_eq _ hch, rawValue_eq _ hch, y.f_self, y'.f_self]
        exact congr_arg_heq (fun X => EnrichedDGCategory.id (k := k) X) (congrFun hobj i)
      | succ m =>
        rw [rawValue_eq _ hch, rawValue_eq _ hch, y.f_eq_zero _ _ _ _ _ hs,
          y'.f_eq_zero _ _ _ _ _ hs]
        exact zero_heq (congrFun hobj i) (congrFun hobj i) rfl
    · refine (heq_of_eq (y.valueAt_eq_zero rfl rfl (.inl hij) hs)).trans ((zero_heq (congrFun hobj i)
        (congrFun hobj j) rfl).trans (heq_of_eq (y'.valueAt_eq_zero rfl rfl (.inl hij) hs).symm))
  induction i using Fin.cases with
  | succ i =>
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (ne_of_gt ((Fin.succ_pos i).trans hs.lt))
    obtain ⟨d', rfl⟩ : ∃ d', Fin.succ ∘ d' = d := ⟨fun t => (Fin.exists_succ_eq.2 (ne_of_gt
      ((Fin.succ_pos i).trans (hs.left_lt t)))).choose,
      funext fun t => (Fin.exists_succ_eq.2 (ne_of_gt
        ((Fin.succ_pos i).trans (hs.left_lt t)))).choose_spec⟩
    have hd : IsChain i j d' := ⟨Fin.succ_le_succ_iff.1 hs.lt.le,
      fun u w l => Fin.succ_le_succ_iff.1 (hch.mono l), fun t => Fin.succ_le_succ_iff.1 (hch.left_le t),
      fun t => Fin.succ_le_succ_iff.1 (hch.le_right t)⟩
    exact (heq_of_eq (rawValue_map y _ hd)).symm.trans
      ((rawValue_heq e rfl rfl rfl fun _ => rfl).trans (heq_of_eq (rawValue_map y' _ hd)))
  | zero =>
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 (ne_of_gt hs.lt)
    obtain ⟨d', rfl⟩ : ∃ d', Fin.succ ∘ d' = d := ⟨fun t => (Fin.exists_succ_eq.2 (ne_of_gt
      (hs.left_lt t))).choose, funext fun t => (Fin.exists_succ_eq.2 (ne_of_gt
        (hs.left_lt t))).choose_spec⟩
    have hj : y'.obj j.succ = y.obj j.succ := (congrFun hobj j.succ).symm
    have key : y.valueAt m hy rfl (Fin.succ ∘ d') = y'.valueAt m hy' hj (Fin.succ ∘ d') := by
      refine sub_eq_zero.1 (hc.eq_zero (hP j) m _ fun a κ N hN => ?_)
      obtain rfl : N = ((m + a : ℕ) : ℤ) := by omega
      have hi : (z a κ).obj (joinLeft a n 0) = (c.simplex κ).obj 0 :=
        congrFun (congrArg Simplex.obj (h a κ).map_left) 0
      have hj' : (z a κ).obj (joinRight a n j) = y.obj j.succ :=
        congrFun (congrArg Simplex.obj (h a κ).map_right) j
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero,
        ← valueAt_of_isThrough (h a κ) hy j d' hs rfl hi hj',
        ← valueAt_of_isThrough (h' a κ) hy' j d' hs hj hi hj']
    exact ((valueAt_heq y hy rfl _).symm.trans (heq_of_eq key)).trans (valueAt_heq y' hy' hj _)

/-- The values of a family of simplices on joins glued from values on the two parts through the
apex. -/
theorem heq_rawValue_of_split {a : ℕ} (κ : K _⦋a⦌)
    {v : Simplex k C n} (z : ∀ a, K _⦋a⦌ → Simplex k C (a + n + 1))
    (hl : ∀ a κ, (z a κ).map (joinLeft a n) = q.app (op ⦋a⦌) κ)
    (hr : ∀ a κ, (z a κ).map (joinRight a n) = v)
    (hnat : ∀ {a b : ℕ} (f : Fin (b + 1) →o Fin (a + 1)) (κ : K _⦋a⦌),
      z b (K.map (X := op ⦋a⦌) (Y := op ⦋b⦌) (SimplexCategory.mkHom f).op κ) =
        (z a κ).map (joinHom f OrderHom.id))
    (Φ : ∀ (m : ℕ) (j : Fin (n + 1)), (Fin m → Fin (n + 1)) →
      (hom (k := k) T (v.obj j)).X (m : ℤ))
    (hΦ : ∀ (m : ℕ) (j : Fin (n + 1)) (d : Fin m → Fin (n + 1)) (a : ℕ) (κ : K _⦋a⦌),
      comp (k := k) (m : ℤ) a ((m + a : ℕ) : ℤ) (by omega) (Φ m j d) (c.leg κ) =
        (z a κ).valueAt (m + a) (obj_joinLeft (hl a κ) 0) (congrFun (congrArg Simplex.obj (hr a κ)) j)
          (fullTuple a d))
    {X : Fin (a + 1 + (n + 1) + 1) → C}
    {g : ∀ (m : ℕ) (i j : Fin (a + 1 + (n + 1) + 1)), (Fin m → Fin (a + 1 + (n + 1) + 1)) →
      (hom (k := k) (X i) (X j)).X (m : ℤ)}
    (hobj : ∀ w, (z a κ).obj w = X (joinSkip a n w))
    (hT : X (junction (a + 1) (n + 1)) = T)
    (hg : IsSplitAt g (junction (a + 1) (n + 1)))
    (hzero : ∀ (m : ℕ) (i j : Fin (a + 1 + (n + 1) + 1)) (d : Fin m → Fin (a + 1 + (n + 1) + 1)),
      IsChain i j d → i < junction (a + 1) (n + 1) → junction (a + 1) (n + 1) < j →
        ¬ IsStrictChain i j d → g m i j d = 0)
    (hfirst : ∀ (m : ℕ) (i j : Fin (a + 1 + 1)) (d : Fin m → Fin (a + 1 + 1)), IsChain i j d →
      HEq (g m (inFirst (a + 1) (n + 1) i) (inFirst (a + 1) (n + 1) j)
        (inFirst (a + 1) (n + 1) ∘ d)) ((c.simplex κ).rawValue m i j d))
    (hright : ∀ (m : ℕ) (i j : Fin (n + 1)) (d : Fin m → Fin (n + 1)), IsChain i j d →
      HEq (g m (inSecond (a + 1) (n + 1) i.succ) (inSecond (a + 1) (n + 1) j.succ)
        (inSecond (a + 1) (n + 1) ∘ (Fin.succ ∘ d))) (v.rawValue m i j d))
    (hcross : ∀ (m : ℕ) (j : Fin (n + 1)) (d : Fin m → Fin (n + 1)),
      IsStrictChain 0 j.succ (Fin.succ ∘ d) →
        HEq (g m (junction (a + 1) (n + 1)) (inSecond (a + 1) (n + 1) j.succ)
          (inSecond (a + 1) (n + 1) ∘ (Fin.succ ∘ d))) (Φ m j d))
    {N : ℕ} {i j : Fin (a + n + 1 + 1)} {d : Fin N → Fin (a + n + 1 + 1)} (hch : IsChain i j d) :
    HEq (g N (joinSkip a n i) (joinSkip a n j) (joinSkip a n ∘ d))
      ((z a κ).rawValue N i j d) := by
  classical
  have hL : ∀ w : Fin (a + n + 1 + 1), (w : ℕ) < a + 1 → ∃ e, joinLeft a n e = w := fun w hw =>
    ⟨⟨w, hw⟩, rfl⟩
  have hR : ∀ w : Fin (a + n + 1 + 1), a + 1 ≤ (w : ℕ) → ∃ e, joinRight a n e = w := fun w hw =>
    ⟨⟨w - (a + 1), by omega⟩, Fin.ext (Nat.add_sub_cancel' hw)⟩
  rcases Nat.lt_or_ge (j : ℕ) (a + 1) with hj | hj
  · obtain ⟨i, rfl⟩ := hL i ((Fin.le_def.1 hch.le).trans_lt hj)
    obtain ⟨j, rfl⟩ := hL j hj
    choose e he using fun t => hL (d t) ((Fin.le_def.1 (hch.le_right t)).trans_lt hj)
    obtain rfl : joinLeft a n ∘ e = d := funext he
    have he' : IsChain i j e := ⟨hch.le, hch.mono, hch.left_le, hch.le_right⟩
    rw [joinSkip_joinLeft, joinSkip_joinLeft, show joinSkip a n ∘ (joinLeft a n ∘ e) =
      inFirst (a + 1) (n + 1) ∘ (Fin.castSucc ∘ e) from funext fun t => joinSkip_joinLeft (e t)]
    refine (hfirst _ _ _ _ (he'.map Fin.castSuccOrderEmb.toOrderHom)).trans ?_
    exact (heq_of_eq (rawValue_map _ _ he')).symm.trans
      ((rawValue_heq ((c.map_castSucc κ).trans (hl a κ).symm) rfl rfl rfl fun _ => rfl).trans
        (heq_of_eq (rawValue_map _ _ he')))
  obtain ⟨j, rfl⟩ := hR j hj
  rcases Nat.lt_or_ge (i : ℕ) (a + 1) with hi | hi
  swap
  · obtain ⟨i, rfl⟩ := hR i hi
    choose e he using fun t => hR (d t) (hi.trans (Fin.le_def.1 (hch.left_le t)))
    obtain rfl : joinRight a n ∘ e = d := funext he
    have hm : ∀ {u w : Fin (n + 1)}, joinRight a n u ≤ joinRight a n w → u ≤ w := fun h =>
      Fin.le_def.2 (Nat.le_of_add_le_add_left h)
    have he' : IsChain i j e := ⟨hm hch.le, fun _ _ h => hm (hch.mono h),
      fun t => hm (hch.left_le t), fun t => hm (hch.le_right t)⟩
    rw [joinSkip_joinRight, joinSkip_joinRight, show joinSkip a n ∘ (joinRight a n ∘ e) =
      inSecond (a + 1) (n + 1) ∘ (Fin.succ ∘ e) from funext fun t => joinSkip_joinRight (e t)]
    exact (hright _ _ _ _ he').trans ((rawValue_heq (hr a κ).symm rfl rfl rfl fun _ => rfl).trans
      (heq_of_eq (rawValue_map _ _ he')))
  obtain ⟨i, rfl⟩ := hL i hi
  have hne : ∀ w, joinSkip a n w ≠ junction (a + 1) (n + 1) := fun w e => by
    have e' : (if (w : ℕ) < a + 1 then (w : ℕ) else w + 1) = a + 1 := congrArg Fin.val e
    split_ifs at e' <;> omega
  have hmono : StrictMono (joinSkip a n) := fun u w h => by
    refine Fin.lt_def.2 ?_
    show (if (u : ℕ) < a + 1 then (u : ℕ) else u + 1) < if (w : ℕ) < a + 1 then (w : ℕ) else w + 1
    have := Fin.lt_def.1 h
    split_ifs <;> omega
  have hiP : joinSkip a n (joinLeft a n i) < junction (a + 1) (n + 1) := by
    rw [joinSkip_joinLeft]; exact Fin.mk_lt_mk.2 i.isLt
  have hjP : junction (a + 1) (n + 1) < joinSkip a n (joinRight a n j) := by
    rw [joinSkip_joinRight]; exact Fin.mk_lt_mk.2 (Nat.lt_add_of_pos_right (Nat.succ_pos _))
  by_cases hs : IsStrictChain (joinLeft a n i) (joinRight a n j) d
  swap
  · rw [hzero _ _ _ _ (hch.map (joinSkip a n)) hiP hjP fun h =>
      hs (hch.isStrictChain_of_map (joinSkip a n) h)]
    exact (zero_heq (hobj _).symm (hobj _).symm rfl).trans (heq_of_eq ((z a κ).valueAt_eq_zero
      rfl rfl (.inl (Fin.ne_of_val_ne (show (i : ℕ) ≠ a + 1 + (j : ℕ) by omega))) hs).symm)
  obtain ⟨b, hb⟩ := exists_isCut (P := junction (a + 1) (n + 1)) (c := joinSkip a n ∘ d)
    (hmono.monotone.comp hch.mono) fun t => hne _
  obtain ⟨m, rfl⟩ : ∃ m, N = m + b := ⟨N - b, (Nat.sub_add_cancel hb.le).symm⟩
  have hlow : ∀ t : Fin (m + b), (t : ℕ) < b → (d t : ℕ) < a + 1 := fun t ht => by
    have h' : (if (d t : ℕ) < a + 1 then (d t : ℕ) else d t + 1) < a + 1 := hb.lt t ht
    split_ifs at h' <;> omega
  have hhigh : ∀ t : Fin (m + b), b ≤ (t : ℕ) → a + 1 ≤ (d t : ℕ) := fun t ht => by
    have h' : a + 1 < if (d t : ℕ) < a + 1 then (d t : ℕ) else d t + 1 := hb.gt t ht
    split_ifs at h' <;> omega
  choose e he using fun r : Fin b => hL (d ⟨r, by omega⟩) (hlow _ r.isLt)
  choose d' hd' using fun r : Fin m => hR (d ⟨b + r, by omega⟩) (hhigh _ (Nat.le_add_right b r))
  obtain rfl : splitChain rfl (joinLeft a n ∘ e) (joinRight a n ∘ d') = d := funext fun t => by
    unfold splitChain
    split_ifs with ht
    · exact he ⟨t, ht⟩
    · exact (hd' _).trans (congrArg d (Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt ht))))
  have hR' : ∀ {u w : Fin (n + 1)}, joinRight a n u < joinRight a n w → u < w := fun h =>
    Fin.lt_def.2 (Nat.lt_of_add_lt_add_left h)
  have hsplit : ∀ r : Fin m, splitChain rfl (joinLeft a n ∘ e) (joinRight a n ∘ d')
      (⟨b + r, by omega⟩ : Fin (m + b)) = joinRight a n (d' r) := fun r => by
    rw [splitChain, dif_neg (by simp)]
    exact congrArg (joinRight a n ∘ d') (Fin.ext (Nat.add_sub_cancel_left b r))
  have hsplit' : ∀ r : Fin b, splitChain rfl (joinLeft a n ∘ e) (joinRight a n ∘ d')
      (⟨r, by omega⟩ : Fin (m + b)) = joinLeft a n (e r) := fun r => by
    rw [splitChain, dif_pos r.isLt]
    rfl
  have hd : IsStrictChain 0 j.succ (Fin.succ ∘ d') := by
    refine ⟨Fin.succ_pos _, fun u w h => Fin.succ_lt_succ_iff.2 (hR' ?_), fun _ => Fin.succ_pos _,
      fun t => Fin.succ_lt_succ_iff.2 (hR' ?_)⟩
    · rw [← hsplit, ← hsplit]
      exact hs.strictMono (Fin.mk_lt_mk.2 (Nat.add_lt_add_left h b))
    · rw [← hsplit]
      exact hs.lt_right _
  have hie : ∀ r, i < e r := fun r => by
    have := hs.left_lt ⟨r, by omega⟩
    rw [hsplit' r] at this
    exact this
  have hemono : StrictMono e := fun u w h => by
    have := hs.strictMono (show (⟨u, by omega⟩ : Fin (m + b)) < ⟨w, by omega⟩ from h)
    rw [hsplit' u, hsplit' w] at this
    exact this
  let f : Fin (b + 1) →o Fin (a + 1) := ⟨Fin.cases i e, fun u w h => by
    induction u using Fin.cases with
    | zero =>
      induction w using Fin.cases with
      | zero => exact le_rfl
      | succ w => exact (hie w).le
    | succ u =>
      induction w using Fin.cases with
      | zero => exact absurd h (not_le.2 (Fin.succ_pos u))
      | succ w => exact hemono.monotone (Fin.succ_le_succ_iff.1 h)⟩
  let lo : Fin b → Fin (a + 1 + (n + 1) + 1) := inFirst (a + 1) (n + 1) ∘ (Fin.castSucc ∘ e)
  let up : Fin m → Fin (a + 1 + (n + 1) + 1) := inSecond (a + 1) (n + 1) ∘ (Fin.succ ∘ d')
  have hskip : joinSkip a n ∘ splitChain rfl (joinLeft a n ∘ e) (joinRight a n ∘ d') =
      splitChain rfl lo up := by
    rw [comp_splitChain]
    exact congrArg₂ (splitChain rfl) (funext fun t => joinSkip_joinLeft _)
      (funext fun t => joinSkip_joinRight _)
  have hlo : IsStrictChain (inFirst (a + 1) (n + 1) i.castSucc) (junction (a + 1) (n + 1)) lo :=
    ⟨Fin.mk_lt_mk.2 i.isLt, fun u w h => Fin.mk_lt_mk.2 (hemono h), fun t => Fin.mk_lt_mk.2 (hie t),
      fun t => Fin.mk_lt_mk.2 (e t).isLt⟩
  have hm : ∀ {u w : Fin (n + 1 + 1)}, u < w →
      inSecond (a + 1) (n + 1) u < inSecond (a + 1) (n + 1) w := fun e =>
    Fin.mk_lt_mk.2 (Nat.add_lt_add_left e _)
  have hup : IsStrictChain (junction (a + 1) (n + 1)) (inSecond (a + 1) (n + 1) j.succ) up :=
    ⟨hm hd.lt, fun _ _ e => hm (hd.strictMono e), fun t => hm (hd.left_lt t),
      fun t => hm (hd.lt_right t)⟩
  rw [hskip, joinSkip_joinLeft, joinSkip_joinRight, split_splitChain hg hlo rfl hup]
  let κ' : K _⦋b⦌ := K.map (X := op ⦋a⦌) (Y := op ⦋b⦌) (SimplexCategory.mkHom f).op κ
  have hκ : (c.simplex κ).map (extendLast f) = c.simplex κ' := c.map_extendLast f κ
  have h₀ : X (inFirst (a + 1) (n + 1) i.castSucc) = (c.simplex κ').obj 0 := by
    rw [← joinSkip_joinLeft, ← hobj, obj_joinLeft (hl a κ) i, ← hκ]
    exact congrArg (c.simplex κ).obj (extendLast_castSucc f 0).symm
  have hj₀ : X (inSecond (a + 1) (n + 1) j.succ) = v.obj j := by
    rw [← joinSkip_joinRight, ← hobj]
    exact congrFun (congrArg Simplex.obj (hr a κ)) j
  refine (comp_heq h₀ hT hj₀ rfl rfl _ (by omega) (hcross m j d' hd)
    (l' := c.leg κ') ?_).trans ((heq_of_eq (hΦ m j d' b κ')).trans ?_)
  · refine (hfirst b i.castSucc (Fin.last _) (Fin.castSucc ∘ e) ⟨Fin.le_last _, fun _ _ h =>
      hemono.monotone h, fun t => (hie t).le, fun _ => Fin.le_last _⟩).trans
      (HEq.trans ?_ (valueAt_heq _ rfl (c.last κ') _).symm)
    refine HEq.trans ?_ ((heq_of_eq (rawValue_map _ (extendLast f) (isChain_midChain b))).symm.trans
      (rawValue_heq hκ rfl rfl rfl fun _ => rfl))
    refine rawValue_heq rfl rfl (extendLast_castSucc f 0).symm (extendLast_last f).symm fun t => ?_
    exact (extendLast_castSucc f t.succ).symm.trans (congrArg (extendLast f) (Fin.ext rfl))
  · have hfull : IsChain (joinLeft b n 0) (joinRight b n j) (fullTuple b d') :=
      isChain_fullTuple b (fun u w h => Fin.succ_le_succ_iff.1 (hd.strictMono.monotone h))
        fun t => Fin.succ_le_succ_iff.1 (hd.lt_right t).le
    refine (valueAt_heq _ _ _ _).trans ((rawValue_heq (hnat f κ) rfl rfl rfl fun _ => rfl).trans
      ((heq_of_eq (rawValue_map _ _ hfull)).trans ?_))
    refine rawValue_heq rfl rfl (joinHom_joinLeft _ _ _) (joinHom_joinRight _ _ _) fun t => ?_
    show joinHom f OrderHom.id (fullTuple b d' t) = _
    rw [fullTuple, ← Function.comp_apply (f := joinHom f OrderHom.id), comp_splitChain]
    refine congrFun (congrArg₂ (splitChain rfl) (funext fun r => ?_) (funext fun r => ?_)) t
    · exact joinHom_joinLeft f _ _
    · exact joinHom_joinRight f _ _

/-- A natural family of simplices on joins, ending in the class, is read through a universal apex
from a single simplex. -/
theorem IsUniversal.exists_tail (hc : c.IsUniversal P) (v : Simplex k C n)
    (hv : ∀ j, v.obj j ∈ P) (z : ∀ a, K _⦋a⦌ → Simplex k C (a + n + 1))
    (hl : ∀ a κ, (z a κ).map (joinLeft a n) = q.app (op ⦋a⦌) κ)
    (hr : ∀ a κ, (z a κ).map (joinRight a n) = v)
    (hnat : ∀ {a b : ℕ} (f : Fin (b + 1) →o Fin (a + 1)) (κ : K _⦋a⦌),
      z b (K.map (X := op ⦋a⦌) (Y := op ⦋b⦌) (SimplexCategory.mkHom f).op κ) =
        (z a κ).map (joinHom f OrderHom.id)) :
    ∃ y : Simplex k C (n + 1), y.obj 0 = T ∧ y.map (Fin.succOrderEmb _).toOrderHom = v ∧
      ∀ a κ, IsThrough (c.simplex κ) y (z a κ) := by
  classical
  have hφ : ∀ (m : ℕ) (j : Fin (n + 1)) (d : Fin m → Fin (n + 1)) (a : ℕ) (κ : K _⦋a⦌),
      κ ∈ K.degenerate a → (z a κ).valueAt (m + a) (obj_joinLeft (c := c) (hl a κ) 0)
        (congrFun (congrArg Simplex.obj (hr a κ)) j) (fullTuple a d) = 0 := by
    intro m j d a κ hκ
    obtain _ | a := a
    · simp [SSet.degenerate_zero] at hκ
    rw [SSet.degenerate_eq_iUnion_range_σ] at hκ
    obtain ⟨i, l, rfl⟩ : ∃ i : Fin (a + 1), ∃ l, K.σ i l = κ := by simpa using hκ
    by_cases hs : IsStrictChain (joinLeft (a + 1) n 0) (joinRight (a + 1) n j) (fullTuple (a + 1) d)
    swap
    · exact valueAt_eq_zero _ _ _ (.inr (Nat.succ_ne_zero _)) hs
    let F := joinHom (SimplexCategory.σ i).toOrderHom (OrderHom.id (α := Fin (n + 1)))
    have hσ : z (a + 1) (K.σ i l) = (z a l).map F := hnat (SimplexCategory.σ i).toOrderHom l
    have hF : ¬ IsStrictChain (F (joinLeft (a + 1) n 0)) (F (joinRight (a + 1) n j))
        (F ∘ fullTuple (a + 1) d) := fun h => by
      have hFl : ∀ w : Fin (a + 1 + 1), F (joinLeft (a + 1) n w) =
          joinLeft a n (i.predAbove w) := fun w => joinHom_joinLeft _ _ _
      have hat : ∀ (t : ℕ) (ht : t < a + 1), fullTuple (a + 1) d ⟨t, by omega⟩ =
          joinLeft (a + 1) n ⟨t + 1, by omega⟩ := fun t ht => dif_pos ht
      have heq : F (joinLeft (a + 1) n i.castSucc) = F (joinLeft (a + 1) n i.succ) := by
        rw [hFl, hFl, Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
      refine lt_irrefl (F (joinLeft (a + 1) n i.castSucc)) ?_
      conv_rhs => rw [heq]
      rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
      · have h₁ : F (joinLeft (a + 1) n 0) < F (fullTuple (a + 1) d ⟨i, by omega⟩) := h.left_lt _
        rw [hat i i.isLt] at h₁
        rwa [show i.castSucc = 0 from Fin.ext hi]
      · have h₁ : F (fullTuple (a + 1) d ⟨i - 1, by omega⟩) < F (fullTuple (a + 1) d ⟨i, by omega⟩) :=
          h.strictMono (Fin.mk_lt_mk.2 (by omega))
        rw [hat i i.isLt, hat (i - 1) (by omega)] at h₁
        rwa [show i.castSucc = ⟨(i : ℕ) - 1 + 1, by omega⟩ from Fin.ext (Nat.sub_add_cancel hi).symm]
    refine eq_of_heq (((valueAt_heq _ _ _ _).trans
      (rawValue_heq hσ rfl rfl rfl fun _ => rfl)).trans ?_)
    rw [rawValue_map _ _ hs.isChain]
    refine (heq_of_eq ((z a l).valueAt_eq_zero rfl rfl (.inr (Nat.succ_ne_zero _)) hF)).trans
      (zero_heq ?_ ?_ rfl)
    · exact (congrFun (congrArg Simplex.obj hσ) _).symm.trans (obj_joinLeft (c := c) (hl _ _) 0)
    · exact (congrFun (congrArg Simplex.obj hσ) _).symm.trans
        (congrFun (congrArg Simplex.obj (hr _ _)) j)
  choose Φ hΦ using fun (m : ℕ) (j : Fin (n + 1)) (d : Fin m → Fin (n + 1)) =>
    hc.exists_comp_eq (hv j) m (fun a κ => (z a κ).valueAt (m + a)
      (obj_joinLeft (c := c) (hl a κ) 0) (congrFun (congrArg Simplex.obj (hr a κ)) j)
      (fullTuple a d)) (hφ m j d)
  have hΦ0 : ∀ (m : ℕ) (j : Fin (n + 1)) (d : Fin (m + 1) → Fin (n + 1)),
      ¬ IsStrictChain 0 j.succ (Fin.succ ∘ d) → Φ (m + 1) j d = 0 := fun m j d hd => by
    refine hc.eq_zero (hv j) _ _ fun a κ N hN => ?_
    obtain rfl : N = ((m + 1 + a : ℕ) : ℤ) := by omega
    refine (hΦ _ j d a κ).trans (valueAt_eq_zero _ _ _ (.inr (by omega)) fun hs => hd
      ⟨Fin.succ_pos _, fun u w e => Fin.succ_lt_succ_iff.2 ?_, fun _ => Fin.succ_pos _,
        fun t => Fin.succ_lt_succ_iff.2 ?_⟩)
    · have := hs.strictMono (show (⟨a + u, by omega⟩ : Fin (m + 1 + a)) < ⟨a + w, by omega⟩ from
        Nat.add_lt_add_left e a)
      simp only [fullTuple, splitChain, Nat.not_lt.2 (Nat.le_add_right a _), dif_neg, not_false_eq_true,
        Nat.add_sub_cancel_left, Function.comp_apply] at this
      exact Fin.lt_def.2 (Nat.lt_of_add_lt_add_left this)
    · have := hs.lt_right (⟨a + t, by omega⟩ : Fin (m + 1 + a))
      simp only [fullTuple, splitChain, Nat.not_lt.2 (Nat.le_add_right a _), dif_neg, not_false_eq_true,
        Nat.add_sub_cancel_left, Function.comp_apply] at this
      exact Fin.lt_def.2 (Nat.lt_of_add_lt_add_left this)
  let Y : Fin (n + 1 + 1) → C := Fin.cases T v.obj
  let pr : Fin (n + 1 + 1) → Fin (n + 1) := Fin.cases 0 id
  let unit : ∀ m : ℕ, (hom (k := k) T T).X (m : ℤ) := fun m => match m with
    | 0 => EnrichedDGCategory.id (k := k) T
    | _ + 1 => 0
  let fy : ∀ (m : ℕ) (i j : Fin (n + 1 + 1)), (Fin m → Fin (n + 1 + 1)) →
      (hom (k := k) (Y i) (Y j)).X (m : ℤ) := fun m =>
    Fin.cases (motive := fun i => ∀ j : Fin (n + 1 + 1), (Fin m → Fin (n + 1 + 1)) →
        (hom (k := k) (Y i) (Y j)).X (m : ℤ))
      (Fin.cases (motive := fun j => (Fin m → Fin (n + 1 + 1)) →
          (hom (k := k) (Y 0) (Y j)).X (m : ℤ)) (fun _ => unit m)
        fun j d => if ∀ t, d t ≠ 0 then Φ m j (pr ∘ d) else 0)
      fun i => Fin.cases (motive := fun j => (Fin m → Fin (n + 1 + 1)) →
          (hom (k := k) (Y i.succ) (Y j)).X (m : ℤ)) (fun _ => 0)
        fun j d => v.rawValue m i j (pr ∘ d)
  have fy_zero : ∀ (m : ℕ) (j : Fin (n + 1)) (d : Fin m → Fin (n + 1)),
      fy m 0 j.succ (Fin.succ ∘ d) = Φ m j d := fun m j d => if_pos fun t => Fin.succ_ne_zero _
  have hlift : ∀ {m : ℕ} {i j : Fin (n + 1)} {d : Fin m → Fin (n + 1 + 1)},
      IsChain i.succ j.succ d → ∃ d', Fin.succ ∘ d' = d ∧ IsChain i j d' := fun {m i j d} h => by
    choose d' hd' using fun t => Fin.exists_succ_eq.2
      (ne_of_gt ((Fin.succ_pos i).trans_le (h.left_le t)))
    refine ⟨d', funext hd', Fin.succ_le_succ_iff.1 h.le, fun u w e => Fin.succ_le_succ_iff.1 ?_,
      fun t => Fin.succ_le_succ_iff.1 ?_, fun t => Fin.succ_le_succ_iff.1 ?_⟩
    · rw [hd', hd']; exact h.mono e
    · rw [hd']; exact h.left_le t
    · rw [hd']; exact h.le_right t
  have fy_eq_zero : ∀ (m : ℕ) (i j : Fin (n + 1 + 1)) (d : Fin (m + 1) → Fin (n + 1 + 1)),
      IsChain i j d → ¬ IsStrictChain i j d → fy (m + 1) i j d = 0 := fun m i j d h hs => by
    induction j using Fin.cases with
    | zero =>
      obtain rfl : i = 0 := le_antisymm h.le (Fin.zero_le _)
      rfl
    | succ j =>
      induction i using Fin.cases with
      | zero =>
        show (if ∀ t, d t ≠ 0 then Φ (m + 1) j (pr ∘ d) else 0) = 0
        split_ifs with hd
        · refine hΦ0 m j _ fun h' => hs ?_
          have he : Fin.succ ∘ (pr ∘ d) = d := funext fun t => by
            obtain ⟨w, hw⟩ := Fin.exists_succ_eq.2 (hd t)
            show Fin.succ (pr (d t)) = d t
            rw [← hw]
            rfl
          rwa [he] at h'
        · rfl
      | succ i =>
        obtain ⟨d', rfl, hd'⟩ := hlift h
        exact v.valueAt_eq_zero rfl rfl (.inr (Nat.succ_ne_zero _)) fun h' => hs
          ⟨Fin.succ_lt_succ_iff.2 h'.lt, fun _ _ e => Fin.succ_lt_succ_iff.2 (h'.strictMono e),
            fun t => Fin.succ_lt_succ_iff.2 (h'.left_lt t),
            fun t => Fin.succ_lt_succ_iff.2 (h'.lt_right t)⟩
  have heq_succ : ∀ {m : ℕ} {i j : Fin (n + 1)} {d : Fin m → Fin (n + 1)}, IsChain i j d →
      BoundaryEq fy m i.succ j.succ (Fin.succ ∘ d) := fun {m i j d} h =>
    (boundaryEq_pullback (g := fy) (f := v.rawValue) Fin.succ (fun _ => rfl) (S := fun _ => True)
      (fun _ _ _ _ _ _ => HEq.rfl) h trivial fun _ => trivial).2 (v.boundaryEq_rawValue h)
  have heq_zero : ∀ {m : ℕ} {j : Fin (n + 1)} {d : Fin m → Fin (n + 1 + 1)},
      IsStrictChain 0 j.succ d → BoundaryEq fy m 0 j.succ d := by
    intro m j d hd
    obtain ⟨d, rfl⟩ : ∃ d', Fin.succ ∘ d' = d := ⟨fun t => (Fin.exists_succ_eq.2 (ne_of_gt
      (hd.left_lt t))).choose, funext fun t => (Fin.exists_succ_eq.2 (ne_of_gt
        (hd.left_lt t))).choose_spec⟩
    have key : ∀ (a : ℕ) (κ : K _⦋a⦌), ∃ (X : Fin (a + 1 + (n + 1) + 1) → C)
        (g : ∀ (m : ℕ) (i j : Fin (a + 1 + (n + 1) + 1)), (Fin m → Fin (a + 1 + (n + 1) + 1)) →
          (hom (k := k) (X i) (X j)).X (m : ℤ))
        (l : Fin a → Fin (a + 1 + (n + 1) + 1)),
        (∀ w, Y w = X (inSecond (a + 1) (n + 1) w)) ∧ IsSplitAt g (junction (a + 1) (n + 1)) ∧
        IsStrictChain (inFirst (a + 1) (n + 1) 0) (junction (a + 1) (n + 1)) l ∧
        BoundaryEq g a (inFirst (a + 1) (n + 1) 0) (junction (a + 1) (n + 1)) l ∧
        X (inFirst (a + 1) (n + 1) 0) = (c.simplex κ).obj 0 ∧
        HEq (g a (inFirst (a + 1) (n + 1) 0) (junction (a + 1) (n + 1)) l) (c.leg κ) ∧
        (∀ (m : ℕ) (i j : Fin (n + 1 + 1)) (d : Fin m → Fin (n + 1 + 1)), IsChain i j d → j ≠ 0 →
          HEq (g m (inSecond (a + 1) (n + 1) i) (inSecond (a + 1) (n + 1) j)
            (inSecond (a + 1) (n + 1) ∘ d)) (fy m i j d)) ∧
        ∀ {L : ℕ} (hL : m + a = L),
          BoundaryEq g L (inFirst (a + 1) (n + 1) 0) (inSecond (a + 1) (n + 1) j.succ)
            (splitChain hL l (inSecond (a + 1) (n + 1) ∘ (Fin.succ ∘ d))) := by
      intro a κ
      let X : Fin (a + 1 + (n + 1) + 1) → C := fun w =>
        if (w : ℕ) ≤ a + 1 then (c.simplex κ).obj (toFirst (a + 1) (n + 1) w)
        else Y (toSecond (a + 1) (n + 1) w)
      have hX₁ : ∀ w, (c.simplex κ).obj w = X (inFirst (a + 1) (n + 1) w) := fun w =>
        ((if_pos (Fin.is_le w)).trans
          (congrArg (c.simplex κ).obj (Fin.ext (min_eq_left (Fin.is_le w))))).symm
      have hX₂ : ∀ w, Y w = X (inSecond (a + 1) (n + 1) w) := fun w => by
        induction w using Fin.cases with
        | zero =>
          refine (c.last κ).symm.trans ((hX₁ (Fin.last _)).trans (congrArg X (Fin.ext ?_)))
          rfl
        | succ w =>
          exact (congrArg Y (Fin.ext (Nat.add_sub_cancel_left (a + 1) _).symm)).trans
            (if_neg (show ¬ a + 1 + ((w : ℕ) + 1) ≤ a + 1 by omega)).symm
      obtain ⟨g, hfirst, hsecond, hsplit, hgz⟩ := exists_glueValues (X := X)
        (fun m i j d => (c.simplex κ).valueAt m (hX₁ i) (hX₁ j) d)
        (fun m i j d => cast (congrArg₂ (fun U V => ((hom (k := k) U V).X (m : ℤ) : Type v))
          (hX₂ i) (hX₂ j)) (fy m i j d))
      have hfirst' : ∀ (m : ℕ) (i j : Fin (a + 1 + 1)) (d : Fin m → Fin (a + 1 + 1)),
          IsChain i j d → HEq (g m (inFirst (a + 1) (n + 1) i) (inFirst (a + 1) (n + 1) j)
            (inFirst (a + 1) (n + 1) ∘ d)) ((c.simplex κ).rawValue m i j d) :=
        fun m i j d h => (heq_of_eq (hfirst m i j d h)).trans (valueAt_heq _ _ _ _)
      have hsecond' : ∀ (m : ℕ) (i j : Fin (n + 1 + 1)) (d : Fin m → Fin (n + 1 + 1)),
          IsChain i j d → j ≠ 0 → HEq (g m (inSecond (a + 1) (n + 1) i)
            (inSecond (a + 1) (n + 1) j) (inSecond (a + 1) (n + 1) ∘ d)) (fy m i j d) :=
        fun m i j d h hj => (heq_of_eq (hsecond m i j d h hj)).trans (cast_heq _ _)
      have hobj : ∀ w, (z a κ).obj w = X (joinSkip a n w) := fun w => by
        rcases Nat.lt_or_ge (w : ℕ) (a + 1) with hw | hw
        · obtain ⟨w, rfl⟩ : ∃ e, joinLeft a n e = w := ⟨⟨w, hw⟩, rfl⟩
          rw [joinSkip_joinLeft, ← hX₁]
          exact obj_joinLeft (hl a κ) w
        · obtain ⟨w, rfl⟩ : ∃ e, joinRight a n e = w :=
            ⟨⟨w - (a + 1), by omega⟩, Fin.ext (Nat.add_sub_cancel' hw)⟩
          rw [joinSkip_joinRight, ← hX₂]
          exact congrFun (congrArg Simplex.obj (hr a κ)) w
      refine ⟨X, g, inFirst (a + 1) (n + 1) ∘ midChain a, hX₂, hsplit,
        ⟨Fin.mk_lt_mk.2 (Nat.succ_pos _), fun _ _ e => Fin.mk_lt_mk.2 (Nat.succ_lt_succ e),
          fun _ => Fin.mk_lt_mk.2 (Nat.succ_pos _),
          fun t => Fin.mk_lt_mk.2 (Nat.succ_lt_succ t.isLt)⟩, ?_, (hX₁ 0).symm, ?_, hsecond',
        fun {L} hL => ?_⟩
      · exact (boundaryEq_pullback (g := g) (f := (c.simplex κ).rawValue) (inFirst (a + 1) (n + 1))
          hX₁ (S := fun _ => True) (fun m i j d h _ => hfirst' m i j d h) (isChain_midChain a)
          trivial fun _ => trivial).2 ((c.simplex κ).boundaryEq_rawValue (isChain_midChain a))
      · exact (hfirst' _ _ _ _ (isChain_midChain a)).trans (valueAt_heq _ rfl (c.last κ) _).symm
      · have hch : IsChain (joinLeft a n 0) (joinRight a n j) (fullTuple a d) :=
          isChain_fullTuple a (fun u w e => Fin.succ_le_succ_iff.1 (hd.strictMono.monotone e))
            fun t => Fin.succ_le_succ_iff.1 (hd.lt_right t).le
        subst hL
        have hskip : joinSkip a n ∘ fullTuple a d = splitChain rfl
            (inFirst (a + 1) (n + 1) ∘ midChain a) (inSecond (a + 1) (n + 1) ∘ (Fin.succ ∘ d)) := by
          rw [fullTuple, comp_splitChain]
          exact congrArg₂ (splitChain rfl) (funext fun t => joinSkip_joinLeft _)
            (funext fun t => joinSkip_joinRight _)
        rw [← hskip, show inFirst (a + 1) (n + 1) 0 = joinSkip a n (joinLeft a n 0) from
          (joinSkip_joinLeft 0).symm, ← joinSkip_joinRight]
        refine (boundaryEq_pullback (g := g) (f := (z a κ).rawValue) (joinSkip a n) hobj
          (S := fun _ => True) (fun m i j d h _ => ?_) hch trivial fun _ => trivial).2
          ((z a κ).boundaryEq_rawValue hch)
        exact heq_rawValue_of_split κ z hl hr hnat Φ hΦ hobj (hX₂ 0).symm hsplit
          (fun m i j d _ hi hj hs => hgz m i j d hi hj (.inr hs)) hfirst'
          (fun m i j d h => hsecond' m i.succ j.succ _ (h.map (Fin.succOrderEmb _).toOrderHom)
            (Fin.succ_ne_zero _))
          (fun m j d h => (hsecond' m 0 j.succ _ h.isChain (Fin.succ_ne_zero _)).trans
            (heq_of_eq (fy_zero m j d))) h
    have hm : ∀ {a : ℕ} {u w : Fin (n + 1 + 1)}, u < w →
        inSecond (a + 1) (n + 1) u < inSecond (a + 1) (n + 1) w := fun e =>
      Fin.mk_lt_mk.2 (Nat.add_lt_add_left e _)
    cases m with
    | zero =>
      refine hc.eq_zero (hv j) (-1) _ fun a κ N hN => ?_
      obtain rfl : N = (a : ℤ) - 1 := by omega
      obtain ⟨X, g, l, hY, hg, hlo, hle, hU, hleg, hsec, hw⟩ := key a κ
      refine eq_of_heq (HEq.trans ?_ ((heq_of_eq (comp_d_eq_zero hg hlo hle
        (u := inSecond (a + 1) (n + 1) ∘ (Fin.succ ∘ d)) ⟨hm hd.lt, fun t => t.elim0,
          fun t => t.elim0, fun t => t.elim0⟩ (hw (zero_add a)))).trans
        (zero_heq hU (hY j.succ).symm rfl)))
      refine comp_heq hU.symm (hY 0) (hY j.succ) rfl rfl _ _
        (d_heq (hY 0) (hY j.succ) _ _ ?_) hleg.symm
      exact ((hsec 0 0 j.succ _ hd.isChain (Fin.succ_ne_zero _))).symm
    | succ m =>
      show _ = rhs fy m 0 j.succ (Fin.succ ∘ d)
      refine sub_eq_zero.1 (hc.eq_zero (hv j) (m : ℤ) _ fun a κ N hN => ?_)
      obtain rfl : N = ((m + a : ℕ) : ℤ) := by omega
      obtain ⟨X, g, l, hY, hg, hlo, hle, hU, hleg, hsec, hw⟩ := key a κ
      refine eq_of_heq (HEq.trans ?_ ((heq_of_eq (comp_d_sub_rhs_eq_zero hg hlo hle
        (u := inSecond (a + 1) (n + 1) ∘ (Fin.succ ∘ d)) ⟨hm hd.lt, fun _ _ e => hm (hd.strictMono e),
          fun t => hm (hd.left_lt t), fun t => hm (hd.lt_right t)⟩ (hw (Nat.succ_add m a)))).trans
        (zero_heq hU (hY j.succ).symm rfl)))
      refine comp_heq hU.symm (hY 0) (hY j.succ) rfl rfl _ _
        (d_sub_heq (hY 0) (hY j.succ) _ _ ?_ ?_) hleg.symm
      · exact ((hsec _ 0 j.succ _ hd.isChain (Fin.succ_ne_zero _))).symm
      · exact (rhs_pullback (g := g) (f := fy) (inSecond (a + 1) (n + 1)) hY (S := fun w => w ≠ 0)
          hsec hd.isChain (Fin.succ_ne_zero _) fun t => Fin.succ_ne_zero _).symm
  let y : Simplex k C (n + 1) :=
    { obj := Y
      f := fun m i j d _ => fy m i j d
      f_self := fun i d h => by
        induction i using Fin.cases with
        | zero => rfl
        | succ i =>
          obtain ⟨d', rfl, hd'⟩ := hlift h
          exact (v.rawValue_eq hd').trans (v.f_self i d' hd')
      f_eq_zero := fun m i j d h hs => fy_eq_zero m i j d h hs
      d_f_zero := fun i j d h hs => by
        induction j using Fin.cases with
        | zero => exact absurd hs.lt (not_lt.2 (Fin.zero_le _))
        | succ j =>
          induction i using Fin.cases with
          | zero => exact heq_zero hs
          | succ i =>
            obtain ⟨d', rfl, hd'⟩ := hlift h
            exact heq_succ hd'
      d_f_succ := fun m i j d h hs => by
        induction j using Fin.cases with
        | zero => exact absurd hs.lt (not_lt.2 (Fin.zero_le _))
        | succ j =>
          induction i using Fin.cases with
          | zero => exact heq_zero hs
          | succ i =>
            obtain ⟨d', rfl, hd'⟩ := hlift h
            exact heq_succ hd' }
  have hy : y.map (Fin.succOrderEmb _).toOrderHom = v := by
    refine Simplex.ext_rawValue rfl fun m i j d h => ?_
    exact (heq_of_eq (rawValue_map y _ h)).trans
      (heq_of_eq (y.rawValue_eq (h.map (Fin.succOrderEmb _).toOrderHom)))
  refine ⟨y, rfl, hy, fun a κ => ?_⟩
  obtain ⟨G, hG₁, hG₂, hG⟩ := exists_glue (c.simplex κ) y (c.last κ)
  refine ⟨G, hG, hG₁, hG₂, ?_⟩
  have hY : ∀ w, G.obj (inSecond (a + 1) (n + 1) w) = Y w := fun w =>
    congrFun (congrArg Simplex.obj hG₂) w
  have hobj : ∀ w, (z a κ).obj w = G.obj (joinSkip a n w) := fun w => by
    rcases Nat.lt_or_ge (w : ℕ) (a + 1) with hw | hw
    · obtain ⟨w, rfl⟩ : ∃ e, joinLeft a n e = w := ⟨⟨w, hw⟩, rfl⟩
      rw [joinSkip_joinLeft, obj_joinLeft (c := c) (hl a κ) w]
      exact (congrFun (congrArg Simplex.obj hG₁) _).symm
    · obtain ⟨w, rfl⟩ : ∃ e, joinRight a n e = w :=
        ⟨⟨w - (a + 1), by omega⟩, Fin.ext (Nat.add_sub_cancel' hw)⟩
      rw [joinSkip_joinRight, hY]
      exact congrFun (congrArg Simplex.obj (hr a κ)) w
  have hsec : ∀ (m : ℕ) (i j : Fin (n + 1 + 1)) (d : Fin m → Fin (n + 1 + 1)), IsChain i j d →
      HEq (G.rawValue m (inSecond (a + 1) (n + 1) i) (inSecond (a + 1) (n + 1) j)
        (inSecond (a + 1) (n + 1) ∘ d)) (fy m i j d) := fun m i j d h =>
    (heq_of_eq (rawValue_map G _ h)).symm.trans
      ((rawValue_heq hG₂ rfl rfl rfl fun _ => rfl).trans (heq_of_eq (y.rawValue_eq h)))
  refine (Simplex.ext_rawValue (funext hobj) fun m i j d h =>
    HEq.trans ?_ (heq_of_eq (rawValue_map G _ h)).symm).symm
  refine (heq_rawValue_of_split κ z hl hr hnat Φ hΦ hobj (hY 0) hG
    (fun m i j d h hi hj hs => G.valueAt_eq_zero rfl rfl (.inl (hi.trans hj).ne) hs)
    (fun m i j d h => (heq_of_eq (rawValue_map G _ h)).symm.trans
      (rawValue_heq hG₁ rfl rfl rfl fun _ => rfl))
    (fun m i j d h => hsec m i.succ j.succ _ (h.map (Fin.succOrderEmb _).toOrderHom))
    (fun m j d h => (hsec m 0 j.succ _ h.isChain).trans (heq_of_eq (fy_zero m j d))) h).symm

end TopCocone

end InfinityCat.DGNerve
