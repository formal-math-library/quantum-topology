import Canon.Lemmas.FurtherTheory.LinkAugmentation.Chain
import Canon.Lemmas.FurtherTheory.LinkAugmentation.Longitude
import Canon.Lemmas.NgDGA.BraidTwist
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Mathlib.Tactic.FieldSimp

/-!
# Augmentations of a link from its abelian representations

At `Q = 1` every link has an augmentation for all values of its meridians, the longitude of a
component being the product of the meridians of the others to the linking numbers.
-/

noncomputable section

namespace FurtherTheory.LinkAugmentation

open KnotContact Equiv

variable {K : Type*} [Field K] {n : ℕ}

/-- The values of the cords for which the matrix `A` has the entries `c i * (1 - μ j) / c j`. -/
def abelianCord (c μ : Fin n → Kˣ) (q : {q : Fin n × Fin n // q.1 ≠ q.2}) : K :=
  if q.1.1 < q.1.2 then c q.1.1 * (1 - μ q.1.2) / c q.1.2
  else -(c q.1.1 * (1 - μ q.1.2) / c q.1.2 / μ q.1.2)

/-- The weights of the strands after a letter. -/
def letterWeight (μ : Fin n → Kˣ) (g : Fin (n - 1) × Bool) (c : Fin n → Kˣ) (i : Fin n) : Kˣ :=
  c (swap (letterFst g.1) (letterSnd g.1) i) *
    if g.2 then (if i = letterFst g.1 then (μ (letterFst g.1))⁻¹ else 1)
    else if i = letterSnd g.1 then μ (letterSnd g.1) else 1

theorem values_comp_letter (c μ : Fin n → Kˣ) (g : Fin (n - 1) × Bool) :
    (values μ (abelianCord c μ)).comp (homologyLetterAction K n g) =
      values (μ ∘ swap (letterFst g.1) (letterSnd g.1)) (abelianCord (letterWeight μ g c)
        (μ ∘ swap (letterFst g.1) (letterSnd g.1))) := by
  obtain ⟨k, b⟩ := g
  have hl : (letterSnd k : ℕ) = letterFst k + 1 := rfl
  generalize hk' : (letterFst k : Fin n) = k' at hl
  generalize hl' : (letterSnd k : Fin n) = l' at hl
  have hkl : k' < l' := Fin.lt_def.2 (by omega)
  have h := hkl.ne
  have h' := hkl.ne'
  have h'' := not_lt.2 hkl.le
  have side := strand_cases hl
  refine homologyHom_ext (fun i j hij => ?_) fun i => ?_
  · simp only [AlgHom.comp_apply, homologyLetterAction, homologyLift_cord _ _ _ hij, hk', hl']
    rcases side i with rfl | rfl | ⟨a₁, a₂, b₁, b₂, ⟨a₃, a₄, a₅, a₆⟩ | ⟨a₃, a₄, a₅, a₆⟩⟩ <;>
    rcases side j with rfl | rfl | ⟨c₁, c₂, d₁, d₂, ⟨c₃, c₄, c₅, c₆⟩ | ⟨c₃, c₄, c₅, c₆⟩⟩ <;>
    cases b <;>
    first
      | exact absurd rfl hij
      | (simp [homologyCrossingImage, homologyInverseCrossingImage, homologyLift_cord, abelianCord,
          letterWeight, swap_apply_of_ne_of_ne, *] <;> field_simp <;> ring)
  · simp [homologyLetterAction, hk', hl']

theorem blockMatrix_mulVec {k l : Fin n} (h : k ≠ l) (x y z w : K) (v : Fin n → K) :
    (blockMatrix k l x y z w).mulVec v = fun i =>
      if i = k then x * v k + y * v l else if i = l then z * v k + w * v l else v i := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  by_cases h' : i = k ∨ i = l
  · rw [Fintype.sum_eq_add _ _ h fun j hj => by
      rcases h' with rfl | rfl <;> simp [blockMatrix, hj.1, hj.2, hj.1.symm, hj.2.symm, h, h.symm]]
    rcases h' with rfl | rfl <;> simp [blockMatrix, h, h.symm]
  · rw [not_or] at h'
    rw [Fintype.sum_eq_single i fun j hj => by simp [blockMatrix, h'.1, h'.2, hj.symm]]
    simp [blockMatrix, h'.1, h'.2]

theorem vecMul_blockMatrix {k l : Fin n} (h : k ≠ l) (x y z w : K) (v : Fin n → K) :
    (blockMatrix k l x y z w).vecMul v = fun j =>
      if j = k then v k * x + v l * z else if j = l then v k * y + v l * w else v j := by
  ext j
  rw [Matrix.vecMul, dotProduct]
  by_cases h' : j = k ∨ j = l
  · rw [Fintype.sum_eq_add _ _ h fun i hi => by
      rcases h' with rfl | rfl <;> simp [blockMatrix, hi.1, hi.2, h, h.symm]]
    rcases h' with rfl | rfl <;> simp [blockMatrix, h, h.symm]
  · rw [not_or] at h'
    rw [Fintype.sum_eq_single j fun i hi => by simp [blockMatrix, h'.1, h'.2, hi]]
    simp [blockMatrix, h'.1, h'.2]

theorem blockMatrix_map {S T : Type*} [Zero S] [One S] [Zero T] [One T] {f : S → T} (h0 : f 0 = 0)
    (h1 : f 1 = 1) (k l : Fin n) (x y z w : S) :
    (blockMatrix k l x y z w).map f = blockMatrix k l (f x) (f y) (f z) (f w) := by
  ext i j
  simp only [blockMatrix, Matrix.map_apply]
  split_ifs <;> simp [h0, h1]

theorem letterLeft_mulVec (c μ : Fin n → Kˣ) (g : Fin (n - 1) × Bool) :
    ((homologyLetterLeft K n g).map (values μ (abelianCord c μ))).mulVec (fun i => (c i : K)) =
        (fun i => (letterWeight μ g c i : K)) ∧
      ((homologyLetterRight K n g).map (values μ (abelianCord c μ))).vecMul
          (fun i => (1 - μ i) / (c i : K)) =
        fun i => (1 - μ (swap (letterFst g.1) (letterSnd g.1) i)) / (letterWeight μ g c i : K) := by
  obtain ⟨k, b⟩ := g
  have hl : (letterSnd k : ℕ) = letterFst k + 1 := rfl
  generalize hk' : (letterFst k : Fin n) = k' at hl
  generalize hl' : (letterSnd k : Fin n) = l' at hl
  have hkl : k' < l' := Fin.lt_def.2 (by omega)
  have h := hkl.ne
  have h' := hkl.ne'
  have h'' := not_lt.2 hkl.le
  constructor <;> ext i <;>
  rcases strand_cases hl i with rfl | rfl | ⟨a₁, a₂, b₁, b₂, -⟩ <;> cases b <;>
  simp [homologyLetterLeft, homologyLetterRight, blockMatrix_map, blockMatrix_mulVec,
    vecMul_blockMatrix, homologyLift_cord, abelianCord, letterWeight, swap_apply_of_ne_of_ne, *] <;>
  field_simp <;> ring

/-- The weights of the strands after a word. -/
def wordWeight : List (Fin (n - 1) × Bool) → (Fin n → Kˣ) → (Fin n → Kˣ) → Fin n → Kˣ
  | [], _, c => c
  | g :: w, μ, c => wordWeight w (μ ∘ swap (letterFst g.1) (letterSnd g.1)) (letterWeight μ g c)

/-- The permutation of a word, as for its components. -/
abbrev wordPerm (w : List (Fin (n - 1) × Bool)) : Perm (Fin n) :=
  Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w))

theorem wordPerm_nil : wordPerm ([] : List (Fin (n - 1) × Bool)) = 1 := by
  simp [wordPerm, ← FreeGroup.one_eq_mk]

theorem values_comp_braid (w : List (Fin (n - 1) × Bool)) (c μ : Fin n → Kˣ) :
    (values μ (abelianCord c μ)).comp (homologyBraidAction K n w) =
        values (μ ∘ wordPerm w) (abelianCord (wordWeight w μ c) (μ ∘ wordPerm w)) ∧
      ((homologyLeftMatrix K n w).map (values μ (abelianCord c μ))).mulVec (fun i => (c i : K)) =
        (fun i => (wordWeight w μ c i : K)) ∧
      ((homologyRightMatrix K n w).map (values μ (abelianCord c μ))).vecMul
          (fun i => (1 - μ i) / (c i : K)) =
        fun i => (1 - μ (wordPerm w i)) / (wordWeight w μ c i : K) := by
  induction w generalizing c μ with
  | nil =>
    simp [homologyBraidAction, homologyLeftMatrix, homologyRightMatrix, wordWeight, wordPerm_nil,
      Matrix.map_one]
  | cons g w ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih (letterWeight μ g c) (μ ∘ swap (letterFst g.1) (letterSnd g.1))
    have hπ : ∀ i, swap (letterFst g.1) (letterSnd g.1) (wordPerm w i) = wordPerm (g :: w) i :=
      fun i => (DFunLike.congr_fun (toPerm_cons g w) i).symm
    have hM : ∀ M : Matrix (Fin n) (Fin n) (HomologyCordAlgebra K n),
        (M.map (homologyLetterAction K n g)).map (values μ (abelianCord c μ)) =
          M.map (values (μ ∘ swap (letterFst g.1) (letterSnd g.1)) (abelianCord
            (letterWeight μ g c) (μ ∘ swap (letterFst g.1) (letterSnd g.1)))) := fun M => by
      rw [Matrix.map_map, ← AlgHom.coe_comp, values_comp_letter]
    refine ⟨?_, ?_, ?_⟩
    · rw [homologyBraidAction, ← AlgHom.comp_assoc, values_comp_letter, h₁]
      simp only [wordWeight, Function.comp_def, hπ]
    · rw [homologyLeftMatrix, Matrix.map_mul, ← Matrix.mulVec_mulVec, (letterLeft_mulVec c μ g).1,
        hM, h₂, wordWeight]
    · rw [homologyRightMatrix, Matrix.map_mul, ← Matrix.vecMul_vecMul, (letterLeft_mulVec c μ g).2,
        hM]
      simpa only [Function.comp_apply, hπ, wordWeight] using h₃

theorem linkMatrix_abelianCord (c μ : Fin n → Kˣ) :
    linkMatrix (1 : K) μ (fun i => 1 - μ i) (abelianCord c μ) =
      Matrix.vecMulVec (fun i => (c i : K)) fun i => (1 - μ i) / (c i : K) := by
  ext i j
  rcases lt_trichotomy i j with h | rfl | h
  · simp [linkMatrix, abelianCord, Matrix.vecMulVec_apply, h, h.ne, mul_div_assoc]
  · simp [linkMatrix, Matrix.vecMulVec_apply, mul_div_cancel₀]
  · simp [linkMatrix, abelianCord, Matrix.vecMulVec_apply, h.ne', h.not_gt]
    field_simp

/-- Weights of the strands that the braid and the longitudes preserve give an augmentation. -/
theorem augments_abelianCord {w : List (Fin (n - 1) × Bool)} {lam μ c : Fin n → Kˣ}
    (hμ : ∀ i, μ (wordPerm w i) = μ i)
    (hc : ∀ i, c i = linkLongitude w lam μ 1 i * wordWeight w μ c i) :
    Augments w lam μ 1 (abelianCord c μ) := by
  obtain ⟨h₁, h₂, h₃⟩ := values_comp_braid w c μ
  have hμ' : μ ∘ wordPerm w = μ := funext hμ
  have hA := linkMatrix_abelianCord c μ
  rw [Augments, comp_firstStrand hμ]
  simp only [AugmentsWith, Units.val_one, hA]
  refine ⟨fun q => ?_, ?_, ?_⟩
  · have h := DFunLike.congr_fun h₁ (homologyCord K q.1.1 q.1.2)
    rw [AlgHom.comp_apply] at h
    rw [h, values, homologyLift_cord _ _ _ q.2, hμ', abelianCord, abelianCord, hc q.1.1, hc q.1.2]
    push_cast
    split_ifs <;> field_simp
  · rw [Matrix.mul_assoc, Matrix.mul_vecMulVec, h₂, Matrix.mul_vecMulVec]
    congr 1
    ext i
    rw [Matrix.mulVec_diagonal, hc i, Units.val_mul]
  · rw [Matrix.vecMulVec_mul, h₃, Matrix.vecMulVec_mul]
    congr 1
    ext i
    rw [Matrix.vecMul_diagonal, hμ, hc i, Units.val_mul]
    have := (linkLongitude w lam μ 1 i).ne_zero
    have := (wordWeight w μ c i).ne_zero
    rw [Units.val_inv_eq_inv_val]
    field_simp

/-- The weights of the strands go with the permutation. -/
theorem wordWeight_eq (w : List (Fin (n - 1) × Bool)) (μ c : Fin n → Kˣ) (i : Fin n) :
    wordWeight w μ c i = c (wordPerm w i) * wordWeight w μ 1 i := by
  induction w generalizing c μ with
  | nil => simp [wordWeight, wordPerm_nil]
  | cons g w ih =>
    have hπ : wordPerm (g :: w) i = swap (letterFst g.1) (letterSnd g.1) (wordPerm w i) :=
      DFunLike.congr_fun (toPerm_cons g w) i
    rw [wordWeight, ih, wordWeight, ih _ (letterWeight μ g 1), hπ]
    simp [letterWeight, mul_assoc]

/-- A tuple with product one on each cycle of a permutation is a coboundary. -/
theorem exists_coboundary_of_cycles {ι G : Type*} [Fintype ι] [CommGroup G] (π : Perm ι) (d : ι → G)
    [∀ x, DecidablePred (π.SameCycle x)] (hd : ∀ x, ∏ i with π.SameCycle x i, d i = 1) :
    ∃ v : ι → G, ∀ i, v (π i) = v i * d i := by
  classical
  have h : ∀ x, ∃ v : {i // π.SameCycle x i} → G, ∀ i : {i // π.SameCycle x i},
      v ⟨π i, i.2.apply_right⟩ = v i * d i := fun x => by
    have hx : ∀ i, π.SameCycle x (π i) ↔ π.SameCycle x i := fun i => Perm.sameCycle_apply_right
    refine NgDGA.exists_coboundary (π.subtypePerm hx)
      (fun a b => Perm.sameCycle_subtypePerm.2 (a.2.symm.trans b.2)) (fun i => d i) ?_
    exact (Finset.prod_subtype _ (fun i => by simp) d).symm.trans (hd x)
  choose v hv using h
  let r : ι → ι := fun i => (Quotient.mk (Perm.SameCycle.setoid π) i).out
  have hr : ∀ i, π.SameCycle (r i) i := fun i =>
    Quotient.exact (s := Perm.SameCycle.setoid π) (Quotient.out_eq _)
  have hr' : ∀ i, r (π i) = r i := fun i =>
    congrArg Quotient.out (Quotient.sound (s := Perm.SameCycle.setoid π)
      (Perm.sameCycle_apply_left.2 (.refl _ _)))
  refine ⟨fun i => v (r i) ⟨i, hr i⟩, fun i => ?_⟩
  rw [← hv (r i) ⟨i, hr i⟩]
  have : ∀ (x y : ι) (h : x = y) (hx : π.SameCycle x (π i)),
      v x ⟨π i, hx⟩ = v y ⟨π i, h ▸ hx⟩ := by
    rintro x _ rfl hx
    rfl
  exact this _ _ (hr' i) _

/-- The signed number of letters at which a strand counted by `α` takes the weight of a strand
counted by `β`. -/
def passes (α β : Fin n → ℤ) : List (Fin (n - 1) × Bool) → Perm (Fin n) → ℤ
  | [], _ => 0
  | g :: w, p =>
    (if g.2 then α (p (letterSnd g.1)) * β (p (letterFst g.1))
      else -(α (p (letterFst g.1)) * β (p (letterSnd g.1)))) +
      passes α β w (p * swap (letterFst g.1) (letterSnd g.1))

theorem prod_wordWeight {D : Type*} [Fintype D] (m : D → Kˣ) (β : D → Fin n → ℤ) (α : Fin n → ℤ)
    (w : List (Fin (n - 1) × Bool)) (p : Perm (Fin n)) :
    ∏ i, wordWeight w (fun x => ∏ d, m d ^ β d (p x)) 1 i ^ α (p (wordPerm w i)) =
      ∏ d, m d ^ (-passes α (β d) w p) := by
  induction w generalizing p with
  | nil => simp [wordWeight, passes]
  | cons g w ih =>
    have hπ : ∀ i, wordPerm (g :: w) i = swap (letterFst g.1) (letterSnd g.1) (wordPerm w i) :=
      DFunLike.congr_fun (toPerm_cons g w)
    simp only [wordWeight, wordWeight_eq w _ (letterWeight _ _ _), hπ, mul_zpow,
      Finset.prod_mul_distrib]
    refine (congrArg₂ _ ?_ (ih (p * swap (letterFst g.1) (letterSnd g.1)))).trans
      (?_ : (∏ d, m d ^ (-(if g.2 then α (p (letterSnd g.1)) * β d (p (letterFst g.1))
        else -(α (p (letterFst g.1)) * β d (p (letterSnd g.1)))))) * _ = _)
    · rw [Equiv.prod_comp (wordPerm w) fun j => letterWeight (fun x => ∏ d, m d ^ β d (p x)) g 1 j ^
        α (p (swap (letterFst g.1) (letterSnd g.1) j))]
      obtain ⟨k, b⟩ := g
      cases b
      · rw [Fintype.prod_eq_single (letterSnd k) fun j hj => by simp [letterWeight, hj]]
        simp [letterWeight, ← Finset.prod_zpow, ← zpow_mul, mul_comm]
      · rw [Fintype.prod_eq_single (letterFst k) fun j hj => by simp [letterWeight, hj]]
        simp [letterWeight, ← Finset.prod_zpow, ← zpow_mul, mul_comm]
    · rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun d _ => ?_
      rw [← zpow_add, passes, neg_add]

/-- The sum of `α (p x) * β (p y)` over the pairs of positions `x < y`. -/
def orderedSum (α β : Fin n → ℤ) (p : Perm (Fin n)) : ℤ :=
  ∑ x, ∑ y, if x < y then α (p x) * β (p y) else 0

theorem orderedSum_mul_swap (α β : Fin n → ℤ) (p : Perm (Fin n)) (k : Fin (n - 1)) :
    orderedSum α β (p * swap (letterFst k) (letterSnd k)) = orderedSum α β p +
      α (p (letterSnd k)) * β (p (letterFst k)) - α (p (letterFst k)) * β (p (letterSnd k)) := by
  have hl : (letterSnd k : ℕ) = letterFst k + 1 := rfl
  generalize (letterFst k : Fin n) = k' at hl ⊢
  generalize (letterSnd k : Fin n) = l' at hl ⊢
  have hkl : k' < l' := Fin.lt_def.2 (by omega)
  have h := hkl.ne
  have h' := hkl.ne'
  have h'' := not_lt.2 hkl.le
  have e : ∀ x y, (if swap k' l' x < swap k' l' y then α (p x) * β (p y) else 0) =
      (if x < y then α (p x) * β (p y) else 0) +
        (if y = k' then if x = l' then α (p x) * β (p y) else 0 else 0) -
        (if y = l' then if x = k' then α (p x) * β (p y) else 0 else 0) := fun x y => by
    rcases strand_cases hl x with rfl | rfl | ⟨a₁, a₂, b₁, b₂, ⟨a₃, a₄, a₅, a₆⟩ | ⟨a₃, a₄, a₅, a₆⟩⟩ <;>
    rcases strand_cases hl y with rfl | rfl | ⟨c₁, c₂, d₁, d₂, ⟨c₃, c₄, c₅, c₆⟩ | ⟨c₃, c₄, c₅, c₆⟩⟩ <;>
    simp [swap_apply_of_ne_of_ne, *]
  have h₁ : orderedSum α β (p * swap k' l') =
      ∑ x, ∑ y, if swap k' l' x < swap k' l' y then α (p x) * β (p y) else 0 := by
    rw [orderedSum, ← Equiv.sum_comp (swap k' l')]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Equiv.sum_comp (swap k' l')]
    simp
  rw [h₁]
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rfl

theorem two_mul_passes (α β : Fin n → ℤ) (w : List (Fin (n - 1) × Bool)) (p : Perm (Fin n)) :
    2 * passes α β w p = (∑ a, ∑ b, α a * β b * ReshetikhinTuraev.crossingAux w p a b) +
      orderedSum α β (p * wordPerm w) - orderedSum α β p := by
  induction w generalizing p with
  | nil => simp [passes, ReshetikhinTuraev.crossingAux, wordPerm_nil]
  | cons g w ih =>
    have hπ : wordPerm (g :: w) = swap (letterFst g.1) (letterSnd g.1) * wordPerm w :=
      toPerm_cons g w
    have h := orderedSum_mul_swap α β p g.1
    have h' := ih (p * swap (letterFst g.1) (letterSnd g.1))
    have h'' := ReshetikhinTuraev.sum_crossingAux_cons α β g w p
    change _ = _ * (α (p (letterFst g.1)) * β (p (letterSnd g.1)) +
      α (p (letterSnd g.1)) * β (p (letterFst g.1))) + ∑ a, ∑ b, α a * β b *
        ReshetikhinTuraev.crossingAux w (p * swap (letterFst g.1) (letterSnd g.1)) a b at h''
    rw [h'', hπ, ← mul_assoc p, passes, mul_add, h', h]
    split_ifs <;> ring

theorem two_mul_passes_one {α β : Fin n → ℤ} {w : List (Fin (n - 1) × Bool)}
    (hα : ∀ x, α (wordPerm w x) = α x) (hβ : ∀ x, β (wordPerm w x) = β x) :
    2 * passes α β w 1 = ∑ a, ∑ b, α a * β b * ReshetikhinTuraev.crossing w a b := by
  rw [two_mul_passes, show orderedSum α β (1 * wordPerm w) = orderedSum α β 1 by
    simp only [orderedSum, one_mul, Perm.one_apply, hα, hβ], add_sub_cancel_right]
  rfl

theorem strandPerm_eq (w : List (Fin (n - 1) × Bool)) : Braid.strandPerm w = (wordPerm w)⁻¹ := by
  induction w with
  | nil => rw [wordPerm_nil, inv_one, Braid.strandPerm_nil]
  | cons g w ih =>
    rw [show wordPerm (g :: w) = swap (letterFst g.1) (letterSnd g.1) * wordPerm w from
      toPerm_cons g w, mul_inv_rev, swap_inv, Braid.strandPerm_cons, ih]
    rfl

/-- Two strands lie in one component when they lie in one cycle of the permutation. -/
theorem component_mk_eq_iff {w : List (Fin (n - 1) × Bool)} {i j : Fin n} :
    ReshetikhinTuraev.Component.mk w i = ReshetikhinTuraev.Component.mk w j ↔
      SameComponent w i j := by
  rw [ReshetikhinTuraev.Component.mk_eq_mk_iff, strandPerm_eq, Perm.sameCycle_inv]

/-- For two components of the closure the number of such letters is the linking number. -/
theorem passes_eq_linkingMatrix (w : List (Fin (n - 1) × Bool)) (c d : ReshetikhinTuraev.Component w) :
    passes (fun x => if ReshetikhinTuraev.Component.mk w x = c then 1 else 0)
      (fun x => if ReshetikhinTuraev.Component.mk w x = d then 1 else 0) w 1 =
      ReshetikhinTuraev.linkingMatrix w c d := by
  have hπ : ∀ x, ReshetikhinTuraev.Component.mk w (wordPerm w x) =
      ReshetikhinTuraev.Component.mk w x := fun x =>
    component_mk_eq_iff.2 (Perm.sameCycle_apply_left.2 (.refl _ _))
  refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ((two_mul_passes_one (fun x => ?_)
    fun x => ?_).trans ?_)
  · simp only [hπ]
  · simp only [hπ]
  rw [ReshetikhinTuraev.two_mul_linkingMatrix]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [ite_and]
  split_ifs <;> simp

/-- The writhe of a component with itself is the diagonal entry of the linking matrix. -/
theorem selfWrithe_eq_linkingMatrix (w : List (Fin (n - 1) × Bool)) (i : Fin n) :
    selfWrithe (wordPerm w) w 1 i = ReshetikhinTuraev.linkingMatrix w
      (ReshetikhinTuraev.Component.mk w i) (ReshetikhinTuraev.Component.mk w i) := by
  have h : ∀ (α : Fin n → ℤ) (π : Perm (Fin n)), (∀ x, α x = if π.SameCycle i x then 1 else 0) →
      ∀ (v : List (Fin (n - 1) × Bool)) (p : Perm (Fin n)), selfWrithe π v p i = passes α α v p := by
    intro α π hα v
    induction v with
    | nil => exact fun _ => rfl
    | cons g v ih =>
      intro p
      obtain ⟨k, b⟩ := g
      rw [selfWrithe, passes, ih, hα, hα]
      cases b <;> by_cases h₁ : π.SameCycle i (p (letterFst k)) <;>
        by_cases h₂ : π.SameCycle i (p (letterSnd k)) <;> simp [h₁, h₂]
  rw [← passes_eq_linkingMatrix]
  refine h _ _ (fun x => ?_) w 1
  simp only [component_mk_eq_iff, Perm.sameCycle_comm]

open ReshetikhinTuraev in
/-- At `Q = 1` a link has an augmentation for all values `m` of its meridians, the longitude of a
component being the product of the meridians of the others to the linking numbers. -/
theorem exists_augments_abelian (w : List (Fin (n - 1) × Bool)) (m : Component w → Kˣ) :
    ∃ a, Augments w (fun i => ∏ d ∈ Finset.univ.erase (Component.mk w i),
        m d ^ linkingMatrix w (Component.mk w i) d) (fun i => m (Component.mk w i)) 1 a := by
  set μ : Fin n → Kˣ := fun i => m (Component.mk w i) with hμ
  set lam : Fin n → Kˣ := fun i => ∏ d ∈ Finset.univ.erase (Component.mk w i),
    m d ^ linkingMatrix w (Component.mk w i) d with hlam
  have hπ : ∀ i, Component.mk w (wordPerm w i) = Component.mk w i := fun i =>
    component_mk_eq_iff.2 (Perm.sameCycle_apply_left.2 (.refl _ _))
  have hμ' : μ = fun x => ∏ d, m d ^ (if Component.mk w x = d then 1 else 0 : ℤ) := by
    funext x
    simp [μ]
  have hprod : ∀ x, ∏ i with SameComponent w x i, wordWeight w μ 1 i =
      ∏ d, m d ^ (-linkingMatrix w (Component.mk w x) d) := fun x => by
    have h : ∏ i, wordWeight w μ 1 i ^
        (if Component.mk w (wordPerm w i) = Component.mk w x then 1 else 0 : ℤ) =
          ∏ d, m d ^ (-linkingMatrix w (Component.mk w x) d) := by
      rw [hμ']
      refine (prod_wordWeight m (fun d x => if Component.mk w x = d then 1 else 0)
        (fun y => if Component.mk w y = Component.mk w x then 1 else 0) w 1).trans ?_
      simp only [passes_eq_linkingMatrix]
    rw [← h, Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hπ, eq_comm (b := Component.mk w x), component_mk_eq_iff]
    split_ifs <;> simp
  obtain ⟨v, hv⟩ := exists_coboundary_of_cycles (wordPerm w)
    (fun i => (linkLongitude w lam μ 1 i * wordWeight w μ 1 i)⁻¹) fun x => by
      have hl := prod_linkLongitude (w := w) (lam := lam) (μ := μ) (fun i j h => by
        simp only [lam, μ, component_mk_eq_iff.2 h, and_self]) 1 x
      rw [componentLongitude, one_zpow, mul_one, ← selfWrithe_eq_componentWrithe,
        selfWrithe_eq_linkingMatrix] at hl
      rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib, hprod, hl,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ (Component.mk w x))]
      simp only [lam, μ, zpow_neg, Finset.prod_inv_distrib]
      group
  refine ⟨_, augments_abelianCord (c := v) (fun i => by simp only [μ, hπ]) fun i => ?_⟩
  rw [wordWeight_eq, hv]
  ext
  push_cast
  field_simp

end FurtherTheory.LinkAugmentation
