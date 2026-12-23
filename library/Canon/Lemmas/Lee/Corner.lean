/-
Gradings of Lee's homology when the canonical generators sit in the first corner of the cube.
-/
import Canon.Lemmas.Lee.CubeColouring
import Canon.Lemmas.Khovanov.CubeDegree
import Canon.Lemmas.Filtration.Gradings
import Canon.Khovanov.Lee
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.IncidenceBridge
import Canon.Lemmas.Filtration.Cancellation
import Canon.Lemmas.Lee.AlternatingStates
import Canon.Lemmas.Khovanov.PlanarLeeGrading

section

/-!
# Lee's canonical generators in the all-zero corner

Setting of `Canon.Lemmas.Khovanov.CubeCommutes`: an abstract cube of resolutions in which every
edge is a merge or a split, with Lee's structure constants. Suppose that the circles of the
all-zero smoothing carry a labelling `κ` by two colours such that the two circles at every
crossing have different colours; for a diagram all of whose crossings are positive this is the
oriented resolution with Lee's labels `a` and `b`.

* `cornerChain κ` is the chain `⊗ (1 ± x)` of the all-zero smoothing, with `1 + x` on the circles
  coloured `false` and `1 - x` on those coloured `true`;
* `vecMul_cornerChain`: it is a cycle of Lee's differential;
* `gradings_of_alternating_corner`: if the homology has dimension two, the gradings of its
  nonzero classes for the degree `qDegree + e` are exactly `e - k` and `e - k + 2`, where `k` is
  the number of circles of the all-zero smoothing.

For a positive diagram with `n` crossings the shift is `e = n`, which gives
`s_min = n - k`, `s_max = n - k + 2` and `s = n - k + 1`.
-/

namespace KhovanovB

namespace LeeCorner

open CubeCommutes CubeDegree FilteredComplex Finset

section Weights

variable {A : Type*} [Fintype A]

/-- Exchanging the two colours multiplies the weight of a labelling by `-1` to the number of
circles labelled `x`. -/
theorem labelWeight_hadamard_not (κ ε : A → Bool) :
    labelWeight hadamard (fun a => !κ a) ε =
      labelWeight hadamard κ ε * ∏ a, (if ε a then (-1 : ℤ) else 1) := by
  unfold labelWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  show hadamard (!κ a) (ε a) = hadamard (κ a) (ε a) * (if ε a then (-1 : ℤ) else 1)
  cases κ a <;> cases ε a <;> simp [hadamard]

/-- The weight of a labelling is `1` or `-1`. -/
theorem labelWeight_hadamard_mul_self (κ ε : A → Bool) :
    labelWeight hadamard κ ε * labelWeight hadamard κ ε = 1 := by
  unfold labelWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun a _ => ?_
  cases κ a <;> cases ε a <;> simp [hadamard]

/-- The weight of a labelling is not zero. -/
theorem labelWeight_hadamard_ne_zero (κ ε : A → Bool) : labelWeight hadamard κ ε ≠ 0 := by
  intro h
  have h1 := labelWeight_hadamard_mul_self κ ε
  rw [h] at h1
  simp at h1

/-- The product of the signs of the labels is `-1` to the number of circles labelled `x`. -/
theorem prod_label_sign (ε : A → Bool) :
    ∏ a, (if ε a then (-1 : ℤ) else 1) = (-1) ^ (univ.filter fun a => ε a = true).card := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- The sum of the degrees of the labels is the number of circles minus twice the number of
circles labelled `x`. -/
theorem sum_label_degree (ε : A → Bool) :
    ∑ a, (if ε a then (-1 : ℤ) else 1) =
      (Fintype.card A : ℤ) - 2 * ((univ.filter fun a => ε a = true).card : ℤ) := by
  have h : ∀ a : A, (if ε a then (-1 : ℤ) else 1) = 1 - 2 * (if ε a = true then 1 else 0) := by
    intro a
    cases ε a <;> simp
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole]
  simp

end Weights

variable {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
  [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]

/-- The chain of the all-zero smoothing attached to a colouring `κ` of its circles: the tensor
product of `1 + x` over the circles coloured `false` and `1 - x` over those coloured `true`,
written on the enhanced states. -/
def cornerChain (κ : Circ (fun _ => false) → Bool) (x : Σ s : Fin n → Bool, Circ s → Bool) : ℚ :=
  ((transfer hadamard (⟨fun _ => false, κ⟩ : Σ s : Fin n → Bool, Circ s → Bool) x : ℤ) : ℚ)

omit [∀ s, DecidableEq (Circ s)] in
/-- The coefficient of `cornerChain κ` at a labelling of the all-zero smoothing. -/
theorem cornerChain_mk (κ ε : Circ (fun _ => false) → Bool) :
    cornerChain κ (⟨fun _ => false, ε⟩ : Σ s : Fin n → Bool, Circ s → Bool) =
      (labelWeight hadamard κ ε : ℚ) := by
  unfold cornerChain
  rw [transfer_mk]

omit [∀ s, DecidableEq (Circ s)] in
/-- `cornerChain κ` vanishes away from the all-zero smoothing. -/
theorem cornerChain_of_ne (κ : Circ (fun _ => false) → Bool)
    {x : Σ s : Fin n → Bool, Circ s → Bool} (hx : x.1 ≠ fun _ => false) :
    cornerChain κ x = 0 := by
  unfold cornerChain
  rw [transfer_of_ne hadamard (x := ⟨fun _ => false, κ⟩) (y := x) (Ne.symm hx), Int.cast_zero]

omit [∀ s, Fintype (Circ s)] in
/-- With diagonal structure constants, the row of the incidence matrix at a colouring of the
all-zero smoothing whose two circles at every crossing have different colours is zero. -/
theorem cubeIncidence_delta_corner (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (μ ν : Bool → ℤ) (κ : Circ (fun _ => false) → Bool)
    (hκ : ∀ c, κ (circleOf (fun _ => false) (p c)) ≠ κ (circleOf (fun _ => false) (q c)))
    (z : Σ s : Fin n → Bool, Circ s → Bool) :
    CubeCommutes.cubeIncidence circleOf p q (deltaMul μ) (deltaComul ν) ⟨fun _ => false, κ⟩ z = 0 := by
  by_contra h
  obtain ⟨c, -, -, -, hcoef⟩ := exists_of_cubeIncidence_ne_zero circleOf p q _ _ h
  have hne : circleOf (fun _ => false) (p c) ≠ circleOf (fun _ => false) (q c) :=
    fun h' => hκ c (by rw [h'])
  rw [if_neg hne] at hcoef
  unfold deltaMul at hcoef
  rw [if_neg (fun h' => hκ c h'.1)] at hcoef
  exact hcoef rfl

/-- **The canonical chain is a cycle.** If the change of basis `hadamard` turns the structure
constants `(m, Δ)` into diagonal ones, and the two circles of the all-zero smoothing at every
crossing have different colours, then `cornerChain κ` is a cycle of the differential of the
cube. -/
theorem vecMul_cornerChain (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    {m Δ : Bool → Bool → Bool → ℤ} {μ ν : Bool → ℤ}
    (Hm : ∀ a b γ, ∑ r, m a b r * hadamard r γ =
      ∑ r₁, ∑ r₂, deltaMul μ r₁ r₂ γ * (hadamard a r₁ * hadamard b r₂))
    (HΔ : ∀ a γ₁ γ₂, ∑ r₁, ∑ r₂, Δ a r₁ r₂ * (hadamard r₁ γ₁ * hadamard r₂ γ₂) =
      ∑ r, deltaComul ν r γ₁ γ₂ * hadamard a r)
    (κ : Circ (fun _ => false) → Bool)
    (hκ : ∀ c, κ (circleOf (fun _ => false) (p c)) ≠ κ (circleOf (fun _ => false) (q c))) :
    Matrix.vecMul (cornerChain κ) (cubeMatrix circleOf p q m Δ) = 0 := by
  have hconj := cubeMatrix_mul_transferMatrix circleOf p q hsurj hMS Hm HΔ
  apply (transferEquiv Circ).injective
  rw [map_zero, transferEquiv_apply, Matrix.vecMul_vecMul, hconj, ← Matrix.vecMul_vecMul]
  have h2 : Matrix.vecMul (cornerChain κ) (transferMatrix Circ) =
      fun z => (transferMatrix Circ * transferMatrix Circ)
        (⟨fun _ => false, κ⟩ : Σ s : Fin n → Bool, Circ s → Bool) z := by
    funext z
    rw [Matrix.mul_apply]
    rfl
  rw [h2, transferMatrix_mul_self]
  funext z
  simp only [Matrix.vecMul, dotProduct, Matrix.diagonal_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : (⟨fun _ => false, κ⟩ : Σ s : Fin n → Bool, Circ s → Bool) = x
  · subst hx
    have h0 : cubeMatrix circleOf p q (deltaMul μ) (deltaComul ν)
        (⟨fun _ => false, κ⟩ : Σ s : Fin n → Bool, Circ s → Bool) z = 0 := by
      show ((CubeCommutes.cubeIncidence circleOf p q (deltaMul μ) (deltaComul ν) _ z : ℤ) : ℚ) = 0
      rw [cubeIncidence_delta_corner circleOf p q μ ν κ hκ z, Int.cast_zero]
    rw [h0, mul_zero]
  · rw [if_neg hx, zero_mul]

omit [∀ s, Fintype (Circ s)] in
/-- No boundary reaches the all-zero smoothing: the differential of the cube vanishes at every
enhanced state of the all-zero smoothing. -/
theorem apply_eq_zero_of_corner [Fintype (Σ s : Fin n → Bool, Circ s → Bool)]
    (circleOf : ∀ s, X → Circ s) (p q : Fin n → X) (m Δ : Bool → Bool → Bool → ℤ)
    (d : ((Σ s : Fin n → Bool, Circ s → Bool) → ℚ) →ₗ[ℚ] ((Σ s : Fin n → Bool, Circ s → Bool) → ℚ))
    (hd : ∀ f y, d f y = ∑ x, f x * (CubeCommutes.cubeIncidence circleOf p q m Δ x y : ℚ))
    (f : (Σ s : Fin n → Bool, Circ s → Bool) → ℚ) (y : Σ s : Fin n → Bool, Circ s → Bool)
    (hy : y.1 = fun _ => false) : d f y = 0 := by
  rw [hd]
  refine Finset.sum_eq_zero fun x _ => ?_
  have h0 : CubeCommutes.cubeIncidence circleOf p q m Δ x y = 0 := by
    by_contra h
    obtain ⟨c, -, hy', -⟩ := exists_of_cubeIncidence_ne_zero circleOf p q m Δ h
    have h1 := congrFun hy' c
    rw [hy, Function.update_self] at h1
    exact Bool.false_ne_true h1
  rw [h0, Int.cast_zero, mul_zero]

omit [Fintype X] [∀ s, DecidableEq (Circ s)] in
/-- The degree of an enhanced state of the all-zero smoothing: the number of circles minus twice
the number of circles labelled `x`. -/
theorem qDegree_corner (ε : Circ (fun _ => false) → Bool) :
    qDegree (⟨fun _ => false, ε⟩ : Σ s : Fin n → Bool, Circ s → Bool) =
      (Fintype.card (Circ fun _ => false) : ℤ) -
        2 * ((univ.filter fun C => ε C = true).card : ℤ) := by
  unfold qDegree labelSum height
  rw [sum_label_degree]
  simp

omit [∀ s, DecidableEq (Circ s)] in
/-- The coefficients of a combination of the chains of a colouring and of the opposite
colouring. -/
theorem cornerChain_add_smul_mk (κ ε : Circ (fun _ => false) → Bool) (σ : ℚ) :
    (cornerChain κ + σ • cornerChain fun C => !κ C)
        (⟨fun _ => false, ε⟩ : Σ s : Fin n → Bool, Circ s → Bool) =
      (labelWeight hadamard κ ε : ℚ) *
        (1 + σ * (-1) ^ (univ.filter fun C => ε C = true).card) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cornerChain_mk, labelWeight_hadamard_not,
    prod_label_sign]
  push_cast
  ring

omit [∀ s, DecidableEq (Circ s)] in
/-- A combination of the chains of a colouring and of the opposite colouring vanishes away from
the all-zero smoothing. -/
theorem cornerChain_add_smul_of_ne (κ : Circ (fun _ => false) → Bool) (σ : ℚ)
    {x : Σ s : Fin n → Bool, Circ s → Bool} (hx : x.1 ≠ fun _ => false) :
    (cornerChain κ + σ • cornerChain fun C => !κ C) x = 0 := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cornerChain_of_ne _ hx, mul_zero,
    add_zero]

/-- The chain `cornerChain κ` has least degree `-k`, attained where all circles are labelled
`x`; here `k` is the number of circles of the all-zero smoothing. -/
theorem hasGrading_cornerChain (κ : Circ (fun _ => false) → Bool) (e : ℤ) :
    HasGrading (degreeFiltration (Pi.basisFun ℚ (Σ s : Fin n → Bool, Circ s → Bool))
        fun x => qDegree x + e)
      (cornerChain κ) (e - Fintype.card (Circ fun _ => false)) := by
  rw [hasGrading_degreeFiltration_basisFun_iff]
  constructor
  · rintro ⟨s, ε⟩ hx
    by_cases hs : s = fun _ => false
    · subst hs
      rw [qDegree_corner]
      have hle : (univ.filter fun C => ε C = true).card ≤ Fintype.card (Circ fun _ => false) :=
        Finset.card_filter_le _ _
      omega
    · exact absurd (cornerChain_of_ne κ (x := ⟨s, ε⟩) hs) hx
  · refine ⟨⟨fun _ => false, fun _ => true⟩, ?_, ?_⟩
    · rw [cornerChain_mk]
      exact_mod_cast labelWeight_hadamard_ne_zero κ _
    · rw [qDegree_corner]
      have hcard : (univ.filter fun _ : Circ fun _ => false => true = true).card =
          Fintype.card (Circ fun _ => false) := by
        simp
      rw [hcard]
      ring

/-- The combination `cornerChain κ + (-1) ^ k • cornerChain (¬ κ)`, where `k` is the number of
circles of the all-zero smoothing, has least degree `-k`, attained where all circles are
labelled `x`. -/
theorem hasGrading_cornerChain_low (κ : Circ (fun _ => false) → Bool) (e : ℤ) :
    HasGrading (degreeFiltration (Pi.basisFun ℚ (Σ s : Fin n → Bool, Circ s → Bool))
        fun x => qDegree x + e)
      (cornerChain κ + ((-1 : ℚ) ^ Fintype.card (Circ fun _ => false)) •
        cornerChain fun C => !κ C)
      (e - Fintype.card (Circ fun _ => false)) := by
  rw [hasGrading_degreeFiltration_basisFun_iff]
  constructor
  · rintro ⟨s, ε⟩ hx
    by_cases hs : s = fun _ => false
    · subst hs
      rw [qDegree_corner]
      have hle : (univ.filter fun C => ε C = true).card ≤ Fintype.card (Circ fun _ => false) :=
        Finset.card_filter_le _ _
      omega
    · exact absurd (cornerChain_add_smul_of_ne κ _ (x := ⟨s, ε⟩) hs) hx
  · refine ⟨⟨fun _ => false, fun _ => true⟩, ?_, ?_⟩
    · rw [cornerChain_add_smul_mk]
      have hcard : (univ.filter fun _ : Circ fun _ => false => true = true).card =
          Fintype.card (Circ fun _ => false) := by
        simp
      rw [hcard, ← mul_pow]
      norm_num
      exact labelWeight_hadamard_ne_zero κ _
    · rw [qDegree_corner]
      have hcard : (univ.filter fun _ : Circ fun _ => false => true = true).card =
          Fintype.card (Circ fun _ => false) := by
        simp
      rw [hcard]
      ring

/-- The combination `cornerChain κ - (-1) ^ k • cornerChain (¬ κ)`, where `k ≥ 1` is the number
of circles of the all-zero smoothing, has least degree `-k + 2`, attained where all circles but
one are labelled `x`. -/
theorem hasGrading_cornerChain_high (κ : Circ (fun _ => false) → Bool)
    (C₀ : Circ fun _ => false) (e : ℤ) :
    HasGrading (degreeFiltration (Pi.basisFun ℚ (Σ s : Fin n → Bool, Circ s → Bool))
        fun x => qDegree x + e)
      (cornerChain κ + (-(-1 : ℚ) ^ Fintype.card (Circ fun _ => false)) •
        cornerChain fun C => !κ C)
      (e - Fintype.card (Circ fun _ => false) + 2) := by
  rw [hasGrading_degreeFiltration_basisFun_iff]
  constructor
  · rintro ⟨s, ε⟩ hx
    by_cases hs : s = fun _ => false
    · subst hs
      rw [qDegree_corner]
      have hle : (univ.filter fun C => ε C = true).card ≤ Fintype.card (Circ fun _ => false) :=
        Finset.card_filter_le _ _
      have hne : (univ.filter fun C => ε C = true).card ≠ Fintype.card (Circ fun _ => false) := by
        intro heq
        apply hx
        rw [cornerChain_add_smul_mk, heq, neg_mul, ← mul_pow]
        norm_num
      omega
    · exact absurd (cornerChain_add_smul_of_ne κ _ (x := ⟨s, ε⟩) hs) hx
  · have hcard : (univ.filter fun C : Circ fun _ => false => decide (C ≠ C₀) = true).card + 1 =
        Fintype.card (Circ fun _ => false) := by
      have h1 : (univ.filter fun C : Circ fun _ => false => decide (C ≠ C₀) = true) =
          univ.erase C₀ := by
        ext C
        simp
      rw [h1, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ]
      have : 0 < Fintype.card (Circ fun _ => false) := Fintype.card_pos_iff.2 ⟨C₀⟩
      omega
    refine ⟨⟨fun _ => false, fun C => decide (C ≠ C₀)⟩, ?_, ?_⟩
    · rw [cornerChain_add_smul_mk, ← hcard, pow_succ]
      have h2 : ∀ t : ℕ, (-((-1 : ℚ) ^ t * -1)) * (-1) ^ t = 1 := by
        intro t
        have : ((-1 : ℚ) ^ t) * (-1) ^ t = 1 := by
          rw [← mul_pow]
          norm_num
        linear_combination this
      rw [h2]
      norm_num
      exact labelWeight_hadamard_ne_zero κ _
    · rw [qDegree_corner]
      omega

/-- The standard enumeration of the enhanced states of a cube. -/
private abbrev stdFintype (Circ : (Fin n → Bool) → Type*) [∀ s, DecidableEq (Circ s)]
    [∀ s, Fintype (Circ s)] : Fintype (Σ s : Fin n → Bool, Circ s → Bool) :=
  inferInstance

/-- **Gradings of Lee's homology from the all-zero corner.** Let `d` be the endomorphism of the
rational functions on the enhanced states of a cube of resolutions whose matrix is the incidence
matrix for Lee's structure constants, and suppose that its homology has dimension two. If the
circles of the all-zero smoothing can be coloured so that the two circles at every crossing have
different colours, then the gradings of the nonzero homology classes, for the filtration by the
degree shifted by `e`, are exactly `e - k` and `e - k + 2`, where `k` is the number of circles of
the all-zero smoothing. -/
theorem gradings_of_alternating_corner [inst : Fintype (Σ s : Fin n → Bool, Circ s → Bool)]
    (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (m Δ : Bool → Bool → Bool → ℤ) (hm : ∀ a b c, m a b c = if c = xor a b then 1 else 0)
    (hΔ : ∀ a b c, Δ a b c = if xor b c = !a then 1 else 0)
    (d : ((Σ s : Fin n → Bool, Circ s → Bool) → ℚ) →ₗ[ℚ] ((Σ s : Fin n → Bool, Circ s → Bool) → ℚ))
    (hd : ∀ f y, d f y = ∑ x, f x * (CubeCommutes.cubeIncidence circleOf p q m Δ x y : ℚ))
    (hrank : Module.finrank ℚ
      (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) = 2)
    (κ : Circ (fun _ => false) → Bool)
    (hκ : ∀ c, κ (circleOf (fun _ => false) (p c)) ≠ κ (circleOf (fun _ => false) (q c)))
    (pt : X) (e : ℤ) :
    {i | ∃ z : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d),
      z ≠ 0 ∧ HasGrading (inducedFiltration d (degreeFiltration (Pi.basisFun ℚ _)
        fun x => qDegree x + e)) z i} =
      {e - Fintype.card (Circ fun _ => false), e - Fintype.card (Circ fun _ => false) + 2} := by
  obtain rfl : inst = stdFintype Circ := Subsingleton.elim _ _
  obtain rfl : m = fun a b c => if c = xor a b then 1 else 0 := by
    funext a b c
    exact hm a b c
  obtain rfl : Δ = fun a b c => if xor b c = !a then 1 else 0 := by
    funext a b c
    exact hΔ a b c
  have Hm : ∀ a b γ, ∑ r, (if r = xor a b then (1 : ℤ) else 0) * hadamard r γ =
      ∑ r₁, ∑ r₂, deltaMul (fun _ => 1) r₁ r₂ γ * (hadamard a r₁ * hadamard b r₂) := by
    decide
  have HΔ : ∀ a γ₁ γ₂, ∑ r₁, ∑ r₂, (if xor r₁ r₂ = !a then (1 : ℤ) else 0) *
      (hadamard r₁ γ₁ * hadamard r₂ γ₂) =
      ∑ r, deltaComul (fun b => if b then -2 else 2) r γ₁ γ₂ * hadamard a r := by
    decide
  have hdvec : ∀ f, d f = Matrix.vecMul f (cubeMatrix circleOf p q
      (fun a b c => if c = xor a b then 1 else 0) (fun a b c => if xor b c = !a then 1 else 0)) := by
    intro f
    funext y
    rw [hd]
    rfl
  have hcycle : ∀ κ' : Circ (fun _ => false) → Bool,
      (∀ c, κ' (circleOf (fun _ => false) (p c)) ≠ κ' (circleOf (fun _ => false) (q c))) →
      d (cornerChain κ') = 0 := by
    intro κ' hκ'
    rw [hdvec]
    exact vecMul_cornerChain circleOf p q hsurj hMS Hm HΔ κ' hκ'
  have hκ' : ∀ c, (fun C => !κ C) (circleOf (fun _ => false) (p c)) ≠
      (fun C => !κ C) (circleOf (fun _ => false) (q c)) := by
    intro c h
    apply hκ c
    simpa using h
  have hcomb : ∀ σ : ℚ, (cornerChain κ + σ • cornerChain fun C => !κ C) ∈ LinearMap.ker d := by
    intro σ
    rw [LinearMap.mem_ker, map_add, map_smul, hcycle κ hκ, hcycle _ hκ', smul_zero, add_zero]
  have hsupp : ∀ (σ : ℚ) (x : Σ s : Fin n → Bool, Circ s → Bool),
      (cornerChain κ + σ • cornerChain fun C => !κ C) x ≠ 0 →
        x ∈ {x : Σ s : Fin n → Bool, Circ s → Bool | x.1 = fun _ => false} := by
    intro σ x hx
    by_contra hne
    exact hx (cornerChain_add_smul_of_ne κ σ hne)
  exact gradings_eq_pair_of_boundaryFree d (fun x => qDegree x + e)
    {x : Σ s : Fin n → Bool, Circ s → Bool | x.1 = fun _ => false}
    (fun f y hy => apply_eq_zero_of_corner circleOf p q _ _ d hd f y hy) hrank
    ⟨_, hcomb ((-1 : ℚ) ^ Fintype.card (Circ fun _ => false))⟩
    ⟨_, hcomb (-(-1 : ℚ) ^ Fintype.card (Circ fun _ => false))⟩
    (hsupp _) (hsupp _) (hasGrading_cornerChain_low κ e)
    (hasGrading_cornerChain_high κ (circleOf (fun _ => false) pt) e) (by omega)

end LeeCorner

end KhovanovB


end

section

/-
Gradings of Lee's homology of a planar knot diagram whose canonical generators sit in the
all-zero smoothing.
-/

/-!
# Lee's homology of a knot diagram with canonical generators in the all-zero smoothing

Let `D` be a planar diagram with one component, and suppose that the circles of its all-zero
smoothing can be coloured by two colours so that the two arcs at every crossing lie on circles of
different colours. This is the case when every crossing of `D` is positive: the all-zero
smoothing is then the oriented resolution, and Lee's labels `a`, `b` are such a colouring.

`Diagram.PD.IsPlanar.gradings_of_alternating_corner`: for the filtration of Lee's complex by the
degree shifted by `e`, the gradings of the nonzero homology classes are exactly `e - k` and
`e - k + 2`, where `k` is the number of circles of the all-zero smoothing. With the shift
`e = n` of a positive diagram with `n` crossings this is Rasmussen's computation
`s_min = n - k`, `s_max = n - k + 2`.

The same is then stated for Lee's differential `KhovanovB.leeDifferential D` on the rational
functions on the enhanced states of `D`, filtered by the degree `qDegree + e`:

* `KhovanovB.filteredEquiv_leeDifferential`: for a planar diagram this filtered complex has the
  same filtered homology as the abstract cube of resolutions on the arcs of the diagram.
* `KhovanovB.leeGradings D e`: the set of the gradings of the nonzero classes of Lee homology.
* `KhovanovB.leeGradings_of_alternating_corner`: the gradings `e - k` and `e - k + 2` for Lee's
  differential.
* `KhovanovB.leeDifferential_eq_zero`, `KhovanovB.leeGradings_of_numCrossings_eq_zero`: a diagram
  without crossings has zero differential, and the gradings are the degrees of its enhanced
  states.
* `Diagram.PD.IsPlanar.exists_alternating_orientedResolution`,
  `Diagram.PD.IsPlanar.exists_alternating_of_positive`: the oriented resolution of an oriented
  planar diagram carries such a colouring; for a diagram with only positive crossings it is the
  all-zero smoothing.
* `KhovanovB.leeGradings_of_positive`: the gradings `e - k` and `e - k + 2` for a planar diagram
  with one component and only positive crossings.
* `KhovanovB.leeDifferential_sum_corner`, `KhovanovB.hasGrading_mk_sum_corner`: Lee's canonical
  chain of such a colouring, written out in the enhanced states of the all-zero smoothing, is a
  cycle, and its class has the least grading `e - k`.
-/

namespace Diagram

namespace PD

open KhovanovB KhovanovB.CubeCommutes KhovanovB.CubeDegree FilteredComplex Finset

/-- **Gradings of Lee's homology from the all-zero smoothing of a knot diagram.** Let `D` be a
planar diagram with one component and `d` the endomorphism of the rational functions on its
enhanced states whose matrix is the incidence matrix of the cube of resolutions for Lee's
structure constants. If the circles of the all-zero smoothing can be coloured so that the two
arcs at every crossing lie on circles of different colours, then the gradings of the nonzero
homology classes of `d`, for the filtration by the degree shifted by `e`, are exactly `e - k`
and `e - k + 2`, where `k` is the number of circles of the all-zero smoothing. -/
theorem IsPlanar.gradings_of_alternating_corner {D : PD} (h : D.IsPlanar)
    (h1 : D.numComponentsB = 1)
    (κ : D.Circle (fun _ => false) → Bool)
    (hκ : ∀ c, κ (D.circleOf (fun _ => false) (D.edgeOf (c, 0))) ≠
      κ (D.circleOf (fun _ => false) (D.edgeOf (c, 2))))
    (m Δ : Bool → Bool → Bool → ℤ) (hm : ∀ a b c, m a b c = if c = xor a b then 1 else 0)
    (hΔ : ∀ a b c, Δ a b c = if xor b c = !a then 1 else 0)
    [Fintype (Σ s : D.State, D.Circle s → Bool)]
    (d : ((Σ s : D.State, D.Circle s → Bool) → ℚ) →ₗ[ℚ] ((Σ s : D.State, D.Circle s → Bool) → ℚ))
    (hd : ∀ f y, d f y = ∑ x, f x * (cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) m Δ x y : ℚ))
    (e : ℤ) :
    {i | ∃ z : LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d),
      z ≠ 0 ∧ HasGrading (inducedFiltration d (degreeFiltration (Pi.basisFun ℚ _)
        fun x => qDegree x + e)) z i} =
      {e - D.numCircles (fun _ => false), e - D.numCircles (fun _ => false) + 2} := by
  obtain ⟨pt⟩ := nonempty_edge_of_numComponents_eq_one h1
  have hdL : d = Matrix.vecMulLinear (Matrix.of fun x y =>
      (cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) m Δ x y :
        ℚ)) := by
    refine LinearMap.ext fun f => ?_
    funext y
    rw [hd]
    rfl
  have hrank : Module.finrank ℚ
      (LinearMap.ker d ⧸ (LinearMap.range d).submoduleOf (LinearMap.ker d)) = 2 := by
    have hL := h.finrank_lee_homology m Δ hm hΔ (Matrix.of fun x y =>
      (cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) m Δ x y :
        ℚ)) (fun _ _ => rfl)
    rw [hdL, hL, h1, pow_one]
  rw [← D.card_circle]
  exact LeeCorner.gradings_of_alternating_corner D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) D.circleOf_surjective
    (mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
      (fun s c hs => h.circleOf_merge_or_split s c hs))
    m Δ hm hΔ d hd hrank κ hκ pt e

/-- **The oriented resolution carries Lee's colouring.** For an oriented planar diagram, the
circles of the state that gives every positive crossing the `0`-smoothing and every negative
crossing the `1`-smoothing can be coloured by two colours so that the two arcs at every crossing
lie on circles of different colours: colour a circle by its direction combined with a
checkerboard colouring of the faces. -/
theorem IsPlanar.exists_alternating_orientedResolution {D : PD} (h : D.IsPlanar)
    (o : D.Orientation) :
    ∃ κ : D.Circle (fun c => decide (D.sign o c = -1)) → Bool,
      ∀ c, κ (D.circleOf (fun c => decide (D.sign o c = -1)) (D.edgeOf (c, 0))) ≠
        κ (D.circleOf (fun c => decide (D.sign o c = -1)) (D.edgeOf (c, 2))) := by
  obtain ⟨χ, h1, h2⟩ := h.exists_checkerboard
  have k1 : ∀ d, xor (o.out (D.edge d)) (χ (D.edge d)) = xor (o.out d) (χ d) := fun d => by
    rw [o.out_edge, h2]
    cases o.out d <;> cases χ d <;> rfl
  have k2 : ∀ d, xor (o.out (D.opp d)) (χ (D.opp d)) = !xor (o.out d) (χ d) := fun d => by
    rw [o.out_opp, D.checkerboard_opp h1 h2]
    cases o.out d <;> cases χ d <;> rfl
  have hs : Alternating.stateOfColouring D (fun d => xor (o.out d) (χ d)) =
      fun c => decide (D.sign o c = -1) := by
    funext c
    have hχ : χ (c, 1) = !χ (c, 0) := D.checkerboard_rot h1 h2 (c, 0)
    have hover : D.isOver (c, 1) = !D.isOver (c, 0) := D.isOver_rot c 0
    unfold Alternating.stateOfColouring sign oddOver
    beta_reduce
    rw [hχ, hover]
    cases o.out (c, 0) <;> cases o.out (c, 1) <;> cases χ (c, 0) <;> cases D.isOver (c, 0) <;>
      decide
  rw [← hs]
  obtain ⟨f, f1, -⟩ := Alternating.exists_label D (Alternating.stateOfColouring D
    (fun d => xor (o.out d) (χ d))) (fun d => xor (o.out d) (χ d))
    (fun d d' hd => Alternating.eq_of_dartCircle_eq D k1
      (Alternating.smooth_stateOfColouring D k2) hd) (fun _ => false)
  refine ⟨f, fun c => ?_⟩
  rw [D.circleOf_edgeOf, D.circleOf_edgeOf, f1, f1]
  have h3 := k2 (c, 0)
  have h4 : D.opp (c, 0) = (c, 2) := rfl
  rw [h4] at h3
  rw [h3]
  cases xor (o.out (c, 0)) (χ (c, 0)) <;> decide

/-- **The all-zero smoothing of a positive diagram carries Lee's colouring.** If every crossing
of an oriented planar diagram is positive, the circles of its all-zero smoothing can be coloured
by two colours so that the two arcs at every crossing lie on circles of different colours. -/
theorem IsPlanar.exists_alternating_of_positive {D : PD} (h : D.IsPlanar) (o : D.Orientation)
    (hpos : ∀ c, D.sign o c = 1) :
    ∃ κ : D.Circle (fun _ => false) → Bool,
      ∀ c, κ (D.circleOf (fun _ => false) (D.edgeOf (c, 0))) ≠
        κ (D.circleOf (fun _ => false) (D.edgeOf (c, 2))) := by
  have hs : (fun c => decide (D.sign o c = -1)) = fun _ : D.Crossing => false := by
    funext c
    rw [hpos c]
    rfl
  have key := h.exists_alternating_orientedResolution o
  rw [hs] at key
  exact key

end PD

end Diagram

namespace KhovanovB

open Diagram FilteredComplex

/-- The gradings of the nonzero classes of the Lee homology of the diagram `D`, for the
filtration induced by the filtration of Lee's complex by the degree of the enhanced states
shifted by `e`: the span of the enhanced states `x` with `n ≤ x.qDegree + e` is the `n`-th term.
With `e = n₊ - 2 n₋` the degree is the `q`-grading of an oriented diagram. -/
def leeGradings (D : PD) (e : ℤ) : Set ℤ :=
  {i | ∃ z : LinearMap.ker (leeDifferential D) ⧸
      (LinearMap.range (leeDifferential D)).submoduleOf (LinearMap.ker (leeDifferential D)),
    z ≠ 0 ∧ HasGrading (inducedFiltration (leeDifferential D)
      (degreeFiltration (Pi.basisFun ℚ (EnhancedState D)) fun x => x.qDegree + e)) z i}

/-- The gradings of the nonzero classes of Lee homology for a filtration of Lee's complex whose
`n`-th term is the span of the enhanced states `x` with `n ≤ x.qDegree + e`. -/
theorem gradings_eq_leeGradings_of_span (D : PD) (F : ℤ → Submodule ℚ (EnhancedState D → ℚ))
    (e : ℤ) (hF : ∀ n, F n = Submodule.span ℚ
      (Pi.basisFun ℚ (EnhancedState D) '' {x | n ≤ x.qDegree + e})) :
    {i | ∃ z : LinearMap.ker (leeDifferential D) ⧸
        (LinearMap.range (leeDifferential D)).submoduleOf (LinearMap.ker (leeDifferential D)),
      z ≠ 0 ∧ HasGrading (inducedFiltration (leeDifferential D) F) z i} = leeGradings D e := by
  have h : F = degreeFiltration (Pi.basisFun ℚ (EnhancedState D)) fun x => x.qDegree + e :=
    funext hF
  rw [h]
  rfl

variable {D : PD}

/-- **Lee's filtered complex is the filtered cube.** For a planar diagram, Lee's differential on
the enhanced states, filtered by the degree shifted by `e`, has the same filtered homology as the
differential of the abstract cube of resolutions on the arcs of the diagram with Lee's structure
constants, filtered in the same way. -/
theorem filteredEquiv_leeDifferential (h : D.IsPlanar) (e : ℤ) :
    FilteredEquiv (leeDifferential D)
      (degreeFiltration (Pi.basisFun ℚ (EnhancedState D)) fun x => x.qDegree + e)
      (Matrix.vecMulLinear (Matrix.of fun x y : Σ s : D.State, D.Circle s → Bool =>
        (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
          (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ)))
      (degreeFiltration (Pi.basisFun ℚ (Σ s : D.State, D.Circle s → Bool))
        fun x => CubeDegree.qDegree x + e) := by
  have key := filteredEquiv_reindex
    (Matrix.of fun x y : Σ s : D.State, D.Circle s → Bool =>
      (CubeCommutes.cubeIncidence D.circleOf (fun c => D.edgeOf (c, 0))
        (fun c => D.edgeOf (c, 2)) leeMulCoeff leeComulCoeff x y : ℚ))
    (Matrix.of fun x y : EnhancedState D => (leeIncidence D x y : ℚ))
    (EnhancedState.equivSigma D) (fun _ => 1)
    (fun x y => by
      simp only [Units.val_one, one_mul, mul_one, Matrix.of_apply]
      rw [leeIncidence, cubeIncidence_eq_of_isPlanar h])
    (fun x => CubeDegree.qDegree x + e)
  have hq : (fun x : EnhancedState D => CubeDegree.qDegree (EnhancedState.equivSigma D x) + e) =
      fun x => x.qDegree + e := by
    funext x
    rw [qDegree_eq_cube]
  rw [hq] at key
  exact key.symm

/-- **Gradings of Lee homology from the all-zero smoothing.** Let `D` be a planar diagram with
one component. If the circles of its all-zero smoothing can be coloured so that the two arcs at
every crossing lie on circles of different colours, then the gradings of the nonzero classes of
Lee homology, for the filtration by the degree shifted by `e`, are exactly `e - k` and
`e - k + 2`, where `k` is the number of circles of the all-zero smoothing. -/
theorem leeGradings_of_alternating_corner (h : D.IsPlanar) (h1 : D.numComponentsB = 1)
    (κ : D.Circle (fun _ => false) → Bool)
    (hκ : ∀ c, κ (D.circleOf (fun _ => false) (D.edgeOf (c, 0))) ≠
      κ (D.circleOf (fun _ => false) (D.edgeOf (c, 2)))) (e : ℤ) :
    leeGradings D e =
      {e - D.numCircles (fun _ => false), e - D.numCircles (fun _ => false) + 2} := by
  unfold leeGradings
  rw [(filteredEquiv_leeDifferential h e).gradings_eq]
  exact h.gradings_of_alternating_corner h1 κ hκ leeMulCoeff leeComulCoeff (by decide)
    (by decide) _ (fun _ _ => rfl) e

/-- Lee's differential of a diagram without crossings is zero. -/
theorem leeDifferential_eq_zero (h0 : D.numCrossings = 0) : leeDifferential D = 0 := by
  have : IsEmpty D.Crossing := by
    rw [PD.Crossing, h0]
    infer_instance
  refine LinearMap.ext fun f => ?_
  funext y
  change ∑ x, f x * (leeIncidence D x y : ℚ) = 0
  refine Finset.sum_eq_zero fun x _ => ?_
  have h1 : leeIncidence D x y = 0 := by
    unfold leeIncidence cubeIncidence
    exact Finset.sum_of_isEmpty _
  rw [h1, Int.cast_zero, mul_zero]

/-- For a diagram without crossings, the gradings of the nonzero classes of Lee homology, for
the filtration by the degree shifted by `e`, are the shifted degrees of the enhanced states. -/
theorem leeGradings_of_numCrossings_eq_zero (h0 : D.numCrossings = 0) (e : ℤ) :
    leeGradings D e = Set.range fun x : EnhancedState D => x.qDegree + e :=
  gradings_eq_range_of_eq_zero (leeDifferential_eq_zero h0) _

/-- **Gradings of the Lee homology of a positive knot diagram.** For an oriented planar diagram
with one component all of whose crossings are positive, the gradings of the nonzero classes of
Lee homology, for the filtration by the degree shifted by `e`, are exactly `e - k` and
`e - k + 2`, where `k` is the number of circles of the all-zero smoothing, the oriented
resolution of the diagram. -/
theorem leeGradings_of_positive {D : PD} (h : D.IsPlanar) (h1 : D.numComponentsB = 1)
    (o : D.Orientation) (hpos : ∀ c, D.sign o c = 1) (e : ℤ) :
    leeGradings D e =
      {e - D.numCircles (fun _ => false), e - D.numCircles (fun _ => false) + 2} := by
  obtain ⟨κ, hκ⟩ := h.exists_alternating_of_positive o hpos
  exact leeGradings_of_alternating_corner h h1 κ hκ e

/-- The coefficients of Lee's canonical chain of a colouring `κ` of the circles of the all-zero
smoothing of a diagram, the sum over the labellings `ε` of these circles of the basis vectors of
the enhanced states `(0, ε)` with the sign `-1` to the number of circles coloured `true` and
labelled `x`: it is the chain `LeeCorner.cornerChain κ` of the cube of resolutions. -/
theorem sum_corner_apply (κ : D.Circle (fun _ => false) → Bool) (x : EnhancedState D) :
    (∑ ε : D.Circle (fun _ => false) → Bool,
        (∏ C, if κ C && ε C then (-1 : ℚ) else 1) •
          Pi.basisFun ℚ (EnhancedState D) ⟨fun _ => false, ε⟩) x =
      LeeCorner.cornerChain κ (EnhancedState.equivSigma D x) := by
  obtain ⟨s, ℓ⟩ := x
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.basisFun_apply, smul_eq_mul, Pi.single_apply]
  by_cases hs : s = fun _ => false
  · subst hs
    rw [Finset.sum_eq_single ℓ]
    · rw [if_pos rfl, mul_one]
      show _ = LeeCorner.cornerChain κ (⟨fun _ => false, ℓ⟩ : Σ s : D.State, D.Circle s → Bool)
      rw [LeeCorner.cornerChain_mk]
      unfold CubeCommutes.labelWeight
      push_cast
      refine Finset.prod_congr rfl fun C _ => ?_
      cases κ C <;> cases ℓ C <;> simp [CubeCommutes.hadamard]
    · intro ε _ hε
      rw [if_neg, mul_zero]
      intro h
      apply hε
      have h2 := (EnhancedState.mk.injEq _ _ _ _).mp h
      exact (eq_of_heq h2.2).symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have h0 : LeeCorner.cornerChain κ (EnhancedState.equivSigma D ⟨s, ℓ⟩) = 0 :=
      LeeCorner.cornerChain_of_ne κ (x := (⟨s, ℓ⟩ : Σ s : D.State, D.Circle s → Bool)) hs
    rw [h0]
    refine Finset.sum_eq_zero fun ε _ => ?_
    rw [if_neg, mul_zero]
    intro h
    exact hs ((EnhancedState.mk.injEq _ _ _ _).mp h).1

/-- **Lee's canonical chain is a cycle.** For a planar diagram, if the two arcs at every
crossing lie on circles of different colours in the all-zero smoothing, then the canonical chain
of the colouring is a cycle of Lee's differential. -/
theorem leeDifferential_sum_corner (h : D.IsPlanar) (κ : D.Circle (fun _ => false) → Bool)
    (hκ : ∀ c, κ (D.circleOf (fun _ => false) (D.edgeOf (c, 0))) ≠
      κ (D.circleOf (fun _ => false) (D.edgeOf (c, 2)))) :
    leeDifferential D (∑ ε : D.Circle (fun _ => false) → Bool,
        (∏ C, if κ C && ε C then (-1 : ℚ) else 1) •
          Pi.basisFun ℚ (EnhancedState D) ⟨fun _ => false, ε⟩) = 0 := by
  funext y
  change ∑ x, (∑ ε : D.Circle (fun _ => false) → Bool,
        (∏ C, if κ C && ε C then (-1 : ℚ) else 1) •
          Pi.basisFun ℚ (EnhancedState D) ⟨fun _ => false, ε⟩) x * (leeIncidence D x y : ℚ) = 0
  have key : Matrix.vecMul (LeeCorner.cornerChain κ)
      (CubeCommutes.cubeMatrix D.circleOf (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2))
        leeMulCoeff leeComulCoeff) (EnhancedState.equivSigma D y) = 0 :=
    congrFun (LeeCorner.vecMul_cornerChain D.circleOf (fun c => D.edgeOf (c, 0))
      (fun c => D.edgeOf (c, 2)) D.circleOf_surjective
      (CubeCommutes.mergeOrSplit_of_forall D.circleOf (fun c => D.edgeOf (c, 0))
        (fun c => D.edgeOf (c, 2)) (fun s c hs => h.circleOf_merge_or_split s c hs))
      (m := leeMulCoeff) (Δ := leeComulCoeff) (μ := fun _ => 1)
      (ν := fun b => if b then -2 else 2) (by decide) (by decide) κ hκ)
      (EnhancedState.equivSigma D y)
  rw [← key]
  simp only [Matrix.vecMul, dotProduct]
  rw [← Equiv.sum_comp (EnhancedState.equivSigma D)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_corner_apply, leeIncidence, cubeIncidence_eq_of_isPlanar h]
  rfl

/-- **The grading of Lee's canonical class.** For a planar diagram, the class of a cycle equal
to the canonical chain of a colouring of the circles of the all-zero smoothing has grading
`e - k` for the filtration induced by the degree shifted by `e`, where `k` is the number of
circles of the all-zero smoothing: no boundary reaches the all-zero smoothing, and the least
degree of the chain is attained where all circles are labelled `x`. -/
theorem hasGrading_mk_sum_corner (h : D.IsPlanar) (κ : D.Circle (fun _ => false) → Bool) (e : ℤ)
    (z : LinearMap.ker (leeDifferential D))
    (hz : (z : EnhancedState D → ℚ) = ∑ ε : D.Circle (fun _ => false) → Bool,
        (∏ C, if κ C && ε C then (-1 : ℚ) else 1) •
          Pi.basisFun ℚ (EnhancedState D) ⟨fun _ => false, ε⟩) :
    HasGrading (inducedFiltration (leeDifferential D)
        (degreeFiltration (Pi.basisFun ℚ (EnhancedState D)) fun x => x.qDegree + e))
      (Submodule.Quotient.mk z : LinearMap.ker (leeDifferential D) ⧸
        (LinearMap.range (leeDifferential D)).submoduleOf (LinearMap.ker (leeDifferential D)))
      (e - D.numCircles (fun _ => false)) := by
  have hzx : ∀ x, (z : EnhancedState D → ℚ) x =
      LeeCorner.cornerChain κ (EnhancedState.equivSigma D x) := by
    intro x
    rw [hz, sum_corner_apply]
  rw [hasGrading_mk_iff_of_boundaryFree (leeDifferential D) (fun x => x.qDegree + e)
    {x : EnhancedState D | x.state = fun _ => false}]
  · have hc := LeeCorner.hasGrading_cornerChain (Circ := D.Circle) κ e
    rw [hasGrading_degreeFiltration_basisFun_iff] at hc ⊢
    rw [D.card_circle] at hc
    obtain ⟨hc1, x₀, hx₀, hq⟩ := hc
    constructor
    · intro x hx
      rw [hzx] at hx
      have := hc1 _ hx
      rwa [← qDegree_eq_cube] at this
    · refine ⟨(EnhancedState.equivSigma D).symm x₀, ?_, ?_⟩
      · rw [hzx, Equiv.apply_symm_apply]
        exact hx₀
      · rw [qDegree_eq_cube, Equiv.apply_symm_apply]
        exact hq
  · intro f y hy
    change ∑ x, f x * (leeIncidence D x y : ℚ) = 0
    refine Finset.sum_eq_zero fun x _ => ?_
    have h0 : leeIncidence D x y = 0 := by
      by_contra hne
      rw [leeIncidence, cubeIncidence_eq_of_isPlanar h] at hne
      obtain ⟨c, -, hy', -⟩ := CubeDegree.exists_of_cubeIncidence_ne_zero _ _ _ _ _ hne
      have h1 := congrFun hy' c
      have h2 : (EnhancedState.equivSigma D y).1 = fun _ => false := hy
      rw [h2, Function.update_self] at h1
      exact Bool.false_ne_true h1
    rw [h0, Int.cast_zero, mul_zero]
  · intro x hx
    by_contra hne
    apply hx
    rw [hzx]
    exact LeeCorner.cornerChain_of_ne κ hne

end KhovanovB

end
