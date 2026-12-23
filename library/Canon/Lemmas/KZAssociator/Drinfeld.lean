/-
The Knizhnik–Zamolodchikov associator is a Drinfeld associator in two free variables.
-/
import Canon.Lemmas.KZAssociator.Values
import Canon.Lemmas.KZAssociator.Hexagon
import Canon.Lemmas.StrandChord.KZ
import Canon.Lemmas.ChordDiagram.Horizontal
import Canon.Associator.Drinfeld

/-!
# The Knizhnik–Zamolodchikov associator is a Drinfeld associator

The series `KZ.phi` in two free variables is a Drinfeld associator with parameter `2 π i`: it is
group-like, and it satisfies the two-cycle relation, the hexagon relation with the half turns
`exp(π i A)`, and the pentagon relation in the algebra of horizontal chord diagrams on four
strands.

The new ingredient is the product formula for the ratio `kzPhi` of the normalised solutions of
the reduced Knizhnik–Zamolodchikov equation: for two pairs of elements of degree one that
commute with each other, the associator of the sum of the pairs is the product of the
associators.  Applied in the tensor square of the free algebra, with the coproduct for which
the letters are primitive, it says that the associator is group-like.

## Main results

* `KZAssociator.kzPhi_add_add`: the product formula.
* `KZAssociator.isGroupLike_kzPhi_letter`: the associator of two letters is group-like.
* `KZAssociator.eval_phi`: the value of `KZ.phi` at two elements of degree one is `kzPhi`.
* `Associator.isDrinfeldAssociator_phi`: `KZ.phi` is a Drinfeld associator with parameter
  `2 π i`.
* `Associator.isDrinfeldAssociator_phi_iff`: the parameters for which `KZ.phi` is a Drinfeld
  associator are `2 π i` and `-2 π i`; the term of degree two of the hexagon relation decides.
-/

namespace KZAssociator

open Finset Filter Topology

section Product

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]

/-- Two series commute as soon as every component of one commutes with every component of the
other. -/
theorem commute_of_component {S T : GradedCompletion 𝒜}
    (h : ∀ i j, Commute (GradedCompletion.component 𝒜 i S) (GradedCompletion.component 𝒜 j T)) :
    Commute S T := by
  refine GradedCompletion.ext fun n => ?_
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul,
    ← Finset.Nat.sum_antidiagonal_swap]
  exact sum_congr rfl fun p _ => (h _ _).eq

variable [∀ d, FiniteDimensional ℂ (𝒜 d)]

/-- The components of the formal solution commute with every element that commutes with `a`
and the coefficients `ρ k`. -/
theorem commute_component_solP (a : 𝒜 1) {ρ : ℕ → 𝒜 1} (hρ : WConv fun k => (ρ k : A)) (x : A)
    (hxa : x * a = a * x) (hxρ : ∀ k, x * ρ k = ρ k * x) {z : ℂ} (hz : ‖z‖ < 1) (d : ℕ) :
    Commute (GradedCompletion.component 𝒜 d (solP a ρ z)) x := by
  rw [component_solP]
  have h1 := psum_linear (𝒜 d) (coef_mem a ρ d) (wConv_coef a hρ d) hz (LinearMap.mulLeft ℂ x)
  have h2 := psum_linear (𝒜 d) (coef_mem a ρ d) (wConv_coef a hρ d) hz (LinearMap.mulRight ℂ x)
  simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at h1 h2
  show psum (coef a ρ d) z * x = x * psum (coef a ρ d) z
  rw [← h1, ← h2]
  congr 1
  funext i
  exact (mul_coef_comm a ρ x hxa hxρ d i).symm

/-- The solution normalised at `0` commutes with every series whose components commute with
`a` and `b`. -/
theorem commute_kzG0_of_component (a b : 𝒜 1) {T : GradedCompletion 𝒜}
    (hTa : ∀ j, Commute (GradedCompletion.component 𝒜 j T) (a : A))
    (hTb : ∀ j, Commute (GradedCompletion.component 𝒜 j T) (b : A)) {z : ℂ} (hz : ‖z‖ < 1) :
    Commute (kzG0 a b z) T := by
  have h1 : Commute (solP a (fun _ => -b) z) T :=
    commute_of_component fun i j =>
      commute_component_solP a (wConv_const_neg b) _ (hTa j).eq
        (fun _ => by rw [Submodule.coe_neg, mul_neg, neg_mul, (hTb j).eq]) hz i
  exact h1.mul_left (commute_expS a _ hTa).symm

/-- The solution normalised at `1` commutes with every series whose components commute with
`a` and `b`. -/
theorem commute_kzG1_of_component (a b : 𝒜 1) {T : GradedCompletion 𝒜}
    (hTa : ∀ j, Commute (GradedCompletion.component 𝒜 j T) (a : A))
    (hTb : ∀ j, Commute (GradedCompletion.component 𝒜 j T) (b : A)) {z : ℂ}
    (hz : ‖1 - z‖ < 1) : Commute (kzG1 a b z) T :=
  commute_kzG0_of_component b a hTb hTa hz

/-- The associator `Φ(a, b)` commutes with every series whose components commute with `a` and
`b`. -/
theorem commute_kzPhi_of_component (a b : 𝒜 1) {T : GradedCompletion 𝒜}
    (hTa : ∀ j, Commute (GradedCompletion.component 𝒜 j T) (a : A))
    (hTb : ∀ j, Commute (GradedCompletion.component 𝒜 j T) (b : A)) :
    Commute (kzPhi a b) T :=
  (commute_inverse (component_zero_kzG1 a b _)
    (commute_kzG1_of_component a b hTa hTb (one_sub_mem_lens half_mem_lens).1)).mul_left
    (commute_kzG0_of_component a b hTa hTb half_mem_lens.1)

/-- The solution normalised at `0` for the sum of two pairs that commute with each other is
the product of the solutions of the pairs. -/
theorem kzG0_add_add (a b a' b' : 𝒜 1) (haa : (a : A) * a' = a' * a)
    (hab : (a : A) * b' = b' * a) (hba : (b : A) * a' = a' * b) (hbb : (b : A) * b' = b' * b)
    {z : ℂ} (hz : z ∈ lens) :
    kzG0 (a + a') (b + b') z = kzG0 a b z * kzG0 a' b' z := by
  refine (eq_kzG0_of_asymptotics (a + a') (b + b')
    (G := fun z => kzG0 a b z * kzG0 a' b' z)
    (F := fun z => solP a (fun _ => -b) z * solP a' (fun _ => -b') z) ?_ ?_ ?_ z hz).symm
  · intro w hw
    have h := (dHasDerivAt_kzG0_of_mem_lens a b hw).mul (dHasDerivAt_kzG0_of_mem_lens a' b' hw)
    have c1 := commute_kzG0 a b a' haa.symm hba.symm hw.1
    have c2 := commute_kzG0 a b b' hab.symm hbb.symm hw.1
    have e : kzOmega (a + a') (b + b') w * (kzG0 a b w * kzG0 a' b' w) =
        kzOmega a b w * kzG0 a b w * kzG0 a' b' w +
          kzG0 a b w * (kzOmega a' b' w * kzG0 a' b' w) := by
      have e1 : kzG0 a b w * kzOmega a' b' w = kzOmega a' b' w * kzG0 a b w := by
        rw [kzOmega, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
          smul_mul_assoc, c1.eq, c2.eq]
      rw [← mul_assoc (kzG0 a b w), e1, kzOmega, kzOmega, kzOmega, map_add, map_add, smul_add,
        smul_add]
      noncomm_ring
    rw [e]
    exact h
  · have h1 := ((dTendsto_solP_zero a (wConv_const_neg b)).mono_left
      (nhdsWithin_le_nhds (s := lens))).mul
      ((dTendsto_solP_zero a' (wConv_const_neg b')).mono_left (nhdsWithin_le_nhds (s := lens)))
    rwa [mul_one] at h1
  · intro w hw
    have c : Commute (solP a' (fun _ => -b') w) (expS a (Complex.log w)) :=
      commute_expS_of_commute a (commute_solP a' (wConv_const_neg b') a haa
        (fun _ => by rw [Submodule.coe_neg, mul_neg, neg_mul, hab]) hw.1) _
    rw [kzG0, kzG0, solG, solG, expS_add_of_commute a a' haa, mul_assoc, mul_assoc,
      ← mul_assoc (expS a _), ← c.eq, mul_assoc]

/-- The solution normalised at `1` for the sum of two pairs that commute with each other is
the product of the solutions of the pairs. -/
theorem kzG1_add_add (a b a' b' : 𝒜 1) (haa : (a : A) * a' = a' * a)
    (hab : (a : A) * b' = b' * a) (hba : (b : A) * a' = a' * b) (hbb : (b : A) * b' = b' * b)
    {z : ℂ} (hz : z ∈ lens) :
    kzG1 (a + a') (b + b') z = kzG1 a b z * kzG1 a' b' z :=
  kzG0_add_add b a b' a' hbb hba hab haa (one_sub_mem_lens hz)

/-- **The product formula**: the associator of the sum of two pairs that commute with each
other is the product of the associators of the pairs. -/
theorem kzPhi_add_add (a b a' b' : 𝒜 1) (haa : (a : A) * a' = a' * a)
    (hab : (a : A) * b' = b' * a) (hba : (b : A) * a' = a' * b) (hbb : (b : A) * b' = b' * b) :
    kzPhi (a + a') (b + b') = kzPhi a b * kzPhi a' b' := by
  have h0 := kzG0_eq_kzG1_mul_kzPhi (a + a') (b + b') half_mem_lens
  rw [kzG0_add_add a b a' b' haa hab hba hbb half_mem_lens,
    kzG1_add_add a b a' b' haa hab hba hbb half_mem_lens,
    kzG0_eq_kzG1_mul_kzPhi a b half_mem_lens, kzG0_eq_kzG1_mul_kzPhi a' b' half_mem_lens] at h0
  have c : Commute (kzPhi a b) (kzG1 a' b' 2⁻¹) :=
    commute_kzPhi_of_component a b
      (commute_component a (commute_kzG1 a' b' a haa hab (one_sub_mem_lens half_mem_lens).1))
      (commute_component b (commute_kzG1 a' b' b hba hbb (one_sub_mem_lens half_mem_lens).1))
  have h1 : kzG1 a b 2⁻¹ * (kzG1 a' b' 2⁻¹ * (kzPhi a b * kzPhi a' b')) =
      kzG1 a b 2⁻¹ * (kzG1 a' b' 2⁻¹ * kzPhi (a + a') (b + b')) := by
    rw [← mul_assoc (kzG1 a' b' 2⁻¹), ← c.eq, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← h0]
    simp only [mul_assoc]
  exact (mul_left_cancel_of_component_zero (component_zero_kzG1 a' b' _)
    (mul_left_cancel_of_component_zero (component_zero_kzG1 a b _) h1)).symm

end Product

section GroupLike

open TensorProduct

variable (X : Type*)

/-- The algebra map from the free algebra on two copies of the letters to the tensor square of
the free algebra on the letters: a letter `x` of the first copy goes to `x ⊗ 1` and one of the
second copy to `1 ⊗ x`. -/
noncomputable def twoCopies :
    FreeAlgebra ℂ (X ⊕ X) →ₐ[ℂ] FreeAlgebra ℂ X ⊗[ℂ] FreeAlgebra ℂ X :=
  FreeAlgebra.lift ℂ (Sum.elim (fun x => FreeAlgebra.ι ℂ x ⊗ₜ[ℂ] 1)
    (fun x => 1 ⊗ₜ[ℂ] FreeAlgebra.ι ℂ x))

/-- The part of total degree `d` of the tensor square of the free algebra: the image of the
part of degree `d` of the free algebra on two copies of the letters. -/
noncomputable abbrev squarePart (d : ℕ) :
    Submodule ℂ (FreeAlgebra ℂ X ⊗[ℂ] FreeAlgebra ℂ X) :=
  imageFamily (twoCopies X) (FreeAlgebra.gradedPart ℂ (X ⊕ X)) d

variable {X}

/-- The element `x ⊗ 1` of a letter `x` has degree one. -/
theorem left_mem_squarePart (x : X) :
    FreeAlgebra.ι ℂ x ⊗ₜ[ℂ] (1 : FreeAlgebra ℂ X) ∈ squarePart X 1 := by
  have h := apply_mem_imageFamily (twoCopies X) (FreeAlgebra.gradedPart ℂ (X ⊕ X)) 1 _
    (letter (Sum.inl x : X ⊕ X)).2
  have e : twoCopies X (letter (Sum.inl x : X ⊕ X) : FreeAlgebra ℂ (X ⊕ X)) =
      FreeAlgebra.ι ℂ x ⊗ₜ[ℂ] 1 := by
    rw [twoCopies]
    exact FreeAlgebra.lift_ι_apply _ _
  rwa [e] at h

/-- The element `1 ⊗ x` of a letter `x` has degree one. -/
theorem right_mem_squarePart (x : X) :
    (1 : FreeAlgebra ℂ X) ⊗ₜ[ℂ] FreeAlgebra.ι ℂ x ∈ squarePart X 1 := by
  have h := apply_mem_imageFamily (twoCopies X) (FreeAlgebra.gradedPart ℂ (X ⊕ X)) 1 _
    (letter (Sum.inr x : X ⊕ X)).2
  have e : twoCopies X (letter (Sum.inr x : X ⊕ X) : FreeAlgebra ℂ (X ⊕ X)) =
      1 ⊗ₜ[ℂ] FreeAlgebra.ι ℂ x := by
    rw [twoCopies]
    exact FreeAlgebra.lift_ι_apply _ _
  rwa [e] at h

/-- The coproduct of the free algebra for which the letters are primitive respects the
degrees. -/
theorem freeComul_mem_squarePart (d : ℕ) (a : FreeAlgebra ℂ X)
    (ha : a ∈ FreeAlgebra.gradedPart ℂ X d) : Associator.freeComul ℂ X a ∈ squarePart X d :=
  FreeAlgebra.lift_mem_of_mem_gradedPart (𝒜 := squarePart X)
    (fun x => Submodule.add_mem _ (left_mem_squarePart x) (right_mem_squarePart x)) d a ha

/-- The map `a ↦ a ⊗ 1` respects the degrees. -/
theorem includeLeft_mem_squarePart (d : ℕ) (a : FreeAlgebra ℂ X)
    (ha : a ∈ FreeAlgebra.gradedPart ℂ X d) :
    (Algebra.TensorProduct.includeLeft : FreeAlgebra ℂ X →ₐ[ℂ]
      FreeAlgebra ℂ X ⊗[ℂ] FreeAlgebra ℂ X) a ∈ squarePart X d := by
  have e : (Algebra.TensorProduct.includeLeft : FreeAlgebra ℂ X →ₐ[ℂ]
      FreeAlgebra ℂ X ⊗[ℂ] FreeAlgebra ℂ X) =
      FreeAlgebra.lift ℂ (fun x => FreeAlgebra.ι ℂ x ⊗ₜ[ℂ] (1 : FreeAlgebra ℂ X)) := by
    refine FreeAlgebra.hom_ext (funext fun x => ?_)
    simp
  rw [e]
  exact FreeAlgebra.lift_mem_of_mem_gradedPart (𝒜 := squarePart X) left_mem_squarePart d a ha

/-- The map `a ↦ 1 ⊗ a` respects the degrees. -/
theorem includeRight_mem_squarePart (d : ℕ) (a : FreeAlgebra ℂ X)
    (ha : a ∈ FreeAlgebra.gradedPart ℂ X d) :
    (Algebra.TensorProduct.includeRight : FreeAlgebra ℂ X →ₐ[ℂ]
      FreeAlgebra ℂ X ⊗[ℂ] FreeAlgebra ℂ X) a ∈ squarePart X d := by
  have e : (Algebra.TensorProduct.includeRight : FreeAlgebra ℂ X →ₐ[ℂ]
      FreeAlgebra ℂ X ⊗[ℂ] FreeAlgebra ℂ X) =
      FreeAlgebra.lift ℂ (fun x => (1 : FreeAlgebra ℂ X) ⊗ₜ[ℂ] FreeAlgebra.ι ℂ x) := by
    refine FreeAlgebra.hom_ext (funext fun x => ?_)
    simp
  rw [e]
  exact FreeAlgebra.lift_mem_of_mem_gradedPart (𝒜 := squarePart X) right_mem_squarePart d a ha

variable [Finite X]

/-- **The associator of two letters is group-like**: for the coproduct of the free algebra for
which the letters are primitive, the coproduct of the term of degree `d` of `Φ(x, y)` is
`∑_{i + j = d} Φᵢ ⊗ Φⱼ`.  Indeed the coproduct sends `Φ(x, y)` to
`Φ(x ⊗ 1 + 1 ⊗ x, y ⊗ 1 + 1 ⊗ y)`, which is `Φ(x ⊗ 1, y ⊗ 1) Φ(1 ⊗ x, 1 ⊗ y)` by the product
formula. -/
theorem isGroupLike_kzPhi_letter (x y : X) :
    Associator.IsGroupLike (kzPhi (letter x) (letter y)) := by
  refine ⟨component_zero_kzPhi _ _, fun d => ?_⟩
  have hΔ := map_kzPhi (Associator.freeComul ℂ X) freeComul_mem_squarePart (letter x) (letter y)
  have hL := map_kzPhi (Algebra.TensorProduct.includeLeft : FreeAlgebra ℂ X →ₐ[ℂ]
    FreeAlgebra ℂ X ⊗[ℂ] FreeAlgebra ℂ X) includeLeft_mem_squarePart (letter x) (letter y)
  have hR := map_kzPhi (Algebra.TensorProduct.includeRight : FreeAlgebra ℂ X →ₐ[ℂ]
    FreeAlgebra ℂ X ⊗[ℂ] FreeAlgebra ℂ X) includeRight_mem_squarePart (letter x) (letter y)
  have e : ∀ u : X, mapPart (Associator.freeComul ℂ X) freeComul_mem_squarePart 1 (letter u) =
      mapPart (Algebra.TensorProduct.includeLeft : FreeAlgebra ℂ X →ₐ[ℂ]
        FreeAlgebra ℂ X ⊗[ℂ] FreeAlgebra ℂ X) includeLeft_mem_squarePart 1 (letter u) +
      mapPart (Algebra.TensorProduct.includeRight : FreeAlgebra ℂ X →ₐ[ℂ]
        FreeAlgebra ℂ X ⊗[ℂ] FreeAlgebra ℂ X) includeRight_mem_squarePart 1 (letter u) := by
    intro u
    apply Subtype.ext
    rw [Submodule.coe_add, coe_mapPart, coe_mapPart, coe_mapPart]
    show Associator.freeComul ℂ X (FreeAlgebra.ι ℂ u) = _
    rw [Associator.freeComul, FreeAlgebra.lift_ι_apply]
    rfl
  have c : ∀ u v : X, ((mapPart (Algebra.TensorProduct.includeLeft : FreeAlgebra ℂ X →ₐ[ℂ]
        FreeAlgebra ℂ X ⊗[ℂ] FreeAlgebra ℂ X) includeLeft_mem_squarePart 1 (letter u) :
        squarePart X 1) : FreeAlgebra ℂ X ⊗[ℂ] FreeAlgebra ℂ X) *
      (mapPart (Algebra.TensorProduct.includeRight : FreeAlgebra ℂ X →ₐ[ℂ]
        FreeAlgebra ℂ X ⊗[ℂ] FreeAlgebra ℂ X) includeRight_mem_squarePart 1 (letter v) :
        squarePart X 1) =
      (mapPart (Algebra.TensorProduct.includeRight : FreeAlgebra ℂ X →ₐ[ℂ]
        FreeAlgebra ℂ X ⊗[ℂ] FreeAlgebra ℂ X) includeRight_mem_squarePart 1 (letter v) :
        squarePart X 1) *
      (mapPart (Algebra.TensorProduct.includeLeft : FreeAlgebra ℂ X →ₐ[ℂ]
        FreeAlgebra ℂ X ⊗[ℂ] FreeAlgebra ℂ X) includeLeft_mem_squarePart 1 (letter u) :
        squarePart X 1) := by
    intro u v
    rw [coe_mapPart, coe_mapPart]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [e x, e y, kzPhi_add_add _ _ _ _ (c x x) (c x y) (c y x) (c y y), ← hL, ← hR] at hΔ
  have h := congr(GradedCompletion.component (squarePart X) d $hΔ)
  rw [GradedCompletion.component_map, GradedCompletion.component_mul] at h
  rw [h]
  refine sum_congr rfl fun p _ => ?_
  rw [GradedCompletion.component_map, GradedCompletion.component_map]
  simp [Algebra.TensorProduct.tmul_mul_tmul]

end GroupLike

section Bridge

variable {S : Type*} [Ring S] [Algebra ℂ S] {𝒮 : ℕ → Submodule ℂ S} [SetLike.GradedMonoid 𝒮]

/-- The algebra map out of the free algebra on two letters with values of degree one respects
the degrees. -/
theorem lift_pair_mem (a b : 𝒮 1) (d : ℕ) (x : FreeAlgebra ℂ (Fin 2))
    (hx : x ∈ FreeAlgebra.gradedPart ℂ (Fin 2) d) :
    FreeAlgebra.lift ℂ ![(a : S), (b : S)] x ∈ 𝒮 d :=
  FreeAlgebra.lift_mem_of_mem_gradedPart (fun i => by
    fin_cases i
    · exact a.2
    · exact b.2) d x hx

/-- The series `exp(c a T)` of a scalar `c` and an element `a` of degree one is the exponential
series `expS a c` of the graded completion. -/
theorem expSeries_eq_expS (c : ℂ) (a : 𝒮 1) :
    Associator.expSeries c (a : S) = ((expS a c : GradedCompletion 𝒮) : PowerSeries S) := by
  refine PowerSeries.ext fun n => ?_
  have h := component_expS a c n
  rw [GradedCompletion.component_apply] at h
  rw [h, Associator.expSeries, PowerSeries.coeff_mk, eq_ratCast, Rat.cast_inv, Rat.cast_natCast]

/-- The value of the series `KZ.phi` at two elements of degree one of a graded algebra is the
associator `kzPhi` of these elements. -/
theorem eval_phi (a b : 𝒮 1) :
    Associator.eval KZ.phi (a : S) (b : S) =
      ((kzPhi a b : GradedCompletion 𝒮) : PowerSeries S) := by
  have h := map_kzPhi (FreeAlgebra.lift ℂ ![(a : S), (b : S)]) (lift_pair_mem a b)
    (letter 0) (letter 1)
  have e0 : mapPart (FreeAlgebra.lift ℂ ![(a : S), (b : S)]) (lift_pair_mem a b) 1 (letter 0) =
      a := by
    apply Subtype.ext
    rw [coe_mapPart]
    show FreeAlgebra.lift ℂ ![(a : S), (b : S)] (FreeAlgebra.ι ℂ 0) = _
    rw [FreeAlgebra.lift_ι_apply]
    rfl
  have e1 : mapPart (FreeAlgebra.lift ℂ ![(a : S), (b : S)]) (lift_pair_mem a b) 1 (letter 1) =
      b := by
    apply Subtype.ext
    rw [coe_mapPart]
    show FreeAlgebra.lift ℂ ![(a : S), (b : S)] (FreeAlgebra.ι ℂ 1) = _
    rw [FreeAlgebra.lift_ι_apply]
    rfl
  rw [e0, e1, ← phi_eq_kzPhi] at h
  rw [← h]
  rfl

end Bridge

section Hexagon

/-- The hexagon relation of the associator of two letters `A`, `B` and `C = -A - B`, with the
positive half turns:
`exp(π i A) Φ(C, A) exp(π i C) Φ(B, C) exp(π i B) Φ(A, B) = 1`. -/
theorem kzPhi_letter_hexagon :
    expS (letter (0 : Fin 2)) (Real.pi * Complex.I) *
        kzPhi (-letter (0 : Fin 2) - letter 1) (letter 0) *
        expS (-letter (0 : Fin 2) - letter 1) (Real.pi * Complex.I) *
        kzPhi (letter (1 : Fin 2)) (-letter 0 - letter 1) *
        expS (letter (1 : Fin 2)) (Real.pi * Complex.I) *
        kzPhi (letter (0 : Fin 2)) (letter 1) = 1 := by
  have hz : ((letter (0 : Fin 2) : FreeAlgebra.gradedPart ℂ (Fin 2) 1) : FreeAlgebra ℂ (Fin 2)) +
      (letter (1 : Fin 2) : FreeAlgebra.gradedPart ℂ (Fin 2) 1) +
      ((-letter (0 : Fin 2) - letter 1 : FreeAlgebra.gradedPart ℂ (Fin 2) 1) :
        FreeAlgebra ℂ (Fin 2)) = 0 := by
    rw [Submodule.coe_sub, Submodule.coe_neg]
    abel
  have h := kzPhi_hexagon_inv (letter (0 : Fin 2)) (letter 1) (-letter 0 - letter 1)
    (by rw [hz]; exact Commute.zero_left _) (by rw [hz]; exact Commute.zero_left _)
    (by rw [hz]; exact Commute.zero_left _)
  have e : letter (0 : Fin 2) + (-letter (0 : Fin 2) - letter 1) = -letter (1 : Fin 2) := by abel
  rw [e, expS_neg_left, neg_neg] at h
  have s := kzPhi_swap_mul (letter (0 : Fin 2)) (-letter (0 : Fin 2) - letter 1)
  calc _ = expS (letter (0 : Fin 2)) (Real.pi * Complex.I) *
        kzPhi (-letter (0 : Fin 2) - letter 1) (letter 0) *
        expS (-letter (0 : Fin 2) - letter 1) (Real.pi * Complex.I) *
        (kzPhi (letter (1 : Fin 2)) (-letter 0 - letter 1) *
        expS (letter (1 : Fin 2)) (Real.pi * Complex.I) *
        kzPhi (letter (0 : Fin 2)) (letter 1)) := by simp only [mul_assoc]
    _ = expS (letter (0 : Fin 2)) (Real.pi * Complex.I) *
        (kzPhi (-letter (0 : Fin 2) - letter 1) (letter 0) *
        (expS (-letter (0 : Fin 2) - letter 1) (Real.pi * Complex.I) *
        expS (-letter (0 : Fin 2) - letter 1) (-(Real.pi * Complex.I))) *
        kzPhi (letter (0 : Fin 2)) (-letter 0 - letter 1)) *
        expS (letter (0 : Fin 2)) (-(Real.pi * Complex.I)) := by
      rw [h]
      simp only [mul_assoc]
    _ = 1 := by rw [expS_mul_neg, mul_one, s, mul_one, expS_mul_neg]

end Hexagon

section Parameter

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]

/-- The terms of degree at most two of a product of two series with constant term `1`. -/
theorem component_low_mul {S T : GradedCompletion 𝒜} {s₁ s₂ t₁ t₂ : A}
    (hS : GradedCompletion.component 𝒜 0 S = 1) (hS1 : GradedCompletion.component 𝒜 1 S = s₁)
    (hS2 : GradedCompletion.component 𝒜 2 S = s₂) (hT : GradedCompletion.component 𝒜 0 T = 1)
    (hT1 : GradedCompletion.component 𝒜 1 T = t₁) (hT2 : GradedCompletion.component 𝒜 2 T = t₂) :
    GradedCompletion.component 𝒜 0 (S * T) = 1 ∧
      GradedCompletion.component 𝒜 1 (S * T) = s₁ + t₁ ∧
      GradedCompletion.component 𝒜 2 (S * T) = s₂ + s₁ * t₁ + t₂ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [GradedCompletion.component_zero_mul, hS, hT, mul_one]
  · rw [component_one_mul_of_one hS hT, hS1, hT1]
  · rw [component_two_mul_of_one hS hT, hS1, hS2, hT1, hT2]

variable [∀ d, FiniteDimensional ℂ (𝒜 d)]

/-- The term of degree two of the left hand side of the hexagon relation with half turns
`exp(s x)`, for `a`, `b` and `c = -a - b`: it is `-(s² / 2 + 3 ζ(2)) [a, b]`. -/
theorem component_two_hexagon (a b : 𝒜 1) (s : ℂ) :
    GradedCompletion.component 𝒜 2 (expS a s * kzPhi (-a - b) a * expS (-a - b) s *
      kzPhi b (-a - b) * expS b s * kzPhi a b) =
      -(s ^ 2 / 2 + 3 * ((Real.pi ^ 2 / 6 : ℝ) : ℂ)) • ((a : A) * b - b * a) := by
  have hE : ∀ x : 𝒜 1, GradedCompletion.component 𝒜 2 (expS x s) =
      (s ^ 2 / 2) • ((x : A) * x) := fun x => by
    rw [component_expS, sq (x : A)]
    congr 1
    norm_num [Nat.factorial]
    ring
  have h1 := component_low_mul (component_zero_expS a s) (component_one_expS a s) (hE a)
    (component_zero_kzPhi (-a - b) a) (component_one_kzPhi (-a - b) a)
    (component_two_kzPhi (-a - b) a)
  have h2 := component_low_mul h1.1 h1.2.1 h1.2.2 (component_zero_expS (-a - b) s)
    (component_one_expS (-a - b) s) (hE (-a - b))
  have h3 := component_low_mul h2.1 h2.2.1 h2.2.2 (component_zero_kzPhi b (-a - b))
    (component_one_kzPhi b (-a - b)) (component_two_kzPhi b (-a - b))
  have h4 := component_low_mul h3.1 h3.2.1 h3.2.2 (component_zero_expS b s)
    (component_one_expS b s) (hE b)
  have h5 := component_low_mul h4.1 h4.2.1 h4.2.2 (component_zero_kzPhi a b)
    (component_one_kzPhi a b) (component_two_kzPhi a b)
  rw [h5.2.2]
  simp only [Submodule.coe_sub, Submodule.coe_neg, add_mul, mul_sub, sub_mul, mul_neg, neg_mul,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_neg, mul_zero, add_zero, smul_smul]
  module

end Parameter

/-- If the hexagon relation with half turns `exp(s x)` holds for the associator of two letters,
then `s² = -π²`. -/
theorem sq_eq_of_letter_hexagon {s : ℂ}
    (h : expS (letter (0 : Fin 2)) s * kzPhi (-letter (0 : Fin 2) - letter 1) (letter 0) *
      expS (-letter (0 : Fin 2) - letter 1) s * kzPhi (letter (1 : Fin 2)) (-letter 0 - letter 1) *
      expS (letter (1 : Fin 2)) s * kzPhi (letter (0 : Fin 2)) (letter 1) = 1) :
    s ^ 2 = -(Real.pi : ℂ) ^ 2 := by
  have h2 := component_two_hexagon (letter (0 : Fin 2)) (letter 1) s
  rw [h, GradedCompletion.component_one, if_neg (by norm_num)] at h2
  rcases smul_eq_zero.1 h2.symm with h3 | h3
  · have h4 : s ^ 2 = -(6 * ((Real.pi ^ 2 / 6 : ℝ) : ℂ)) := by linear_combination -2 * h3
    rw [h4]
    push_cast
    ring
  · exact absurd h3 (ι_mul_ι_sub_ne_zero (by decide : (0 : Fin 2) ≠ 1))

section Pentagon

open ChordDiagram

/-- The parts of the algebra of horizontal chord diagrams by the number of chords are
finite-dimensional. -/
theorem finiteDimensional_horizontal (n d : ℕ) :
    @FiniteDimensional ℂ (HorizontalAlgebra.gradedPart ℂ n d) _ (Submodule.addCommGroup _)
      (Submodule.module _) :=
  @FiniteDimensional.span_of_finite ℂ (HorizontalAlgebra ℂ n) _
    (instRingHorizontalAlgebra ℂ n).toAddCommGroup Algebra.toModule _
    ((List.finite_length_eq (Chord n) d).image _)

/-- The generator `u_ij` of the algebra of horizontal chord diagrams, as an element of degree
one. -/
noncomputable def chordOne {n : ℕ} (i j : Fin n) (h : i ≠ j) :
    HorizontalAlgebra.gradedPart ℂ n 1 :=
  ⟨HorizontalAlgebra.chord ℂ i j h, HorizontalAlgebra.chord_mem_gradedPart_one i j h⟩

/-- The pentagon relation of the associator `kzPhi` at the chords of the algebra of horizontal
chord diagrams on four strands. -/
theorem kzPhi_chord_pentagon :
    kzPhi (chordOne (0 : Fin 4) 1 (by decide))
        (chordOne (1 : Fin 4) 2 (by decide) + chordOne (1 : Fin 4) 3 (by decide)) *
      kzPhi (chordOne (0 : Fin 4) 2 (by decide) + chordOne (1 : Fin 4) 2 (by decide))
        (chordOne (2 : Fin 4) 3 (by decide)) =
    kzPhi (chordOne (1 : Fin 4) 2 (by decide)) (chordOne (2 : Fin 4) 3 (by decide)) *
      kzPhi (chordOne (0 : Fin 4) 1 (by decide) + chordOne (0 : Fin 4) 2 (by decide))
        (chordOne (1 : Fin 4) 3 (by decide) + chordOne (2 : Fin 4) 3 (by decide)) *
      kzPhi (chordOne (0 : Fin 4) 1 (by decide)) (chordOne (1 : Fin 4) 2 (by decide)) := by
  refine (@kzPhi_pentagon (HorizontalAlgebra ℂ 4) _ _ (HorizontalAlgebra.gradedPart ℂ 4) _
    (finiteDimensional_horizontal 4) _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_).symm
  · exact HorizontalAlgebra.chord_mul_chord_of_disjoint (k := ℂ) (0 : Fin 4) 1 2 3 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact HorizontalAlgebra.chord_mul_chord_of_disjoint (k := ℂ) (0 : Fin 4) 2 1 3 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact HorizontalAlgebra.chord_mul_add (k := ℂ) (0 : Fin 4) 1 2 (by decide) (by decide)
      (by decide)
  · have h := HorizontalAlgebra.chord_mul_add (k := ℂ) (1 : Fin 4) 2 0 (by decide) (by decide)
      (by decide)
    rw [HorizontalAlgebra.chord_comm ℂ (1 : Fin 4) 0, HorizontalAlgebra.chord_comm ℂ (2 : Fin 4) 0]
      at h
    exact h
  · exact HorizontalAlgebra.chord_mul_add (k := ℂ) (1 : Fin 4) 2 3 (by decide) (by decide)
      (by decide)
  · have h := HorizontalAlgebra.chord_mul_add (k := ℂ) (2 : Fin 4) 3 1 (by decide) (by decide)
      (by decide)
    rw [HorizontalAlgebra.chord_comm ℂ (2 : Fin 4) 1, HorizontalAlgebra.chord_comm ℂ (3 : Fin 4) 1]
      at h
    exact h

end Pentagon

end KZAssociator

namespace Associator

open KZAssociator ChordDiagram

/-- The left hand side of the hexagon relation of the series `KZ.phi`, with `exp(s A)` for the
half turns, is the power series of the corresponding product of exponential series and
associators of the letters in the graded completion. -/
theorem hexagon_phi_eq (s : ℂ) :
    expSeries s (FreeAlgebra.ι ℂ (0 : Fin 2)) *
      eval KZ.phi (-FreeAlgebra.ι ℂ (0 : Fin 2) - FreeAlgebra.ι ℂ (1 : Fin 2))
        (FreeAlgebra.ι ℂ (0 : Fin 2)) *
      expSeries s (-FreeAlgebra.ι ℂ (0 : Fin 2) - FreeAlgebra.ι ℂ (1 : Fin 2)) *
      eval KZ.phi (FreeAlgebra.ι ℂ (1 : Fin 2))
        (-FreeAlgebra.ι ℂ (0 : Fin 2) - FreeAlgebra.ι ℂ (1 : Fin 2)) *
      expSeries s (FreeAlgebra.ι ℂ (1 : Fin 2)) *
      eval KZ.phi (FreeAlgebra.ι ℂ (0 : Fin 2)) (FreeAlgebra.ι ℂ (1 : Fin 2)) =
    ((expS (letter (0 : Fin 2)) s * kzPhi (-letter (0 : Fin 2) - letter 1) (letter 0) *
      expS (-letter (0 : Fin 2) - letter 1) s * kzPhi (letter (1 : Fin 2)) (-letter 0 - letter 1) *
      expS (letter (1 : Fin 2)) s * kzPhi (letter (0 : Fin 2)) (letter 1) :
        GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))) :
      PowerSeries (FreeAlgebra ℂ (Fin 2))) := by
  have e1 := expSeries_eq_expS (𝒮 := FreeAlgebra.gradedPart ℂ (Fin 2)) s (letter 0)
  have e2 := expSeries_eq_expS (𝒮 := FreeAlgebra.gradedPart ℂ (Fin 2)) s (-letter 0 - letter 1)
  have e3 := expSeries_eq_expS (𝒮 := FreeAlgebra.gradedPart ℂ (Fin 2)) s (letter 1)
  have f1 := eval_phi (𝒮 := FreeAlgebra.gradedPart ℂ (Fin 2)) (-letter 0 - letter 1) (letter 0)
  have f2 := eval_phi (𝒮 := FreeAlgebra.gradedPart ℂ (Fin 2)) (letter 1) (-letter 0 - letter 1)
  have f3 := eval_phi (𝒮 := FreeAlgebra.gradedPart ℂ (Fin 2)) (letter 0) (letter 1)
  change expSeries _ (FreeAlgebra.ι ℂ (0 : Fin 2)) = _ at e1
  change expSeries _ (-FreeAlgebra.ι ℂ (0 : Fin 2) - FreeAlgebra.ι ℂ (1 : Fin 2)) = _ at e2
  change expSeries _ (FreeAlgebra.ι ℂ (1 : Fin 2)) = _ at e3
  change eval KZ.phi (-FreeAlgebra.ι ℂ (0 : Fin 2) - FreeAlgebra.ι ℂ (1 : Fin 2))
    (FreeAlgebra.ι ℂ (0 : Fin 2)) = _ at f1
  change eval KZ.phi (FreeAlgebra.ι ℂ (1 : Fin 2))
    (-FreeAlgebra.ι ℂ (0 : Fin 2) - FreeAlgebra.ι ℂ (1 : Fin 2)) = _ at f2
  change eval KZ.phi (FreeAlgebra.ι ℂ (0 : Fin 2)) (FreeAlgebra.ι ℂ (1 : Fin 2)) = _ at f3
  rw [e1, e2, e3, f1, f2, f3]
  rfl

/-- **The Knizhnik–Zamolodchikov associator is a Drinfeld associator** with parameter
`μ = 2 π i`: the series `KZ.phi` is group-like and satisfies the two-cycle relation, the hexagon
relation with `exp(π i A)` and the pentagon relation in the algebra of horizontal chord
diagrams on four strands. -/
theorem isDrinfeldAssociator_phi :
    IsDrinfeldAssociator (2 * (Real.pi : ℂ) * Complex.I) KZ.phi where
  hexagon := by
    have hμ : (2⁻¹ : ℚ) • (2 * (Real.pi : ℂ) * Complex.I) = Real.pi * Complex.I := by
      rw [Algebra.smul_def, eq_ratCast]
      push_cast
      ring
    rw [hμ, hexagon_phi_eq, kzPhi_letter_hexagon]
    rfl
  pentagon := by
    have h := congrArg (fun x : GradedCompletion (HorizontalAlgebra.gradedPart ℂ 4) =>
      (x : PowerSeries (HorizontalAlgebra ℂ 4))) kzPhi_chord_pentagon
    have f1 := eval_phi (𝒮 := HorizontalAlgebra.gradedPart ℂ 4)
      (chordOne (0 : Fin 4) 1 (by decide))
      (chordOne (1 : Fin 4) 2 (by decide) + chordOne (1 : Fin 4) 3 (by decide))
    have f2 := eval_phi (𝒮 := HorizontalAlgebra.gradedPart ℂ 4)
      (chordOne (0 : Fin 4) 2 (by decide) + chordOne (1 : Fin 4) 2 (by decide))
      (chordOne (2 : Fin 4) 3 (by decide))
    have f3 := eval_phi (𝒮 := HorizontalAlgebra.gradedPart ℂ 4)
      (chordOne (1 : Fin 4) 2 (by decide)) (chordOne (2 : Fin 4) 3 (by decide))
    have f4 := eval_phi (𝒮 := HorizontalAlgebra.gradedPart ℂ 4)
      (chordOne (0 : Fin 4) 1 (by decide) + chordOne (0 : Fin 4) 2 (by decide))
      (chordOne (1 : Fin 4) 3 (by decide) + chordOne (2 : Fin 4) 3 (by decide))
    have f5 := eval_phi (𝒮 := HorizontalAlgebra.gradedPart ℂ 4)
      (chordOne (0 : Fin 4) 1 (by decide)) (chordOne (1 : Fin 4) 2 (by decide))
    change eval KZ.phi (HorizontalAlgebra.chord ℂ (0 : Fin 4) 1 (by decide))
      (HorizontalAlgebra.chord ℂ (1 : Fin 4) 2 (by decide) +
        HorizontalAlgebra.chord ℂ (1 : Fin 4) 3 (by decide)) = _ at f1
    change eval KZ.phi (HorizontalAlgebra.chord ℂ (0 : Fin 4) 2 (by decide) +
        HorizontalAlgebra.chord ℂ (1 : Fin 4) 2 (by decide))
      (HorizontalAlgebra.chord ℂ (2 : Fin 4) 3 (by decide)) = _ at f2
    change eval KZ.phi (HorizontalAlgebra.chord ℂ (1 : Fin 4) 2 (by decide))
      (HorizontalAlgebra.chord ℂ (2 : Fin 4) 3 (by decide)) = _ at f3
    change eval KZ.phi (HorizontalAlgebra.chord ℂ (0 : Fin 4) 1 (by decide) +
        HorizontalAlgebra.chord ℂ (0 : Fin 4) 2 (by decide))
      (HorizontalAlgebra.chord ℂ (1 : Fin 4) 3 (by decide) +
        HorizontalAlgebra.chord ℂ (2 : Fin 4) 3 (by decide)) = _ at f4
    change eval KZ.phi (HorizontalAlgebra.chord ℂ (0 : Fin 4) 1 (by decide))
      (HorizontalAlgebra.chord ℂ (1 : Fin 4) 2 (by decide)) = _ at f5
    rw [f1, f2, f3, f4, f5]
    exact h
  groupLike := by
    rw [phi_eq_kzPhi]
    exact isGroupLike_kzPhi_letter 0 1
  swap_mul := by
    have h := congrArg (fun x : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2)) =>
      (x : PowerSeries (FreeAlgebra ℂ (Fin 2)))) (kzPhi_swap_mul (letter (0 : Fin 2)) (letter 1))
    have f1 := eval_phi (𝒮 := FreeAlgebra.gradedPart ℂ (Fin 2)) (letter 1) (letter 0)
    have f2 := eval_phi (𝒮 := FreeAlgebra.gradedPart ℂ (Fin 2)) (letter 0) (letter 1)
    change eval KZ.phi (FreeAlgebra.ι ℂ (1 : Fin 2)) (FreeAlgebra.ι ℂ (0 : Fin 2)) = _ at f1
    change eval KZ.phi (FreeAlgebra.ι ℂ (0 : Fin 2)) (FreeAlgebra.ι ℂ (1 : Fin 2)) = _ at f2
    rw [f1, f2]
    exact h

/-- The Knizhnik–Zamolodchikov associator is also a Drinfeld associator with parameter
`-2 π i`: the hexagon relation holds with the negative half turns `exp(-π i A)` as well. -/
theorem isDrinfeldAssociator_neg_phi :
    IsDrinfeldAssociator (-(2 * (Real.pi : ℂ) * Complex.I)) KZ.phi where
  hexagon := by
    have hμ : (2⁻¹ : ℚ) • (-(2 * (Real.pi : ℂ) * Complex.I)) = -(Real.pi * Complex.I) := by
      rw [Algebra.smul_def, eq_ratCast]
      push_cast
      ring
    have hz : ((letter (0 : Fin 2) : FreeAlgebra.gradedPart ℂ (Fin 2) 1) :
        FreeAlgebra ℂ (Fin 2)) + (letter (1 : Fin 2) : FreeAlgebra.gradedPart ℂ (Fin 2) 1) +
        ((-letter (0 : Fin 2) - letter 1 : FreeAlgebra.gradedPart ℂ (Fin 2) 1) :
          FreeAlgebra ℂ (Fin 2)) = 0 := by
      rw [Submodule.coe_sub, Submodule.coe_neg]
      abel
    rw [hμ, hexagon_phi_eq, kzPhi_hexagon_of_add_eq_zero _ _ _ hz]
    rfl
  pentagon := isDrinfeldAssociator_phi.pentagon
  groupLike := isDrinfeldAssociator_phi.groupLike
  swap_mul := isDrinfeldAssociator_phi.swap_mul

/-- The parameter of the Knizhnik–Zamolodchikov associator is determined up to sign: the series
`KZ.phi` is a Drinfeld associator with parameter `μ` exactly for `μ = 2 π i` and `μ = -2 π i`.
The term of degree two of the hexagon relation is `-(μ² / 8 + 3 ζ(2)) [A, B]`. -/
theorem isDrinfeldAssociator_phi_iff {μ : ℂ} :
    IsDrinfeldAssociator μ KZ.phi ↔
      μ = 2 * (Real.pi : ℂ) * Complex.I ∨ μ = -(2 * (Real.pi : ℂ) * Complex.I) := by
  constructor
  · intro h
    have hμ : (2⁻¹ : ℚ) • μ = μ / 2 := by
      rw [Algebra.smul_def, eq_ratCast]
      push_cast
      ring
    have h1 := h.hexagon
    rw [hμ, hexagon_phi_eq] at h1
    have h2 := sq_eq_of_letter_hexagon (Subtype.ext h1)
    have h3 : (μ - 2 * (Real.pi : ℂ) * Complex.I) * (μ + 2 * (Real.pi : ℂ) * Complex.I) = 0 := by
      linear_combination 4 * h2 - 4 * (Real.pi : ℂ) ^ 2 * Complex.I_sq
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact Or.inl (sub_eq_zero.1 h4)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h4)
  · rintro (rfl | rfl)
    · exact isDrinfeldAssociator_phi
    · exact isDrinfeldAssociator_neg_phi

/-- The Knizhnik–Zamolodchikov associator is not a Drinfeld associator with parameter `1`. -/
theorem not_isDrinfeldAssociator_one_phi : ¬ IsDrinfeldAssociator (1 : ℂ) KZ.phi := by
  intro h
  rcases isDrinfeldAssociator_phi_iff.1 h with h1 | h1
  · have h2 := congrArg Complex.im h1
    simp at h2
  · have h2 := congrArg Complex.im h1
    simp at h2

end Associator
