/-
The Reshetikhin–Turaev theories of the two square roots of the dimension have the same projective
operators.
-/
import Canon.DefectTQFT.Proofs.RT.Uniqueness.Theory
import Canon.Lemmas.FurtherProofs.LaszloTransport.GluingParity
import Canon.Lemmas.FurtherProofs.LaszloTransport.OppositeRoot

/-!
# The theories for the two roots of the dimension

For a modular category and a square root `D` of its dimension the theories of `D` and of `-D`
have isomorphic spaces on connected surfaces, and the isomorphisms intertwine the operators of all
cobordisms up to signs.

## Main results

* `LaszloTransport.closedValue_neg_all`: the numbers of all closed cobordisms.
* `LaszloTransport.exists_rootEquiv`: the isomorphisms of the spaces of connected surfaces.
* `LaszloTransport.exists_rootEquiv_map`: they intertwine the operators up to signs.
-/

open AlgebraicTopology BordismB CategoryTheory DefectTQFT DGGPR Module MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

universe v

namespace LaszloTransport

section Pairing

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- The sign of a number depends on its parity. -/
theorem neg_one_zpow_of_even {a b : ℤ} (h : Even (a + b)) : (-1 : k) ^ a = (-1) ^ b := by
  rw [show a = a + b - b by ring, zpow_sub₀ (by simp), h.neg_one_zpow, one_div, ← inv_zpow, inv_neg,
    inv_one]

/-- The closed value of a composite along the empty surface. -/
theorem closedValue_gluing (Z : RTTheory k θ D)
    {P Q Y : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty} (h : P.IsGluing Q Y) :
    closedValue Z.map Z.unit Y = closedValue Z.map Z.unit P * closedValue Z.map Z.unit Q := by
  obtain ⟨p, hp⟩ := MappingCylinder.exists_scalar Z.unit (Z.map P)
  obtain ⟨q, hq⟩ := MappingCylinder.exists_scalar Z.unit (Z.map Q)
  simp only [closedValue, fillingVector, Z.isGraphTQFT.1.map_comp P Q Y h, hp, hq]
  simp [mul_comm]

/-- The value of a cobordism to the empty surface on a vector. -/
def pairing (Z : RTTheory k θ D) {S : DecoratedSurface C}
    (N : DecoratedCobordism S DecoratedSurface.empty) : Z.obj S →ₗ[k] k :=
  Z.unit.inv.hom ∘ₗ (Z.map N).hom

/-- A vector on which all cobordisms to the empty surface vanish is zero. -/
theorem eq_zero_of_pairing (Z : RTTheory k θ D) {S : DecoratedSurface C} {v : Z.obj S}
    (h : ∀ N, pairing Z N v = 0) : v = 0 := by
  refine SkeinStructure.GraphBasis.IsUniversalConstruction.separates Z.isGraphTQFT.2.1 v
    fun N => ?_
  have h1 := congrArg Z.unit.hom.hom (h N)
  simpa [pairing] using h1

/-- The value on the vector of a filling is the closed value of the composite. -/
theorem pairing_fillingVector (Z : RTTheory k θ D) {S : DecoratedSurface C}
    {M : DecoratedCobordism DecoratedSurface.empty S}
    {N : DecoratedCobordism S DecoratedSurface.empty}
    {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (h : M.IsGluing N X) :
    pairing Z N (fillingVector Z.map Z.unit M) = closedValue Z.map Z.unit X := by
  simp [pairing, closedValue, fillingVector, Z.isGraphTQFT.1.map_comp M N X h]

end Pairing

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- The characters of the weight of the two theories are opposite. -/
theorem weightFactor_neg (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) (Z' : RTTheory k θ (-D))
    {c c' : kˣ} (hc : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (n : ℤ),
      Z.map (MappingCylinder.reweight M n) = ((c ^ (n - M.weight) : kˣ) : k) • Z.map M)
    (hc' : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T) (n : ℤ),
      Z'.map (MappingCylinder.reweight M n) = ((c' ^ (n - M.weight) : kˣ) : k) • Z'.map M) :
    c' = -c := by
  obtain ⟨X, hX, h0⟩ := RT.exists_connected_map_ne_zero hθ hD Z
  have x : X.toBordismB.carrier := Classical.arbitrary _
  have h1 := closedValue_neg Z Z' X hX x
  have h2 : closedValue Z'.map Z'.unit (MappingCylinder.reweight X (X.weight + 1)) =
      closedSign k x (X.weight + 1) *
        closedValue Z.map Z.unit (MappingCylinder.reweight X (X.weight + 1)) :=
    closedValue_neg Z Z' (MappingCylinder.reweight X (X.weight + 1)) hX x
  have h3 : ∀ {E : k} (W : RTTheory k θ E) {e : kˣ}, (∀ {S T : DecoratedSurface C}
      (M : DecoratedCobordism S T) (n : ℤ), W.map (MappingCylinder.reweight M n) =
        ((e ^ (n - M.weight) : kˣ) : k) • W.map M) →
      closedValue W.map W.unit (MappingCylinder.reweight X (X.weight + 1)) =
        e * closedValue W.map W.unit X := fun W e he => by
    simp only [closedValue, fillingVector, he, add_sub_cancel_left, zpow_one]
    simp
  have h4 : closedSign k x (X.weight + 1) = -closedSign k x X.weight := by
    rw [closedSign, closedSign, show X.weight + 1 + 1 + _ = X.weight + 1 +
      (finrank ℝ (Additive (FundamentalGroup X.toBordismB.carrier x) →+ ℝ) : ℤ) + 1 by ring,
      zpow_add_one₀ (by simp), mul_neg_one]
  have h5 : closedSign k x X.weight ≠ 0 := zpow_ne_zero _ (by simp)
  have h6 : closedValue Z.map Z.unit X ≠ 0 := fun h => h0 (ModuleCat.hom_ext
    (LinearMap.ext_ring h))
  rw [h3 Z hc, h3 Z' hc', h1, h4] at h2
  refine Units.ext (mul_right_cancel₀ (mul_ne_zero h5 h6) (h2.trans ?_))
  rw [Units.val_neg]
  ring

/-- **The numbers of the theories of `D` and `-D`** on all closed cobordisms. -/
theorem closedValue_neg_all (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) (Z' : RTTheory k θ (-D))
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty) :
    closedValue Z'.map Z'.unit X = (-1) ^ closedParity X * closedValue Z.map Z.unit X := by
  refine closed_induction (motive := fun X => closedValue Z'.map Z'.unit X =
    (-1) ^ closedParity X * closedValue Z.map Z.unit X) (fun Y hY => ?_) (fun Y hY => ?_)
    (fun P Q Y h hP hQ => ?_) X
  · obtain ⟨c, hc⟩ := MappingCylinder.exists_weightFactor Z.isGraphTQFT.1
    obtain ⟨c', hc'⟩ := MappingCylinder.exists_weightFactor Z'.isGraphTQFT.1
    have h1 : closedValue Z.map Z.unit Y = ((c ^ Y.weight : kˣ) : k) :=
      (congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k))
        (map_of_isEmpty Z.isGraphTQFT.1 (fun X n => hc X n) Y hY)).trans (mul_one _)
    have h2 : closedValue Z'.map Z'.unit Y = ((c' ^ Y.weight : kˣ) : k) :=
      (congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k))
        (map_of_isEmpty Z'.isGraphTQFT.1 (fun X n => hc' X n) Y hY)).trans (mul_one _)
    have h3 : Subsingleton (singularCohomologyB ℝ Y.toBordismB.carrier ℝ 1) :=
      singularCohomologyB.subsingleton_of_isEmpty _ _ _
    have h4 : Subsingleton (LocallyConstant Y.toBordismB.carrier ℝ) :=
      ⟨fun f g => LocallyConstant.ext isEmptyElim⟩
    rw [h1, h2, weightFactor_neg hθ hD Z Z' hc hc', closedParity, finrank_zero_of_subsingleton,
      finrank_zero_of_subsingleton, Nat.cast_zero, add_zero, add_zero, Units.val_zpow_eq_zpow_val,
      Units.val_zpow_eq_zpow_val, Units.val_neg, ← neg_one_mul, mul_zpow]
  · have x : Y.toBordismB.carrier := Classical.arbitrary _
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace (2 + 1)) Y.toBordismB.carrier
    have : PathConnectedSpace Y.toBordismB.carrier := pathConnectedSpace_iff_connectedSpace.2 hY
    have h1 : finrank ℝ (LocallyConstant Y.toBordismB.carrier ℝ) = 1 := by
      refine (LinearEquiv.ofBijective (LocallyConstant.constₗ ℝ) ⟨fun a b h => ?_, fun f => ?_⟩
        |>.finrank_eq.symm).trans (finrank_self ℝ)
      · exact LocallyConstant.congr_fun h x
      · exact ⟨f x, (f.eq_const x).symm⟩
    rw [closedValue_neg Z Z' Y hY x, closedSign, closedParity, h1,
      (singularCohomologyOneEquivHom ℝ Y.toBordismB.carrier ℝ x).finrank_eq, Nat.cast_one]
  · rw [closedValue_gluing Z h, closedValue_gluing Z' h, hP, hQ, mul_mul_mul_comm,
      neg_one_zpow_of_even (even_closedParity_add_of_isGluing h), zpow_add₀ (by simp)]

/-- **The spaces of the theories of `D` and `-D`** on a connected surface are isomorphic, the vector
of a filling going to plus or minus the vector of the filling. -/
theorem exists_rootEquiv (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) (Z' : RTTheory k θ (-D))
    (S : DecoratedSurface C) [PreconnectedSpace S.surface.carrier] :
    ∃ Φ : Z.obj S ≃ₗ[k] Z'.obj S, ∀ M : DecoratedCobordism DecoratedSurface.empty S,
      Φ (fillingVector Z.map Z.unit M) =
        (-1 : k) ^ fillingParity M • fillingVector Z'.map Z'.unit M := by
  let f := Finsupp.linearCombination k (fillingVector Z.map Z.unit (S := S))
  let g := Finsupp.linearCombination k fun M : DecoratedCobordism DecoratedSurface.empty S =>
    (-1 : k) ^ fillingParity M • fillingVector Z'.map Z'.unit M
  have hf : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    exact SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings Z.isGraphTQFT.2.1 S
  have hg : Function.Surjective g := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, eq_top_iff,
      ← SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings Z'.isGraphTQFT.2.1 S,
      Submodule.span_le]
    rintro _ ⟨M, rfl⟩
    have h := Submodule.smul_mem _ ((-1 : k) ^ fillingParity M) (Submodule.subset_span
      (s := Set.range fun M : DecoratedCobordism DecoratedSurface.empty S =>
        (-1 : k) ^ fillingParity M • fillingVector Z'.map Z'.unit M) ⟨M, rfl⟩)
    rwa [smul_smul, ← mul_zpow, neg_one_mul, neg_neg, one_zpow, one_smul] at h
  let τ : DecoratedCobordism S DecoratedSurface.empty → k := fun N => (-1) ^ (cofillingParity N +
    (finrank ℝ S.lagrangian + finrank ℝ (LocallyConstant S.surface.carrier ℝ)))
  have hpair : ∀ N, pairing Z' N ∘ₗ g = τ N • (pairing Z N ∘ₗ f) := fun N => by
    refine Finsupp.lhom_ext fun M b => ?_
    obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing M N
    have h1 : (-1 : k) ^ closedParity X = (-1) ^ fillingParity M * τ N := by
      rw [← zpow_add₀ (by simp)]
      refine neg_one_zpow_of_even ?_
      rw [← add_assoc (fillingParity M), ← add_assoc (closedParity X)]
      exact even_closedParity_add hX
    simp only [f, g, LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.linearCombination_single,
      map_smul, pairing_fillingVector Z hX, pairing_fillingVector Z' hX,
      closedValue_neg_all hθ hD Z Z' X, h1, smul_eq_mul]
    have h2 : (-1 : k) ^ fillingParity M * (-1) ^ fillingParity M = 1 := by
      rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]
    linear_combination b * τ N * closedValue Z.map Z.unit X * h2
  have hker : LinearMap.ker f = LinearMap.ker g := by
    ext a
    have hτ : ∀ N, τ N ≠ 0 := fun N => zpow_ne_zero _ (by simp)
    refine ⟨fun h => eq_zero_of_pairing Z' fun N => ?_, fun h => eq_zero_of_pairing Z fun N => ?_⟩
    · refine (LinearMap.congr_fun (hpair N) a).trans ?_
      rw [LinearMap.smul_apply, LinearMap.comp_apply, show f a = 0 from h, map_zero, smul_zero]
    · refine (smul_eq_zero.1 ((LinearMap.congr_fun (hpair N) a).symm.trans ?_)).resolve_left (hτ N)
      rw [LinearMap.comp_apply, show g a = 0 from h, map_zero]
  obtain ⟨Φ, hΦ⟩ := exists_equiv_of_ker_eq f g hf hg hker
  refine ⟨Φ, fun M => ?_⟩
  simpa [f, g] using hΦ (Finsupp.single M 1)

/-- **The theories of `D` and `-D` have the same operators up to signs** on a connected surface. -/
theorem exists_rootEquiv_map (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) (Z' : RTTheory k θ (-D))
    (S : DecoratedSurface C) [PreconnectedSpace S.surface.carrier] :
    ∃ Φ : Z.obj S ≃ₗ[k] Z'.obj S, ∀ M : DecoratedCobordism S S, ∃ ε : k, ε ≠ 0 ∧
      ∀ v, Φ ((Z.map M).hom v) = ε • (Z'.map M).hom (Φ v) := by
  obtain ⟨Φ, hΦ⟩ := exists_rootEquiv hθ hD Z Z' S
  refine ⟨Φ, fun M => ?_⟩
  by_cases hN : Nonempty (DecoratedCobordism S DecoratedSurface.empty)
  swap
  · exact ⟨1, one_ne_zero, fun v => (eq_zero_of_pairing Z' fun N => (hN ⟨N⟩).elim).trans
      (eq_zero_of_pairing Z' fun N => (hN ⟨N⟩).elim).symm⟩
  obtain ⟨N⟩ := hN
  obtain ⟨MN, hMN⟩ := DecoratedCobordism.exists_isGluing M N
  refine ⟨(-1) ^ (cofillingParity N + cofillingParity MN), zpow_ne_zero _ (by simp), fun v => ?_⟩
  have hv := (SkeinStructure.GraphBasis.IsUniversalConstruction.span_fillings
    Z.isGraphTQFT.2.1 S).ge (Submodule.mem_top (x := v))
  induction hv using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb, smul_add]
  | smul r a _ ha => simp only [map_smul, ha, smul_comm r]
  | mem a ha =>
    obtain ⟨H, rfl⟩ := ha
    obtain ⟨HM, hHM⟩ := DecoratedCobordism.exists_isGluing H M
    obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing HM N
    obtain ⟨Y, hY⟩ := DecoratedCobordism.exists_isGluing H MN
    have h1 := even_closedParity_add hX
    have h2 := even_closedParity_add hY
    rw [closedParity_eq_of_isDiffeomorphic
      ((cobordismLaws C).gluing_assoc H M N HM MN X Y hHM hMN hX hY)] at h1
    have h3 : (-1 : k) ^ fillingParity HM =
        (-1) ^ (cofillingParity N + cofillingParity MN) * (-1) ^ fillingParity H := by
      rw [← zpow_add₀ (by simp)]
      refine neg_one_zpow_of_even ?_
      rw [Int.even_iff] at h1 h2 ⊢
      omega
    have h4 : ∀ {E : k} (W : RTTheory k θ E), (W.map M).hom (fillingVector W.map W.unit H) =
        fillingVector W.map W.unit HM := fun W => by
      simp [fillingVector, W.isGraphTQFT.1.map_comp H M HM hHM]
    change Φ ((Z.map M).hom (fillingVector Z.map Z.unit H)) =
      _ • (Z'.map M).hom (Φ (fillingVector Z.map Z.unit H))
    rw [h4 Z, hΦ, hΦ, map_smul, h4 Z', smul_smul, h3]

end LaszloTransport

end
