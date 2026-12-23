/-
The Hamiltonian bundle over a Kostant slice in terms of values at points.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentBundle
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Functions
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SliceBundle

/-!
# The bundle `G × S` over a Kostant slice

The functions on `G × S` are a Hamiltonian algebra.  The Hamiltonian field of an element `ξ` of the
Lie algebra, as a function on `S`, is at a point `(g, s)` the right translation by an element `x` of
the centraliser of `s`, the component of `ξ` in this centraliser along the image of `ad f`.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_bundle`: the Hamiltonian algebra and its values.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra LieAlgebra WithConv

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup}

section Cotangent

/-- The restriction of a function on the cotangent bundle to the points over a linear form. -/
def levelRestrict (ν : Module.Dual ℂ G.LieAlg) : G.CotangentFunctions →ₐ[ℂ] G.functions :=
  (Algebra.TensorProduct.rid ℂ ℂ _).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id ℂ _) (SymmetricAlgebra.lift ν))

/-- A function on the group restricts to itself. -/
@[simp]
theorem levelRestrict_baseFunction (ν : Module.Dual ℂ G.LieAlg) (f : G.functions) :
    levelRestrict ν (baseFunction f) = f := by
  simp [levelRestrict]

/-- An element of the Lie algebra restricts to a constant. -/
@[simp]
theorem levelRestrict_fibreFunction (ν : Module.Dual ℂ G.LieAlg) (η : G.LieAlg) :
    levelRestrict ν (fibreFunction η) = algebraMap ℂ _ (ν η) := by
  simp [levelRestrict, Algebra.algebraMap_eq_smul_one]

/-- The values of the restriction. -/
theorem apply_levelRestrict (g : G.Point) (ν : Module.Dual ℂ G.LieAlg) (x : G.CotangentFunctions) :
    g (levelRestrict ν x) = cotangentEval g ν x :=
  DFunLike.congr_fun (cotangentFunctions_algHom_ext (F := g.comp (levelRestrict ν))
    (fun f ↦ by simp) fun η ↦ by simp) x

variable {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ G)}
  {ε : G.CotangentFunctions ≃ₐ[ℂ] T.carrier} (hT : T.IsCotangentTrivialization ε)
include hT

/-- The left translations move the points. -/
theorem cotangentEval_act_left (h g : PointGroup G) (ν : Module.Dual ℂ G.LieAlg)
    (x : G.CotangentFunctions) :
    cotangentEval g.ofConv ν (ε.symm ((T.action (.inl ())).act h.ofConv (ε x))) =
      cotangentEval (h⁻¹ * g).ofConv ν x := by
  refine DFunLike.congr_fun (cotangentFunctions_algHom_ext
    (F := (cotangentEval g.ofConv ν).comp (ε.symm.toAlgHom.comp
      (((T.action (.inl ())).act h.ofConv).comp ε.toAlgHom))) (fun f ↦ ?_) fun η ↦ ?_) x
  · change cotangentEval _ _ (ε.symm ((T.action (.inl ())).act _ (ε (baseFunction f)))) = _
    rw [hT.act_left_base, ε.symm_apply_apply, cotangentEval_baseFunction,
      cotangentEval_baseFunction, apply_leftShift_pointInv]
  · change cotangentEval _ _ (ε.symm ((T.action (.inl ())).act _ (ε (fibreFunction η)))) = _
    rw [hT.act_left_fibre, ε.symm_apply_apply, cotangentEval_fibreFunction,
      cotangentEval_fibreFunction]

/-- The Hamiltonian field of an element of the Lie algebra on the functions on the group. -/
theorem cotangentEval_bracket_baseFunction [Algebra.Smooth ℂ G.functions]
    (ν : Module.Dual ℂ G.LieAlg) (x : G.LieAlg) (g : PointGroup G) (φ : G.functions) :
    cotangentEval g.ofConv ν (ε.symm (T.poisson.bracket (ε (fibreFunction x))
      (ε (baseFunction φ)))) = -unitDerivative x fun h : PointGroup G ↦ (g * h).ofConv φ := by
  rw [unitDerivative_eq (f := leftShift g.ofConv φ) (fun h ↦ (apply_leftShift _ _ _).symm),
    ← apply_leftInvariant, hT.bracket_fibre_base, map_neg, ε.symm_apply_apply, map_neg,
    cotangentEval_baseFunction]
  rfl

/-- The Hamiltonian field of an element of the centraliser is the right translation. -/
theorem cotangentEval_bracket_fibreFunction [Algebra.Smooth ℂ G.functions]
    {ν : Module.Dual ℂ G.LieAlg} {x : G.LieAlg} (hx : ∀ y, ν ⁅x, y⁆ = 0) (g : PointGroup G)
    (F : G.CotangentFunctions) :
    cotangentEval g.ofConv ν (ε.symm (T.poisson.bracket (ε (fibreFunction x)) (ε F))) =
      -unitDerivative x fun h : PointGroup G ↦ cotangentEval (g * h).ofConv ν F := by
  rw [unitDerivative_eq (f := leftShift g.ofConv (levelRestrict ν F)) (fun h ↦ by
    rw [apply_leftShift, apply_levelRestrict]), ← apply_leftInvariant]
  have hF : F ∈ Algebra.adjoin ℂ
      (Set.range (baseFunction (G := G)) ∪ Set.range (fibreFunction (G := G))) := by
    rw [adjoin_cotangentFunctions]
    exact Algebra.mem_top
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    obtain ⟨f, rfl⟩ | ⟨η, rfl⟩ := hF
    · rw [hT.bracket_fibre_base, map_neg, ε.symm_apply_apply, map_neg, cotangentEval_baseFunction,
        levelRestrict_baseFunction]
      rfl
    · rw [hT.bracket_fibre, map_neg, ε.symm_apply_apply, map_neg, cotangentEval_fibreFunction, hx,
        levelRestrict_fibreFunction, Derivation.map_algebraMap, map_zero]
  | algebraMap c =>
    rw [AlgEquiv.commutes, AlgHom.commutes, Derivation.map_algebraMap, map_zero, neg_zero,
      Algebra.algebraMap_eq_smul_one, map_smul, (HamiltonianAction.bracket_one _ _).2, smul_zero,
      map_zero, map_zero]
  | add F F' _ _ h h' => simp only [map_add, h, h', neg_add]
  | mul F F' _ _ h h' =>
    rw [map_mul, T.poisson.leibniz, map_add, map_mul, map_mul, map_add, map_mul, map_mul, h, h',
      ε.symm_apply_apply, ε.symm_apply_apply, map_mul, Derivation.leibniz, map_add, smul_eq_mul,
      smul_eq_mul, map_mul, map_mul, apply_levelRestrict, apply_levelRestrict]
    ring

end Cotangent

variable [IsSemisimple ℂ G.LieAlg] [Algebra.Smooth ℂ G.functions] {e h f : G.LieAlg}
  (hehf : IsPrincipalSl2Triple e h f)
  {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ G)}
  {ε : G.CotangentFunctions ≃ₐ[ℂ] T.carrier} (hT : T.IsCotangentTrivialization ε)
include hT

omit [Algebra.Smooth ℂ G.functions] hT in
/-- At a point of `G × S` the equations of the slice count in a bracket with their linear parts and
the values of their coefficients. -/
theorem cotangentEval_bracket_sub_sum {n : ℕ} (u : Fin n → G.LieAlg)
    (c : Fin n → G.CotangentFunctions) (z w : G.CotangentFunctions) (g : G.Point)
    (s : kostantSlice hehf) :
    cotangentEval g s.1 (ε.symm
        (T.poisson.bracket (ε (z - ∑ j, c j * sliceEquation e f (u j))) (ε w))) =
      cotangentEval g s.1 (ε.symm (T.poisson.bracket
        (ε (z - ∑ j, cotangentEval g s.1 (c j) • fibreFunction ⁅f, u j⁆)) (ε w))) := by
  have h0 : ∀ (r : ℂ), T.poisson.bracket (ε (algebraMap ℂ _ r)) (ε w) = 0 := fun r ↦ by
    rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply,
      (HamiltonianAction.bracket_one _ _).1, smul_zero]
  simp only [map_sub, map_sum, LinearMap.sub_apply, LinearMap.sum_apply, map_mul, map_smul,
    LinearMap.smul_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : cotangentEval g s.1 (sliceEquation e f (u j)) = 0 := by
    rw [cotangentEval_sliceEquation, (mem_kostantSlice_iff_forall hehf).1 s.2, sub_self]
  rw [T.poisson.bracket_skew_and_leibniz.2, map_add, map_mul, map_mul, ε.symm_apply_apply,
    ε.symm_apply_apply, map_add, map_mul, map_mul, h1, zero_mul, add_zero, smul_eq_mul,
    sliceEquation, map_sub, map_sub, LinearMap.sub_apply, h0, sub_zero]

/-- Every function on the cotangent bundle becomes tangent to `G × S` by subtracting a combination
of equations of the slice. -/
theorem exists_tangent (z : G.CotangentFunctions) :
    ∃ (n : ℕ) (u : Fin n → G.LieAlg) (c : Fin n → G.CotangentFunctions),
      ∀ x, bundleMap (kostantSlice hehf) x = 0 → bundleMap (kostantSlice hehf) (ε.symm
        (T.poisson.bracket (ε (z - ∑ j, c j * sliceEquation e f (u j))) (ε x))) = 0 := by
  obtain ⟨n, u, hu, hsol⟩ := exists_sliceForm_eq hehf
  obtain ⟨c, hc⟩ := hsol fun i ↦ -bundleMap (kostantSlice hehf) (ε.symm
    (T.poisson.bracket (ε z) (ε (fibreFunction ⁅f, u i⁆))))
  choose c' hc' using fun j ↦ bundleMap_surjective (c j)
  refine ⟨n, u, c', fun x hx ↦ ?_⟩
  let D : G.CotangentFunctions →ₗ[ℂ] bundleFunctions (kostantSlice hehf) :=
    (bundleMap (kostantSlice hehf)).toLinearMap ∘ₗ ε.symm.toLinearMap ∘ₗ
      T.poisson.bracket (ε (z - ∑ j, c' j * sliceEquation e f (u j))) ∘ₗ ε.toLinearMap
  have hmul : ∀ x y, D (x * y) = D x * bundleMap _ y + bundleMap _ x * D y := fun x y ↦ by
    change bundleMap _ (ε.symm (T.poisson.bracket _ (ε (x * y)))) = _
    rw [map_mul, T.poisson.leibniz, map_add, map_mul, map_mul, map_add, map_mul, map_mul,
      ε.symm_apply_apply, ε.symm_apply_apply]
    rfl
  have hone : D 1 = 0 := by simpa using hmul 1 1
  have h1 : ∀ i, D (fibreFunction ⁅f, u i⁆) = 0 := fun i ↦ bundleMap_eq_zero_iff.2 fun g s ↦ by
    change cotangentEval _ _ (ε.symm (T.poisson.bracket _ (ε (fibreFunction _)))) = 0
    have h : ∑ j, cotangentEval g.ofConv s.1 (c' j) * s.1 ⁅⁅f, u j⁆, ⁅f, u i⁆⁆ =
        -cotangentEval g.ofConv s.1
          (ε.symm (T.poisson.bracket (ε z) (ε (fibreFunction ⁅f, u i⁆)))) := by
      refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) (hc i (g, s))
      rw [← hc', bundleMap_apply]
    rw [cotangentEval_bracket_sub_sum hehf]
    simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, hT.bracket_fibre, map_neg, ε.symm_apply_apply,
      cotangentEval_fibreFunction, smul_eq_mul, mul_neg, Finset.sum_neg_distrib, h]
    ring
  have h2 : ∀ v, D (sliceEquation e f v) = 0 := fun v ↦ by
    rw [sliceEquation, map_sub, Algebra.algebraMap_eq_smul_one, map_smul, hone, smul_zero, sub_zero]
    have hv := hu v
    generalize ⁅f, v⁆ = y at hv ⊢
    induction hv using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact h1 i
    | zero => simp [fibreFunction]
    | add y y' _ _ h h' =>
      rw [fibreFunction, map_add, TensorProduct.tmul_add, map_add, h, h', add_zero]
    | smul r y _ h => rw [fibreFunction, map_smul, TensorProduct.tmul_smul, map_smul, h, smul_zero]
  change D x = 0
  rw [← RingHom.mem_ker, ker_bundleMap hehf] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact h2 v
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul d x hx hx' =>
    rw [smul_eq_mul, hmul, hx', mul_zero, add_zero,
      RingHom.mem_ker.1 ((ker_bundleMap hehf).symm ▸ hx : x ∈ RingHom.ker (bundleMap _)), mul_zero]

omit hT

/-- **The bundle over a Kostant slice.**  The functions on `G × S` form the Hamiltonian algebra of
the slice, the Hamiltonian field of an element of the Lie algebra at a point `(g, s)` is the right
translation by its component in the centraliser of `s`, and the bracket of two functions on the
group is given by the inverse of the form `s ⁅·, ·⁆` on the image of `ad f`. -/
theorem exists_bundle : ∃ (Z : HamiltonianAlgebra fun _ : Unit ↦ G)
    (δ : Z.carrier ≃ₐ[ℂ] bundleFunctions (kostantSlice hehf)),
    HamiltonianAlgebra.IsSliceBundle (kostantSlice hehf) Z ∧
    (∀ (h : PointGroup G) F g s,
      (δ ((Z.action ()).act h.ofConv F)).1 (g, s) = (δ F).1 (h⁻¹ * g, s)) ∧
    (∀ ξ (g : PointGroup G) s, (δ ((Z.action ()).comoment ξ)).1 (g, s) =
      s.1 (PointDerivation.adjoint (pointInv g.ofConv) ξ)) ∧
    (∀ ξ x u (s : kostantSlice hehf), ξ = x + ⁅f, u⁆ → (∀ y, s.1 ⁅x, y⁆ = 0) → ∀ F g,
      (δ (Z.poisson.bracket (δ.symm (bundleMap _ (fibreFunction ξ))) F)).1 (g, s) =
        -unitDerivative x fun h ↦ (δ F).1 (g * h, s)) ∧
    ∀ (φ φ' : G.functions) (g : PointGroup G) (s : kostantSlice hehf) u,
      (∀ w, s.1 ⁅⁅f, u⁆, ⁅f, w⁆⁆ = unitDerivative ⁅f, w⁆ fun h ↦ (g * h).ofConv φ) →
        (δ (Z.poisson.bracket (δ.symm (bundleMap _ (baseFunction φ)))
          (δ.symm (bundleMap _ (baseFunction φ'))))).1 (g, s) =
            -unitDerivative ⁅f, u⁆ fun h ↦ (g * h).ofConv φ' := by
  obtain ⟨T, ⟨ε, hT⟩, -⟩ := HamiltonianAlgebra.exists_isCotangent_of_smooth G
  let ρ : T.carrier →ₐ[ℂ] bundleFunctions (kostantSlice hehf) :=
    (bundleMap (kostantSlice hehf)).comp ε.symm.toAlgHom
  have hρ : ∀ x, ρ (ε x) = bundleMap _ x := fun x ↦ by
    change bundleMap _ (ε.symm (ε x)) = _
    rw [ε.symm_apply_apply]
  have hρ' : ∀ x, ρ x = bundleMap _ (ε.symm x) := fun _ ↦ rfl
  have hact : ∀ (h : PointGroup G) x g s, (ρ ((T.action (.inl ())).act h.ofConv x)).1 (g, s) =
      (ρ x).1 (h⁻¹ * g, s) := fun h x g s ↦ by
    obtain ⟨x, rfl⟩ := ε.surjective x
    rw [hρ, hρ']
    exact cotangentEval_act_left hT h g s.1 x
  have hsurj : Function.Surjective ρ := bundleMap_surjective.comp ε.symm.surjective
  have heq : ∀ {n : ℕ} (u : Fin n → G.LieAlg) (c : Fin n → G.CotangentFunctions) z,
      bundleMap (kostantSlice hehf) (z - ∑ j, c j * sliceEquation e f (u j) - z) = 0 :=
    fun u c z ↦ bundleMap_eq_zero_iff.2 fun g s ↦ by
      simp only [sub_sub_cancel_left, map_neg, map_sum, map_mul, cotangentEval_sliceEquation,
        (mem_kostantSlice_iff_forall hehf).1 s.2, sub_self, mul_zero, Finset.sum_const_zero,
        neg_zero]
  obtain ⟨Z, δ, hZ, hZact, hZμ, hZbr⟩ := GarsideBaxter.MooreTachikawa.exists_isSliceBundle hT
    (ρ := ρ) (S := kostantSlice hehf) hsurj
    ⟨inferInstance, e, h, f, hehf, rfl⟩
    (fun x ↦ by
      rw [hρ, bundleMap_eq_zero_iff]
      exact ⟨fun h g ν hν ↦ h (toConv g) ⟨ν, hν⟩, fun h g s ↦ h g.ofConv s.1 s.2⟩)
    (fun g x hx ↦ RingHom.mem_ker.2 (Subtype.ext (funext fun y ↦ (hact (toConv g) x y.1 y.2).trans
      (congrFun (congrArg Subtype.val (RingHom.mem_ker.1 hx)) _))))
    (fun z ↦ by
      obtain ⟨z, rfl⟩ := ε.surjective z
      obtain ⟨n, u, c, h⟩ := exists_tangent hehf hT z
      refine ⟨ε (z - ∑ j, c j * sliceEquation e f (u j)), RingHom.mem_ker.2 ?_, fun i hi ↦ ?_⟩
      · rw [← map_sub, hρ, heq]
      · obtain ⟨i, rfl⟩ := ε.surjective i
        exact h i ((hρ i).symm.trans (RingHom.mem_ker.1 hi)))
  refine ⟨Z, δ, hZ, fun h F g s ↦ ?_, fun ξ g s ↦ ?_, fun ξ x u s hξ hx F g ↦ ?_,
    fun φ φ' g s u hu ↦ ?_⟩
  · obtain ⟨F, rfl⟩ := δ.symm.surjective F
    obtain ⟨F, rfl⟩ := hsurj F
    rw [hZact, δ.apply_symm_apply, δ.apply_symm_apply, hact]
  · rw [hZμ, hρ', bundleMap_apply, cotangentEval, AlgHom.comp_apply, hT.comoment_left,
      SymmetricAlgebra.lift_ι_apply]
  · obtain ⟨F, rfl⟩ := δ.symm.surjective F
    obtain ⟨F, rfl⟩ := hsurj F
    obtain ⟨F, rfl⟩ := ε.surjective F
    obtain ⟨n, v, c, hc⟩ := exists_tangent hehf hT (fibreFunction ξ)
    -- at the point the tangent function counts as an element of the Lie algebra
    let x' := ξ - ∑ j, cotangentEval g.ofConv s.1 (c j) • ⁅f, v j⁆
    have hx' : ∀ w, cotangentEval g.ofConv s.1 (ε.symm (T.poisson.bracket
        (ε (fibreFunction ξ - ∑ j, c j * sliceEquation e f (v j))) (ε w))) =
        cotangentEval g.ofConv s.1 (ε.symm (T.poisson.bracket (ε (fibreFunction x')) (ε w))) :=
      fun w ↦ by
        rw [cotangentEval_bracket_sub_sum hehf]
        simp only [x', fibreFunction, map_sub, map_sum, map_smul, TensorProduct.tmul_sub,
          TensorProduct.tmul_sum, TensorProduct.tmul_smul]
    have hcent : ∀ w, s.1 ⁅x', ⁅f, w⁆⁆ = 0 := fun w ↦ by
      have h0 : bundleMap (kostantSlice hehf) (sliceEquation e f w) = 0 :=
        bundleMap_eq_zero_iff.2 fun g s ↦ by
          rw [cotangentEval_sliceEquation, (mem_kostantSlice_iff_forall hehf).1 s.2, sub_self]
      have h1 := bundleMap_eq_zero_iff.1 (hc _ h0) g s
      rwa [hx', sliceEquation, map_sub, map_sub, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one,
        map_smul, (HamiltonianAction.bracket_one _ _).2, smul_zero, sub_zero, hT.bracket_fibre,
        map_neg, ε.symm_apply_apply, map_neg, cotangentEval_fibreFunction, neg_eq_zero] at h1
    have hxt : x' = x + ⁅f, u - ∑ j, cotangentEval g.ofConv s.1 (c j) • v j⁆ := by
      simp only [x', hξ, lie_sub, lie_sum, lie_smul]
      abel
    obtain rfl : x' = x := by
      rw [hxt, lie_eq_zero_of_mem_kostantSlice hehf s.2 fun w ↦ ?_, add_zero]
      have h1 := hcent w
      rwa [hxt, add_lie, map_add, hx, zero_add] at h1
    have hZ' := hZbr (ε (fibreFunction ξ - ∑ j, c j * sliceEquation e f (v j))) (fun i hi ↦ by
      obtain ⟨i, rfl⟩ := ε.surjective i
      exact hc i ((hρ i).symm.trans (RingHom.mem_ker.1 hi))) (ε F)
    have hξ' : ρ (ε (fibreFunction ξ - ∑ j, c j * sliceEquation e f (v j))) =
        bundleMap (kostantSlice hehf) (fibreFunction ξ) := by
      rw [hρ, ← sub_eq_zero, ← map_sub, heq]
    rw [← hξ', hZ', δ.apply_symm_apply, δ.apply_symm_apply, hρ', bundleMap_apply, hx', hρ]
    exact cotangentEval_bracket_fibreFunction hT hx g F
  · obtain ⟨n, v, c, hc⟩ := exists_tangent hehf hT (baseFunction φ)
    -- at the point the tangent function counts as the sum with an element of the Lie algebra
    let x := ∑ j, cotangentEval g.ofConv s.1 (c j) • ⁅f, v j⁆
    have hx : ∀ w, cotangentEval g.ofConv s.1 (ε.symm (T.poisson.bracket
        (ε (baseFunction φ - ∑ j, c j * sliceEquation e f (v j))) (ε w))) =
        cotangentEval g.ofConv s.1 (ε.symm (T.poisson.bracket
          (ε (baseFunction φ - fibreFunction x)) (ε w))) := fun w ↦ by
      rw [cotangentEval_bracket_sub_sum hehf]
      simp only [x, fibreFunction, map_sub, map_sum, map_smul, TensorProduct.tmul_sum,
        TensorProduct.tmul_smul]
    have hxw : ∀ w, s.1 ⁅x, ⁅f, w⁆⁆ = -unitDerivative ⁅f, w⁆ fun h ↦ (g * h).ofConv φ := fun w ↦ by
      have h0 : bundleMap (kostantSlice hehf) (sliceEquation e f w) = 0 :=
        bundleMap_eq_zero_iff.2 fun g s ↦ by
          rw [cotangentEval_sliceEquation, (mem_kostantSlice_iff_forall hehf).1 s.2, sub_self]
      have hsl : ∀ a, T.poisson.bracket a (ε (sliceEquation e f w)) =
          T.poisson.bracket a (ε (fibreFunction ⁅f, w⁆)) := fun a ↦ by
        rw [sliceEquation, map_sub, map_sub, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one,
          map_smul, (HamiltonianAction.bracket_one _ _).2, smul_zero, sub_zero]
      have h1 := bundleMap_eq_zero_iff.1 (hc _ h0) g s
      rw [hx, hsl, map_sub, map_sub, LinearMap.sub_apply, hT.bracket_fibre, sub_neg_eq_add,
        T.poisson.bracket_skew_and_leibniz.1, map_add, map_neg, map_add, map_neg,
        cotangentEval_bracket_baseFunction hT, neg_neg, ε.symm_apply_apply,
        cotangentEval_fibreFunction] at h1
      exact eq_neg_of_add_eq_zero_right h1
    have hxu : x = -⁅f, u⁆ := by
      have h1 : x + ⁅f, u⁆ = ⁅f, u + ∑ j, cotangentEval g.ofConv s.1 (c j) • v j⁆ := by
        simp only [x, lie_add, lie_sum, lie_smul]
        rw [add_comm]
      refine eq_neg_of_add_eq_zero_left (h1.trans (lie_eq_zero_of_mem_kostantSlice hehf s.2
        fun w ↦ ?_))
      rw [← h1, add_lie, map_add, hxw, hu, neg_add_cancel]
    have hZ' := hZbr (ε (baseFunction φ - ∑ j, c j * sliceEquation e f (v j))) (fun i hi ↦ by
      obtain ⟨i, rfl⟩ := ε.surjective i
      exact hc i ((hρ i).symm.trans (RingHom.mem_ker.1 hi))) (ε (baseFunction φ'))
    have hφ : ρ (ε (baseFunction φ - ∑ j, c j * sliceEquation e f (v j))) =
        bundleMap (kostantSlice hehf) (baseFunction φ) := by
      rw [hρ, ← sub_eq_zero, ← map_sub, heq]
    rw [← hφ, ← hρ (baseFunction φ'), hZ', δ.apply_symm_apply, hρ', bundleMap_apply, hx, hxu,
      map_sub, map_sub, LinearMap.sub_apply, hT.bracket_base, zero_sub,
      show fibreFunction (-⁅f, u⁆) = -fibreFunction ⁅f, u⁆ by
        rw [fibreFunction, map_neg, TensorProduct.tmul_neg], map_neg ε, map_neg T.poisson.bracket,
      LinearMap.neg_apply, neg_neg]
    exact cotangentEval_bracket_baseFunction hT _ _ _ _

end FurtherTheory.GinzburgKazhdan
