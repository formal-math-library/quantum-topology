import Canon.Lemmas.LanglandsSpectral.LS.PointPaths

/-!
# Relations between classes of degree two at a point

A relation between classes of degree two with coefficients in `H₀` makes the combination of
their values at a point null, so the maps to `K ⊕ V[1]` that differ by it are the ends of a path.

## Main results

* `LanglandsSpectral.exists_null_of_sum_eq_zero`;
* `LanglandsSpectral.exists_pathHom_shiftMap`, `LanglandsSpectral.exists_null_of_pathHom_shiftMap`.
-/

universe u

open CategoryTheory TrivSqZeroExt CommDGAlgCat DerivedGeometry DerivedGeometry.DG
  DerivedGeometry.DGModule DerivedGeometry.FreeGenerators

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k} (G : FreeGenerators R)
  {K : Type u} [CommRing K] [Algebra k K] (ev : R.zeroHomology →ₐ[k] K)
  {ι : Type*} [Fintype ι] (f : ι → homCycles (differentials R) (DGModule.self R.obj) (-1))

omit [Algebra ℚ k] in
/-- The extension of values that come from `H₀` is evaluation of their combination. -/
theorem pointCombination_comp (χ : G.Index → R.zeroHomology) (z : G.LinearModule) :
    pointCombination G ev (fun i => ev (χ i)) z =
      ev (Finsupp.linearCombination R.zeroHomology χ z) := by
  induction z using Finsupp.induction_linear with
  | zero => rw [LinearMap.map_zero, LinearMap.map_zero, map_zero]
  | add p q hp hq => rw [LinearMap.map_add, LinearMap.map_add, map_add, hp, hq]
  | single i c =>
    rw [pointCombination_single, Finsupp.linearCombination_single, smul_eq_mul, smul_eq_mul,
      map_mul]

/-- **Relations between classes give null combinations.** -/
theorem exists_null_of_sum_eq_zero [Fact (IsSemifree R)] (b : ι → R.zeroHomology)
    (h : ∑ r, b r • homClass (f r) = 0) :
    ∃ h : R.obj.carrier →ₗ[k] K, IsDerivationInto (fromGround R) (G.pointEval ev) h 0 ∧
      ∀ a, G.combinedValue ev f (fun r => ev (b r)) a = h (R.obj.d a) := by
  classical
  have h' := congrArg (degreeTwoClassHom G) h
  rw [map_sum, map_zero] at h'
  simp only [map_smul, degreeTwoClassHom_homClass] at h'
  have h'' : Submodule.Quotient.mk (p := (degreeOneCoboundaries G).submoduleOf
      (degreeOneCocycles G)) (∑ r, b r • classFunctional G (f r)) = 0 := by
    rw [← h', ← Submodule.mkQ_apply, map_sum]
    simp only [map_smul, Submodule.mkQ_apply]
  obtain ⟨θ, hθ⟩ := (Submodule.Quotient.mk_eq_zero _).1 h''
  let u : G.Index → K := fun i => ev (generatorValues G θ i)
  have hu : ∀ i, (G.degree i : ℤ) ≠ 0 → u i = 0 := fun i hi => by
    show ev (generatorValues G θ i) = 0
    rw [generatorValues, dif_neg (by omega), map_zero]
  refine ⟨pointDerivation G ev u, isDerivationInto_pointDerivation G ev hu,
    eq_pointDerivation_d G ev (G.isDerivationInto_combinedValue ev f _) hu fun i hi => ?_⟩
  have hz : G.linearPart (R.obj.d (G.gen i)) =
      (G.linearDiff 0 ⟨_, single_mem_linearPiece G hi⟩).1 := by
    rw [coe_linearDiff, G.linearD_single, one_smul]
  rw [combinedValue_apply, pointCombination_comp, hz,
    linearCombination_generatorValues G θ (Subtype.prop _)]
  refine Eq.trans ?_ (congrArg ev
    (LinearMap.congr_fun hθ ⟨Finsupp.single i 1, single_mem_linearPiece G hi⟩).symm)
  simp only [Submodule.coe_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, classFunctional_apply, Submodule.coe_subtype,
    Finsupp.linearCombination_single, map_sum, map_mul, one_mul, pointValue_gen]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

variable {V : Type u} [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V]
  [IsCentralScalar K V] [IsScalarTower k K V] (v : ι → V)

omit [Algebra ℚ k] in
/-- The part in `K` of the map of a combination. -/
theorem fst_shiftMap (a : R.obj.carrier) :
    TrivSqZeroExt.fst (R := K) (M := V) ((G.shiftMap ev f v).hom.toAlgHom a) =
      G.pointEval ev a := by
  rw [shiftMap_apply]
  simp

omit [Algebra ℚ k] in
/-- The part in `V` of the map of a combination. -/
theorem sndPart_shiftMap (a : R.obj.carrier) :
    sndPart (G.shiftMap ev f v) a = G.combinedValue ev f v a := by
  show TrivSqZeroExt.snd (R := K) (M := V) ((G.shiftMap ev f v).hom.toAlgHom a) = _
  rw [shiftMap_apply, combinedValue_apply]
  simp

omit [Algebra ℚ k] in
/-- **Combinations with a null difference give the ends of a path.** -/
theorem exists_pathHom_shiftMap {ι' : Type*} [Fintype ι']
    (f' : ι' → homCycles (differentials R) (DGModule.self R.obj) (-1)) (v' : ι' → V)
    {h : R.obj.carrier →ₗ[k] V} (hh : IsDerivationInto (fromGround R) (G.pointEval ev) h 0)
    (he : ∀ a, G.combinedValue ev f' v' a = G.combinedValue ev f v a + h (R.obj.d a)) :
    ∃ H : R ⟶ PathForms.obj (squareZeroShift k K V 1),
      H ≫ PathForms.eval _ 0 = G.shiftMap ev f v ∧
        H ≫ PathForms.eval _ 1 = G.shiftMap ev f' v' :=
  exists_pathHom_of_null G ev (fst_shiftMap G ev f v) (fst_shiftMap G ev f' v') hh fun a => by
    rw [sndPart_shiftMap, sndPart_shiftMap, he]

/-- **Paths give null differences.** -/
theorem exists_null_of_pathHom_shiftMap {ι' : Type*} [Fintype ι']
    (f' : ι' → homCycles (differentials R) (DGModule.self R.obj) (-1)) (v' : ι' → V)
    (H : R ⟶ PathForms.obj (squareZeroShift k K V 1))
    (h₀ : H ≫ PathForms.eval _ 0 = G.shiftMap ev f v)
    (h₁ : H ≫ PathForms.eval _ 1 = G.shiftMap ev f' v') :
    ∃ h : R.obj.carrier →ₗ[k] V, IsDerivationInto (fromGround R) (G.pointEval ev) h 0 ∧
      ∀ a, G.combinedValue ev f' v' a = G.combinedValue ev f v a + h (R.obj.d a) := by
  obtain ⟨h, hh, he⟩ := exists_of_homotopy_between
    (fun n hn x hx => G.eq_zero_of_neg hn hx)
    (fun _ hn _ hx => (congrArg ev (G.classZero_of_ne hn hx)).trans (map_zero ev))
    (fun x => (congrArg ev (G.classZero_d x)).trans (map_zero ev))
    (G.isDerivationInto_combinedValue ev f' v') (G.combinedValue_d ev f' v') H
    (groundAlgebra_hom_ext _ _) (G.combinedValue ev f v)
    (fun x => (congrArg (fun F : R ⟶ _ => F.hom.toAlgHom x) h₀).trans
      ((G.shiftMap_apply ev f v x).trans (congrArg (fun y => inl _ + inr y)
        (G.combinedValue_apply ev f v x).symm))) h₁
  exact ⟨h, by simpa using hh, fun a => eq_add_of_sub_eq' (he a)⟩

end LanglandsSpectral

end
