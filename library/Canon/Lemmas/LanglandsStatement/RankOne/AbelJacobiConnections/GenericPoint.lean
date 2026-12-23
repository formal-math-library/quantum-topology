import Canon.Lemmas.ClassicalLanglands.VectorField.Frame
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.CotangentPullback
import Mathlib.RingTheory.OrzechProperty
import Mathlib.RingTheory.Smooth.Field

/-!
# Invariant forms do not vanish at the generic point

Let `G` be an integral group scheme over a field of characteristic zero. On an affine chart the
pullbacks of a basis of the cotangent space at the identity are a basis of the differentials, so
their images in the differentials of any field whose point hits the generic point are independent,
extensions of fields of characteristic zero being formally smooth.

## Main results

* `AlgebraicGeometry.cotangentPullback_basis_linearIndependent`: on a chart the pullbacks of a
  basis are independent.
* `AlgebraicGeometry.injective_cotangentPullback`: the cotangent space injects at points over the
  generic point.
-/

noncomputable section

open CategoryTheory Opposite CartesianMonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry

/-- Extensions of fields of characteristic zero are formally smooth. -/
theorem formallySmooth_of_charZero (K L : Type u) [Field K] [CharZero K] [Field L] [Algebra K L] :
    Algebra.FormallySmooth K L := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K L
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range ((↑) : s → L))) L := by
    convert! hs.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable hs.1

/-- For a domain in characteristic zero inside a field the differentials inject after base
change. -/
theorem injective_mapBaseChange_of_charZero (k B L : Type u) [Field k] [CharZero k] [CommRing B]
    [IsDomain B] [Field L] [Algebra k B] [Algebra k L] [Algebra B L] [IsScalarTower k B L]
    (hB : Function.Injective (algebraMap B L)) :
    Function.Injective (KaehlerDifferential.mapBaseChange k B L) := by
  have : FaithfulSMul B L := (faithfulSMul_iff_algebraMap_injective B L).2 hB
  let K := FractionRing B
  let : Algebra K L := FractionRing.liftAlgebra B L
  have : IsScalarTower B K L := FractionRing.isScalarTower_liftAlgebra B L
  have : Algebra.FormallySmooth B K := .of_isLocalization (nonZeroDivisors B)
  have : CharZero K := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective k K)
  have : Algebra.FormallySmooth K L := formallySmooth_of_charZero K L
  have : Algebra.FormallySmooth B L := .comp B K L
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k B L x).1 hx
  rw [Subsingleton.elim y 0, map_zero]

/-- A differential of such a domain with free differentials that vanishes in the field is zero. -/
theorem eq_zero_of_map_eq_zero (k B L : Type u) [Field k] [CharZero k] [CommRing B]
    [IsDomain B] [Field L] [Algebra k B] [Algebra k L] [Algebra B L] [IsScalarTower k B L]
    [Module.Free B Ω[B⁄k]] (hB : Function.Injective (algebraMap B L)) {w : Ω[B⁄k]}
    (hw : KaehlerDifferential.map k k B L w = 0) : w = 0 := by
  have h : (1 : L) ⊗ₜ[B] w = 0 := injective_mapBaseChange_of_charZero k B L hB (by
    rw [map_zero, KaehlerDifferential.mapBaseChange_tmul, one_smul, hw])
  let c := Module.Free.chooseBasis B Ω[B⁄k]
  refine c.repr.map_eq_zero_iff.1 (Finsupp.ext fun i => hB ?_)
  have := congrArg (fun z => (c.baseChange L).repr z i) h
  simpa [Module.Basis.baseChange_repr_tmul, Algebra.smul_def] using this

variable {k : Type u} [Field k] {B₀ : Type u} [CommRing B₀] [Algebra k B₀] [Algebra B₀ k]
  [IsScalarTower k B₀ k] {n : ℕ} (b : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k]))
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G) [IsOpenImmersion j₀.left]
  (h₀ : chartPoint k B₀ j₀ = 1)

/-- On a chart the pullbacks of a basis of the cotangent space are independent. -/
theorem cotangentPullback_basis_linearIndependent {B : Type u} [CommRing B] [Algebra k B]
    (j : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)) ⟶ G) [IsOpenImmersion j.left] :
    LinearIndependent B fun i => cotangentPullback j₀ h₀ j (b i) := by
  let φ : B₀ →ₐ[k] B := (Algebra.ofId k B).comp (IsScalarTower.toAlgHom k B₀ k)
  let : Algebra B₀ B := φ.toRingHom.toAlgebra
  have : IsScalarTower k B₀ B := IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  have : IsScalarTower B₀ k B := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨w, -⟩ := exists_invariant_basis b j j₀ h₀
  let v := fun i => cotangentPullback j₀ h₀ j (b i)
  let T : (Fin n → B) →ₗ[B] Ω[B⁄k] := Fintype.linearCombination B v
  have hspan : Submodule.span B (Set.range v) = ⊤ := by
    refine top_le_iff.1 ((span_range_cotangentPullback j₀ h₀ j).ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨x, rfl⟩
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, ← algebraMap_smul B]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hsurj : Function.Surjective T := LinearMap.range_eq_top.1
    ((Fintype.range_linearCombination B v).trans hspan)
  have hinj := OrzechProperty.injective_of_surjective_endomorphism (w.equivFun.toLinearMap ∘ₗ T)
    (w.equivFun.surjective.comp hsurj)
  rw [Fintype.linearIndependent_iffₛ]
  intro a a' h
  refine congrFun (hinj (congrArg w.equivFun ?_))
  simpa [T, Fintype.linearCombination_apply] using h

omit [GrpObj G] in
/-- A point of an affine chart over the generic point is given by an injective map of rings. -/
theorem injective_of_affineChart [IsIntegral G.left] {L : Type u} [Field L] [Algebra k L]
    {W : G.left.Opens} (hW : IsAffineOpen W) (φ : chartRing G W ⟶ CommAlgCat.of k L)
    (hφ : ∀ x, ((algSpec (CommRingCat.of k)).map φ.op ≫ affineChart hW).left x =
      genericPoint G.left) :
    Function.Injective φ.hom := by
  let := chartAlgebra G W
  let x₀ : PrimeSpectrum L := IsLocalRing.closedPoint L
  have hx : hW.fromSpec (Spec.map (CommRingCat.ofHom φ.hom.toRingHom) x₀) =
      genericPoint G.left := hφ x₀
  have hxW : genericPoint G.left ∈ W := hW.range_fromSpec.le ⟨_, hx⟩
  have : Nonempty W := ⟨⟨_, hxW⟩⟩
  have hp : Spec.map (CommRingCat.ofHom φ.hom.toRingHom) x₀ = hW.primeIdealOf ⟨_, hxW⟩ :=
    hW.fromSpec.isOpenEmbedding.injective (hx.trans (hW.fromSpec_primeIdealOf ⟨_, hxW⟩).symm)
  rw [IsAffineOpen.primeIdealOf_genericPoint] at hp
  have h := congrArg PrimeSpectrum.asIdeal hp
  rw [genericPoint_eq_bot_of_affine] at h
  refine (RingHom.injective_iff_ker_eq_bot φ.hom.toRingHom).2 (Eq.trans ?_ h)
  change Ideal.comap φ.hom.toRingHom ⊥ =
    Ideal.comap φ.hom.toRingHom (IsLocalRing.maximalIdeal L)
  rw [IsLocalRing.maximalIdeal_eq_bot]

include b in
/-- A point over the generic point pulls the cotangent space back injectively. -/
theorem injective_cotangentPullback [CharZero k] [IsIntegral G.left]
    {L : Type u} [Field L] [Algebra k L]
    (g : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k L)) ⟶ G)
    (hg : ∀ x, g.left x = genericPoint G.left) :
    Function.Injective (cotangentPullback j₀ h₀ g) := by
  obtain ⟨_, ⟨W, (hW : IsAffineOpen W), rfl⟩, hxW, -⟩ :=
    G.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (genericPoint G.left))
      isOpen_univ
  obtain ⟨φ, hφ⟩ := exists_affineChart_factor hW g fun x => (hg x).symm ▸ hxW
  have hinj := injective_of_affineChart hW φ fun x => by rw [hφ]; exact hg x
  have : Nonempty W := ⟨⟨_, hxW⟩⟩
  let := chartAlgebra G W
  let B := Γ(G.left, W)
  let : Algebra B L := φ.hom.toRingHom.toAlgebra
  have : IsScalarTower k B L := IsScalarTower.of_algebraMap_eq' φ.hom.comp_algebraMap.symm
  let j : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)) ⟶ G := affineChart hW
  have : IsOpenImmersion j.left := isOpenImmersion_affineChart hW
  let φ₀ : B₀ →ₐ[k] B := (Algebra.ofId k B).comp (IsScalarTower.toAlgHom k B₀ k)
  let : Algebra B₀ B := φ₀.toRingHom.toAlgebra
  have : IsScalarTower k B₀ B := IsScalarTower.of_algebraMap_eq' φ₀.comp_algebraMap.symm
  have : IsScalarTower B₀ k B := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨w, -⟩ := exists_invariant_basis b j j₀ h₀
  have : Module.Free B Ω[B⁄k] := .of_basis w
  rw [show g = specMap (IsScalarTower.toAlgHom k B L) ≫ j from hφ.symm,
    cotangentPullback_comp]
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have h2 := eq_zero_of_map_eq_zero k B L hinj hx
  rw [← b.sum_repr x, map_sum] at h2
  have h3 := Fintype.linearIndependent_iff.1 (cotangentPullback_basis_linearIndependent b j₀ h₀ j)
    (fun i => algebraMap k B (b.repr x i)) (by simpa [algebraMap_smul] using h2)
  exact b.repr.map_eq_zero_iff.1 (Finsupp.ext fun i =>
    (FaithfulSMul.algebraMap_injective k B) ((h3 i).trans (map_zero _).symm))

end AlgebraicGeometry

end
