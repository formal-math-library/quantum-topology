import Canon.Lemmas.ClassicalLanglands.BunG.Charts.Bundle
import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.OneFormsFrame

/-!
# Rows of sections over charts under multiplication and inverse image

Over an affine chart the sections of an associated bundle are rows of the torsor algebra.
Multiplication by a function is multiplication of rows by its value in the chart, and inverse
image along a map of torsors is the map of rows of the map of torsor algebras.

## Main definitions

* `LanglandsSpectral.chartFunction`: the values of functions in a chart.
* `LanglandsSpectral.bundleRows`: the rows of a section.

## Main results

* `LanglandsSpectral.bundleRows_smul`
* `LanglandsSpectral.bundleRows_pullSection`, `LanglandsSpectral.bundleRows_map`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits TopologicalSpace Opposite
open AlgebraicGeometry BeilinsonDrinfeldGrassmannian ClassicalLanglands ClassicalLanglands.BunG
  ClassicalLanglands.BunG.Chart
open HopfAlgebra (AffineTorsor)
open AlgebraicGeometry.SchemeTorsor (MapOver pullSection)
open scoped TensorProduct

namespace LanglandsSpectral

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B]
  {Y : Over (Spec (CommRingCat.of k))}

/-- The values of functions in a chart. -/
def chartFunction (j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y) {U : Y.left.Opens}
    (hU : ∀ x, j.left x ∈ U) : overSections Y.hom U →ₐ[k] B :=
  specPullback j.left (Over.w j) fun x _ => hU x

/-- The values in a chart with image `U` are all the elements, each once. -/
theorem bijective_chartFunction {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y}
    {U : Y.left.Opens} (hU : ∀ x, j.left x ∈ U) [IsOpenImmersion j.left]
    (hU' : U ≤ j.left.opensRange) : Function.Bijective (chartFunction j hU) :=
  let g : Spec (.of B) ⟶ Y.left := j.left
  have : IsOpenImmersion g := ‹IsOpenImmersion j.left›
  bijective_specPullback (g := g) hU'

/-- Values of inverse images of functions. -/
theorem chartFunction_appLE {B' : Type u} [CommRing B'] [Algebra k B']
    {Y' : Over (Spec (CommRingCat.of k))} {g : Y' ⟶ Y}
    {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y}
    {j' : (Spec (.of B')).asOver (Spec (.of k)) ⟶ Y'} {φ : B →ₐ[k] B'}
    (w : algHomEquivSpec φ ≫ j = j' ≫ g) {U : Y.left.Opens} {U' : Y'.left.Opens}
    (hU : ∀ x, j.left x ∈ U) (hU' : ∀ x, j'.left x ∈ U') (h : U' ≤ g.left ⁻¹ᵁ U)
    (a : Γ(Y.left, U)) :
    chartFunction j' hU' (g.left.appLE U U' h a) = φ (chartFunction j hU a) := by
  refine (specPullback_overMap (z := Y'.hom) (z' := Y.hom) (hh := Over.w g) (eh := h) a).trans ?_
  exact specPullback_comp (A := B) (B := B') φ (congrArg (fun f => f.left) w) a

/-- Values of constants. -/
theorem chartFunction_globalScalars {R : Type u} [CommRing R] [Algebra k R]
    {s : Y ⟶ (Spec (.of R)).asOver (Spec (.of k))}
    {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y} {φ : R →ₐ[k] B}
    (w : j ≫ s = algHomEquivSpec φ) {U : Y.left.Opens} (hU : ∀ x, j.left x ∈ U) (a : R) :
    chartFunction j hU (Y.left.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
      (Scheme.Modules.globalScalars (R := CommRingCat.of R) s.left a)) = φ a := by
  have h : Y.left.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
      (Scheme.Modules.globalScalars (R := CommRingCat.of R) s.left a) =
      overMap (z := Spec.map (CommRingCat.ofHom (algebraMap k R))) s.left (Over.w s)
        (W := ⊤) le_top (toSpecSections R a) := by
    show (s.left.appTop ≫ Y.left.presheaf.map _).hom ((Scheme.ΓSpecIso (.of R)).inv.hom a) =
      (s.left.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of R)).inv.hom a)
    rfl
  rw [h]
  refine (specPullback_overMap (z := Y.hom) (toSpecSections R a)).trans ?_
  exact specPullback_toSpecSections φ (congrArg (fun f => f.left) w) a

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y} {T : AffineTorsor k H B}
  {j : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y}
  {q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot}
  (hq : IsBaseChange T.torsor P j q) {U : Y.left.Opens} (hU : ∀ x, j.left x ∈ U)
  {V : FDComod.{u, u} k H} {n : ℕ} (b : Module.Basis (Fin n) k V)

/-- A function in the chart of the torsor. -/
theorem funMap_app (a : Γ(Y.left, U)) :
    funMap hq hU ((P.proj.left.app U).hom a) = algebraMap B T (chartFunction j hU a) := by
  have h : (P.proj.left.app U).hom a = overMap (z := Y.hom) P.proj.left rfl
      (W := U) (W' := P.proj.left ⁻¹ᵁ U) le_rfl a :=
    (baseMap_apply Y.hom P.proj.left U a).symm
  rw [h]
  refine (specPullback_overMap (z := P.proj.left ≫ Y.hom) (z' := Y.hom) a).trans ?_
  exact specPullback_comp (A := B) (B := T) (IsScalarTower.toAlgHom k B T)
    (congrArg (fun f => f.left) hq.isPullback.w).symm a

/-- **Multiplication by a function multiplies rows by its value.** -/
theorem sectionRows_smul (a : Γ(Y.left, U)) (s : Γ(P.associatedBundle V, U)) :
    sectionRows hq hU b (a • s : Γ(P.associatedBundle V, U)) =
      chartFunction j hU a • sectionRows hq hU b s := by
  refine Subtype.ext (funext fun i => ?_)
  have hc : ∀ (r : totalSections Y.hom P.proj.left U)
      (z : totalSections Y.hom P.proj.left U ⊗[k] V),
      TensorProduct.equivFinsuppOfBasisRight b (r • z) i =
        r * TensorProduct.equivFinsuppOfBasisRight b z i := fun r z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [smul_add, map_add, Finsupp.add_apply, hx, hy, mul_add]
    | tmul x v =>
      rw [TensorProduct.smul_tmul', TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
        TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, smul_eq_mul, mul_smul_comm]
  show funMap hq hU (TensorProduct.equivFinsuppOfBasisRight b
      ((show totalSections Y.hom P.proj.left U from (P.proj.left.app U).hom a) •
        (show equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj V U from s).1) i) =
    chartFunction j hU a •
      funMap hq hU (TensorProduct.equivFinsuppOfBasisRight b
        (show equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj V U from s).1 i)
  rw [hc, map_mul, Algebra.smul_def]
  exact congrArg (· * _) (funMap_app hq hU a)

variable {B' : Type u} [CommRing B'] [Algebra k B'] {φ : B →ₐ[k] B'}
  {T' : AffineTorsor k H B'} {Y' : Over (Spec (CommRingCat.of k))}
  {Q : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y'}
  {j' : (Spec (.of B')).asOver (Spec (.of k)) ⟶ Y'}
  {q' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ Q.tot}
  (hq' : IsBaseChange T'.torsor Q j' q') {g : Y' ⟶ Y} (m : MapOver g Q P)

/-- **Rows of the inverse image of a section along a map of torsors.** -/
theorem sectionRows_pullSection (f : AffineTorsor.Hom φ T T')
    (hf : f.specMap ≫ q = q' ≫ m.hom) {U' : Y'.left.Opens} (hU' : ∀ x, j'.left x ∈ U')
    (h : U' ≤ g.left ⁻¹ᵁ U) (s : Γ(P.associatedBundle V, U)) :
    (sectionRows hq' hU' b
        ((Q.associatedBundle V).presheaf.map (homOfLE h).op (pullSection m V s)) :
      Fin n → T') = f.toAlgHom ∘ (sectionRows hq hU b s : Fin n → T) := by
  funext i
  show funMap hq' hU' (TensorProduct.equivFinsuppOfBasisRight b
    ((totalRes Y'.hom Q.proj.left h).toLinearMap.rTensor V
      ((totalPullback Y.hom Y'.hom P.proj.left Q.proj.left g.left (Over.w g) m.hom.left
        (congrArg CommaMorphism.left m.isPullback.w) U).toLinearMap.rTensor V
          (show equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj V U from
            s).1)) i) =
    f.toAlgHom (funMap hq hU (TensorProduct.equivFinsuppOfBasisRight b
      (show equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj V U from s).1 i))
  rw [coords_rTensor, coords_rTensor]
  simp only [funMap, totalRes, totalPullback, AlgHom.toLinearMap_apply]
  refine (specPullback_overMap (A := T') (Z := Q.tot.left) (Z' := Q.tot.left)
    (z := Q.proj.left ≫ Y'.hom) (z' := Q.proj.left ≫ Y'.hom) _).trans ?_
  refine (specPullback_overMap (A := T') (Z := Q.tot.left) (Z' := P.tot.left)
    (z := Q.proj.left ≫ Y'.hom) (z' := P.proj.left ≫ Y.hom) _).trans ?_
  have e : Spec.map (CommRingCat.ofHom f.toAlgHom.toRingHom) ≫ q.left =
      (q'.left ≫ 𝟙 Q.tot.left) ≫ m.hom.left :=
    (congrArg (fun f => f.left) hf).trans
      (congrArg (· ≫ m.hom.left) (Category.comp_id q'.left).symm)
  exact specPullback_comp (A := T) (B := T') f.toAlgHom e _

omit [Algebra.FinitePresentation k H] in
/-- A map of rows is entrywise the map of algebras. -/
theorem coe_mapRows (f : AffineTorsor.Hom φ T T') {c : Fin n → Fin n → H} (v : T.rows c) :
    (f.mapRows v : Fin n → T') = f.toAlgHom ∘ (v : Fin n → T) :=
  rfl

/-- The rows over a chart of a section of the associated bundle. -/
def bundleRows : Γ(P.associatedBundle V, U) →+
    T.rows fun i l => HopfAlgebra.antipode k (FDComod.coeff V b l i) :=
  sectionRows hq hU b

/-- Over a chart the sections are all the rows, each once. -/
theorem bijective_bundleRows (hj : IsOpenImmersion j.left) (hU₀ : U ≤ j.left.opensRange) :
    Function.Bijective (bundleRows hq hU b) :=
  bijective_sectionRows hq hU b hj hU₀

/-- Multiplication by a function multiplies rows by its value. -/
theorem bundleRows_smul (a : Γ(Y.left, U)) (s : Γ(P.associatedBundle V, U)) :
    bundleRows hq hU b (a • s) = chartFunction j hU a • bundleRows hq hU b s :=
  sectionRows_smul hq hU b a s

/-- Rows of the inverse image of a section. -/
theorem bundleRows_pullSection (f : AffineTorsor.Hom φ T T')
    (hf : f.specMap ≫ q = q' ≫ m.hom) {U' : Y'.left.Opens} (hU' : ∀ x, j'.left x ∈ U')
    (h : U' ≤ g.left ⁻¹ᵁ U) (s : Γ(P.associatedBundle V, U)) :
    bundleRows hq' hU' b ((Q.associatedBundle V).presheaf.map (homOfLE h).op (pullSection m V s)) =
      f.mapRows (bundleRows hq hU b s) :=
  Subtype.ext (sectionRows_pullSection hq hU b hq' m f hf hU' h s)

/-- Rows of the inverse image over the preimage of the open. -/
theorem bundleRows_pullSection_preimage (f : AffineTorsor.Hom φ T T')
    (hf : f.specMap ≫ q = q' ≫ m.hom) (hU' : ∀ x, j'.left x ∈ g.left ⁻¹ᵁ U)
    (s : Γ(P.associatedBundle V, U)) :
    bundleRows hq' hU' b (pullSection m V s) = f.mapRows (bundleRows hq hU b s) := by
  refine Eq.trans ?_ (bundleRows_pullSection hq hU b hq' m f hf hU' le_rfl s)
  refine congrArg (bundleRows hq' hU' b) ?_
  exact (ConcreteCategory.congr_hom ((Q.associatedBundle V).presheaf.map_id _)
    (pullSection m V s)).symm

/-- Rows of a restriction. -/
theorem bundleRows_map {j'' : (Spec (.of B')).asOver (Spec (.of k)) ⟶ Y}
    {q'' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ P.tot}
    (hq'' : IsBaseChange T'.torsor P j'' q'') {U' : Y.left.Opens} (hU' : ∀ x, j''.left x ∈ U')
    (f : AffineTorsor.Hom φ T T') (hf : f.specMap ≫ q = q'') (h : U' ≤ U)
    (s : Γ(P.associatedBundle V, U)) :
    bundleRows hq'' hU' b ((P.associatedBundle V).presheaf.map (homOfLE h).op s) =
      f.mapRows (bundleRows hq hU b s) :=
  Subtype.ext (sectionRows_res hq hU b hq'' hU' f hf h s)

end LanglandsSpectral
