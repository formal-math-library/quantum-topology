import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Perfect
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.LanglandsTheory.DetRatio.ClassLocal
import Canon.Lemmas.LanglandsTheory.DetRatio.RatioBaseChange
import Canon.Lemmas.LanglandsTheory.DetRatio.SquareId
import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.TopPower

/-!
# Opens on which classes are free and bundles have resolutions

Near every point of the base the classes of a module of constant rank read in them have bases on
every smaller affine open, and near every point the two-chart complexes of the bundles of sides
have resolutions on every smaller affine open.

## Main results

* `LanglandsTheory.exists_basis_of_isBaseChangeMap`
* `LanglandsTheory.exists_open_classBasis`, `LanglandsTheory.exists_open_pairRes`
* `LanglandsTheory.exists_affine_le`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral
open Module DetCohomology.Inclusion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

section Algebra

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
  [Module.Projective R M] {n : ℕ}

/-- Near every prime a finite projective module becomes free after any change of base inverting
one scalar. -/
theorem exists_basis_of_isBaseChangeMap (p : PrimeSpectrum R)
    (hM : rankAtStalk (R := R) M p = n) : ∃ g ∉ p.asIdeal, ∀ {S : Type u} [CommRing S] (σ : R →+* S)
      {N : Type u} [AddCommGroup N] [Module S N] (u : M →+ N),
      IsUnit (σ g) → σ.IsBaseChangeMap u → Nonempty (Basis (Fin n) S N) := by
  obtain ⟨v, φ, hdet, hφ⟩ := exists_local_frame p hM
  obtain ⟨l, e, he⟩ := Module.Finite.exists_fin' R M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property e LinearMap.id he
  choose t ht c hc using fun j : Fin l => hφ (LinearMap.proj j ∘ₗ s)
  refine ⟨(Matrix.of fun i j => φ j (v i)).det * ∏ j, t j,
    fun h => (p.isPrime.mem_or_mem h).elim hdet fun h =>
      (p.isPrime.prod_mem_iff.1 h).elim fun j hj => ht j hj.2, ?_⟩
  intro S _ σ N _ _ u hg hu
  rw [map_mul, map_prod, IsUnit.mul_iff, IsUnit.prod_iff] at hg
  have hext : ∀ f : Module.Dual R M, ∃ f' : N →ₗ[S] S, ∀ x, f' (u x) = σ (f x) := fun f =>
    (hu.existsUnique S (σ.toAddMonoidHom.comp f.toAddMonoidHom) fun r x => by
      show σ (f (r • x)) = σ r * σ (f x)
      rw [map_smul, smul_eq_mul, map_mul]).exists
  choose φ' hφ' using fun i => hext (φ i)
  choose ψ' hψ' using fun j => hext (LinearMap.proj j ∘ₗ s)
  let Φ : N →ₗ[S] Fin n → S := LinearMap.pi φ'
  have hM' : ∀ x, x = ∑ j, s x j • e (Pi.single j 1) := fun x => by
    conv_lhs => rw [← LinearMap.id_apply (R := R) x, ← hs, LinearMap.comp_apply,
      pi_eq_sum_univ' (s x), map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul]
  have hN : ∀ y, y = ∑ j, ψ' j y • u (e (Pi.single j 1)) := by
    refine fun y => LinearMap.congr_fun (hu.hom_ext (w₁ := (LinearMap.id : N →ₗ[S] N))
      (w₂ := ∑ j, (ψ' j).smulRight (u (e (Pi.single j 1)))) fun x => ?_) y |>.trans (by simp)
    simp only [LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smulRight_apply, hψ']
    conv_lhs => rw [hM' x, map_sum]
    exact Finset.sum_congr rfl fun j _ => hu.map_smul _ _
  have hinj : Function.Injective Φ := (injective_iff_map_eq_zero _).2 fun y hy => by
    rw [hN y]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h : σ (t j) • ψ' j = ∑ i, σ (c j i) • φ' i := hu.hom_ext fun x => by
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, hψ', hφ', smul_eq_mul]
      rw [← map_mul, hc, map_sum]
      exact Finset.sum_congr rfl fun i _ => map_mul σ _ _
    have h' := LinearMap.congr_fun h y
    rw [LinearMap.smul_apply, LinearMap.sum_apply] at h'
    rw [(hg.2 j (Finset.mem_univ _)).smul_eq_zero.1 (h'.trans (Finset.sum_eq_zero fun i _ => by
      rw [LinearMap.smul_apply, show φ' i y = 0 from congrFun hy i, smul_zero])), zero_smul]
  have hsurj : Function.Surjective Φ := fun z => by
    let A := (Matrix.of fun i j => σ (φ j (v i)))
    have hA : IsUnit A.det := by
      have e : A = σ.mapMatrix (Matrix.of fun i j => φ j (v i)) := rfl
      rw [e, ← RingHom.map_det]
      exact hg.1
    refine ⟨∑ i, (Matrix.vecMul z A⁻¹) i • u (v i), funext fun j => ?_⟩
    have h : Matrix.vecMul (Matrix.vecMul z A⁻¹) A = z := by
      rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hA, Matrix.vecMul_one]
    conv_rhs => rw [← h]
    simp only [Φ, LinearMap.pi_apply, map_sum, map_smul, hφ', smul_eq_mul]
    rfl
  exact ⟨.ofEquivFun (LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩)⟩

end Algebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  {R : CommAlgCat.{u} k}

omit [Field k] in
/-- On an open inside a basic open of a spectrum its function is a unit. -/
theorem isUnit_res_spec {A : CommRingCat.{u}} (g : A) {W : (Spec A).Opens}
    (hW : W ≤ PrimeSpectrum.basicOpen g) :
    IsUnit ((Spec A).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op ((Scheme.ΓSpecIso A).inv g)) := by
  have e : PrimeSpectrum.basicOpen g = (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv g) :=
    (basicOpen_eq_of_affine g).symm
  have h : W ≤ (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv g) := hW.trans e.le
  have hu := (RingedSpace.isUnit_res_basicOpen _ ((Scheme.ΓSpecIso A).inv g)).map
    ((Spec A).presheaf.map (homOfLE h).op).hom
  have e₂ : (Spec A).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op =
      (Spec A).presheaf.map (homOfLE le_top).op ≫ (Spec A).presheaf.map (homOfLE h).op := by
    rw [← Functor.map_comp]
    rfl
  rw [e₂]
  exact hu

omit [Algebra.FiniteType k H] in
/-- An affine open inside a neighbourhood of a point. -/
theorem exists_affine_le {W : (testScheme R).left.Opens} {x : (testScheme R).left} (hx : x ∈ W) :
    ∃ V : (testScheme R).left.affineOpens, x ∈ V.1 ∧ V.1 ≤ W := by
  obtain ⟨V, hV, hxV, hVW⟩ :=
    (Opens.isBasis_iff_nbhd.1 (testScheme R).left.isBasis_affineOpens) hx
  exact ⟨⟨V, hV⟩, hxV, hVW⟩

/-- The functions on an open inside the basic open of a scalar invert it. -/
theorem isUnit_openParam (g : R) {W : (testScheme R).left.affineOpens}
    (hW : W.1 ≤ PrimeSpectrum.basicOpen g) : IsUnit (openParam R W g) :=
  isUnit_res_spec (A := CommRingCat.of R) g hW

variable {c : DiscSquare H (X ⊗ testScheme R)} {E F : c.Side} {M M' : ℕ}
  {T : Type u} [AddCommGroup T] [Module R T] [Module.Finite R T] [Module.Projective R T]
  {q : ∀ W : (testScheme R).left.affineOpens,
    T →ₛₗ[openParam R W] ClassModule c E F (adjointComodule k H) M W} {n : ℕ}

/-- **Classes are free near every point.** -/
theorem exists_open_classBasis [IsSeparated X.hom] (hL : E.IsLattice F (adjointComodule k H) M M')
    (hq : IsClassReading q) (hT : ∀ p, rankAtStalk (R := R) T p = n) (x : (testScheme R).left) :
    ∃ V : (testScheme R).left.Opens, x ∈ V ∧ ∀ W : (testScheme R).left.affineOpens, W.1 ≤ V →
      Nonempty (Basis (Fin n) Γ((testScheme R).left, W.1)
        (ClassModule c E F (adjointComodule k H) M W)) := by
  let p : PrimeSpectrum R := x
  obtain ⟨g, hg, h⟩ := exists_basis_of_isBaseChangeMap (n := n) p (hT p)
  exact ⟨PrimeSpectrum.basicOpen g, hg, fun W hW =>
    h _ _ (isUnit_openParam g hW) (hq.isBaseChangeMap hL W)⟩

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {U₀ U₁ : X.left.affineOpens}

/-- **Bundles have resolutions near every point.** -/
theorem exists_open_pairRes (hcov : U₀.1 ⊔ U₁.1 = ⊤) (F : c.Side) (x : (testScheme R).left) :
    ∃ V : (testScheme R).left.Opens, x ∈ V ∧ ∀ W : (testScheme R).left.affineOpens, W.1 ≤ V →
      Nonempty (_root_.DetCohomology.Res
        (pairDiff (bundle F (adjointComodule k H)) W.1 U₀.1 U₁.1)) := by
  have hE : (bundle F (adjointComodule k H)).IsVectorBundle :=
    Bun.isVectorBundle_associatedBundle (bunFamily (sidePoint F)) (adjointComodule k H)
  have := hE.isQuasicoherent
  obtain ⟨V, hxV, ⟨a⟩⟩ := exists_resolution_curve (f := X.hom) hE x
  refine ⟨V.1, hxV, fun W hW => ?_⟩
  have hW' : W.1 ≤ (testHom (𝟙 R)).left ⁻¹ᵁ V.1 := by
    rw [PuncturedDiscData.testHom_id]
    exact hW
  have : Module.Projective Γ((testScheme R).left, V.1)
      Γ(bundle F (adjointComodule k H), box X.hom (testScheme R) (U₀.1 ⊓ U₁.1) V.1) :=
    projective_pointBundle_box (sidePoint F) (infOpen U₀ U₁) V
  let r := a.res.push (isQuis_toPair V.2 U₀ U₁ hcov)
  exact ⟨⟨_, _root_.DetCohomology.Approx.isQuis_mapAlong
    ((isBaseChangeMap_boxHom (sideId F) (adjointComodule k H) hW' U₀).prodMap
      (isBaseChangeMap_boxHom (sideId F) (adjointComodule k H) hW' U₁))
    (isBaseChangeMap_boxHom (sideId F) (adjointComodule k H) hW' (infOpen U₀ U₁))
    (pairDiff_boxHom (sideId F) (adjointComodule k H) hW' U₀ U₁) r.2⟩⟩

end LanglandsTheory

end
