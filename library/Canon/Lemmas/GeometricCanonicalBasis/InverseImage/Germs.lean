import Canon.Lemmas.GeometricCanonicalBasis.Comparison.SheafExact
import Canon.Lemmas.GeometricCanonicalBasis.InverseImage.Criterion
import Canon.Lemmas.GeometricCanonicalBasis.ProEtaleCover
import Canon.Lemmas.GeometricCanonicalBasis.PullbackExact
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Henselization

/-!
# Inverse images in the pro-étale topology

Let `f : Y ⟶ X` be a morphism of schemes. We compare the sections over affine schemes `V` and `U`
that are weakly étale over `Y` and over `X`, for a morphism `V ⟶ U` over `f` that looks like the map
to the ring of germs: all étale covers of `U` and `V` split, and the homomorphism `O(U) → O(V)` is
local and surjective on idempotents. Every object over `Y` is covered by members of such pairs.

## Main definitions

* `IsGermHom`: the condition on the homomorphism of rings.
* `IsGermPair`: the condition on the morphism of schemes.

## Main results

* `mem_topology_of_isGermPair`: the covers that such pairs give.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry StatementNotions StatementNotions.EtaleCohomology

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A ring homomorphism that is local and surjective on idempotents, between rings over which all
étale covers split. -/
structure IsGermHom {B C : Type u} [CommRing B] [CommRing C] (φ : B →+* C) : Prop where
  /-- All étale covers of the first ring split. -/
  hasEtaleSections_left : HasEtaleSections B
  /-- All étale covers of the second ring split. -/
  hasEtaleSections_right : HasEtaleSections C
  /-- The homomorphism is local. -/
  isLocalHom : IsLocalHom φ
  /-- Every idempotent comes from an idempotent of the first ring. -/
  exists_map_eq (c : C) : IsIdempotentElem c → ∃ b, IsIdempotentElem b ∧ φ b = c

/-- The condition does not change along isomorphisms. -/
theorem IsGermHom.of_ringEquiv {B C B' C' : Type u} [CommRing B] [CommRing C] [CommRing B']
    [CommRing C'] {φ : B →+* C} (h : IsGermHom φ) {φ' : B' →+* C'} (e : B ≃+* B') (e' : C ≃+* C')
    (w : ∀ b, φ' (e b) = e' (φ b)) : IsGermHom φ' where
  hasEtaleSections_left :=
    have := h.hasEtaleSections_left
    hasEtaleSections_of_ringEquiv e
  hasEtaleSections_right :=
    have := h.hasEtaleSections_right
    hasEtaleSections_of_ringEquiv e'
  isLocalHom := ⟨fun b hb ↦ by
    have := h.isLocalHom
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [w] at hb
    exact (IsLocalHom.map_nonunit b ((MulEquiv.isUnit_map e').1 hb)).map e⟩
  exists_map_eq c hc := by
    obtain ⟨b, hb, h⟩ := h.exists_map_eq (e'.symm c) (hc.map e'.symm)
    exact ⟨e b, hb.map e, by rw [w, h, e'.apply_symm_apply]⟩

/-- The map of global sections that a ring homomorphism gives has the same property. -/
theorem IsGermHom.appTop {B C : Type u} [CommRing B] [CommRing C] {φ : B →+* C} (h : IsGermHom φ) :
    IsGermHom (Spec.map (CommRingCat.ofHom φ)).appTop.hom :=
  h.of_ringEquiv (Scheme.ΓSpecIso (.of B)).symm.commRingCatIsoToRingEquiv
    (Scheme.ΓSpecIso (.of C)).symm.commRingCatIsoToRingEquiv
    fun b ↦ (ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ)) b).symm

/-- Every homomorphism to a ring over which all étale covers split factors over a weakly étale
algebra such that the second factor is local and surjective on idempotents. -/
theorem exists_isGermHom {A C : Type u} [CommRing A] [CommRing C] [HasEtaleSections C]
    (f : A →+* C) : ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (φ : B →+* C),
      Algebra.WeaklyEtale A B ∧ IsGermHom φ ∧ φ.comp (algebraMap A B) = f := by
  let := f.toAlgebra
  let Y := CommAlgCat.of A C
  have : HasEtaleSections Y := ‹_›
  have hB : ObjectProperty.ind.{u} (etaleAlgebras A) (.of A (germs Y)) :=
    ObjectProperty.of_essentiallySmall_index
      ⟨_, _, colimit.isColimit (Neighbourhood.diagram Y)⟩ fun N ↦ N.left.2
  have h (Y : CommAlgCat.{u} A) (b : germs Y) (hb : IsUnit (germs.eval Y b)) : IsUnit b :=
    IsLocalHom.map_nonunit b hb
  exact ⟨germs Y, inferInstance, inferInstance, (germs.eval Y).toRingHom,
    weaklyEtale_of_ind_etaleAlgebras hB,
    ⟨inferInstance, ‹_›, ⟨h Y⟩, fun c hc ↦ exists_isIdempotentElem_germs (A := A) hc⟩,
    (germs.eval Y).comp_algebraMap⟩

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- An affine scheme `V`, weakly étale over `Y`, and an affine scheme `U`, weakly étale over `X`,
with a morphism `V ⟶ U` that looks like the map to the ring of germs. -/
structure IsGermPair {V : Y.ProEt} {U : X.ProEt} (v : V ⟶ (proEtBaseChange f).obj U) : Prop where
  /-- The first scheme is affine. -/
  isAffine_left : IsAffine V.left
  /-- The second scheme is affine. -/
  isAffine_right : IsAffine U.left
  /-- The condition on the homomorphism between the rings of functions. -/
  isGermHom : IsGermHom (v.left ≫ proEtBaseChangeFst f U).appTop.hom

variable {f} in
/-- The morphism of pro-étale schemes that lies over `g` forms such a pair when the map of global
sections of `g` has this property. -/
theorem isGermPair_proEtLift {W : Y.ProEt} {U : X.ProEt} [hW : IsAffine W.left]
    [hU : IsAffine U.left] {g : W.left ⟶ U.left} (hg : g ≫ U.hom = W.hom ≫ f)
    (h : IsGermHom g.appTop.hom) : IsGermPair f (proEtLift f g hg) :=
  ⟨hW, hU, by rwa [proEtLift_fst]⟩

set_option backward.isDefEq.respectTransparency false in
/-- A sieve on an object `V` with a morphism to the base change of `U` is covering if it contains
the morphisms from all `W` that form a pair with an object over `U`. -/
theorem mem_topology_of_isGermPair {V : Y.ProEt} {U : X.ProEt} (h : V ⟶ (proEtBaseChange f).obj U)
    {S : Sieve V} (hS : ∀ ⦃W : Y.ProEt⦄ (g : W ⟶ V) ⦃U' : X.ProEt⦄ (k : U' ⟶ U)
      (v : W ⟶ (proEtBaseChange f).obj U'), IsGermPair f v →
        v ≫ (proEtBaseChange f).map k = g ≫ h → S g) : S ∈ Scheme.ProEt.topology Y V := by
  refine mem_topology_of_forall_exists S fun x ↦ ?_
  obtain ⟨U₀, hU₀, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := (h.left ≫ proEtBaseChangeFst f U) x) trivial
  obtain ⟨O, hO, hx, hle⟩ := exists_isAffineOpen_mem_and_subset
    (U := (h.left ≫ proEtBaseChangeFst f U) ⁻¹ᵁ U₀) (x := x) hx
  obtain ⟨C, _, _, _, _, hC⟩ := exists_hasEtaleSections Γ(V.left, O)
  have := weaklyEtale_of_ind_etaleAlgebras hC
  let φ : Γ(U.left, U₀) →+* Γ(V.left, O) :=
    ((h.left ≫ proEtBaseChangeFst f U).appLE U₀ O hle).hom
  obtain ⟨B, _, _, ψ, _, hψ, e⟩ := exists_isGermHom ((algebraMap Γ(V.left, O) C).comp φ)
  let c : Spec (.of C) ⟶ Spec Γ(V.left, O) := Spec.map (CommRingCat.ofHom (algebraMap _ C))
  let b : Spec (.of B) ⟶ Spec Γ(U.left, U₀) := Spec.map (CommRingCat.ofHom (algebraMap _ B))
  let g : Spec (.of C) ⟶ Spec (.of B) := Spec.map (CommRingCat.ofHom ψ)
  have : WeaklyEtale c := (weaklyEtale_SpecMap_iff _ _).2 inferInstance
  have : WeaklyEtale b := (weaklyEtale_SpecMap_iff _ _).2 inferInstance
  have hc : Function.Surjective c := PrimeSpectrum.comap_surjective_of_faithfullyFlat
  have hg : g ≫ b ≫ hU₀.fromSpec = (c ≫ hO.fromSpec) ≫ h.left ≫ proEtBaseChangeFst f U := by
    have h₁ : g ≫ b = c ≫ Spec.map (CommRingCat.ofHom φ) := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, e]
    rw [← Category.assoc, h₁, Category.assoc, Category.assoc]
    exact congrArg (c ≫ ·) (hU₀.SpecMap_appLE_fromSpec _ hO hle)
  let W : Y.ProEt := .mk ((c ≫ hO.fromSpec) ≫ V.hom)
  let U' : X.ProEt := .mk ((b ≫ hU₀.fromSpec) ≫ U.hom)
  let i : W ⟶ V := proEtOver V (c ≫ hO.fromSpec)
  let k : U' ⟶ U := proEtOver U (b ≫ hU₀.fromSpec)
  have hg' : g ≫ U'.hom = W.hom ≫ f := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ U.hom) hg).trans ?_)
    rw [Category.assoc, comp_proEtBaseChangeFst_hom]
    exact (Category.assoc _ _ _).symm
  have : IsAffine W.left := isAffine_Spec (.of C)
  have : IsAffine U'.left := isAffine_Spec (.of B)
  have hv : IsGermPair f (proEtLift f (W := W) (U := U') g hg') :=
    isGermPair_proEtLift hg' hψ.appTop
  refine ⟨O, 1, fun _ ↦ W, fun _ ↦ i, hx, hO, fun _ ↦ hS i k _ hv
    (comp_eq_proEtLift_comp f i h k g hg' hg).symm,
    fun _ ↦ inferInstanceAs (CompactSpace (Spec (.of C))), (Set.iUnion_const _).trans ?_⟩
  exact (hc.range_comp hO.fromSpec).trans hO.range_fromSpec

end ComparisonTheorems.GeometricCanonicalBasis
