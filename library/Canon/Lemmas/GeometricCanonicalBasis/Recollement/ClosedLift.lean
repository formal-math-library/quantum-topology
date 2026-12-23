import Canon.Lemmas.GeometricCanonicalBasis.ProEtaleCover
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Henselization
import Canon.FurtherNotions.GeometricCanonicalBasis.AdicSheaf
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Weakly étale schemes over a closed subscheme

Let `V` be weakly étale over a scheme `X` and let `Z` be a closed subscheme of `X`. Every weakly
étale scheme over the restriction of `V` to `Z` has a covering by restrictions of weakly étale
schemes over `V`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

set_option backward.isDefEq.respectTransparency.types false in
/-- Over a closed subscheme `Q` of an affine scheme, an affine weakly étale scheme is covered by the
restriction of a weakly étale scheme over the whole affine scheme. -/
theorem exists_lift_of_affine {A T : CommRingCat.{u}} {Q : Scheme.{u}} (q : Q ⟶ Spec A)
    [IsClosedImmersion q] (h : Spec T ⟶ Q) [WeaklyEtale h] :
    ∃ (C : CommRingCat.{u}) (f : Spec C ⟶ Spec A) (b : pullback q f ⟶ Spec T),
      WeaklyEtale f ∧ Surjective b ∧ b ≫ h = pullback.fst q f := by
  obtain ⟨I, e, rfl⟩ := IsClosedImmersion.Spec_iff.1 ‹IsClosedImmersion q›
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective (h ≫ e.hom)
  let : Algebra (A ⧸ I) T := ψ.hom.toAlgebra
  have : WeaklyEtale (Spec.map ψ) := hψ ▸ inferInstance
  have : Algebra.WeaklyEtale (A ⧸ I) T := (weaklyEtale_SpecMap_iff _ _).1 this
  obtain ⟨C, _, _, φ, _, hφ⟩ := exists_weaklyEtale_lift (A := A) (R := A ⧸ I) T
    Ideal.Quotient.mk_surjective
  let c : Spec (.of (A ⧸ I)) ⟶ Spec A := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let f : Spec (.of C) ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A C))
  let m : pullback (e.hom ≫ c) f ⟶ pullback c f :=
    pullback.map _ _ _ _ e.hom (𝟙 _) (𝟙 _) (by simp) (by simp)
  let p : pullback c f ≅ Spec (.of ((A ⧸ I) ⊗[A] C)) := pullbackSpecIso A (A ⧸ I) C
  let φ' : Spec (.of ((A ⧸ I) ⊗[A] C)) ⟶ Spec T := Spec.map (CommRingCat.ofHom φ.toRingHom)
  have : Surjective φ' := ⟨hφ⟩
  refine ⟨.of C, f, m ≫ p.hom ≫ φ', (weaklyEtale_SpecMap_iff A C).2 inferInstance, inferInstance,
    ?_⟩
  rw [← cancel_mono e.hom, Category.assoc, Category.assoc, Category.assoc, ← hψ]
  have : φ' ≫ Spec.map ψ = Spec.map (CommRingCat.ofHom (algebraMap (A ⧸ I) ((A ⧸ I) ⊗[A] C))) := by
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact φ.commutes x
  rw [this]
  refine (congrArg (m ≫ ·) (pullbackSpecIso_hom_fst' A (A ⧸ I) C)).trans ?_
  exact pullback.lift_fst _ _ _

/-- Let `W` be weakly étale over a closed subscheme `Q` of `V`. Every point of `W` has an affine
open neighbourhood that is covered by the restriction of an affine weakly étale scheme over `V`. -/
theorem exists_lift {Q V W : Scheme.{u}} (c : Q ⟶ V) [IsClosedImmersion c] (g : W ⟶ Q)
    [WeaklyEtale g] (w : W) : ∃ (C : CommRingCat.{u}) (f : Spec C ⟶ V) (W₀ : W.Opens),
      WeaklyEtale f ∧ IsAffineOpen W₀ ∧ w ∈ W₀ ∧
        ∀ {P : Scheme.{u}} {p : P ⟶ Q} {q : P ⟶ Spec C}, IsPullback p q c f →
          ∃ b : P ⟶ W, b ≫ g = p ∧ Set.range b = W₀ := by
  obtain ⟨A, j, _, ⟨x, hx⟩, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (TopologicalSpace.Opens.mem_top (c (g w)))
  obtain ⟨y, hy, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := c) (g := j) (g w) x hx.symm
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := pullback.fst c j)
    w y hy.symm
  let k₁ := pullback.fst g (pullback.fst c j)
  obtain ⟨T, k, _, hw, hk⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := w) (U := k₁.opensRange) ⟨z, hz⟩
  let h := IsOpenImmersion.lift k₁ k hk ≫ pullback.snd g (pullback.fst c j)
  have hh : h ≫ pullback.fst c j = k ≫ g := by
    rw [Category.assoc, ← pullback.condition]
    exact IsOpenImmersion.lift_fac_assoc k₁ k hk g
  have : WeaklyEtale (h ≫ pullback.fst c j) := hh ▸ inferInstance
  have : WeaklyEtale h := .of_comp h (pullback.fst c j)
  obtain ⟨C, f, b, _, _, hb⟩ := exists_lift_of_affine (pullback.snd c j) h
  refine ⟨C, f ≫ j, k.opensRange, inferInstance, isAffineOpen_opensRange k, hw, fun {P p q} hP ↦ ?_⟩
  let l := pullback.lift p (q ≫ f) (by rw [hP.w, Category.assoc])
  have hl : IsPullback l q (pullback.snd c j) f :=
    .of_right (by rwa [pullback.lift_fst]) (pullback.lift_snd _ _ _) (.of_hasPullback c j)
  refine ⟨hl.isoPullback.hom ≫ b ≫ k, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ← hh, reassoc_of% hb, hl.isoPullback_hom_fst_assoc,
      pullback.lift_fst]
  · rw [← Category.assoc, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.2 (hl.isoPullback.hom ≫ b).surjective, Set.image_univ]
    rfl

section

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

set_option backward.isDefEq.respectTransparency false in
instance (V : X.ProEt) : IsClosedImmersion (proEtBaseChangeFst i V) :=
  inferInstanceAs (IsClosedImmersion (pullback.fst V.hom i))

set_option backward.isDefEq.respectTransparency false in
/-- Weakly étale schemes over the base change of `V` to a closed subscheme are covered by base
changes of compact weakly étale schemes over `V`. -/
theorem mem_topology_of_forall_lift {V : X.ProEt} {W : Z.ProEt} (g : W ⟶ (proEtBaseChange i).obj V)
    (R : Sieve W) (hR : ∀ (V' : X.ProEt) [CompactSpace V'.left] (f : V' ⟶ V)
      (b : (proEtBaseChange i).obj V' ⟶ W), b ≫ g = (proEtBaseChange i).map f → R b) :
    R ∈ Scheme.ProEt.topology Z W := by
  refine mem_topology_of_forall_exists R fun w ↦ ?_
  obtain ⟨C, f, W₀, _, hW₀, hw, h⟩ := exists_lift (proEtBaseChangeFst i V) g.left w
  let V' : X.ProEt := .mk (f ≫ V.hom)
  let f' : V' ⟶ V := MorphismProperty.Over.homMk f rfl
  obtain ⟨b, hb, hb'⟩ := h (isPullback_proEtBaseChangeFst i f')
  let b' : (proEtBaseChange i).obj V' ⟶ W := MorphismProperty.Over.homMk b <| by
    rw [← show g.left ≫ ((proEtBaseChange i).obj V).hom = W.hom from Over.w g.hom, reassoc_of% hb]
    exact Over.w ((proEtBaseChange i).map f').hom
  have : CompactSpace V'.left := inferInstanceAs (CompactSpace (Spec C))
  refine ⟨W₀, 1, fun _ ↦ (proEtBaseChange i).obj V', fun _ ↦ b', hw, hW₀, fun _ ↦ hR V' f' b' ?_,
    fun _ ↦ ?_, ?_⟩
  · exact MorphismProperty.Over.Hom.ext hb
  · exact QuasiCompact.compactSpace_of_compactSpace (proEtBaseChangeFst i V')
  · rw [Set.iUnion_const]
    exact hb'

end

end ComparisonTheorems.GeometricCanonicalBasis
