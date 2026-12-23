import Canon.Lemmas.FurtherTheory.EquivariantSheaf.StableCover.SmoothVariety
import Mathlib.AlgebraicGeometry.Cover.Directed

/-!
# A scheme is glued from a stable affine cover

A scheme with an action of the multiplicative group is, with its action, glued from the graded rings
of functions on the members of a stable affine cover.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.stableDiagramIso`: the isomorphism, with the instance that it is
  equivariant.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.SmoothLifting Opposite
open LaurentPolynomial
open scoped MonObj TensorProduct

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {X : Over (Spec (.of ℂ))} [ModObj multiplicativeGroup X] {κ : Type} [Preorder κ]
  {V : κ → X.left.Opens} (hV : ∀ k, IsAffineOpen (V k))
  (hs : ∀ k, IsStableOpen multiplicativeGroup (V k)) (hle : ∀ {k l}, k ≤ l → V l ≤ V k)
  (hcov : ∀ x, ∃ k, x ∈ V k)

/-- The spectra of the functions on the members cover the scheme. -/
def stableOpenCover : X.left.OpenCover :=
  .mkOfCovers κᵒᵖ (fun k => (specDiagram (stableDiagram hV hs hle)).obj k)
    (fun k => (hV k.unop).fromSpec)
    (fun x => by
      obtain ⟨k, hk⟩ := hcov x
      obtain ⟨y, hy⟩ := (hV k).range_fromSpec.ge hk
      exact ⟨op k, y, hy⟩)
    (fun k => inferInstanceAs (IsOpenImmersion (hV k.unop).fromSpec))

instance : Category (stableOpenCover hV hs hle hcov).I₀ :=
  inferInstanceAs (Category κᵒᵖ)

/-- The members meet in members. -/
@[instance_reducible]
def locallyDirected (hlub : ∀ k l : κ, ∃ m, IsLUB {k, l} m)
    (hinf : ∀ {k l m : κ}, IsLUB {k, l} m → V k ⊓ V l ≤ V m) :
    (stableOpenCover hV hs hle hcov).LocallyDirected where
  trans f := (specDiagram (stableDiagram hV hs hle)).map f
  trans_id k := (specDiagram (stableDiagram hV hs hle)).map_id k
  trans_comp f g := (specDiagram (stableDiagram hV hs hle)).map_comp f g
  w {k l} f := (hV l.unop).map_fromSpec (hV k.unop) (homOfLE (hle (leOfHom f.unop))).op
  directed {k l} x := by
    obtain ⟨m, hm⟩ := hlub k.unop l.unop
    have hk : k.unop ≤ m := hm.1 (Set.mem_insert _ _)
    have hl : l.unop ≤ m := hm.1 (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have h := isPullback_fromSpec (hV k.unop) (hV l.unop) (hV m) (hle hk) (hle hl) (hinf hm)
    refine ⟨op m, (homOfLE hk).op, (homOfLE hl).op, h.isoPullback.inv x, ?_⟩
    have h1 {w} : pullback.lift (Spec.map (X.left.presheaf.map (homOfLE (hle hk)).op))
        (Spec.map (X.left.presheaf.map (homOfLE (hle hl)).op)) w = h.isoPullback.hom :=
      pullback.hom_ext ((pullback.lift_fst _ _ _).trans h.isoPullback_hom_fst.symm)
        ((pullback.lift_snd _ _ _).trans h.isoPullback_hom_snd.symm)
    exact (congrArg (fun f : Spec Γ(X.left, V m) ⟶ pullback (hV k.unop).fromSpec
      (hV l.unop).fromSpec => f (h.isoPullback.inv x)) h1).trans
        (Scheme.inv_hom_apply h.isoPullback x)
  property_trans {k l} f := by
    have h := (hV l.unop).map_fromSpec (hV k.unop) (homOfLE (hle (leOfHom f.unop))).op
    have : IsOpenImmersion (Spec.map (X.left.presheaf.map (homOfLE (hle (leOfHom f.unop))).op) ≫
      (hV l.unop).fromSpec) := h ▸ inferInstance
    exact IsOpenImmersion.of_comp (Spec.map (X.left.presheaf.map
      (homOfLE (hle (leOfHom f.unop))).op)) (hV l.unop).fromSpec

variable [IsSmoothVariety (stableDiagram hV hs hle)] (hlub : ∀ k l : κ, ∃ m, IsLUB {k, l} m)
  (hinf : ∀ {k l m : κ}, IsLUB {k, l} m → V k ⊓ V l ≤ V m)

/-- The scheme is glued from the spectra of the functions on the members. -/
def coverSchemeIso : coverScheme (stableDiagram hV hs hle) ≅ X.left :=
  letI := locallyDirected hV hs hle hcov hlub hinf
  (colimit.isColimit (specDiagram (stableDiagram hV hs hle))).coconePointUniqueUpToIso
    (stableOpenCover hV hs hle hcov).isColimitCoconeOfLocallyDirected

/-- The isomorphism on the members. -/
theorem memberHom_coverSchemeIso (k : κ) : memberHom (stableDiagram hV hs hle) k ≫
    (coverSchemeIso hV hs hle hcov hlub hinf).hom = (hV k).fromSpec :=
  letI := locallyDirected hV hs hle hcov hlub hinf
  (colimit.isColimit (specDiagram (stableDiagram hV hs hle))).comp_coconePointUniqueUpToIso_hom
    (stableOpenCover hV hs hle hcov).isColimitCoconeOfLocallyDirected (op k)

/-- The scheme is glued from the spectra of the functions on the members, over the complex
numbers. -/
def stableDiagramIso : overScheme (stableDiagram hV hs hle) ≅ X :=
  Over.isoMk (coverSchemeIso hV hs hle hcov hlub hinf) (hom_ext_member fun k =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ X.hom)
      (memberHom_coverSchemeIso hV hs hle hcov hlub hinf k)).trans
        ((fromSpec_comp (hV k)).trans
          (memberHom_toSpecComplex (stableDiagram hV hs hle) k).symm)))

/-- The isomorphism over the complex numbers on the members. -/
theorem memberOver_stableDiagramIso (k : κ) : memberOver (stableDiagram hV hs hle) k ≫
    (stableDiagramIso hV hs hle hcov hlub hinf).hom = affineOver (hV k) :=
  Over.OverMorphism.ext (memberHom_coverSchemeIso hV hs hle hcov hlub hinf k)

open GradedRingDiagram

/-- **The actions agree.** -/
instance : IsModHom multiplicativeGroup (stableDiagramIso hV hs hle hcov hlub hinf).hom where
  smul_hom := by
    let Y := stableDiagram hV hs hle
    have h : IsIso (lift (toGroup (Map.fst torus Y)) (overMap (Map.snd torus Y))) := by
      rw [toGroup, ← lift_whiskerRight]
      infer_instance
    refine (cancel_epi (lift (toGroup (Map.fst torus Y)) (overMap (Map.snd torus Y)))).1 ?_
    refine hom_ext_memberOver fun k => ?_
    let e := (stableDiagramIso hV hs hle hcov hlub hinf).hom
    let m : (Spec (.of (ℂ[T;T⁻¹] ⊗[ℂ] Y.ring k.2))).asOver (Spec (.of ℂ)) ⟶
      overScheme (torus.prod Y) := memberOver (torus.prod Y) k
    let j : (Spec (.of (Y.ring k.2))).asOver (Spec (.of ℂ)) ⟶ X := affineOver (hV k.2)
    let a : multiplicativeGroup ⊗ (Spec (.of (Y.ring k.2))).asOver (Spec (.of ℂ)) ⟶
      (Spec (.of (Y.ring k.2))).asOver (Spec (.of ℂ)) := stableAction (hV k.2) (hs k.2)
    let i₁ : ℂ[T;T⁻¹] →ₐ[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] Y.ring k.2 := Algebra.TensorProduct.includeLeft
    let i₂ : Y.ring k.2 →ₐ[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] Y.ring k.2 := Algebra.TensorProduct.includeRight
    have ha : a ≫ j = multiplicativeGroup ◁ j ≫ γ[multiplicativeGroup, X] :=
      stableAction_affineOver (hV k.2) (hs k.2)
    have h1 : m ≫ toGroup (Map.fst torus Y) = specOver i₁ := memberOver_toGroup (Map.fst torus Y) k
    have h2 : m ≫ overMap (Map.snd torus Y) = specOver i₂ ≫ memberOver Y k.2 :=
      memberOver_overMap (Map.snd torus Y) k
    have h3 : m ≫ overMap (actMap Y) = specOver (actHom Y k.2) ≫ memberOver Y k.2 :=
      memberOver_overMap (actMap Y) k
    have h4 : memberOver Y k.2 ≫ e = j := memberOver_stableDiagramIso hV hs hle hcov hlub hinf k.2
    have h5 : lift (specOver i₁) (specOver i₂) ≫ a = specOver (actHom Y k.2) :=
      lift_includeLeft_includeRight_comp a
    calc m ≫ lift (toGroup (Map.fst torus Y)) (overMap (Map.snd torus Y)) ≫ smulHom Y ≫ e
      _ = specOver (actHom Y k.2) ≫ j := by
        rw [← Category.assoc (lift _ _), lift_smulHom, lift_fst_snd_comp_actMap, ← Category.assoc,
          h3, Category.assoc, h4]
      _ = m ≫ lift (toGroup (Map.fst torus Y)) (overMap (Map.snd torus Y)) ≫
          multiplicativeGroup ◁ e ≫ γ[multiplicativeGroup, X] := by
        rw [← h5, Category.assoc, ha, ← Category.assoc, ← Category.assoc (lift (toGroup _) _),
          ← Category.assoc m, lift_whiskerLeft, lift_whiskerLeft, comp_lift, h1, ← Category.assoc m,
          h2, Category.assoc, h4]

end FurtherTheory.EquivariantSheaf
