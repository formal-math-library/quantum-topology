/-
Isotopies of a based manifold that keep a handlebody, and isotopies of its surface.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LocalIsotopy
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.Proofs.AmbientDiffeotopy
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.CircleStep
import Canon.Lemmas.Manifold.FamilyInverse

/-!
# Isotopies that keep a handlebody

An isotopy of a based manifold that keeps the lower handlebody of a diagram keeps its surface and
restricts to an isotopy of the surface that fixes the basepoint.  Every such isotopy of the surface
of a vertex is the restriction of one of the manifold.

## Main definitions

* `FurtherTheory.FloerNaturality.IsSideIsotopy`: isotopies that keep a set.

## Main results

* `FurtherTheory.FloerNaturality.IsSideIsotopy.exists_restrict`: the restriction to the surface.
* `FurtherTheory.FloerNaturality.exists_isSideIsotopy`: the extension from the surface.
-/

open Function Set FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- The family `Ψ` is an isotopy of the based manifold from the identity that keeps the set `L`. -/
structure IsSideIsotopy (L : Set X.carrier) (Ψ : ℝ → BasedDiffeomorphism X X) : Prop where
  /-- It is smooth in time and point. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × X.carrier => Ψ p.1 p.2
  /-- It starts at the identity. -/
  apply_zero : ∀ x, Ψ 0 x = x
  /-- It keeps the set. -/
  image_eq : ∀ t, (Ψ t).toDiffeomorph '' L = L

namespace IsSideIsotopy

variable {L : Set X.carrier} {Ψ Ψ' : ℝ → BasedDiffeomorphism X X}

/-- The identity at all times. -/
theorem id (L : Set X.carrier) : IsSideIsotopy L fun _ => BasedDiffeomorphism.id X :=
  ⟨contMDiff_snd, fun _ => rfl, fun _ => image_id L⟩

/-- One isotopy after the other at every time. -/
theorem comp (h' : IsSideIsotopy L Ψ') (h : IsSideIsotopy L Ψ) :
    IsSideIsotopy L fun t => (Ψ' t).comp (Ψ t) where
  contMDiff := h'.contMDiff.comp (contMDiff_fst.prodMk h.contMDiff)
  apply_zero x := (h'.apply_zero _).trans (h.apply_zero x)
  image_eq t := by
    have e : (Ψ' t).toDiffeomorph '' ((Ψ t).toDiffeomorph '' L) =
        ((Ψ' t).comp (Ψ t)).toDiffeomorph '' L := image_image _ _ _
    rw [← e, h.image_eq, h'.image_eq]

/-- The end is isotopic to the identity. -/
theorem isIsotopicToId (h : IsSideIsotopy L Ψ) : (Ψ 1).IsIsotopicToId :=
  ⟨Ψ 0, h.apply_zero, Ψ, h.contMDiff, fun _ => rfl, fun _ => rfl⟩

/-- The end carries every structure to itself. -/
theorem pushesForward (h : IsSideIsotopy L Ψ) (s : X.SpinClass) : (Ψ 1).PushesForward s s := by
  obtain ⟨i, hi, hiso⟩ := h.isIsotopicToId
  obtain rfl : i = BasedDiffeomorphism.id X := BasedDiffeomorphism.ext hi
  exact hiso.pushesForward (BasedDiffeomorphism.pushesForward_id s)

end IsSideIsotopy

section Diagram

variable {D : AnalyticDiagram X.orientation} {d : X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier}

/-- A diffeomorphism that keeps the lower handlebody keeps the upper one. -/
theorem image_upperBody_eq (hd : d '' D.lowerBody = D.lowerBody) :
    d '' D.upperBody = D.upperBody := by
  have h : D.upperBody = (interior D.lowerBody)ᶜ := by
    rw [MOV.interior_fst_eq D.isDiagram.complexStructure.isHeegaardSplitting, compl_compl]
  rw [h, image_compl_eq (f := d) d.toEquiv.bijective]
  exact congrArg compl ((d.toHomeomorph.image_interior D.lowerBody).trans (congrArg interior hd))

/-- A diffeomorphism that keeps the lower handlebody keeps the surface. -/
theorem image_range_inclusion (hd : d '' D.lowerBody = D.lowerBody) :
    d '' range D.inclusion = range D.inclusion := by
  rw [D.isDiagram.complexStructure.range_eq, image_inter (f := d) d.toEquiv.injective, hd,
    image_upperBody_eq hd]

/-- The inclusion of the surface of a diagram is a smooth embedding. -/
theorem isSmoothEmbedding_inclusion (D : AnalyticDiagram X.orientation) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ D.inclusion := by
  have hC := D.isDiagram.complexStructure
  have : CompactSpace D.Surface := (hC.isHeegaardSplitting.isOfType_inter.of_homeomorph
    ((hC.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hC.range_eq)).symm)).compactSpace
  exact (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨hC.contMDiff, hC.isEmbedding.injective, hC.injective_mfderiv⟩

end Diagram

/-- **Restriction to the surface.**  An isotopy that keeps the lower handlebody of a diagram
restricts to its surface. -/
theorem IsSideIsotopy.exists_restrict {D : AnalyticDiagram X.orientation}
    {Ψ : ℝ → BasedDiffeomorphism X X} (hΨ : IsSideIsotopy D.lowerBody Ψ)
    (hw : D.inclusion D.basepoint = X.basepoint) :
    ∃ Φ : ℝ → D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface,
      IsIsotopyOn univ {D.basepoint} Φ ∧ ∀ t p, D.inclusion (Φ t p) = Ψ t (D.inclusion p) := by
  have hemb := isSmoothEmbedding_inclusion D
  have hinj := hemb.isEmbedding.injective
  have h1 : ∀ t p, ∃ q, D.inclusion q = Ψ t (D.inclusion p) := fun t p =>
    (image_range_inclusion (hΨ.image_eq t)).le (mem_image_of_mem _ (mem_range_self p))
  have h2 : ∀ t p, ∃ q, Ψ t (D.inclusion q) = D.inclusion p := fun t p => by
    obtain ⟨_, ⟨q, rfl⟩, hq⟩ := (image_range_inclusion (hΨ.image_eq t)).ge (mem_range_self p)
    exact ⟨q, hq⟩
  choose F hF using h1
  choose G hG using h2
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × D.Surface => F p.1 p.2 :=
    MOV.contMDiff_of_smoothEmbedding_comp hemb (by
      have : D.inclusion ∘ (fun p : ℝ × D.Surface => F p.1 p.2) =
          (fun p : ℝ × X.carrier => Ψ p.1 p.2) ∘ fun p : ℝ × D.Surface => (p.1, D.inclusion p.2) :=
        funext fun p => hF p.1 p.2
      rw [this]
      exact hΨ.contMDiff.comp (contMDiff_fst.prodMk (hemb.contMDiff.comp contMDiff_snd)))
  have hGs : ∀ t, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (G t) := fun t =>
    MOV.contMDiff_of_smoothEmbedding_comp hemb (by
      have : D.inclusion ∘ G t = (Ψ t).toDiffeomorph.symm ∘ D.inclusion := funext fun p =>
        ((Ψ t).toDiffeomorph.toEquiv.symm_apply_eq.2 (hG t p).symm).symm
      rw [this]
      exact (Ψ t).toDiffeomorph.symm.contMDiff.comp hemb.contMDiff)
  refine ⟨fun t =>
    { toFun := F t
      invFun := G t
      left_inv := fun p => hinj ((Ψ t).toDiffeomorph.injective ((hG t _).trans (hF t p)))
      right_inv := fun p => hinj ((hF t _).trans (hG t p))
      contMDiff_toFun := hsm.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hGs t }, ?_, hF⟩
  refine ⟨hsm, fun p => hinj ((hF 0 p).trans (hΨ.apply_zero _)), fun t p hp =>
    absurd (mem_univ p) hp, fun t p hp => ?_⟩
  obtain rfl : p = D.basepoint := hp
  refine hinj ((hF t _).trans ?_)
  rw [hw]
  exact (Ψ t).map_basepoint

/-- **Extension from the surface.**  An isotopy of the surface of a vertex that fixes the basepoint
extends to one of the based manifold that keeps the lower handlebody. -/
theorem exists_isSideIsotopy (n : FloerVertex X f s) (hg : 0 < n.diagram.genus)
    {K : Set n.diagram.Surface}
    {Φ : ℝ → n.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface}
    (hΦ : IsIsotopyOn K {n.diagram.basepoint} Φ) :
    ∃ Ψ : ℝ → BasedDiffeomorphism X X, IsSideIsotopy n.diagram.lowerBody Ψ ∧
      ∀ t p, Ψ t (n.diagram.inclusion p) = n.diagram.inclusion (Φ t p) := by
  obtain ⟨F, hF, h0, hside, hmap⟩ := FloerTheory.exists_ambientDiffeotopy (M := X.toClosed)
    (A := n.stage hg) (n.isOver_stage hg).isSide (Φ := Φ) hΦ.contMDiff
    (fun p => Manifold.contMDiffAt_symm_family hΦ.contMDiff BoundarylessManifold.isInteriorPoint)
    hΦ.apply_zero
  have hw : ∀ t, F t X.basepoint = X.basepoint := fun t => by
    rw [← n.inclusion_basepoint]
    exact (hmap t n.diagram.basepoint).trans
      (congrArg n.diagram.inclusion (hΦ.eq_of_mem t _ rfl))
  refine ⟨fun t => ⟨F t, X.orientation.preserves_of_diffeomorph_family F hF (Diffeomorph.ext h0) t,
    hw t⟩, ⟨hF, h0, fun t => ?_⟩, hmap⟩
  rw [(n.isOver_stage hg).lowerBody_eq]
  exact ((F t).toHomeomorph.image_closure _).trans (congrArg closure (hside t))

end FurtherTheory.FloerNaturality

end
