/-
Vertices that lead to a contact diagram along a page.
-/
import Canon.Lemmas.Manifold.IntersectionIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.LoopIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.MovedDiagram
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.AdmissiblePage
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.MovedPage
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.Proofs.OneSurface
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.Proofs.OneClass

/-!
# Vertices that lead to a contact diagram

A vertex may have a free page that is one of a contact diagram as well, after an isotopy.  If the
surfaces have common bends off the page, then every relation that follows the page joins the vertex,
moved along, to that of the contact diagram.  An isotopy of the manifold carries contact diagrams to
contact diagrams, so the vertex may be moved to any basepoint.  If the distinguished generators of
the structure are not null-homologous, the vertex has a class on the middles of the strips that is
not zero.

## Main definitions

* `FurtherProofs.ContactClass.LeadsToContact α Q G v`: the vertex `v` leads to a contact diagram.

## Main results

* `FurtherProofs.ContactClass.leadsToContact_of_isotopy`: vertices with the page of a contact
  diagram.
* `FurtherProofs.ContactClass.LeadsToContact.exists_isVertexClassOn`: the class.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {w : M}
  {s : Manifold.VectorFieldClass (𝓡 3) M}

/-- The distinguished generator has a class that is not zero. -/
theorem HasNonzeroClass.exists_isVertexClassOn_singleton (hα : HasNonzeroClass o α)
    {n : FloerVertex (reversedBased o w) Flavour.hat s} {x : n.diagram.Generator}
    (hx : IsContactDiagram o α n.diagram x) (hs : x ∈ n.diagram.spinGenerators s) :
    ∃ e, IsVertexClassOn n {x} e ∧ e ≠ 0 := by
  obtain ⟨e, he, -⟩ := FloerTheory.ContactClass.existsUnique_isGeneratorClass n x hx
    (isAdmissible_of_isContactDiagram hx) hs
  refine ⟨e, isClassOn_of_isGeneratorClass he rfl, ?_⟩
  rintro rfl
  exact hα _ _ hx _ n.mem_generic (isBoundaryGenerator_of_isVertexClassOf n hx he)

variable {κ : Type*} {Q : Set M} {G : κ → ℂ → M}
  {v : FloerVertex (reversedBased o w) Flavour.hat s}

/-- The vertex `v` *leads to a contact diagram* of `α` along the page `Q` with the strips `G`: every
diffeomorphism isotopic to the identity carries it to a vertex that every relation which follows the
page joins to one with a contact diagram, whose distinguished generator is the only one through the
middles of the strips. -/
def LeadsToContact (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (Q : Set M)
    (G : κ → ℂ → M) (v : FloerVertex (reversedBased o w) Flavour.hat s) : Prop :=
  ∀ (w' : M) (d : BasedDiffeomorphism (reversedBased o w) (reversedBased o w'))
    (hd : d.PushesForward s s),
    (∃ ψ, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ ψ 1 = d.toDiffeomorph) →
    ∃ (n : FloerVertex (reversedBased o w') Flavour.hat s) (x : n.diagram.Generator),
      IsContactDiagram o α n.diagram x ∧ x ∈ n.diagram.spinGenerators s ∧
      middles n.diagram (fun k => d.toDiffeomorph ∘ G k) = {x} ∧
      ∀ R, FollowsPage (d.toDiffeomorph '' Q) (fun k => d.toDiffeomorph ∘ G k) R →
        R n (v.push d hd)

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- A diffeomorphism carries bends off a set to bends off its image. -/
theorem isBendOff_image {K U V : Set M} (h : HandleCalculus.IsBendOff K U V)
    (e : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : HandleCalculus.IsBendOff (e '' K) (e '' U) (e '' V) := by
  obtain ⟨φ, hφ, hK, hball, hin, hout⟩ := h
  have hmem : ∀ (S : Set M) x, x ∈ e '' S ↔ e.symm x ∈ S := fun S x =>
    e.toHomeomorph.image_eq_preimage_symm S ▸ Iff.rfl
  set φ' := e.symm.toHomeomorph.toOpenPartialHomeomorph.trans φ
  refine ⟨φ', φ'.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hφ).comp e.symm.contMDiff.contMDiffOn fun x hx => hx.2)
      (e.contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono fun y hy => hy.1)),
    disjoint_left.2 fun x hx hxK => disjoint_left.1 hK hx.2 ((hmem K x).1 hxK),
    by simpa [φ'] using hball, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hmem, hmem]
    exact hin _ hx.2
  · rw [hmem, hmem]
    exact hout _ fun hxs => hx ⟨trivial, hxs⟩

/-- **Vertices with the page of a contact diagram**, after an isotopy, lead to it if then the
surface of the diagram has a bend off the page that is the surface of the vertex. -/
theorem leadsToContact_of_isotopy [Nonempty κ] {ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hψ : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ) (hv : HasFreePage v.diagram Q G)
    {n : FloerVertex (reversedBased o (ψ 1 w)) Flavour.hat s} {x : n.diagram.Generator}
    (hx : IsContactDiagram o α n.diagram x) (hs : x ∈ n.diagram.spinGenerators s)
    (hxG : middles n.diagram (fun k => ψ 1 ∘ G k) = {x})
    (hn : HasFreePage n.diagram (ψ 1 '' Q) fun k => ψ 1 ∘ G k) {K : Set M}
    (hK : closure (ψ 1 '' Q) ⊆ K) {U U' : Set M} (hU : n.diagram.upperBody = Uᶜ)
    (hU' : v.diagram.upperBody = U'ᶜ) (hUU' : HandleCalculus.IsBendOff K U (ψ 1 '' U')) :
    LeadsToContact α Q G v := by
  rintro w' d hd ⟨χ, hχ, hχd⟩
  obtain ⟨Θ, hΘ, hΘψ⟩ : ∃ Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) Θ ∧
      ∀ y, Θ 1 (ψ 1 y) = d.toDiffeomorph y :=
    ⟨fun t => (ψ t).symm.trans (χ t), isotopy_trans hψ.symm hχ, fun y =>
      (congrArg (χ 1) ((ψ 1).symm_apply_apply y)).trans (DFunLike.congr_fun hχd y)⟩
  let e : BasedDiffeomorphism (reversedBased o (ψ 1 w)) (reversedBased o w') :=
    ⟨Θ 1, (-o).preserves_of_diffeomorph_family Θ hΘ.1 hΘ.2.1 1, (hΘψ w).trans d.map_basepoint⟩
  have he : e.PushesForward s s := isCarriedBy_of_family hΘ.1
    (isCarriedBy_self_of_forall_eq (fun q => by rw [hΘ.2.1]; rfl) s)
  have hQ : ∀ S : Set M, e.toDiffeomorph '' (ψ 1 '' S) = d.toDiffeomorph '' S := fun S =>
    (image_image ..).trans (image_congr fun y _ => hΘψ y)
  have hG : (fun k => e.toDiffeomorph ∘ ψ 1 ∘ G k) = fun k => d.toDiffeomorph ∘ G k :=
    funext fun k => funext fun z => hΘψ (G k z)
  refine ⟨n.push e he, x, isContactDiagram_pushforwardDiagram hΘ e.preserves hx,
    (n.spinGenerators_push he).subset hs, ?_, fun R hR => ?_⟩
  · rw [← hG]
    exact (middles_carried (d := e) (G := fun k => ψ 1 ∘ G k) n.diagram).trans hxG
  · have h1 := hn.carried (d := e)
    rw [hQ, hG] at h1
    refine hR.of_hasFreePage h1 hv.carried (K := e.toDiffeomorph '' K) ?_
      (U := e.toDiffeomorph '' U) (U' := d.toDiffeomorph '' U') ?_ ?_
      (.single (hQ U' ▸ isBendOff_image hUU' e.toDiffeomorph)) .refl .refl
    · rw [← hQ]
      exact (e.toDiffeomorph.toHomeomorph.image_closure _).symm.subset.trans (image_mono hK)
    · exact (congrArg _ hU).trans (image_compl_eq e.toDiffeomorph.bijective)
    · exact (congrArg _ hU').trans (image_compl_eq d.toDiffeomorph.bijective)

/-- The relations join the vertex, moved by a diffeomorphism, to one at the same basepoint. -/
theorem LeadsToContact.exists_vertex (h : LeadsToContact α Q G v) :
    ∃ (d : BasedDiffeomorphism (reversedBased o w) (reversedBased o w)) (hd : d.PushesForward s s)
      (n : FloerVertex (reversedBased o w) Flavour.hat s) (x : n.diagram.Generator),
      IsContactDiagram o α n.diagram x ∧ x ∈ n.diagram.spinGenerators s ∧
      middles n.diagram (fun k => d.toDiffeomorph ∘ G k) = {x} ∧
      ∀ R, FollowsPage (d.toDiffeomorph '' Q) (fun k => d.toDiffeomorph ∘ G k) R →
        R n (v.push d hd) :=
  let d : BasedDiffeomorphism (reversedBased o w) (reversedBased o w) :=
    ⟨.refl _ _ _, (-o).preserves_diffeomorph_refl, rfl⟩
  have hd : d.PushesForward s s := isCarriedBy_self_of_forall_eq (fun _ => rfl) s
  ⟨d, hd, h w d hd ⟨fun _ => .refl _ _ _,
    ⟨contMDiff_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩, rfl⟩⟩

/-- **The class on the middles** is not zero, if the distinguished generators of the structure are
not null-homologous. -/
theorem LeadsToContact.exists_isVertexClassOn [Nonempty κ] (h : LeadsToContact α Q G v)
    (hα : HasNonzeroClass o α) : ∃ e, IsVertexClassOn v (middles v.diagram G) e ∧ e ≠ 0 := by
  obtain ⟨d, hd, n, x, hx, hs, hxG, hR⟩ := h.exists_vertex
  obtain ⟨e, he, h0⟩ := hα.exists_isVertexClassOn_singleton hx hs
  obtain ⟨⟨m, -, hc⟩, -⟩ := hR _ followsPage
  refine ⟨(v.pushEquiv hd).symm (m e), (isVertexClassOn_pushEquiv_iff hd _ _).1 ?_,
    fun h => h0 (m.map_eq_zero_iff.1 ((v.pushEquiv hd).symm.map_eq_zero_iff.1 h))⟩
  rw [LinearEquiv.apply_symm_apply, ← middles_carried (d := d)]
  exact hc e (hxG ▸ he)

end FurtherProofs.ContactClass

end
