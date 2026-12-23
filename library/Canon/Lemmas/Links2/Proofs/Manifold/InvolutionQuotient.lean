import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Transport
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.Separation.Hausdorff

/-!
# Folding a manifold by an involution of an open part

Let `τ` be an involution without fixed points of an open part `W` of an oriented manifold `X`, a
local diffeomorphism that preserves orientation.  If its graph is closed in `X × X` and a compact
set meets every class, the points `x` and `τ x` can be identified, and the result is a closed
oriented manifold.

## Main results

* `Published2.Links.InvolutionQuotient.exists_quotient`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Published2.Links.InvolutionQuotient

variable {m : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) ∞ X]

/-- **Folding by an involution**: the quotient is a closed oriented manifold, and the projection is
a local diffeomorphism that preserves orientation. -/
theorem exists_quotient (o : Manifold.Orientation (𝓡 m) X) {W : Set X} {τ : X → X}
    (hW : IsOpen W) (hτW : MapsTo τ W W) (hττ : ∀ x ∈ W, τ (τ x) = x) (hne : ∀ x ∈ W, τ x ≠ x)
    (hτ : ∀ x ∈ W, IsLocalDiffeomorphAt (𝓡 m) (𝓡 m) ∞ τ x ∧ o.PreservesAt o τ x)
    (hcl : IsClosed {p : X × X | p.1 ∈ W ∧ τ p.1 = p.2}) {K : Set X} (hK : IsCompact K)
    (hKW : ∀ x ∉ K, x ∈ W ∧ τ x ∈ K) :
    ∃ (P : BordismB.ClosedOrientedManifold m) (f : X → P.carrier),
      IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ f ∧ o.Preserves P.orientation f ∧ Surjective f ∧
      ∀ x y, f x = f y ↔ x = y ∨ x ∈ W ∧ τ x = y := by
  let rel : Setoid X :=
    { r := fun x y => x = y ∨ x ∈ W ∧ τ x = y
      iseqv := by
        refine ⟨fun _ => .inl rfl, ?_, ?_⟩
        · rintro x y (rfl | ⟨hx, rfl⟩)
          exacts [.inl rfl, .inr ⟨hτW hx, hττ x hx⟩]
        · rintro x y z (rfl | ⟨hx, rfl⟩) (rfl | ⟨hy, rfl⟩)
          exacts [.inl rfl, .inr ⟨hy, rfl⟩, .inr ⟨hx, rfl⟩, .inl (hττ x hx).symm] }
  let f : X → Quotient rel := Quotient.mk rel
  have hs : Surjective f := Quotient.mk_surjective
  have hfe : ∀ x y, f x = f y ↔ x = y ∨ x ∈ W ∧ τ x = y := fun x y => Quotient.eq
  have hquot : IsQuotientMap f := isQuotientMap_quotient_mk'
  have hτc : ContinuousOn τ W := fun x hx =>
    (hτ x hx).1.contMDiffAt.continuousAt.continuousWithinAt
  have hopen : IsOpenMap f := fun V hV => by
    refine hquot.isOpen_preimage.1 ?_
    have e : f ⁻¹' (f '' V) = V ∪ W ∩ τ ⁻¹' V := by
      ext y
      constructor
      · rintro ⟨x, hx, e⟩
        rcases (hfe y x).1 e.symm with rfl | ⟨hy, rfl⟩
        exacts [.inl hx, .inr ⟨hy, hx⟩]
      · rintro (hy | ⟨hy, hyV⟩)
        exacts [⟨y, hy, rfl⟩, ⟨τ y, hyV, ((hfe _ _).2 (.inr ⟨hy, rfl⟩)).symm⟩]
    rw [e]
    exact hV.union (hτc.isOpen_inter_preimage hW hV)
  have hloc : IsLocalHomeomorph f := by
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
    intro x
    have hx : (x, x) ∈ {p : X × X | p.1 ∈ W ∧ τ p.1 = p.2}ᶜ := fun h => hne x h.1 h.2
    obtain ⟨V, hV, V', hV', hVV'⟩ := mem_nhds_prod_iff.1 (hcl.isOpen_compl.mem_nhds hx)
    obtain ⟨U, hUV, hU, hxU⟩ := mem_nhds_iff.1 (inter_mem hV hV')
    refine ⟨U, hU.mem_nhds hxU, .of_continuous_injective_isOpenMap
      (hquot.continuous.comp continuous_subtype_val) (fun y z e => ?_) (hopen.domRestrict hU)⟩
    refine Subtype.ext (((hfe _ _).1 e).resolve_right fun h => ?_)
    exact hVV' (mk_mem_prod (hUV y.2).1 (hUV z.2).2) h
  have hlifts : Manifold.HasContMDiffTransitions (𝓡 m) ∞ f := fun x y e => by
    rcases (hfe x y).1 e with rfl | ⟨hx, rfl⟩
    · exact ⟨id, contMDiffAt_id, rfl, .of_forall fun _ => rfl⟩
    · refine ⟨τ, (hτ x hx).1.contMDiffAt, rfl, ?_⟩
      filter_upwards [hW.mem_nhds hx] with z hz
      exact ((hfe _ _).2 (.inr ⟨hz, rfl⟩)).symm
  let : ChartedSpace (EuclideanSpace ℝ (Fin m)) (Quotient rel) := hloc.chartedSpace hs
  have hman : IsManifold (𝓡 m) ∞ (Quotient rel) :=
    Manifold.isManifold_chartedSpace hloc hs hlifts
  have hld : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ f :=
    Manifold.isLocalDiffeomorph_chartedSpace hloc hs hlifts
  obtain ⟨o', ho', -⟩ := o.existsUnique_preserves_of_isLocalDiffeomorph (by simp) hld hs
    fun x y e => by
      rcases (hfe x y).1 e with rfl | ⟨hx, rfl⟩
      · exact ⟨id, rfl, .of_forall fun _ => rfl, mdifferentiableAt_id, o.preservesAt_id x⟩
      · refine ⟨τ, rfl, ?_, (hτ x hx).1.mdifferentiableAt (by simp), (hτ x hx).2⟩
        filter_upwards [hW.mem_nhds hx] with z hz
        exact ((hfe _ _).2 (.inr ⟨hz, rfl⟩)).symm
  have : T2Space (Quotient rel) := by
    refine (t2Space_iff_of_isOpenQuotientMap ⟨hs, hquot.continuous, hopen⟩).2 ?_
    simp only [hfe]
    exact isClosed_diagonal.union hcl
  have : CompactSpace (Quotient rel) := by
    refine ⟨?_⟩
    convert hK.image hquot.continuous
    refine (eq_univ_of_forall fun z => ?_).symm
    obtain ⟨x, rfl⟩ := hs z
    by_cases hx : x ∈ K
    · exact ⟨x, hx, rfl⟩
    · exact ⟨τ x, (hKW x hx).2, ((hfe _ _).2 (.inr ⟨(hKW x hx).1, rfl⟩)).symm⟩
  exact ⟨⟨Quotient rel, o'⟩, f, hld, ho', hs, hfe⟩

end Published2.Links.InvolutionQuotient
