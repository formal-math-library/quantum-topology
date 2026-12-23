/-
Paths at the vertices for fillings of X-cobordisms.
-/
import Canon.Lemmas.Links3.HQFT.CharacteristicSystem
import Canon.Lemmas.Triangulation.TwistedBoundary
import Canon.Published3.HQFT.Filling

/-!
# Paths at the vertices for fillings

The characteristic system of a filling of an X-cobordism consists of the holonomies for paths from
the images of the vertices to the base point that extend, up to homotopy, given paths for the
trivialized ends.  Conversely such paths make a triangulation a filling.

* `Published3.XFilling.exists_paths`: the paths of a filling.
* `Published3.XFilling.ofPaths`: the filling for given paths.
-/

open DefectTQFT
open scoped Manifold

universe u v

namespace Published3

variable {X : Type v} [TopologicalSpace X] {x : X} {W : HQFT.XCobordism.{u} X x 2}
  {τ₀ : XTrivialization W.xBase₀} {τ₁ : XTrivialization W.xBase₁}

/-- The characteristic system of a filling consists of the holonomies for paths that extend given
paths for the trivializations of the two ends. -/
theorem XFilling.exists_paths (F : XFilling W τ₀ τ₁)
    {δ₀ : ∀ v, Path (W.xBase₀.charMap (τ₀.T.vertex v)) x}
    {δ₁ : ∀ v, Path (W.xBase₁.charMap (τ₁.T.vertex v)) x}
    (hb₀ : ∀ v, τ₀.T.vertex v ∈ W.xBase₀.basepoints → ∀ t, δ₀ v t = x)
    (hb₁ : ∀ v, τ₁.T.vertex v ∈ W.xBase₁.basepoints → ∀ t, δ₁ v t = x)
    (h₀ : edgeHolonomy (MulEquiv.refl _) τ₀.T W.xBase₀.charMap δ₀ = τ₀.system)
    (h₁ : edgeHolonomy (MulEquiv.refl _) τ₁.T W.xBase₁.charMap δ₁ = τ₁.system) :
    ∃ δ : ∀ v, Path (W.charMap (F.T.vertex v)) x,
      edgeHolonomy (MulEquiv.refl _) F.T W.charMap δ = F.system ∧
        PathsExtend F.ι₀ δ₀ δ ∧ PathsExtend F.ι₁ δ₁ δ := by
  obtain ⟨δ, hδ, h⟩ := (VertexPaths.exists_hasEdgeHolonomy_iff _ _ _
    (basepoints_subset F.toCobordismTriangulation) _).1 F.isCharacteristicSystem
  have hF {p} := mem_basepoints_iff F.toCobordismTriangulation (p := p)
  exact ⟨δ, h, τ₀.pathsExtend W.isClosedEmbedding₀.continuous F.isSubtriangulation₀
    (fun _ => rfl) hb₀ h₀ (fun v hv => hδ _ (hF.2 (.inl ⟨v, hv, rfl⟩)))
    fun e d hd => by rw [h, F.system_incoming e d hd],
    τ₁.pathsExtend W.isClosedEmbedding₁.continuous F.isSubtriangulation₁
    (fun _ => rfl) hb₁ h₁ (fun v hv => hδ _ (hF.2 (.inr ⟨v, hv, rfl⟩)))
    fun e d hd => by rw [h, F.system_outgoing e d hd]⟩

/-- A path homotopic to a constant one. -/
theorem exists_const_homotopic {a b : X} {δ : Path a x} {δ' : Path b x}
    (h : ∃ h : a = b, (δ'.cast h rfl).Homotopic δ) (hδ : ∀ t, δ t = x) :
    ∃ p : Path b x, (∀ t, p t = x) ∧ p.Homotopic δ' := by
  obtain ⟨rfl, h⟩ := h
  exact ⟨δ, hδ, h.symm⟩

/-- Paths for a triangulated cobordism that extend those of trivializations of the two ends make it
a filling. -/
noncomputable def XFilling.ofPaths (F : CobordismTriangulation W τ₀.T τ₁.T)
    (hF : F.T.IsOfClass (𝓡∂ 3) 1) {δ₀ : ∀ v, Path (W.xBase₀.charMap (τ₀.T.vertex v)) x}
    {δ₁ : ∀ v, Path (W.xBase₁.charMap (τ₁.T.vertex v)) x}
    (hb₀ : ∀ v, τ₀.T.vertex v ∈ W.xBase₀.basepoints → ∀ t, δ₀ v t = x)
    (hb₁ : ∀ v, τ₁.T.vertex v ∈ W.xBase₁.basepoints → ∀ t, δ₁ v t = x)
    (h₀ : edgeHolonomy (MulEquiv.refl _) τ₀.T W.xBase₀.charMap δ₀ = τ₀.system)
    (h₁ : edgeHolonomy (MulEquiv.refl _) τ₁.T W.xBase₁.charMap δ₁ = τ₁.system)
    {δ : ∀ v, Path (W.charMap (F.T.vertex v)) x} (hδ₀ : PathsExtend F.ι₀ δ₀ δ)
    (hδ₁ : PathsExtend F.ι₁ δ₁ δ) : XFilling W τ₀ τ₁ where
  toCobordismTriangulation := F
  isOfClass := hF
  system := edgeHolonomy (MulEquiv.refl _) F.T W.charMap δ
  isCharacteristicSystem := by
    refine (VertexPaths.exists_hasEdgeHolonomy_iff _ _ _ (basepoints_subset F) _).2
      (VertexPaths.exists_edgeHolonomy_eq _ _ _ fun v hv => ?_)
    obtain ⟨u, hu, huv⟩ | ⟨u, hu, huv⟩ := (mem_basepoints_iff F).1 hv
    · obtain rfl := TriangulationB.vertex_injective _ huv
      exact exists_const_homotopic (hδ₀ u) (hb₀ u hu)
    · obtain rfl := TriangulationB.vertex_injective _ huv
      exact exists_const_homotopic (hδ₁ u) (hb₁ u hu)
  system_incoming e d hd := (edgeHolonomy_restrict W.isClosedEmbedding₀.continuous
    F.isSubtriangulation₀ (fun _ => rfl) hδ₀ _ e d hd).trans (congrFun h₀ e)
  system_outgoing e d hd := (edgeHolonomy_restrict W.isClosedEmbedding₁.continuous
    F.isSubtriangulation₁ (fun _ => rfl) hδ₁ _ e d hd).trans (congrFun h₁ e)

end Published3
