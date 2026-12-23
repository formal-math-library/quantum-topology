/-
Connectedness and naturality of the relation between diagrams and four-manifolds.
-/
import Canon.Lemmas.HandleCalculus.DiagramMoves
import Canon.Lemmas.HandleCalculus.Model.Basic
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.Topology.RadialExtension
import Canon.Trisection.Manifold

/-!
# Laws of the relation between trisection diagrams and four-manifolds

A manifold with a diagram is connected, and a diagram may be carried along an orientation
preserving diffeomorphism of surfaces: the curves then correspond up to numbering and parameters,
and a disc bounded by one is, after coning the change of parameter, bounded by the other.

* `HandleCalculus.DiagramOfLaws.connectedSpace_of_isDiagramOf`
* `HandleCalculus.DiagramOfLaws.isDiagramOf_of_isDiffeomorphic`
-/

open Set Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.DiagramOfLaws

open Trisection

variable {T T' : Diagram} {X : Manifold.OrientedManifold.{0} (𝓡 4)}

/-- A manifold with a diagram is connected. -/
theorem connectedSpace_of_isDiagramOf (h : IsDiagramOf T X) : ConnectedSpace X.carrier := by
  obtain ⟨Φ, piece, -, -, -, hu, -, htri, hp⟩ := h
  obtain ⟨-, ⟨u, hu'⟩, -⟩ := hp 0
  obtain ⟨z, hz⟩ : (frontier (Manifold3.handlebody T.genus)).Nonempty :=
    nonempty_frontier_iff.2 ⟨(Manifold3.interior_handlebody_nonempty _).mono interior_subset,
      fun e => (Manifold3.isCompact_handlebody T.genus).ne_univ e⟩
  let y : Manifold3.handlebody T.genus :=
    ⟨z, (Manifold3.isCompact_handlebody T.genus).isClosed.frontier_subset hz⟩
  have h1 := (hu' (u.symm y)).2 (by rw [u.apply_symm_apply]; exact hz)
  refine connectedSpace_iff_univ.2 ⟨⟨(u.symm y : X.carrier), trivial⟩, hu ▸ ?_⟩
  refine isPreconnected_iUnion ⟨(u.symm y : X.carrier), mem_iInter.2 fun c => ?_⟩ fun c => ?_
  · fin_cases c
    exacts [(u.symm y).2.2, h1, (u.symm y).2.1]
  · obtain ⟨⟨f, _, hf, -, he, -⟩, -⟩ := hp c
    exact he ▸ (Model.isPathConnected_model (T.k c)).isConnected.isPreconnected.image f hf

/-- Two embeddings of the circle with one image differ by a homeomorphism of the circle. -/
theorem exists_circle_reparam {S : Type*} [TopologicalSpace S] {a b : Circle → S}
    (ha : Topology.IsEmbedding a) (hb : Topology.IsEmbedding b) (h : range b = range a) :
    ∃ τ : Circle ≃ₜ Circle, ∀ u, a (τ u) = b u :=
  ⟨(hb.toHomeomorph.trans (Homeomorph.setCongr h)).trans ha.toHomeomorph.symm, fun u =>
    (congrArg Subtype.val
      (ha.toHomeomorph.apply_symm_apply (Homeomorph.setCongr h (hb.toHomeomorph u))) :)⟩

/-- **Diffeomorphic diagrams are diagrams of the same manifolds.** -/
theorem isDiagramOf_of_isDiffeomorphic (hd : IsDiffeomorphic T T') (hk : T'.k = T.k)
    (h : IsDiagramOf T X) : IsDiagramOf T' X := by
  have hg := DiagramMoves.genus_eq_of_isDiffeomorphic hd
  have hcl := DiagramMoves.isClosed_isConnected_curve T
  have hcl' := DiagramMoves.isClosed_isConnected_curve T'
  have hdj := T'.disjoint
  obtain ⟨φ, hφ, hsys⟩ := hd
  have hcurve : ∀ c i, ∃ l, range (T'.curve c i) = range (φ ∘ T.curve c l) := fun c i => by
    have hB : ∀ l, IsClosed (range (φ ∘ T.curve c l)) := fun l => by
      rw [range_comp]
      exact φ.toHomeomorph.isClosedMap _ (hcl c l).1
    have hBd : Pairwise (Disjoint on fun l => range (φ ∘ T.curve c l)) := fun a b hab => by
      show Disjoint (range (φ ∘ T.curve c a)) (range (φ ∘ T.curve c b))
      rw [range_comp, range_comp]
      exact (disjoint_image_iff φ.injective).2 (T.disjoint c hab)
    have e : (⋃ l, range (φ ∘ T.curve c l)) = T'.system c := by
      simp only [range_comp, ← image_iUnion]
      exact hsys c
    obtain ⟨l, hl⟩ := DiagramMoves.exists_subset_of_subset_iUnion hB hBd (hcl' c i).2
      (e.symm ▸ subset_iUnion (fun i => range (T'.curve c i)) i)
    obtain ⟨i', hi'⟩ := DiagramMoves.exists_subset_of_subset_iUnion
      (fun m => (hcl' c m).1) (hdj c)
      (s := range (φ ∘ T.curve c l))
      (by rw [range_comp]; exact (hcl c l).2.image φ φ.continuous.continuousOn)
      (by rw [show (⋃ m, range (T'.curve c m)) = T'.system c from rfl, ← e]
          exact subset_iUnion (fun m => range (φ ∘ T.curve c m)) l)
    obtain ⟨x, hx⟩ := (hcl' c i).2.nonempty
    obtain rfl : i = i' := by_contra fun ne => disjoint_left.1 (hdj c ne) hx (hi' (hl hx))
    exact ⟨l, hl.antisymm hi'⟩
  have hemb := fun c l => (T.isSmoothEmbedding c l).isEmbedding
  have hemb' := fun c l => (T'.isSmoothEmbedding c l).isEmbedding
  obtain ⟨⟨S', g', _, k', γ', _, _, _, _⟩, _, _⟩ := T'
  change k' = T.k at hk
  change T.genus = g' at hg
  subst hk hg
  obtain ⟨Φ, piece, hE, hL, hP, hu, hpre, htri, hp⟩ := h
  let P : Diffeomorph ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2))
      (S'.carrier × EuclideanSpace ℝ (Fin 2))
      (T.surface.carrier × EuclideanSpace ℝ (Fin 2)) ∞ :=
    φ.symm.prodCongr (Diffeomorph.refl (𝓡 2) (EuclideanSpace ℝ (Fin 2)) ∞)
  have hPimg : ∀ s : Set (EuclideanSpace ℝ (Fin 2)),
      P '' (univ ×ˢ s) = univ ×ˢ s := fun s => by
    ext ⟨x, w⟩
    refine ⟨fun ⟨q, hq, e⟩ => ⟨trivial, congrArg Prod.snd e ▸ hq.2⟩, fun hw => ?_⟩
    exact ⟨(φ x, w), ⟨trivial, hw.2⟩, Prod.ext (φ.symm_apply_apply x) rfl⟩
  have hPor : (S'.orientation.prod (Manifold.Orientation.euclidean 2)).Preserves
      (T.surface.orientation.prod (Manifold.Orientation.euclidean 2)) P :=
    Manifold.Orientation.Preserves.prodMap hφ.diffeomorph_symm
      (fun w => Manifold.Orientation.preservesAt_id _ w)
      (φ.symm.mdifferentiable (by simp)) mdifferentiable_id
  refine ⟨Φ ∘ P, piece, hE.comp P.toHomeomorph.isOpenEmbedding,
    fun p => IsLocalDiffeomorphAt.comp (𝓡 4) X.carrier (P.isLocalDiffeomorph p) (hL (P p)),
    fun p => Manifold.Orientation.PreservesAt.comp (hP (P p)) (hPor p)
      ((hL (P p)).mdifferentiableAt (by simp)) (P.mdifferentiable (by simp) p),
    hu, fun c => ?_, by rw [image_comp, hPimg, htri], fun c => ?_⟩
  · rw [preimage_comp, hpre c]
    ext ⟨x, w⟩
    exact ⟨fun hw => ⟨trivial, hw.2⟩, fun hw => ⟨trivial, hw.2⟩⟩
  obtain ⟨⟨f, e, hf, hfi, hfe, hfl, hel, hei, hb, hrel⟩, hh, hD⟩ := hp c
  refine ⟨⟨f, e ∘ P, hf, hfi, hfe, by rw [image_comp, hPimg]; exact hfl,
    fun q => IsLocalDiffeomorphAt.comp (𝓡 4) (EuclideanSpace ℝ (Fin 4))
      (P.isLocalDiffeomorph q.1) (hel ⟨P q.1, trivial, q.2.2⟩),
    hei.comp P.injective.injOn fun q hq => ⟨trivial, hq.2⟩,
    fun x w hw => hb (φ.symm x) w hw, fun x => hrel (φ.symm x)⟩, hh, fun i => ?_⟩
  obtain ⟨l, hl⟩ := hcurve c i
  obtain ⟨τ, hτ⟩ := exists_circle_reparam
    (φ.toHomeomorph.isEmbedding.comp (hemb c l)) (hemb' c i) hl
  obtain ⟨F, hF, hFr, hFb, hFc⟩ := hD l
  let τ' : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 := τ
  let G := Homeomorph.radialExtensionClosedBall τ'
  have hGn : ∀ z, ‖(G z : ℂ)‖ = ‖(z : ℂ)‖ := fun z => Homeomorph.norm_radialExtension τ' _
  refine ⟨F ∘ G, hF.comp G.isEmbedding, (range_comp_subset_range G F).trans hFr,
    fun z => (hFb (G z)).trans (by rw [hGn]), fun z u hz => ?_⟩
  have hGu : (G z : ℂ) = (τ u : ℂ) := by
    rw [Homeomorph.coe_radialExtensionClosedBall, hz]
    exact Homeomorph.radialExtension_of_mem_sphere τ' u
  refine (hFc (G z) (τ u) hGu).trans (congrArg Φ (Prod.ext ?_ rfl))
  exact (φ.symm_apply_apply _).symm.trans (congrArg φ.symm (hτ u))

end HandleCalculus.DiagramOfLaws

end
