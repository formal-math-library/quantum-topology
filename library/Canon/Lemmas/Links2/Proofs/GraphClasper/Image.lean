/-
Images of graph claspers: the constructions of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Clasper.DiffeomorphTransport
import Canon.Bridge.Proofs.Clasper.Models
import Canon.Lemmas.Clasper.IncidenceGraph
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Map
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Transport
import Canon.Published2.GraphClasper.Image

/-!
# Images of graph claspers

The proofs carry a graph clasper along a diffeomorphism (`Clasper.GraphClasper.mapDiffeomorph`),
along an open embedding (`Canon.GraphClasper.map`) and along a map that embeds an open set around
the clasper (`Canon.GraphClasper.transport`).  In each case the result is the official image
`Published2.GraphClasper.image`.  For the last construction the charts of the clasper should take
their values in the open set; `Clasper.IsAtlas.exists_isAtlas_subset` provides such charts.

## Main results

* `Published2.Links.GraphClasper.mapDiffeomorph_eq_image`: for diffeomorphisms.
* `Published2.Links.GraphClasper.exists_map_toOtherClasper_eq`: for open embeddings.
* `Published2.Links.GraphClasper.exists_transport_toOtherClasper_eqOn`: for maps that embed an open
  set around the clasper.
* `Published2.Links.GraphClasper.clasper_map_eq_image` and
  `Published2.Links.GraphClasper.clasper_transport_eq_image`: the official clasper of every clasper
  of the proofs goes to that of its image. -/

open Set Topology
open scoped Manifold ContDiff

namespace Published2.Links.GraphClasper

section Diffeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {γ : Set M} {γ' : Set M'}

/-- An orientation-preserving diffeomorphism embeds an open set around a graph clasper in the way
that its official image asks for. -/
theorem exists_isOpen_of_diffeomorph (G : Clasper.GraphClasper o γ) (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hor : o.Preserves o' Φ) (hγ : ∀ x, Φ x ∈ γ' ↔ x ∈ γ) :
    ∃ U : Set M, IsOpen U ∧ G.carrier ⊆ U ∧ ContMDiffOn I I' ∞ Φ U ∧ InjOn Φ U ∧
      ∀ x ∈ U, Φ x ∈ I'.interior M' ∧ o.PreservesAt o' Φ x ∧ (Φ x ∈ γ' ↔ x ∈ γ) := by
  refine ⟨I.interior M, I.isOpen_interior (n := ∞) (by simp), ?_, Φ.contMDiff.contMDiffOn,
    Φ.injective.injOn, fun x hx =>
      ⟨(Φ.preimage_interior (n := ∞) (by simp)).symm.subset hx, hor x, hγ x⟩⟩
  obtain ⟨ends, twist, χ, h⟩ := G.exists_atlas'
  rintro x hx
  obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 (h.iUnion_image_stdStar.symm.subset hx)
  exact (h.2.1 c p (Clasper.stdStar_subset_chartDomain c hp)).1

/-- **Images under diffeomorphisms.**  For an orientation-preserving diffeomorphism the image of a
graph clasper used in the proofs is the official one. -/
theorem mapDiffeomorph_eq_image (G : Clasper.GraphClasper o γ) (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hor : o.Preserves o' Φ) (hγ : ∀ x, Φ x ∈ γ' ↔ x ∈ γ) :
    G.mapDiffeomorph Φ hor hγ = Published2.GraphClasper.image G o' γ' Φ
      (exists_isOpen_of_diffeomorph G Φ hor hγ) := rfl

end Diffeomorph

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  {γ : Set M} {γ' : Set N} {f : M → N}

/-- A map that is a smooth embedding, preserving orientation, of an open set around a graph clasper
has there the properties that the official image of the clasper asks for. -/
theorem exists_isOpen_of_isOpenPush {G : Clasper.GraphClasper o γ} {U : Set M}
    (hf : Canon.IsOpenPush o.toOther o'.toOther U f) (hG : G.carrier ⊆ U)
    (hγ : ∀ x ∈ U, f x ∈ γ' ↔ x ∈ γ) :
    ∃ U : Set M, IsOpen U ∧ G.carrier ⊆ U ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U ∧ InjOn f U ∧
      ∀ x ∈ U, f x ∈ (𝓡 3).interior N ∧ o.PreservesAt o' f x ∧ (f x ∈ γ' ↔ x ∈ γ) :=
  ⟨U, hf.isOpen, hG, fun x hx => (hf.isLocalDiffeomorphAt x hx).contMDiffAt.contMDiffWithinAt,
    hf.injOn, fun x hx => ⟨BoundarylessManifold.isInteriorPoint,
      (o.preservesAt_iff_other o' f x).2 (hf.preservesOrientationAt x hx), hγ x hx⟩⟩

/-- An orientation-preserving smooth open embedding has the properties that the official image of a
graph clasper asks for. -/
theorem exists_isOpen_of_isOpenEmbedding (G : Clasper.GraphClasper o γ) (hf : IsOpenEmbedding f)
    (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (ho : Canon.IsOrientationPreserving o.toOther o'.toOther f)
    (hγ : ∀ x, f x ∈ γ' ↔ x ∈ γ) :
    ∃ U : Set M, IsOpen U ∧ G.carrier ⊆ U ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ f U ∧ InjOn f U ∧
      ∀ x ∈ U, f x ∈ (𝓡 3).interior N ∧ o.PreservesAt o' f x ∧ (f x ∈ γ' ↔ x ∈ γ) :=
  ⟨univ, isOpen_univ, subset_univ _, hs.contMDiffOn, hf.injective.injOn, fun x _ =>
    ⟨BoundarylessManifold.isInteriorPoint, (o.preserves_toOther_iff o' f).1 ho x, hγ x⟩⟩

variable {G : Clasper.GraphClasper o γ}
  {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
    Fin G.numEdges × Bool} {twist : Fin G.numEdges → Bool}
  {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}

/-- **Images under open embeddings.**  Let `f` be an orientation-preserving smooth open embedding of
oriented 3-manifolds and `G` an official graph clasper with an atlas `χ` of star charts.  The maps
`f ∘ χ` are an atlas for the official image of `G`, and the clasper of the proofs given by this
atlas is the image, in the sense of the proofs, of the one given by `χ`. -/
theorem exists_map_toOtherClasper_eq
    (h : Clasper.IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    (hf : IsOpenEmbedding f) (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (ho : Canon.IsOrientationPreserving o.toOther o'.toOther f) (hγ : ∀ x, f x ∈ γ' ↔ x ∈ γ) :
    let G' := Published2.GraphClasper.image G o' γ' f
      (exists_isOpen_of_isOpenEmbedding G hf hs ho hγ)
    ∃ h' : Clasper.IsAtlas o' γ' G'.leaf G'.diskLeaf G'.node G'.edge ends twist fun c => f ∘ χ c,
      (h.toOtherClasper Clasper.ModelBridge.forthModel).map hf hs ho =
        h'.toOtherClasper Clasper.ModelBridge.forthModel :=
  ⟨Published2.GraphClasper.isAtlas_comp h isOpen_univ (fun _ _ _ => mem_univ _) hs.contMDiffOn
    hf.injective.injOn fun x _ => ⟨BoundarylessManifold.isInteriorPoint,
      (o.preserves_toOther_iff o' f).1 ho x, hγ x⟩, rfl⟩

/-- **Images under maps defined near the clasper.**  Let `f` embed an open set `U` of an oriented
3-manifold smoothly, with its orientation, in another one, and let `G` be an official graph clasper
with an atlas `χ` of star charts that take their values in `U`.  The maps `f ∘ χ` are an atlas for
the official image of `G`.  The clasper of the proofs given by this atlas and the one that the
proofs carry along `f` have the same constituents, edges and incidences, and the same charts on the
models of the constituents and of the edges. -/
theorem exists_transport_toOtherClasper_eqOn
    (h : Clasper.IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) {U : Set M}
    (hf : Canon.IsOpenPush o.toOther o'.toOther U f)
    (hχ : ∀ c, ∀ p ∈ Clasper.chartDomain c, χ c p ∈ U) (hγ : ∀ x ∈ U, f x ∈ γ' ↔ x ∈ γ) :
    ∃ (hG : G.carrier ⊆ U) (hR : (h.toOtherClasper Clasper.ModelBridge.forthModel).region ⊆ U),
      let G' := Published2.GraphClasper.image G o' γ' f (exists_isOpen_of_isOpenPush hf hG hγ)
      ∃ h' : Clasper.IsAtlas o' γ' G'.leaf G'.diskLeaf G'.node G'.edge ends twist fun c => f ∘ χ c,
        let P := (h.toOtherClasper Clasper.ModelBridge.forthModel).transport hf hR
        let P' := h'.toOtherClasper Clasper.ModelBridge.forthModel
        P.endEquiv = P'.endEquiv ∧
          (∀ v, P.kind v = P'.kind v ∧
            EqOn (P.constituentChart v) (P'.constituentChart v) (P.kind v).region) ∧
          ∀ e, EqOn (P.edgeChart e) (P'.edgeChart e) Canon.Clasper.edgeRegion := by
  have hN : (⋃ c, χ c '' Clasper.chartDomain c) ⊆ U :=
    iUnion_subset fun c => image_subset_iff.2 (hχ c)
  have hR := (h.region_toOtherClasper_subset Clasper.ModelBridge.forthModel).trans hN
  refine ⟨fun x hx => ?_, hR, Published2.GraphClasper.isAtlas_comp h hf.isOpen hχ
    (fun x hx => (hf.isLocalDiffeomorphAt x hx).contMDiffAt.contMDiffWithinAt) hf.injOn
    fun x hx => ⟨BoundarylessManifold.isInteriorPoint,
      (o.preservesAt_iff_other o' f x).2 (hf.preservesOrientationAt x hx), hγ x hx⟩, rfl,
    fun v => ⟨rfl, fun p hp => ?_⟩, fun e p hp => ?_⟩
  · obtain ⟨c, p, hp, rfl⟩ := mem_iUnion.1 (h.iUnion_image_stdStar.symm.subset hx)
    exact hχ c p (Clasper.stdStar_subset_chartDomain c hp)
  · exact congrArg (fun q => f ((h.toOtherClasper _).constituentChart v q))
      (((h.toOtherClasper _).exists_squeeze_constituent hf hR v).choose_spec.2.2.1 p hp)
  · exact congrArg (fun q => f ((h.toOtherClasper _).edgeChart e q))
      (((h.toOtherClasper _).exists_squeeze_edgeChart hf hR e).choose_spec.2.2 p hp)

section Clasper

variable {P : Canon.GraphClasper o.toOther} {U : Set M} (m : Clasper.StarModel) {nl nd nn : ℕ}
  (g : Fin nl ⊕ Fin nd ⊕ Fin nn ≃ Fin P.numConstituents)
  (hg : ∀ c, P.kind (g c) = Clasper.kindOf c)

/-- The official clasper of a clasper of the proofs lies in the region of the latter. -/
theorem carrier_clasper_subset (hP : P.region ⊆ U) : (m.clasper P g hg).carrier ⊆ U := by
  rintro x hx
  obtain ⟨c, p, hp, rfl⟩ :=
    mem_iUnion.1 ((m.isAtlas_starChart P g hg).iUnion_image_stdStar.symm.subset hx)
  exact hP (m.image_starChart_subset P g hg c
    (mem_image_of_mem _ (Clasper.stdStar_subset_chartDomain c hp)))

/-- Let two claspers of the proofs have the same constituents, edges and incidences, and let a map
`f`, injective around the first of them, take the charts of the first to those of the second on the
models of the constituents and of the edges.  Then `f` takes the official clasper of the first to
that of the second. -/
theorem clasper_eq_image (hP : P.region ⊆ U) (hf : InjOn f U)
    {κ : Fin P.numConstituents → EuclideanSpace ℝ (Fin 3) → N}
    {ε : Fin P.numEdges → EuclideanSpace ℝ (Fin 3) → N} {h₁ h₂ h₃ h₄ h₅ h₆}
    (hκ : ∀ v, ∀ p ∈ (P.kind v).region, κ v p = f (P.constituentChart v p))
    (hε : ∀ e, ∀ p ∈ Canon.Clasper.edgeRegion, ε e p = f (P.edgeChart e p)) (h) :
    m.clasper (o := o')
        ⟨P.numConstituents, P.numEdges, P.kind, P.endEquiv, κ, ε, h₁, h₂, h₃, h₄, h₅, h₆⟩ g hg =
      Published2.GraphClasper.image (m.clasper P g hg) o' ∅ f h := by
  set P' : Canon.GraphClasper o'.toOther :=
    ⟨P.numConstituents, P.numEdges, P.kind, P.endEquiv, κ, ε, h₁, h₂, h₃, h₄, h₅, h₆⟩
  have hr (x : Σ v, Fin (P.kind v).numEnds) :
      Clasper.StarModel.reversalAt P' x = Clasper.StarModel.reversalAt P x := by
    have h {p q : Bool → Prop} (hp : ∃ s, p s) (hq : ∃ s, q s) (e : p = q) :
        hp.choose = hq.choose := by
      subst e
      rfl
    refine h _ _ (funext fun s => propext (forall₂_congr fun r hr => ?_))
    have h1 : (P.kind x.1).turn x.2 r ∈ (P.kind x.1).region := P.turn_model_mem _ _ (.inr hr)
    have h2 : Canon.Clasper.edgeTurn (P.endEquiv x).2 (Canon.Clasper.joinMap s r) ∈
        Canon.Clasper.edgeRegion :=
      mem_iUnion.2 ⟨_, mem_image_of_mem _ (by
        obtain ⟨⟨h3, h4⟩, h5⟩ := Clasper.joinMap_mem_joint s hr
        exact ⟨⟨by linarith, h4⟩, h5⟩)⟩
    exact (Eq.congr (hκ _ _ h1) (hε _ _ h2)).trans
      (hf.eq_iff (hP (.inl (mem_iUnion.2 ⟨_, mem_image_of_mem _ h1⟩)))
        (hP (.inr (mem_iUnion.2 ⟨_, mem_image_of_mem _ h2⟩))))
  have he : Clasper.StarModel.edgeData P' = Clasper.StarModel.edgeData P :=
    funext₂ fun _ _ => Prod.ext rfl (hr _)
  have H {S : Set (ℝ × ℂ)} (c) (hS : S ⊆ Clasper.chartDomain c) :
      m.starChart P' g c '' S = f '' (m.starChart P g c '' S) := by
    rw [image_image]
    refine image_congr fun p hp => ?_
    have hp := hS hp
    rw [← Clasper.StarModel.starDomain_eq P g hg] at hp
    obtain hA | ⟨j, q, hq, rfl⟩ := m.mem_body_or_box hp
    · exact (m.chart_of_mem (P := P') hA).trans
        ((hκ _ _ (m.mapsTo_bodyMap _ hA)).trans (congrArg f (m.chart_of_mem hA)).symm)
    · refine (m.chart_slotRot (P := P') _ j hq).trans
        (Eq.trans ?_ (congrArg f (m.chart_slotRot _ j hq)).symm)
      rw [Clasper.StarModel.boxPoint, he]
      exact hε _ _ (m.mapsTo_endMap _ _ hq)
  have K {l l' : Fin nl → Set N} {d d' : Fin nd → Set N} {v v' : Fin nn → Set N}
      {e e' : Fin P.numEdges → Set N} (h h') (hl : l = l') (hd : d = d') (hv : v = v')
      (he : e = e') : (⟨nl, nd, nn, _, l, d, v, e, h⟩ : Clasper.GraphClasper o' ∅) =
        ⟨nl, nd, nn, _, l', d', v', e', h'⟩ := by
    subst hl hd hv he
    rfl
  exact K _ _ (funext fun l => H (.inl l) (Clasper.stdPiece_subset_chartDomain (.inl l)))
    (funext fun d => H (.inr (.inl d)) (Clasper.stdPiece_subset_chartDomain (.inr (.inl d))))
    (funext fun v => H (.inr (.inr v)) (Clasper.stdPiece_subset_chartDomain (.inr (.inr v))))
    (funext fun e => H _ (Clasper.slotRot_image_stdBand_subset_chartDomain _))

/-- **Open embeddings of the claspers of the proofs.**  The official clasper of the image of a
clasper of the proofs is the official image of its official clasper. -/
theorem clasper_map_eq_image (hf : IsOpenEmbedding f) (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (ho : Canon.IsOrientationPreserving o.toOther o'.toOther f) :
    m.clasper (P.map hf hs ho) g hg = Published2.GraphClasper.image (m.clasper P g hg) o' ∅ f
      (exists_isOpen_of_isOpenEmbedding _ hf hs ho fun _ => Iff.rfl) :=
  clasper_eq_image m g hg (subset_univ _) hf.injective.injOn (fun _ _ _ => rfl) (fun _ _ _ => rfl) _

/-- **Maps defined near the claspers of the proofs.**  The official clasper of a clasper of the
proofs that is carried along a map embedding an open set around it is the official image of its
official clasper. -/
theorem clasper_transport_eq_image (hf : Canon.IsOpenPush o.toOther o'.toOther U f)
    (hP : P.region ⊆ U) : m.clasper (P.transport hf hP) g hg =
      Published2.GraphClasper.image (m.clasper P g hg) o' ∅ f
        (exists_isOpen_of_isOpenPush hf (carrier_clasper_subset m g hg hP) fun _ _ => Iff.rfl) :=
  clasper_eq_image m g hg hP hf.injOn
    (fun v p hp => congrArg (fun q => f (P.constituentChart v q))
      ((P.exists_squeeze_constituent hf hP v).choose_spec.2.2.1 p hp))
    (fun e p hp => congrArg (fun q => f (P.edgeChart e q))
      ((P.exists_squeeze_edgeChart hf hP e).choose_spec.2.2 p hp)) _

end Clasper

end Published2.Links.GraphClasper
