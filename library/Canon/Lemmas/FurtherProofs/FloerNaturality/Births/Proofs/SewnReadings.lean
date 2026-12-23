/-
Complete systems of handlebodies, read on Riemann surfaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CompleteSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CoordinatesOver
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ExchangeSystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SewnBase

/-!
# Complete systems, read on Riemann surfaces

A Riemann surface, sewn to a torus, is read on a based surface with a handle whose base reads the
old surface: the coordinate circles of the torus are the circle of the handle and a dual circle.
Complete systems of handlebodies on the base give complete systems on the sewn surface.

## Main definitions

* `FurtherProofs.FloerNaturality.Body.IsReadBy`: circles on a Riemann surface that are a complete
  system of a handlebody.

## Main results

* `FurtherProofs.FloerNaturality.exists_cut_of_isSystem`: a system of circles on a Riemann surface
  can be cut along each of them;
* `FurtherProofs.FloerNaturality.Body.IsReadBy.add`: complete systems on a sewn surface;
* `FurtherProofs.FloerNaturality.exists_sewnReading`,
  `FurtherProofs.FloerNaturality.exists_isReadBy_snoc`: a sewn surface, read over a given base;
* `FurtherProofs.FloerNaturality.exists_isReadBy_modelDiagram`: the sewn surface of a diagram.
-/

open Set Function Filter Topology Metric Canon HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface} {n : ℕ}

namespace Body

/-- The order of the circles of a system does not matter. -/
theorem IsOfSystem.comp_equiv {V : Body F} {a : Fin n → SimpleClosedCurve (𝓡 2) F}
    (h : V.IsOfSystem a) (τ : Fin n ≃ Fin n) : V.IsOfSystem (a ∘ τ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun i j hij => h1 (τ.injective.ne hij), fun i => h2 _, ?_, h4, fun i => h5 _,
    fun W hW hb => h6 W hW fun i => τ.apply_symm_apply i ▸ hb (τ.symm i)⟩
  have e : ⋃ i, ((a ∘ τ) i).range = ⋃ i, (a i).range :=
    τ.surjective.iUnion_comp fun i => (a i).range
  rwa [e]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The circles `γ` on a surface that is read on `F` by `d` are a complete system of the body. -/
def IsReadBy (V : Body F) (d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) (γ : Fin n → Circle → S) : Prop :=
  ∃ a : Fin n → SimpleClosedCurve (𝓡 2) F, V.IsCompleteSystem a ∧
    ∀ i, (a i).range = d '' range (γ i)

variable {V : Body F} {d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {γ : Fin n → Circle → S}

/-- Diffeomorphisms carry complete systems along. -/
theorem IsReadBy.map (h : V.IsReadBy d γ) (g : Diffeo F F') :
    Body.IsReadBy (V.map g.loops) (d.trans g.toDiffeomorph) γ := by
  obtain ⟨a, ha, hr⟩ := h
  refine ⟨fun i => (a i).mapDiffeomorph g.toDiffeomorph,
    ha.map g fun i => ((a i).range_mapDiffeomorph _).symm, fun i => ?_⟩
  rw [SimpleClosedCurve.range_mapDiffeomorph, hr, ← image_comp]
  rfl

end Body

/-- A reading, carried along by a diffeomorphism. -/
theorem BasedSurface.IsReadOn.trans {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {w : S} {d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hd : F.IsReadOn w d)
    (g : Diffeo F F') : F'.IsReadOn w (d.trans g.toDiffeomorph) where
  map_point := (congrArg g hd.map_point).trans g.map_point
  exists_preserves := by
    have : IsManifold 𝓘(ℝ, ℂ) ∞ S := RiemannSurface.isManifold_real
    obtain ⟨o, ho, h⟩ := hd.exists_preserves
    exact ⟨o, ho, (o.preserves_toOther_iff (.ofOther F'.surface.orientation) _).1
      (g.isOrientationPreserving.comp ((o.preserves_toOther_iff (.ofOther F.surface.orientation)
        _).2 h) (g.toDiffeomorph.contMDiff.mdifferentiable (by simp))
        (d.contMDiff.mdifferentiable (by simp)))⟩

section Reading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [Nonempty S]

/-- An embedded circle, read on a based surface. -/
theorem exists_range_eq_image (d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) {c : Circle → S}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, γ.range = d '' range c := by
  let C : MinusParity.Target := { Surface := S }
  refine ⟨MinusParity.circleCurve (C := C) d.symm hc, ?_⟩
  rw [← MinusParity.image_range_circleCurve (C := C) d.symm hc, ← image_comp]
  exact (image_id' _).symm.trans (image_congr fun x _ => (d.apply_symm_apply x).symm)

variable {w : S} {γ : Fin n → Circle → S} {d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}

/-- A system of circles can be cut along each of them. -/
theorem exists_cut_of_isSystem (hγ : MOV.IsSystem {w} γ) (hw : d w = F.point) (i : Fin n) :
    ∃ K : Cut F, K.curve.range = d '' range (γ i) := by
  have hc : F.IsCircleSystem (range fun i => d '' range (γ i)) := by
    refine ⟨finite_range _, forall_mem_range.2 fun i =>
      exists_range_eq_image d (hγ.isSmoothEmbedding i), ?_, forall_mem_range.2 fun i => ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
      exact disjoint_image_of_injective d.injective (hγ.disjoint fun h => hij (by rw [h]))
    · rintro ⟨x, hx, h⟩
      exact disjoint_left.1 (hγ.disjoint_avoid i) hx (d.injective (h.trans hw.symm))
    · have h : (⋃₀ range fun i => d '' range (γ i))ᶜ = d '' (⋃ i, range (γ i))ᶜ := by
        rw [sUnion_range, ← image_iUnion]
        exact (image_compl_eq d.bijective).symm
      rw [h]
      refine ⟨⟨d w, w, fun h => ?_, rfl⟩,
        hγ.isPreconnected_compl.image _ d.continuous.continuousOn⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hγ.disjoint_avoid i) hi rfl
  exact hc.exists_cut ⟨i, rfl⟩

end Reading

section Sewn

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {c : BoundaryCoordinates S 1} (hc : (c.coord 0).target = ball 0 4)
  {d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} {K : Cut F'}
  {β : Diffeo F K.base} (hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x)))
  {ε : Circle → AngleTorus} (hε : Disjoint (torusCoordinates.coord 0).source (range ε))
  (hK : K.curve.range = d' '' (newMap c '' range ε))
include hc hβ hε hK

/-- **Complete systems on the sewn surface**: the old circles and the rim of the new handle. -/
theorem Body.IsReadBy.add (b : Option K.Dual) {X : Body F} {γ : Fin n → Circle → S}
    (hX : X.IsReadBy d γ) {δ : Circle → AngleTorus}
    (hδ : Disjoint (torusCoordinates.coord 0).source (range δ))
    (hb : (K.rim b).range = d' '' (newMap c '' range δ)) (hγ : ∀ i t, γ i t ∉ (c.coord 0).source)
    (he : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (oldMap c ∘ γ i)) :
    Body.IsReadBy (Cut.add b (X.map β.loops)) d' (Fin.snoc (fun i => oldMap c ∘ γ i)
      (newMap c ∘ δ) : Fin (n + 1) → Circle → ModelSurface c) := by
  have : CompactSpace (ModelSurface c) := d'.symm.toHomeomorph.compactSpace
  obtain ⟨a, ha, hr⟩ := hX
  choose α hα using fun i => exists_range_eq_image d' (he i)
  have hold : ∀ i t, γ i t ∈ (oldMap c).source := fun i t => by
    rw [oldMap_source]
    exact notMem_small_disc c (hγ i t)
  have hoff : ∀ {ε : Circle → AngleTorus}, Disjoint (torusCoordinates.coord 0).source (range ε) →
      ∀ i, Disjoint (α i).range (d' '' (newMap c '' range ε)) := by
    intro ε hε i
    rw [hα]
    refine disjoint_image_of_injective d'.injective (disjoint_left.2 ?_)
    rintro _ ⟨t, rfl⟩
    exact oldMap_notMem_newMap_image c (hold i t) hε hc
  have ha' := ha.map β (a' := fun i => (a i).mapDiffeomorph β.toDiffeomorph)
    fun i => ((a i).range_mapDiffeomorph _).symm
  have hsys := K.isOfSystem_add b ha'.isOfSystem (a' := α) (fun i => by
    rw [hK, hb]
    exact disjoint_union_right.2 ⟨hoff hε i, hoff hδ i⟩) fun i => by
    rw [SimpleClosedCurve.range_mapDiffeomorph, hα, hr, ← range_comp, ← range_comp, ← range_comp,
      ← range_comp]
    exact congrArg range (funext fun t => (hβ _ (hγ i t)).symm)
  refine ⟨_, ⟨n.succ_pos, K.isOfType_succ ha'.isOfType, hsys.comp_equiv (finRotate (n + 1))⟩,
    fun i => ?_⟩
  induction i using Fin.lastCases with
  | last =>
    rw [comp_apply, finRotate_last, Fin.cons_zero, hb, Fin.snoc_last, range_comp]
  | cast i =>
    rw [comp_apply, finRotate_of_lt (by simp), Fin.snoc_castSucc, ← hα]
    rfl

end Sewn

section Sewn

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {c : BoundaryCoordinates S 1} (hc : (c.coord 0).target = ball 0 4) {w : S}
  (hw : w ∉ (c.coord 0).source) {K : Cut F} (e : K.Dual)
  {d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ K.base} (hd : K.base.IsReadOn w d)

variable {d₀ : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} (hd₀ : F'.IsReadOn (oldMap c w) d₀)
  {δ δ' : Circle → AngleTorus}
  (hδ : δ = torusLower ∧ δ' = torusUpper ∨ δ = torusUpper ∧ δ' = torusLower)
include hc hw hd hd₀ hδ

/-- **The sewn surface, read over a given base**: the coordinate circles of the torus, in either
order, are the circle of a cut and a dual circle. -/
theorem exists_sewnReading :
    ∃ (d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) (k : Diffeo K.base K.base),
      k.loops = MonoidHom.id _ ∧ F.IsReadOn (oldMap c w) d' ∧
      K.curve.range = d' '' (newMap c '' range δ) ∧ e.curve.range = d' '' (newMap c '' range δ') ∧
      ∀ x ∉ (c.coord 0).source, k (d x) = K.cap.toFun (d' (oldMap c x)) := by
  obtain ⟨K₀, e₀, hK₀, he₀⟩ : ∃ (K₀ : Cut F') (e₀ : K₀.Dual),
      K₀.curve.range = d₀ '' (newMap c '' range δ) ∧
        e₀.curve.range = d₀ '' (newMap c '' range δ') := by
    obtain ⟨K₁, hK₁⟩ := Cut.exists_torusLower hc hw hd₀
    obtain ⟨e₁, he₁⟩ := Cut.exists_dual_torusUpper hc hw hd₀ hK₁
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hδ
    · exact ⟨K₁, e₁, hK₁, he₁⟩
    · obtain ⟨K₂, e₂, h, h'⟩ := e₁.exists_cut
      exact ⟨K₂, e₂, h ▸ he₁, h' ▸ hK₁⟩
  have hU : range δ ∪ range δ' = range torusLower ∪ range torusUpper := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hδ
    exacts [rfl, union_comm _ _]
  obtain ⟨β, hβ⟩ := exists_sewnBase_of_dual hc hw hd₀ e₀
    (by rw [hK₀, he₀, ← image_union, ← image_union, hU]) hd
  obtain ⟨g, k, hk, hg, he⟩ := Cut.exists_induces_loops e₀ e β.symm
  refine ⟨d₀.trans g.toDiffeomorph, β.trans k, ?_, hd₀.trans g, ?_, ?_, fun x hx => ?_⟩
  · rw [BasedSurface.Diffeo.loops_trans, hk, β.loops_symm_comp]
  · rw [← hg.image_curve, hK₀, ← image_comp]
    rfl
  · rw [← he, he₀, ← image_comp]
    rfl
  · refine (congrArg k (hβ x hx)).trans (hg.apply_toFun _ ?_)
    rw [hK₀]
    rintro ⟨y, hy, h⟩
    refine oldMap_notMem_newMap_image c (T := range δ) ?_ ?_ hc (d₀.injective h ▸ hy)
    · rw [oldMap_source]
      exact notMem_small_disc c hx
    · obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ := hδ
      exacts [disjoint_torusCoord_source.1, disjoint_torusCoord_source.2]

/-- **Complete systems on the sewn surface, read over a given base**: the circles of the torus, in
either order, are the rims of one more handle. -/
theorem exists_isReadBy_snoc :
    ∃ d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F, F.IsReadOn (oldMap c w) d' ∧
      K.curve.range = d' '' (newMap c '' range δ) ∧ e.curve.range = d' '' (newMap c '' range δ') ∧
      ∀ {X : Body K.base} {n : ℕ} {γ : Fin n → Circle → S}, X.IsReadBy d γ →
        (∀ i t, γ i t ∉ (c.coord 0).source) →
        (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (oldMap c ∘ γ i)) →
        Body.IsReadBy (K.addCut X) d' (Fin.snoc (fun i => oldMap c ∘ γ i) (newMap c ∘ δ) :
          Fin (n + 1) → Circle → ModelSurface c) ∧
        Body.IsReadBy (K.addDual e X) d' (Fin.snoc (fun i => oldMap c ∘ γ i) (newMap c ∘ δ') :
          Fin (n + 1) → Circle → ModelSurface c) := by
  obtain ⟨d', k, hk, hd', hK, he, h⟩ := exists_sewnReading hc hw e hd hd₀ hδ
  obtain ⟨hl, hu⟩ : Disjoint (torusCoordinates.coord 0).source (range δ) ∧
      Disjoint (torusCoordinates.coord 0).source (range δ') := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hδ
    exacts [disjoint_torusCoord_source, disjoint_torusCoord_source.symm]
  refine ⟨d', hd', hK, he, fun {X n γ} hX hγ hγ' => ?_⟩
  have hback : X.map k.loops = X := by rw [hk, Subgroup.map_id]
  have h1 := hX.add hc h hl hK none hl hK hγ hγ'
  have h2 := hX.add hc h hl hK (some e) hu he hγ hγ'
  rw [hback] at h1 h2
  exact ⟨(K.addCut_eq_add X).symm ▸ h1, h2⟩

end Sewn

/-- **The sewn surface of a diagram** reads one more handle with two dual circles. -/
theorem exists_isReadBy_modelDiagram {E : PointedDiagram} {m : Fin E.k}
    {c : BoundaryCoordinates E.Surface 1} (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper ∪ range E.w))
    {K : Cut F} (e : K.Dual) {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ K.base}
    (hd : K.base.IsReadOn (E.w m) d) :
    ∃ d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F,
      F.IsReadOn (oldMap c (E.w m)) d' ∧
      K.curve.range = d' '' (newMap c '' range torusLower) ∧
      e.curve.range = d' '' (newMap c '' range torusUpper) ∧
      (∀ {X : Body K.base}, X.IsReadBy d E.lower →
        Body.IsReadBy (K.addCut X) d' (modelDiagram E c hc hdis).lower) ∧
      ∀ {Y : Body K.base}, Y.IsReadBy d E.upper →
        Body.IsReadBy (K.addDual e Y) d' (modelDiagram E c hc hdis).upper := by
  obtain ⟨hl, hu, hw⟩ := notMem_coord_source E c hdis
  let E' := modelDiagram E c hc hdis
  have : CompactSpace (ModelSurface c) := inferInstanceAs (CompactSpace E'.Surface)
  have : ConnectedSpace (ModelSurface c) := inferInstanceAs (ConnectedSpace E'.Surface)
  obtain ⟨F', d₀, hd₀⟩ := BasedSurface.exists_isReadOn (S := ModelSurface c) (oldMap c (E.w m))
  obtain ⟨d', hd', hK, he, h⟩ := exists_isReadBy_snoc hc (hw m) e hd hd₀ (.inl ⟨rfl, rfl⟩)
  exact ⟨d', hd', hK, he,
    fun hX => (h hX hl fun i => Fin.snoc_castSucc (α := fun _ => Circle → ModelSurface c)
      (newMap c ∘ torusLower) (fun i => oldMap c ∘ E.lower i) i ▸
        E'.lower_isSmoothEmbedding i.castSucc).1,
    fun hY => (h hY hu fun i => Fin.snoc_castSucc (α := fun _ => Circle → ModelSurface c)
      (newMap c ∘ torusUpper) (fun i => oldMap c ∘ E.upper i) i ▸
        E'.upper_isSmoothEmbedding i.castSucc).2⟩

end FurtherProofs.FloerNaturality
