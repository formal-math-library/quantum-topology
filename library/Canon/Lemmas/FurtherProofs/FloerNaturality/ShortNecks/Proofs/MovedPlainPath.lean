/-
Plain paths over another surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.CarriedPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.ProductCoefficients
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MovedGluing
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlainCurve
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlainData
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.SewnDiffeomorph

/-!
# Plain paths over another surface

Let two surfaces with a neck be identified by a map that carries one neck to the other and is the
identity on the torus.  A plain path over the second surface becomes a path over the first one: a
product on the tuples with one point on the torus, and the complex structure of the second surface
on the other tuples.

## Main definitions

* `FurtherProofs.FloerNaturality.IsSewn`: maps of the surfaces with a torus.

## Main results

* `FurtherProofs.FloerNaturality.isScaledProduct_pullbackPath`: the products.
* `FurtherProofs.FloerNaturality.plainPath_map_apply`: the other tuples.
-/

open Set Metric Function Filter FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality
open HeegaardFloer SymmetricProductSpace FloerAnalysis.Scaling HeegaardFloer.ModuliTransport
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

section Sewn

variable {S S₀ S₁ : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S₀] [ChartedSpace ℂ S₀] [RiemannSurface S₀] [TopologicalSpace S₁]
  [ChartedSpace ℂ S₁] [RiemannSurface S₁] {c : BoundaryCoordinates S 1}
  {c₀ : BoundaryCoordinates S₀ 1} {c₁ : BoundaryCoordinates S₁ 1}

/-- The map `σ` of the surfaces with a torus is the identity on the torus and the map `z` on the old
points in `O`. -/
structure IsSewn (c₀ : BoundaryCoordinates S₀ 1) (c₁ : BoundaryCoordinates S₁ 1) (O : Set S₀)
    (z : S₀ → S₁) (σ : ModelSurface c₀ → ModelSurface c₁) : Prop where
  new : ∀ e ∈ (newMap c₀).source, σ (newMap c₀ e) = newMap c₁ e
  old : ∀ a ∈ O, σ (oldMap c₀ a) = oldMap c₁ (z a)

/-- The map between the images of two such maps. -/
theorem IsSewn.symm_trans {O : Set S} {z₀ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₀}
    {z₁ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S₁}
    {σ₀ : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface c₀}
    {σ₁ : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface c₁} (h₀ : IsSewn c c₀ O z₀ σ₀)
    (h₁ : IsSewn c c₁ O z₁ σ₁) (hc : (c.coord 0).target = ball 0 4)
    (hc₀ : (c₀.coord 0).target = ball 0 4) :
    IsSewn c₀ c₁ (z₀.symm ⁻¹' O) (z₀.symm.trans z₁) (σ₀.symm.trans σ₁) := by
  refine ⟨fun e he => ?_, fun a ha => ?_⟩
  · have he' : e ∈ (newMap c).source := by rwa [newMap_source c hc, ← newMap_source c₀ hc₀]
    exact (congrArg σ₁ ((congrArg σ₀.symm (h₀.new e he').symm).trans
      (σ₀.symm_apply_apply _))).trans (h₁.new e he')
  · have h2 := (congrArg σ₀.symm (h₀.old _ ha).symm).trans (σ₀.symm_apply_apply _)
    rw [z₀.apply_symm_apply] at h2
    exact (congrArg σ₁ h2).trans (h₁.old _ ha)

end Sewn

variable {D : PointedDiagram} {A : AnalyticData D} {Z₀ Z₁ : MarkedSurface D.Surface}
  {N₀ : NeckPlace (markedDiagram D Z₀)} {N₁ : NeckPlace (markedDiagram D Z₁)} {l₀ l₁ : ℝ}
  {c₀ : BoundaryCoordinates Z₀.Carrier 1} {c₁ : BoundaryCoordinates Z₁.Carrier 1}
  {z : Z₀.Carrier ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Z₁.Carrier}
  {σ : ModelSurface c₀ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ModelSurface c₁}
  (hc₀ : IsShrunkCoordinate c₀ N₀.coord l₀) (hl₀ : 16 * l₀ ≤ 1)
  (hc₁ : IsShrunkCoordinate c₁ N₁.coord l₁) (hl₁ : 16 * l₁ ≤ 1)
  (hz : IsMatched N₀.coord N₁.coord z) {O : Set Z₀.Carrier} (hO : IsOpen O)
  (hσ : IsSewn c₀ c₁ O z σ)
  {J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z₁.Carrier D.d)}
  (hJ : (markedData Z₁ A).IsPath J₁) {χ : AngleTorus → ℝ} (hχ : ∀ e, χ e ∈ Icc (0 : ℝ) 1)
  (hJI : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ N₁.discTuples, ∀ v : Fin D.d → ℂ, J₁ s x v = Complex.I • v)
  {W : Set (SymmetricProductSpace Z₀.Carrier D.d)}
  {M K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace Z₀.Carrier D.d)}
  (hMK : CarriesPaths W M K J₁ z)
  {Φ : SymmetricProductSpace (ModelSurface c₀) (D.d + 1) ≃ₘ^∞⟮𝓘(ℝ, Fin (D.d + 1) → ℂ),
    𝓘(ℝ, Fin (D.d + 1) → ℂ)⟯ SymmetricProductSpace (ModelSurface c₁) (D.d + 1)}

include hc₀ hl₀ hc₁ hl₁ hz hO hσ hJ hχ hJI hMK in
/-- A plain path over another surface, pulled back, is a product at a tuple. -/
theorem pullbackPath_plainPath {x : SymmetricProductSpace Z₀.Carrier D.d} {e : ModelSurface c₀}
    (hxO : ∀ a ∈ points x, a ∈ O) (hxW : x ∉ W) (hx : x ∉ repeatedTuples Z₀.Carrier D.d)
    (hp : N₀.IsSplitTuple (.refl (ModelSurface c₀)) (1 / 2) (x, e)) (he : e ∈ (newMap c₀).target)
    (hr : glueTuple (.refl (ModelSurface c₀)) (x, e) ∉ repeatedTuples (ModelSurface c₀) (D.d + 1))
    (hΦ : Φ =ᶠ[𝓝 (glueTuple (.refl (ModelSurface c₀)) (x, e))] SymmetricProductSpace.map σ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsUnit (endAt (blendSum (1 - torusFunction c₀ χ e) M M K M M) s x) ∧
      ∀ (ξ : Fin D.d → ℂ) (τ : ℂ), pullbackPath Φ (N₁.plainPath χ J₁ (.refl (ModelSurface c₁))) s
        (glueTuple (.refl (ModelSurface c₀)) (x, e))
          (glueDeriv (.refl (ModelSurface c₀)) (x, e) (ξ, τ)) =
        glueDeriv (.refl (ModelSurface c₀)) (x, e)
          (blendPath (1 - torusFunction c₀ χ e) M M K M M s x ξ, Complex.I * τ) := by
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (newMap c₀).source, newMap c₀ y = e :=
    ⟨_, (newMap c₀).map_target he, (newMap c₀).right_inv he⟩
  have hy₁ : y ∈ (newMap c₁).source := by
    rwa [newMap_source c₁ hc₁.target, ← newMap_source c₀ hc₀.target]
  have hσy := hσ.new y hy
  have hχ₀ : torusFunction c₀ χ (newMap c₀ y) = χ y := by
    rw [torusFunction, if_pos he, (newMap c₀).left_inv hy]
  have hχ₁ : torusFunction c₁ χ (newMap c₁ y) = χ y := by
    rw [torusFunction, if_pos ((newMap c₁).map_source hy₁), (newMap c₁).left_inv hy₁]
  have hp₁ : N₁.IsSplitTuple (.refl (ModelSurface c₁)) (1 / 2)
      (SymmetricProductSpace.map z x, σ (newMap c₀ y)) := by
    refine ⟨fun a ha h => ?_, ⟨_, Or.inl ((newMap c₁).map_source hy₁), hσy.symm⟩⟩
    rw [points_map, Multiset.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    have h1 := hz.symm.mem_source _ h.1
    rw [z.symm_apply_apply] at h1
    exact hp.1 b hb ⟨h1, (hz.coord_eq b h1) ▸ h.2⟩
  have hu := isUnit_scaling (markedData Z₁ A).diagonal_subset (markedData Z₁ A).isInvariantI_metric
    hJ hs (hχ y) (SymmetricProductSpace.map z x)
  rw [hχ₀]
  have h₀ : MDifferentiableAt ((𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ)
      (glueTuple (.refl (ModelSurface c₀))) (x, newMap c₀ y) :=
    mdifferentiableAt_glueTuple (D := markedDiagram D Z₀) hc₀
      (isNeckMarking_refl (D := markedDiagram D Z₀) c₀) (by linarith) (by norm_num) hp
  have h₁ : MDifferentiableAt ((𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin (D.d + 1) → ℂ)
      (glueTuple (.refl (ModelSurface c₁))) (SymmetricProductSpace.map z x, σ (newMap c₀ y)) :=
    mdifferentiableAt_glueTuple (D := markedDiagram D Z₁) hc₁
      (isNeckMarking_refl (D := markedDiagram D Z₁) c₁) (by linarith) (by norm_num) hp₁
  have h₂ : ∀ τ : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ (newMap c₀ y) (Complex.I * τ : ℂ)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ (newMap c₀ y) τ) := fun τ => by
    have h1 : σ =ᶠ[𝓝 (newMap c₀ y)] (newMap c₀).symm ≫ₕ newMap c₁ := by
      filter_upwards [(newMap c₀).open_target.mem_nhds he] with q hq
      exact (congrArg σ ((newMap c₀).right_inv hq).symm).trans
        (hσ.new _ ((newMap c₀).map_target hq))
    rw [h1.mfderiv_eq]
    refine mfderiv_mul_I ((newMap c₀).symm ≫ₕ newMap c₁) ?_ ⟨he, ?_⟩ τ
    · exact (contMDiffOn_newMap c₁).1.comp ((contMDiffOn_newMap c₀).2.mono fun _ h => h.1)
        fun _ h => h.2
    · show (newMap c₀).symm (newMap c₀ y) ∈ (newMap c₁).source
      rwa [(newMap c₀).left_inv hy]
  have h₃ : ∀ (ξ : Fin D.d → ℂ) (τ : ℂ), N₁.plainPath χ J₁ (.refl (ModelSurface c₁)) s
      (glueTuple (.refl (ModelSurface c₁)) (SymmetricProductSpace.map z x, σ (newMap c₀ y)))
        (glueDeriv (.refl (ModelSurface c₁)) (SymmetricProductSpace.map z x, σ (newMap c₀ y))
          (ξ, τ)) =
      glueDeriv (.refl (ModelSurface c₁)) (SymmetricProductSpace.map z x, σ (newMap c₀ y))
        (scaleToI (χ y) (modelMap (J₁ s (SymmetricProductSpace.map z x))) ξ, Complex.I * τ) := by
    intro ξ τ
    have h1 := N₁.plainPath_apply (D := markedDiagram D Z₁) (χ := χ) hc₁
      (isNeckMarking_refl (D := markedDiagram D Z₁) c₁) (hJI s hs) (by linarith) le_rfl hp₁ ξ τ
    rwa [show torusFunction c₁ χ ((MarkedSurface.refl (ModelSurface c₁)).map.symm
      (SymmetricProductSpace.map z x, σ (newMap c₀ y)).2) = χ y from
        (congrArg (torusFunction c₁ χ) hσy).trans hχ₁] at h1
  exact pullbackPath_apply_glueDeriv (S₀ := Z₀.Carrier) (S₁ := Z₁.Carrier) (d := D.d) (c₀ := c₀)
    (c₁ := c₁) (z := z) (σ := σ) (Y₀ := .refl (ModelSurface c₀)) (Y₁ := .refl (ModelSurface c₁))
    hO hσ.old hxO hx hr h₀ h₁ hΦ h₂ (ContinuousLinearMap.ext fun v => hJ.1.1 s hs _ v) hu.1 hu.2
    (fun v => (hMK s x hxW v).1) (fun v => (hMK s x hxW v).2) h₃

include hc₀ hc₁ hl₁ hz hσ in
/-- Where a plain path over another surface is the complex structure. -/
theorem plainPath_map_apply (hON : (N₀.coord.coord 0).sourceᶜ ⊆ O)
    (hχ₀ : ∀ e, χ e ≠ 0 → e ∉ (torusCoordinates.coord 0).source) {s : ℝ}
    (hJs : ∀ x, (∃ a ∈ points x, a ∈ (N₁.coord.coord 0).source) → ∀ v : Fin D.d → ℂ,
      J₁ s x v = Complex.I • v) {y : SymmetricProductSpace (ModelSurface c₀) (D.d + 1)}
    (hy : ∀ x : SymmetricProductSpace Z₀.Carrier D.d,
      (∀ a ∈ points x, a ∉ (N₀.coord.coord 0).source) → ∀ e ∈ torusCore c₀,
        glueTuple (.refl (ModelSurface c₀)) (x, e) = y → ∀ v : Fin D.d → ℂ,
          J₁ s (SymmetricProductSpace.map z x) v = Complex.I • v) (v : Fin (D.d + 1) → ℂ) :
    N₁.plainPath χ J₁ (.refl (ModelSurface c₁)) s (SymmetricProductSpace.map σ y) v =
      Complex.I • v := by
  refine N₁.plainPath_apply_of_forall (D := markedDiagram D Z₁) hc₁
    (isNeckMarking_refl (D := markedDiagram D Z₁) c₁) (by linarith) (fun x' e he hsp hxy h0 => ?_) v
  by_cases h : ∃ a ∈ points x', a ∈ (N₁.coord.coord 0).source
  · exact hJs x' h
  push Not at h
  have he' := hχ₀ e h0
  have heT : e ∈ ((torusCoordinates.coord 0).symm '' ball 0 (7 / 2))ᶜ := by
    rintro ⟨w, hw, rfl⟩
    exact he' ((torusCoordinates.coord 0).map_target
      (torusCoordinates_target ▸ ball_subset_ball (by norm_num) hw))
  have hx' : SymmetricProductSpace.map z (SymmetricProductSpace.map z.symm x') = x' := by
    rw [SymmetricProductSpace.map_map]
    exact (SymmetricProductSpace.map_congr fun y _ => z.apply_symm_apply y).trans
      (SymmetricProductSpace.map_id' _)
  have hx : ∀ a ∈ points (SymmetricProductSpace.map z.symm x'), a ∉ (N₀.coord.coord 0).source := by
    intro a ha hs
    rw [points_map, Multiset.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    have h1 := hz.mem_source _ hs
    rw [z.apply_symm_apply] at h1
    exact h b hb h1
  have hes : e ∈ (newMap c₀).source := by
    rw [newMap_source c₀ hc₀.target]
    exact notMem_small_disc torusCoordinates he'
  refine hx' ▸ hy _ hx (newMap c₀ e) ⟨e, heT, rfl⟩
    ((SymFamily.symmetricHomeomorph σ).injective ?_)
  refine (map_glueTuple (Y₀ := .refl (ModelSurface c₀)) (Y₁ := .refl (ModelSurface c₁)) (z := z)
    (newMap c₀ e) fun a ha => hσ.old a (hON (hx a ha))).trans ?_
  rw [hx']
  exact (congrArg (fun q => glueTuple (.refl (ModelSurface c₁)) (x', q)) (hσ.new e hes)).trans hxy

include hc₀ hl₀ hc₁ hl₁ hz hO hσ hJ hχ hJI hMK in
/-- **Plain paths over another surface, pulled back,** are products. -/
theorem isScaledProduct_pullbackPath
    {u : Set (SymmetricProductSpace (ModelSurface c₀) (D.d + 1))}
    (hu : ∀ y ∈ u, y ∉ repeatedTuples (ModelSurface c₀) (D.d + 1) ∧
      Φ =ᶠ[𝓝 y] SymmetricProductSpace.map σ)
    (hu' : ∀ p ∈ (splitChart (d := D.d) (neckOuter N₀.coord (.refl (ModelSurface c₀)) (1 / 2))
        (isOpen_neckInner (.refl (ModelSurface c₀)) (1 / 2))
        (disjoint_neckOuter_neckInner (.refl (ModelSurface c₀)) le_rfl)).source,
      glueTuple (.refl (ModelSurface c₀)) p ∈ u → (∀ a ∈ points p.1, a ∈ O) ∧ p.1 ∉ W ∧
        p.1 ∉ repeatedTuples Z₀.Carrier D.d ∧ p.2 ∈ (newMap c₀).target) :
    IsScaledProduct (neckOuter N₀.coord (.refl (ModelSurface c₀)) (1 / 2))
      (isOpen_neckInner (.refl (ModelSurface c₀)) (1 / 2))
      (disjoint_neckOuter_neckInner (.refl (ModelSurface c₀)) le_rfl) (torusFunction c₀ χ) u M K
      (pullbackPath Φ (N₁.plainPath χ J₁ (.refl (ModelSurface c₁)))) := by
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ (splitChart (d := D.d)
      (neckOuter N₀.coord (.refl (ModelSurface c₀)) (1 / 2))
      (isOpen_neckInner (.refl (ModelSurface c₀)) (1 / 2))
      (disjoint_neckOuter_neckInner (.refl (ModelSurface c₀)) le_rfl)).source,
        glueTuple (.refl (ModelSurface c₀)) p ∈ u → _ := fun s hs p hp hpu =>
    pullbackPath_plainPath (x := p.1) (e := p.2) hc₀ hl₀ hc₁ hl₁ hz hO hσ hJ hχ hJI hMK
      (hu' p hp hpu).1 (hu' p hp hpu).2.1 (hu' p hp hpu).2.2.1
      ((N₀.isSplitTuple_iff (D := markedDiagram D Z₀) hc₀ (by linarith) (by norm_num)).2 hp)
      (hu' p hp hpu).2.2.2 (hu _ hpu).1 (hu _ hpu).2 hs
  have hΦ := coe_splitChart_neckOuter (c₀ := N₀.coord) (d := D.d) (.refl (ModelSurface c₀))
    (le_refl (1 / 2 : ℝ))
  have hΦ' := splitDeriv_neckOuter (c₀ := N₀.coord) (d := D.d) (.refl (ModelSurface c₀))
    (le_refl (1 / 2 : ℝ))
  have hcong : ∀ (s : ℝ) (y y' : SymmetricProductSpace (ModelSurface c₀) (D.d + 1)), y = y' →
      ∀ v : Fin (D.d + 1) → ℂ, (show Fin (D.d + 1) → ℂ from pullbackPath Φ
        (N₁.plainPath χ J₁ (.refl (ModelSurface c₁))) s y v) =
          pullbackPath Φ (N₁.plainPath χ J₁ (.refl (ModelSurface c₁))) s y' v := by
    rintro s y _ rfl v
    rfl
  refine ⟨fun s hs p hp hpu => (key s hs p hp (hΦ ▸ hpu)).1, fun s hs p hp hpu ξ τ => ?_⟩
  exact (hcong s _ _ (congrFun hΦ p) _).trans ((congrArg (pullbackPath Φ _ s _)
    (DFunLike.congr_fun (hΦ' p) (ξ, τ))).trans (((key s hs p hp (hΦ ▸ hpu)).2 ξ τ).trans
      (DFunLike.congr_fun (hΦ' p) _).symm))

end FurtherProofs.FloerNaturality

end
