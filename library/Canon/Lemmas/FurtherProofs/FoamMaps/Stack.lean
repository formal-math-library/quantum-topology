/-
Data for the composite of two foams.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamTetrahedra
import Canon.Lemmas.FurtherProofs.FoamMaps.ExistsComposite
import Canon.Lemmas.FurtherProofs.FoamMaps.FoamCobordism
import Canon.Lemmas.FurtherProofs.FoamMaps.Stacked

/-!
# Composites of foams

The data of two foams which may be composed make up data of their composite: a path of balls and a
cobordism of bifolds which consists of those of the foams.  Its tetrahedral points are those of the
two foams.

## Main results

* `FurtherProofs.FoamMaps.exists_stack`
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb FoamBifolds

noncomputable section

namespace FurtherProofs.FoamMaps

variable {K₀ K₁ K₂ : Web} {F : Foam K₀ K₁} {G : Foam K₁ K₂}

/-- Near the middle the composite of two foams is a product. -/
private theorem eventually_foamSlice_stack (F : Foam K₀ K₁) (G : Foam K₁ K₂) :
    ∀ᶠ t in 𝓝 (1 / 2), foamSlice (Foam.stack G F) t = K₁.carrier := by
  obtain ⟨ε, hε, -, h1⟩ := exists_foamSlice_eq F
  obtain ⟨δ, hδ, h2, -⟩ := exists_foamSlice_eq G
  filter_upwards [Ioo_mem_nhds (show (1 - ε) / 2 < 1 / 2 by linarith)
    (show 1 / 2 < (1 + δ) / 2 by linarith)] with t ht
  rcases lt_trichotomy t (1 / 2) with h | rfl | h
  · rw [foamSlice_stack_early h, h1 _ (by linarith [ht.1])]
  · exact foamSlice_stack_half
  · rw [foamSlice_stack_late h, h2 _ (by linarith [ht.2])]

variable {a : SharpData K₀} {b : SharpData K₁} {c : SharpData K₂} {ρ₁ ρ₂ : ℝ → ℝ}

/-- **The composite of two foams** has auxiliary data which consist of those of the foams. -/
theorem exists_stack (h₁ : IsBallPath F a.radius b.radius ρ₁)
    (h₂ : IsBallPath G b.radius c.radius ρ₂) :
    ∃ ε > 0, ∃ l r ρ : ℝ → ℝ, IsEarlyTime ε l ∧ IsEarlyTime ε (fun t => 1 - r (1 - t)) ∧
      IsBallPath (Foam.stack G F) a.radius c.radius ρ ∧
      IsStacked l r (1 / 2) (foamSharpSet F ρ₁) (sharpSet K₁ b.radius) (foamSharpSet G ρ₂)
        (foamSharpSet (Foam.stack G F) ρ) ∧
      ∀ (X : FoamCobordism F a b ρ₁) (Y : FoamCobordism G b c ρ₂),
        ∃ (Z : FoamCobordism (Foam.stack G F) a c ρ) (h : Composite X Y Z),
          h.early = l ∧ h.late = r ∧
            (∀ p : CylinderSpace, p.1 ∈ Ioo 0 1 →
              X.metric.IsIsometryAt Z.metric (Prod.map l id) p ∧
                Y.metric.IsIsometryAt Z.metric (Prod.map r id) p) ∧
            ((∀ i, Convex ℝ (X.atlas.domain i)) → (∀ i, Convex ℝ (Y.atlas.domain i)) →
              ∀ i, Convex ℝ (Z.atlas.domain i)) ∧
            (IsFoamMetric X.metric → IsFoamMetric Y.metric → IsFoamMetric Z.metric) := by
  obtain ⟨ε, h0, h1, h⟩ := exists_isStacked h₁ h₂
  obtain ⟨l, hl⟩ := exists_isEarlyTime h0 h1
  have hr : IsEarlyTime ε fun t => 1 - (fun s => 1 - l (1 - s)) (1 - t) := by
    simpa using hl
  set r : ℝ → ℝ := fun s => 1 - l (1 - s)
  obtain ⟨ρ, hρ, hS, hU, hw⟩ := h l r hl hr
  refine ⟨ε, h0, l, r, ρ, hl, hr, hρ, hS, fun X Y => ?_⟩
  obtain ⟨Z, hZ, hZl, hZr, hn, hm⟩ :=
    exists_composite X Y h0 hl hr hS hU hw b.data.convex_domain
  have hX (p) := mem_image_tetrahedralPoints_iff h₁ hρ (p := p)
    (isLocalDiffeomorph_prodMap hl.contDiff hl.deriv_pos _)
    (.of_forall fun s => by rw [← hS.1]; rfl)
  have hY (p) := mem_image_tetrahedralPoints_iff h₂ hρ (p := p)
    (isLocalDiffeomorph_prodMap hr.contDiff_late hr.deriv_late_pos _)
    (.of_forall fun s => by rw [← hS.2.1]; rfl)
  refine ⟨Z, hZ, hZl, hZr, hm, fun _ _ => Z.convex_domain,
    fun gX gY => ⟨fun ⟨u, y⟩ hp hp' => ?_, fun q hq => ?_⟩⟩
  · rcases lt_trichotomy u (1 / 2) with h3 | rfl | h3
    · obtain ⟨t, rfl⟩ : u ∈ range l := (hl.range_eq h0).superset h3
      exact (hn (t, y)).1 (gX.1 _ (hS.1.subset hp) (mt (hX _).2 hp'))
    · exact (hn (0, y)).2.2 (b.orientedData.2.2 _ (hS.2.2.subset hp))
    · obtain ⟨t, rfl⟩ : u ∈ range r := (hr.range_late h0).superset h3
      exact (hn (t, y)).2.1 (gY.1 _ (hS.2.1.subset hp) (mt (hY _).2 hp'))
  · rcases lt_trichotomy q.1 (1 / 2) with h3 | h3 | h3
    · obtain ⟨t, ht⟩ : q.1 ∈ range l := (hl.range_eq h0).superset h3
      have e : Prod.map l id (t, toSphere q.2) = toCylinder q := Prod.ext ht rfl
      obtain ⟨s, hs, hs'⟩ := (hX _).1 (e ▸ mem_image_of_mem toCylinder hq)
      obtain ⟨ψ, h4, h5⟩ := gX.2 s hs
      exact ⟨Prod.map l id ∘ ψ, by rw [Function.comp_apply, h4, hs', e],
        h5.trans (h4 ▸ (hm _ hs.2.1).1)⟩
    · have hq2 : q.2 ∈ foamSlice (Foam.stack G F) q.1 := .inl hq.1
      have h2 := (hasTetrahedralModel_iff hρ).2 hq
      obtain h4 | ⟨d, hd, hd', h4⟩ := isSurfaceAt_or_seamModel_of_web (K := K₁)
        (S := toCylinder ⁻¹' foamSharpSet (Foam.stack G F) ρ) h2.mem (by
          filter_upwards [eventually_toCylinder_mem_iff hρ hq2, continuousAt_fst.eventually
            (h3 ▸ eventually_foamSlice_stack F G)] with r h4 h5
          rw [mem_preimage, h4, h5])
      · exact (h2.not_isSurfaceAt h4).elim
      · exact (h2.not_isSeamAt (isSeamAt_of_seamModel hd hd' h4)).elim
    · obtain ⟨t, ht⟩ : q.1 ∈ range r := (hr.range_late h0).superset h3
      have e : Prod.map r id (t, toSphere q.2) = toCylinder q := Prod.ext ht rfl
      obtain ⟨s, hs, hs'⟩ := (hY _).1 (e ▸ mem_image_of_mem toCylinder hq)
      obtain ⟨ψ, h4, h5⟩ := gY.2 s hs
      exact ⟨Prod.map r id ∘ ψ, by rw [Function.comp_apply, h4, hs', e],
        h5.trans (h4 ▸ (hm _ hs.2.1).2)⟩

end FurtherProofs.FoamMaps
