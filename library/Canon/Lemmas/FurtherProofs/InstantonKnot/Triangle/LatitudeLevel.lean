/-
The sum along a circle of latitude at a level of a triangle of surgeries.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.OfEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ThinSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.LevelBundle

/-!
# The sum along a circle of latitude at a level

The closed four-manifold of a triangle of surgeries, cut along a level, is a sum of a cylinder and
the projective plane along a circle of latitude.  So it has a family of metrics and perturbations,
one for each circle of latitude, with a tube which is as thin as we want.

## Main result

* `FurtherProofs.InstantonKnot.IsTriangle.IsBundle.exists_latitudeSum`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open Kirby (ProjectivePlane)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Each component contains late points of an end. -/
private theorem Bordism.exists_mem_connectedComponent {ι κ : Type} {N : ι → FloerSlice}
    {N' : κ → FloerSlice} (X : Bordism N N') (x : X.Space) (r : ℝ) :
    (∃ i y t, t < -r ∧ X.incoming i (t, y) ∈ connectedComponent x) ∨
      ∃ k y t, r < t ∧ X.outgoing k (t, y) ∈ connectedComponent x := by
  have key {Y : Type} [TopologicalSpace Y] (e : OpenPartialHomeomorph (ℝ × Y) X.Space) {s : Set ℝ}
      (hs : IsPreconnected s) (he : e.source = {p | p.1 ∈ s}) {z : X.Space} (hz : z ∈ e.target)
      {t : ℝ} (ht : t ∈ s) : ∃ y, e (t, y) ∈ connectedComponent z := by
    obtain ⟨p, hp, rfl⟩ := e.image_source_eq_target.symm ▸ hz
    refine ⟨p.2, (hs.image (fun t => e (t, p.2)) (e.continuousOn.comp (by fun_prop) fun t ht =>
      he.ge ht)).subset_connectedComponent ⟨p.1, he.le hp, rfl⟩ ⟨t, ht, rfl⟩⟩
  obtain ⟨z, hz, ⟨i, hi⟩ | ⟨k, hk⟩⟩ := X.exists_mem_target x
  · obtain ⟨t, ht⟩ := exists_lt (min 0 (-r))
    obtain ⟨y, hy⟩ := key (X.incoming i) isPreconnected_Iio (X.source_incoming i) hi
      (ht.trans_le (min_le_left _ _))
    exact .inl ⟨i, y, t, ht.trans_le (min_le_right _ _), connectedComponent_eq hz ▸ hy⟩
  · obtain ⟨t, ht⟩ := exists_gt (max 0 r)
    obtain ⟨y, hy⟩ := key (X.outgoing k) isPreconnected_Ioi (X.source_outgoing k) hk
      ((le_max_left _ _).trans_lt ht)
    exact .inr ⟨k, y, t, (le_max_right _ _).trans_lt ht, connectedComponent_eq hz ▸ hy⟩

namespace IsTriangle.IsBundle

open Circuit Join

variable {N : Fin 3 → FloerSlice} {κ : ℝ × ℂ → (N 0).Space} {f : (N 0).Space → (N 1).Space}
  {ν : ℝ × ℂ → (N 1).Space} {f' : (N 0).Space → (N 2).Space} {ν' : ℝ × ℂ → (N 2).Space}
  {hτ : IsTube (unroll κ)}
  {ψ : ∀ k, PartialDiffeomorph (𝓡 3) (𝓡 3) (N 0).Space (N k).Space ∞}
  {τ' : ∀ k, Circle × ℂ → (N k).Space} {h : IsTriangle N κ f ν f' ν' hτ ψ τ'}
  {T₀ : MetricFrame (𝓡 4) (Circuit hτ) 4} {F₀ : QuaternionBundle T₀} (hF : h.IsBundle F₀)
  [MeasurableSpace ProjectivePlane] [BorelSpace ProjectivePlane]
include hF

/-- **The sum along a circle of latitude** at the level `k`. -/
theorem exists_latitudeSum {k : Fin 3} {b : ℝ} (hb : 0 < b)
    (hN : DependsOn (N k).datum.term.majorant.toFun (τ' k '' {p | ‖p.2‖ ≤ b})ᶜ)
    {X₀ : Bordism (fun _ : Unit => N k) fun _ : Unit => N k}
    {a : OpenPartialHomeomorph X₀.Space (Circuit hτ)}
    (hX : X₀.IsEmbedded F₀ (between hτ k (k + 3)) (fun _ => earlyEnd (neck hτ (h.isFilling k)))
      (fun _ => lateEnd (neck hτ (h.isFilling k))) a) :
    ∃ (X : Bordism (fun _ : Unit => N k) fun _ : Unit => N k)
      (j : OpenPartialHomeomorph X₀.Space X.Space) (U : X₀.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (m : X.Model)
      (W : m.bundle.Cobordism (fun _ : Fin 1 => (N k).datum) fun _ : Fin 1 => (N k).datum)
      (c : ℝ → Circle), X₀.IsIsomorphism X j U ∧ W.time = m.ends.time ∧
        (W.endAt (.inl 0)).map = (m.ends.endAt (.inl ())).map ∧
        (W.endAt (.inr 0)).map = (m.ends.endAt (.inr ())).map ∧
        ∀ [MeasurableSpace X.Space] [BorelSpace X.Space], ∃ D : LatitudeSum W,
          D.sum.tube = τ' k ∧ D.sum.size 2 < b ∧ D.IsThin ∧
            IsLevelSum hτ (ψ k) k c (a ∘ j.symm) D.sum ∧
            ∀ r, ∀ C ⊆ (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ D.width})ᶜ,
              (D.family r).IsOff (D.sum.inner '' C) := by
  obtain ⟨ρ, hρ₀, hρ₁, hρ₂, hρ, hD⟩ := exists_isThin (𝓘(ℝ, ℝ).prod (𝓡 3)) X₀.Space
  obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min hb one_pos)
  obtain ⟨hεb, hε1⟩ := lt_min_iff.1 hε'
  obtain ⟨T, F, U, V, S, c, hSτ, hSρ, hSε, hLS, ⟨hT, hU, hUF⟩, ⟨hV0, hVm, hVF⟩, hS, r₀, hin,
    hout⟩ := hF.exists_levelBundle hX hρ₀ hρ₁ hρ₂ hρ hε
  -- the ends
  have hK (r : ℝ) : ∃ K, IsCompact K ∧ (S.outer '' {q | r < |q.1|})ᶜ ⊆ K := by
    refine ⟨_, X₀.isCompact (max 0 (max r r₀)) (le_max_left _ _), compl_subset_compl.2
      (union_subset (iUnion_subset fun _ => ?_) (iUnion_subset fun _ => ?_))⟩
    · rintro _ ⟨p, hp : p.1 < _, rfl⟩
      obtain ⟨-, h1⟩ := max_lt_iff.1 (lt_neg.1 hp)
      obtain ⟨h1, h2⟩ := max_lt_iff.1 h1
      exact ⟨(p.1 - 1, p.2), lt_abs.2 (.inr (show r < -(p.1 - 1) by linarith)),
        (hin p (lt_neg.1 h2)).1.symm⟩
    · rintro _ ⟨p, hp : _ < p.1, rfl⟩
      obtain ⟨-, h1⟩ := max_lt_iff.1 hp
      obtain ⟨h1, h2⟩ := max_lt_iff.1 h1
      exact ⟨(p.1 + 1, p.2), lt_abs.2 (.inl (show r < p.1 + 1 by linarith)), (hout p h2).1.symm⟩
  obtain ⟨W, hW, hW'⟩ := S.exists_cobordism (N := (N k).datum) hS (hSε.trans_lt hε1) hK
  have hWo (p) : (W.endAt (.inl 0)).map p = S.outer (p.1 - 1, p.2) := by
    rw [hW]
    exact congrArg (fun t => S.outer (t, p.2)) (sub_eq_add_neg p.1 1).symm
  have hWo' (p) : (W.endAt (.inr 0)).map p = S.outer (p.1 + 1, p.2) := by
    rw [hW']
    rfl
  have hc (x : X₀.Space) : ∃ y ∈ connectedComponent x, 0 < W.time y := by
    have h1 (i) (p) (hp : p ∈ (W.endAt i).map.source) : 0 < W.time ((W.endAt i).map p) :=
      (((W.endAt i).mem_source_map p).1 hp).trans_eq (W.isEndSystem.apply_map i p hp).symm
    obtain ⟨i, y, t, ht, h⟩ | ⟨i, y, t, ht, h⟩ := X₀.exists_mem_connectedComponent x (max 0 r₀)
    · obtain ⟨h2, h3⟩ := max_lt_iff.1 (lt_neg.1 ht)
      exact ⟨_, h, (h1 (.inl 0) (t, y) (((W.endAt (.inl 0)).mem_source_map _).2
        (show 0 < -1 * t by linarith))).trans_eq (congrArg W.time ((hWo (t, y)).trans
          (hin (t, y) (lt_neg.1 h3)).1.symm))⟩
    · obtain ⟨h2, h3⟩ := max_lt_iff.1 ht
      exact ⟨_, h, (h1 (.inr 0) (t, y) (((W.endAt (.inr 0)).mem_source_map _).2
        (show 0 < 1 * t by linarith))).trans_eq (congrArg W.time ((hWo' (t, y)).trans
          (hout (t, y) h3).1.symm))⟩
  refine ⟨(QuaternionBundle.Ends.ofCobordism W).toBordism hc, .refl X₀.Space, U,
    (QuaternionBundle.Ends.ofCobordism W).toModel hc, W, c, ⟨rfl, rfl, hT, hU, hUF,
      fun _ => ⟨r₀, fun p hp => ?_⟩, fun _ => ⟨r₀, fun p hp => ?_⟩⟩, rfl, rfl, rfl, ?_⟩
  · obtain ⟨h1, h2⟩ := hin p hp
    exact ⟨h1.trans (hWo p).symm, h2⟩
  · obtain ⟨h1, h2⟩ := hout p hp
    exact ⟨h1.trans (hWo' p).symm, h2⟩
  intro (_ : MeasurableSpace X₀.Space) (_ : BorelSpace X₀.Space)
  obtain ⟨r, hr, hr', hu, D, hDS, hthin, hoff, -⟩ := hD (N := (N k).datum) (b := b) S hSρ hS hV0 hVm
    hVF hWo hWo' (hSε.trans_lt hε1) (hSε.trans_lt hεb) (hSτ ▸ hN)
  exact ⟨D, hDS ▸ hSτ, hDS ▸ hSε.trans_lt hεb, hthin, hDS ▸ hLS.shrink le_rfl _ _ _ hu, hoff⟩

end IsTriangle.IsBundle

end FurtherProofs.InstantonKnot
