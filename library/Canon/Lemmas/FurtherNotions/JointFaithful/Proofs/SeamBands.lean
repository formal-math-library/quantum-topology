/-
The bands of two tangles which are glued along a surface.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SeamStrips
import Canon.Lemmas.WRT.PointStateSpace.TangleGluing

/-!
# Bands across a seam

Two tangles which end at the same cables from the two sides of a gluing of bordisms make a framed
link.  It has bands which cross the seam only in the strands of the cables, at a constant speed and
with their transversals kept or reversed.

## Main results

* `FurtherNotions.JointFaithful.exists_bands_union`
-/

open scoped Manifold ContDiff Topology
open BordismB Function Manifold Set Skein WRT

noncomputable section

namespace FurtherNotions.JointFaithful

variable {S : ExtendedSurface} {P : BandedPoints S}

/-- A tangle is parametrised by bands which run through the collar at the speed `κ`. -/
theorem exists_productParam {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) W] [IsManifold (𝓡∂ (2 + 1)) ∞ W]
    {c : EuclideanHalfSpace 1 × S.surface.carrier → W} (hc : IsCollarMap (𝓡∂ (2 + 1)) (𝓡 2) c)
    {L : Set W} (hL : P.IsTangle c L) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (δ : ℝ), 0 < δ ∧ δ ≤ 1 / 4 ∧
      IsRelLinkParam (𝓡∂ (2 + 1)) univ
        (Fin.append Fin.elim0 fun j t => c (halfLineMk 0, P.cable j t)) b a ∧
      bandSet b ∪ arcSet a = L ∧
      ∀ j e i, (∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = c (halfLineMk 0, P.cable i t)) →
        ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
          endGerm (a j) e (s, t) = productEnd c (P.cable i) κ (s, t) := by
  have hLr := hL.isRelLink
  obtain ⟨-, ε, hε, hL'⟩ := hL
  have hr : Directed.IsRelLink (𝓡∂ (2 + 1)) univ
      (Fin.append Fin.elim0 fun j t => c (halfLineMk 0, P.cable j t)) L :=
    hLr.reindex (finCongr (Nat.zero_add _)) fun i t _ => by rw [Fin.elim0_append]; rfl
  obtain ⟨n, m, b, a₀, hp, rfl⟩ := hr
  obtain ⟨a, δ, hδ, hδ4, hp', hs, h0, hprod⟩ := hp.exists_productEnds hc P.contMDiffOn_cable
    P.mfderivWithin_cable_ne_zero (fun _ _ _ ht _ ht' => BandedPoints.cable_eq_cable ht ht') hε hL'
    hκ
  exact ⟨n, m, b, a, δ, hδ, hδ4, hp', by rw [hs], fun j e i h =>
    hprod j e i fun t ht => (h0 j e t ht).symm.trans (h t ht)⟩

variable {M R : ClosedOrientedManifold 2} {W₁ : BordismB M S.surface} {W₂ : BordismB S.surface R}
  {X : BordismB M R} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- **Bands across a seam.**  Two tangles which end at the same cables are glued to a framed link.
It has bands whose middle lines meet the seam only in the midpoints of the strands, in all of them,
and which run there across the seam along the strand, at a constant speed. -/
theorem exists_bands_union (h : IsGluing W₁ W₂ X j₁ j₂) {L : Set W₁.carrier} {K : Set W₂.carrier}
    (hL : P.IsTangle W₁.outCollar L) (hK : P.IsTangle W₂.inCollar K) :
    ∃ (n : ℕ) (c : Fin n → ℝ × ℝ → X.carrier), IsBandFamily (𝓡∂ (2 + 1)) c ∧
      bandSet c = j₁ '' L ∪ j₂ '' K ∧
      (∀ i s y, c i (s, 0) = bicollar W₁ W₂ j₁ j₂ (0, y) → ∃ k v g, v ≠ 0 ∧ |g| = 1 ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
          c i q = bicollar W₁ W₂ j₁ j₂ (v * (q.1 - s), P.cable k (g * q.2))) ∧
      ∀ k, ∃ i s, c i (s, 0) = bicollar W₁ W₂ j₁ j₂ (0, P.cable k 0) := by
  obtain ⟨n₁, m₁, b₁, a₁, δ₁, hδ₁, hδ₁4, hp₁, rfl, hprod₁⟩ :=
    exists_productParam W₁.isCollarMap_outCollar hL one_pos
  obtain ⟨n₂, m₂, b₂, a₂, δ₂, hδ₂, -, hp₂, rfl, hprod₂⟩ :=
    exists_productParam W₂.isCollarMap_inCollar hK one_pos
  have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
    ⟨neg_le_neg ht.2, neg_le.1 ht.1⟩
  have hz : ∀ y, ((halfLineMk 0, y) : EuclideanHalfSpace 1 × S.surface.carrier) ∈
      {p : EuclideanHalfSpace 1 × S.surface.carrier | p.1.1 0 = 0} := fun y => by
    simp [halfLineMk]
  -- the second tangle, read against the directions of the strands
  have hflip : ∀ j e s t, endGerm (fun q => a₂ j (1 - q.1, q.2)) e (s, t) =
      endGerm (a₂ j) (!e) (s, -t) := fun j e s t => by
    cases e <;> simp [endGerm]
  have hp₂' : IsRelLinkParam (𝓡∂ (2 + 1)) univ
      (Fin.append Fin.elim0 fun i t => W₂.inCollar (halfLineMk 0, P.cable i (-t))) b₂
      fun j q => a₂ j (1 - q.1, q.2) := by
    convert hp₂.comp_neg using 1
    ext i t
    refine Fin.addCases (fun i => i.elim0) (fun i => ?_) i
    rw [Fin.append_right, Fin.append_right]
  obtain ⟨n, m, c, a, hp, hset, hrun, -⟩ := h.exists_relLinkParam_union P.contMDiffOn_cable
    (fun _ _ _ ht _ ht' => BandedPoints.cable_eq_cable ht ht') (fun i => i.elim0)
    (fun i => i.elim0) hp₁ hp₂' one_pos hδ₁ hδ₁4 hprod₁ hδ₂ fun j e i hi s hs t ht => by
      rw [hflip, hprod₂ j (!e) i (fun t ht => ?_) s hs _ (hneg t ht), productEnd, productEnd]
      have h1 := hi (-t) (hneg t ht)
      rwa [hflip, neg_neg] at h1
  obtain rfl : m = 0 := by
    rcases m with _ | m
    · rfl
    · obtain ⟨i, -⟩ := hp.2.2.2.2.2.2.2.1 0
      exact (Fin.cast (Nat.zero_add _) i).elim0
  have ha : arcSet a = ∅ := eq_empty_iff_forall_notMem.2 fun x ⟨j, _⟩ => j.elim0
  rw [ha, union_empty, arcSet_reverse] at hset
  refine ⟨n, c, hp.1, hset, fun i s y hy => ?_, fun k => ?_⟩
  · obtain ⟨x, σ, v, g, hv, hg, hev⟩ := hrun.1 (Sum.inl i) s (mem_univ _)
    have h0 := (hev.self_of_nhds (mem_univ _)).2
    rw [sub_self, mul_zero, add_zero, mul_zero, Sum.elim_inl, hy] at h0
    -- the parameter is an inner one
    have hin : σ ∈ interior (Sum.elim (Sum.elim (KRel.coreDom (n := n₁) (m := m₁))
        (KRel.coreDom (n := n₂) (m := m₂))) (fun _ => Ioo (-min δ₁ δ₂) (min δ₁ δ₂)) x) := by
      have hline : Filter.Tendsto (fun t : ℝ => ((s + (t - σ) / v, 0) : ℝ × ℝ)) (𝓝 σ)
          (𝓝 (s, 0)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
      refine mem_interior_iff_mem_nhds.2 ?_
      filter_upwards [hline.eventually hev] with t ht
      have h1 := (ht (mem_univ _)).1
      rwa [show σ + v * (s + (t - σ) / v - s) = t by field_simp; ring] at h1
    rcases x with (x | x) | k
    · have h1 : W₁.outCollar (halfLineMk 0, y) = Sum.elim b₁ a₁ x (σ, 0) := h.injective_left <| by
        rwa [IsGluing.bicollar_of_nonpos le_rfl, neg_zero] at h0
      have h2 : W₁.outCollar (halfLineMk 0, y) ∈ (𝓡∂ (2 + 1)).boundary W₁.carrier :=
        W₁.boundary_eq.ge (Or.inr ⟨_, hz y, rfl⟩)
      exact absurd (hp₁.piece_smooth x hin).2.2
        ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 (h1 ▸ h2))
    · have h1 : W₂.inCollar (halfLineMk 0, y) =
          Sum.elim b₂ (fun j q => a₂ j (1 - q.1, q.2)) x (σ, 0) := h.injective_right <| by
        rwa [h.bicollar_of_nonneg le_rfl] at h0
      have h2 : W₂.inCollar (halfLineMk 0, y) ∈ (𝓡∂ (2 + 1)).boundary W₂.carrier :=
        W₂.boundary_eq.ge (Or.inl ⟨_, hz y, rfl⟩)
      exact absurd (hp₂'.piece_smooth x hin).2.2
        ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 (h1 ▸ h2))
    · rw [Sum.elim_inr, seamStrip, one_mul] at h0
      obtain rfl : 0 = σ := (Prod.mk.inj (h.injective_bicollar h0)).1
      refine ⟨k, v, g, hv, hg, hev.mono fun q hq => ?_⟩
      have h1 := (hq (mem_univ _)).2
      rwa [Sum.elim_inl, Sum.elim_inr, seamStrip, one_mul, zero_add] at h1
  · obtain ⟨x, s, -, hs⟩ := hrun.2 (Sum.inr k) 0 (by simp [hδ₁, hδ₂])
    rcases x with i | j
    · exact ⟨i, s, by simpa [seamStrip] using hs⟩
    · exact j.elim0

end FurtherNotions.JointFaithful
