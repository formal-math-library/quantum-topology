/-
Joins and cylinders with a Hopf map, cut in two.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.InnerNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Reglued
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.Ring
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.RingNeck
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.TimedJoin
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.HopfDivisions
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Strata

/-!
# Cuts of four-manifolds with a Hopf map

The join of a cylinder is cut at time zero along the new three-manifold.  If the cylinder consists
of two others, each with one of the two collars, then the join is cut along the product of the
surface and the circle as well.  A cylinder is cut along the same product about a tube.  All pieces
are bordisms over the orbifolds that belong to a Hopf map.

## Main results

* `FurtherProofs.Orbifold.exists_isComposite_time`: the join at time zero.
* `FurtherProofs.Orbifold.exists_isComposite_ring`: the join of two cylinders.
* `FurtherProofs.Orbifold.exists_isComposite_tube`: a cylinder.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Topology

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (IsTimed isTimed_refl)
open InstantonKnot.Join (IsCrossing IsCylinderJoin IsCut collarTube earlyEnd exists_fold_eq
  exists_innerNeck far fold lateEnd mem_slits_collarTube_iff)
open Manifold3 (realLine)

/-- **Each part of a stratum of the join has points far out.** -/
private theorem exists_time_gt {S Y Z : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Z]
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) Z]
    [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Z] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) Z]
    {o : Manifold.Orientation (𝓡 3) Y} {oZ : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) Z}
    {u : (S ⊕ S) × ℝ → Y} {i : OpenPartialHomeomorph (ℝ × Y) Z}
    {r : OpenPartialHomeomorph (S × ℂ) Z} {t : Z → ℝ} (h : IsCylinderJoin o oZ u i r t)
    (hu : Injective u) {φ : Z → ℂ × ℂ} (hφ : IsHopfSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) φ)
    {ψ : Y → ℂ × ℂ} (hi : ∀ q ∈ i.source, φ (i q) = ψ q.2) {p : S → ℂ × ℂ}
    (hr : ∀ s w, w ≠ 0 → φ (r (s, w)) = p s) (b : ℝ) {V : Set Z}
    (hV : IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) V) (hne : V.Nonempty) : ∃ z ∈ V, b < |t z| := by
  suffices key : ∀ z, ∃ C, IsPreconnected C ∧ z ∈ C ∧ (∀ z' ∈ C, φ z' = φ z) ∧
      ∃ z' ∈ C, b < |t z'| by
    obtain ⟨z, hz⟩ := hne
    obtain ⟨C, hC, hzC, hCφ, z', hz', hb⟩ := key z
    exact ⟨z', hφ.subset_of_isPreconnected hV hC hzC hz hCφ hz', hb⟩
  intro z
  by_cases hz : z ∈ i.target
  · -- the half line through the point, away from the slits
    obtain ⟨⟨a, y⟩, hq, rfl⟩ := i.image_source_eq_target.ge hz
    obtain ⟨T, hT, ha, hs, c, hc, hbc⟩ : ∃ T : Set ℝ, IsPreconnected T ∧ a ∈ T ∧
        (∀ c ∈ T, |a| ≤ |c|) ∧ ∃ c ∈ T, b < |c| := by
      have h1 := le_abs_self b
      rcases le_total 0 a with ha | ha
      · exact ⟨Ici a, isPreconnected_Ici, self_mem_Ici, fun c hc => abs_le_abs_of_nonneg ha hc,
          a + |b| + 1, mem_Ici.2 (by linarith [abs_nonneg b]), lt_abs.2 (.inl (by linarith))⟩
      · exact ⟨Iic a, isPreconnected_Iic, self_mem_Iic, fun c hc => abs_le_abs_of_nonpos ha hc,
          a - |b| - 1, mem_Iic.2 (by linarith [abs_nonneg b]), lt_abs.2 (.inr (by linarith))⟩
    have hs' (c) (hc : c ∈ T) : (c, y) ∈ i.source := by
      rw [h.source_left, mem_compl_iff, mem_slits_collarTube_iff] at hq ⊢
      exact fun h' => hq ⟨(hs c hc).trans h'.1, h'.2⟩
    refine ⟨(fun c => i (c, y)) '' T, hT.image _ (i.continuousOn.comp (by fun_prop) hs'),
      ⟨a, ha, rfl⟩, ?_, _, ⟨c, hc, rfl⟩, by rwa [h.time_left _ (hs' c hc)]⟩
    rintro _ ⟨c, hc, rfl⟩
    exact (hi _ (hs' c hc)).trans (hi _ hq).symm
  · obtain ⟨⟨s, w⟩, hw : ‖w‖ = 1, rfl⟩ := h.compl_target.le hz
    have hw : w ≠ 0 := norm_pos_iff.1 (hw ▸ one_pos)
    obtain ⟨w', hw', hf⟩ := exists_fold_eq ⟨0, |b| + 1⟩
    have hw' : w' ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hw')
    refine ⟨(fun w => r (s, w)) '' {0}ᶜ, (isConnected_compl_singleton_of_one_lt_rank (by simp)
      0).isPreconnected.image _ (r.continuousOn.comp (by fun_prop) fun w hw =>
        h.source_right.ge hw), ⟨w, hw, rfl⟩, ?_, _, ⟨w', hw', rfl⟩, ?_⟩
    · rintro _ ⟨w', hw', rfl⟩
      exact (hr _ _ hw').trans (hr _ _ hw).symm
    · rw [h.time_right hu _ hw', hf]
      exact lt_abs.2 (.inl ((le_abs_self b).trans_lt (lt_add_one _)))

section Time

variable {S Y Y' Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [T2Space Y] [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] [T2Space Y'] [TopologicalSpace Z]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) Z] [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Z]
  [T2Space Z] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) Z]
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'} {oZ : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) Z}
  {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}
  {i : OpenPartialHomeomorph (ℝ × Y) Z} {r : OpenPartialHomeomorph (S × ℂ) Z} {t : Z → ℝ}
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) Z 4} {F : QuaternionBundle T}
  {U : Z → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {ψ : Y → ℂ × ℂ} {ψ' : Y' → ℂ × ℂ} {φ : Z → ℂ × ℂ} {p : S → ℂ × ℂ}

/-- **The join is cut at time zero** along a slice `K` which is the new manifold. -/
theorem exists_isComposite_time (hΨ : IsCrossing oS o o' u v Ψ) (h : IsCylinderJoin o oZ u i r t)
    (hZ : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) Z) (hF : F.IsHopfOver oZ φ U)
    (hφ : ∀ q ∈ i.source, φ (i q) = ψ q.2) (hφ' : ∀ s w, w ≠ 0 → φ (r (s, w)) = p s)
    (hψ' : Continuous ψ') (hψ : ∀ y ∉ range (fun p => u (p, 0)), ψ' (Ψ y) = ψ y) {ι : Type}
    [Finite ι] [Nonempty ι] {N : ι → FloerSlice} {a : ∀ i, (N i).Space → Y}
    {m : ∀ i, (N i).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (ha : IsHopfDivision N o ψ a m) {K : FloerSlice}
    {k : K.Space → Y'} {n : K.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hK : K.IsHopf o' ψ' k n)
    (hk : Bijective k) :
    ∃ (X : Bordism (Sum.elim N noSlice) (Sum.elim noSlice N))
      (L : Bordism (Sum.elim N noSlice) (Sum.elim noSlice fun _ : Unit => K))
      (R : Bordism (Sum.elim noSlice fun _ : Unit => K) (Sum.elim N noSlice)) (left : _) (right : _)
      (d : _) (d' : _), X.IsComposite L R left right d d' ∧
        (X.reindex (Equiv.sumEmpty _ _).symm (Equiv.emptySum _ _).symm).IsHopfPart F U univ
          (fun j p => i (p.1 - far, a j p.2)) (fun j p => i (p.1 + far, a j p.2)) m m := by
  have hfar : 1 < far := Real.one_lt_exp_iff.2 (by positivity)
  have hT := h.isTimed hΨ hfar.le
  obtain ⟨c, hc, hct, hcs, hcs', hc1, hc2⟩ := h.exists_neck hΨ
  have hmem {p : ℝ × Y'} (hp : p ∈ c.source) : |p.1| < 1 := abs_lt.2 (hc.le hp).1
  have htc {s : ℝ} (hs : |s| < 1) (y) : t (c (s, y)) = s :=
    (hc1 _ (hc.ge ⟨abs_lt.1 hs, mem_univ _⟩)).2
  have hneg {s : ℝ} (hs : s < -far) (y) : t (i (s, y)) < 0 := by
    rw [hT.time_apply _ (hT.mem_source _ (lt_abs.2 (.inr (lt_neg.1 hs))))]
    exact hs.trans (neg_neg_of_pos (one_pos.trans hfar))
  have hpos {s : ℝ} (hs : far < s) (y) : 0 < t (i (s, y)) := by
    rw [hT.time_apply _ (hT.mem_source _ (lt_abs.2 (.inl hs)))]
    exact (one_pos.trans hfar).trans hs
  have hcut : IsCut (fun _ : Unit => c)
      (fun j => j.elim : ∀ j : Empty, OpenPartialHomeomorph (ℝ × (noSlice j : FloerSlice).Space) Z)
      {z | t z < 0} {z | 0 < t z} := by
    refine ⟨isOpen_lt h.continuous_time continuous_const, isOpen_lt continuous_const
      h.continuous_time, disjoint_left.2 fun z (hz : t z < 0) hz' => lt_asymm hz hz', ?_,
      fun _ => hc, fun j => j.elim, fun _ s y hs hs' => ?_, fun _ s y hs hs' => ?_,
      fun j => j.elim, fun j => j.elim⟩
    · ext z
      simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_lt, iUnion_const,
        iUnion_of_empty, union_empty, mem_range]
      refine ⟨fun hz => ?_, ?_⟩
      · have hz0 : t z = 0 := le_antisymm hz.2 hz.1
        obtain ⟨p, hp, rfl⟩ := c.image_source_eq_target.ge (hct.ge (by simp [hz0] : |t z| < 1))
        have h1 : p.1 = 0 := (hc1 p hp).2.symm.trans hz0
        exact ⟨p.2, by rw [← h1]⟩
      · rintro ⟨y, rfl⟩
        rw [htc (by simp)]
        exact ⟨le_rfl, le_rfl⟩
    · exact (htc (abs_lt.2 ⟨hs, hs'.trans one_pos⟩) y).trans_lt hs'
    · exact hs.trans_eq (htc (abs_lt.2 ⟨(neg_lt_zero.2 one_pos).trans hs, hs'⟩) y).symm
  have hψc (p) (hp : p ∈ c.source) : φ (c p) = ψ' p.2 := by
    have h1 : Continuous fun y => c (p.1, y) := c.continuousOn.comp_continuous (by fun_prop)
      fun y => hc.ge ⟨(hc.le hp).1, mem_univ y⟩
    refine congrFun (Continuous.ext_on hΨ.dense_compl_middle
      (hF.isHopfMap.contMDiff.continuous.comp h1) hψ' fun y hy => ?_) p.2
    obtain ⟨x, rfl⟩ := Ψ.surjective y
    have hx : x ∉ range fun p => u (p, 0) := (hΨ.isReglued.apply_mem_iff x).not.1 hy
    refine (congrArg φ (hc2 _ x (hmem hp) hx)).trans ((hφ _ ?_).trans (hψ x hx).symm)
    rw [h.source_left, mem_compl_iff, mem_slits_collarTube_iff]
    exact fun h => hx h.2
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (N j₀).Space)
  obtain ⟨X, L, R, left, right, d, d', h1, h2, -⟩ := exists_isHopfPart (N₁ := N) (N₂ := noSlice)
    (N₁' := noSlice) (N₂' := N) (K := K) hZ hF hT (zero_le_one.trans hfar.le)
    (fun p hp => hφ p (hT.mem_source p hp)) (fun V => exists_time_gt h
      hΨ.isReglued.isOpenEmbedding_source.injective hF.isHopfSpace hφ hφ' far)
    ha.elim_noSlice ha.noSlice_elim hK hk hc hcs hcs'
    (fun p hp => (hc1 p hp).1) hψc (fun p hp => (hc1 p hp).2 ▸ (hmem hp).le.trans hfar.le) hcut
    ⟨_, hneg (s := -(far + 1)) (by linarith) (a j₀ x₀)⟩
    ⟨_, hpos (s := far + 1) (by linarith) (a j₀ x₀)⟩ (fun j s y hs => hneg hs _)
    (fun j => j.elim) (fun j => j.elim) fun j s y hs => hpos hs _
  exact ⟨X, L, R, left, right, d, d', h1,
    h2.reindex (Equiv.sumEmpty _ _).symm (Equiv.emptySum _ _).symm⟩

end Time

section Ring

variable {S Y Y₁ Y' K₀ Z : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [Nonempty S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₁] [IsManifold (𝓡 3) ∞ Y₁]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  [TopologicalSpace K₀] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K₀] [IsManifold (𝓡 3) ∞ K₀]
  [TopologicalSpace Z] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) Z]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Z] [T2Space Z] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) Z]
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o₁ : Manifold.Orientation (𝓡 3) Y₁} {o' : Manifold.Orientation (𝓡 3) Y'}
  {oK : Manifold.Orientation (𝓡 3) K₀} {oZ : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 3)) Z}
  {u : S × ℝ → Y} {u₁ : S × ℝ → Y₁} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y₁ ⊕ Y ≃ Y'}
  {i : OpenPartialHomeomorph (ℝ × (Y₁ ⊕ Y)) Z} {r : OpenPartialHomeomorph (S × ℂ) Z} {t : Z → ℝ}
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) Z 4} {F : QuaternionBundle T}
  {U : Z → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {ψ : Y → ℂ × ℂ} {ψ₁ : Y₁ → ℂ × ℂ} {φ : Z → ℂ × ℂ} {p : S → ℂ × ℂ}
  {q : S × ℝ → K₀} {e : K₀ ≃ₜ S × Circle}

/-- **The join of two cylinders is cut along the unit circle**, that is, along the product `K` of
the surface and the circle. -/
theorem exists_isComposite_ring (hΨ : IsCrossing oS (o₁.sum o) o'
      (fun p => p.1.elim (fun s => .inr (u (s, p.2))) fun s => .inl (u₁ (s, p.2))) v Ψ)
    (h : IsCylinderJoin (o₁.sum o) oZ
      (fun p => p.1.elim (fun s => .inr (u (s, p.2))) fun s => .inl (u₁ (s, p.2))) i r t)
    (hZ : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) Z) (hF : F.IsHopfOver oZ φ U)
    (hφ : ∀ q ∈ i.source, φ (i q) = Sum.elim ψ₁ ψ q.2) (hφ' : ∀ s w, w ≠ 0 → φ (r (s, w)) = p s)
    (hq : Manifold3.IsMappingTorusMap oS (Diffeomorph.refl (𝓡 2) S ∞) oK q)
    (he : ∀ s x, e (q (s, x)) = (s, Circle.exp (-(2 * Real.pi * x)))) {ι ι₁ : Type} [Finite ι]
    [Finite ι₁] {N : ι → FloerSlice} {N₁ : ι₁ → FloerSlice} {a : ∀ i, (N i).Space → Y}
    {m : ∀ i, (N i).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {a₁ : ∀ i, (N₁ i).Space → Y₁}
    {m₁ : ∀ i, (N₁ i).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (ha : IsHopfDivision N o ψ a m)
    (ha₁ : IsHopfDivision N₁ o₁ ψ₁ a₁ m₁) {K : FloerSlice} {k : K.Space → K₀}
    {n : K.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hK : K.IsHopf oK (fun y => p (e y).1) k n)
    (hk : Bijective k) :
    ∃ (X : Bordism (Sum.elim N₁ N) (Sum.elim N₁ N))
      (L : Bordism (Sum.elim N₁ noSlice) (Sum.elim N₁ fun _ : Unit => K))
      (R : Bordism (Sum.elim N fun _ : Unit => K) (Sum.elim N noSlice)) (left : _) (right : _)
      (d : _) (d' : _), X.IsComposite L R left right d d' ∧
        X.IsHopfPart F U univ (Sum.rec (fun j p => i (p.1 - far, .inl (a₁ j p.2)))
            fun j p => i (p.1 - far, .inr (a j p.2)))
          (Sum.rec (fun j p => i (p.1 + far, .inl (a₁ j p.2)))
            fun j p => i (p.1 + far, .inr (a j p.2))) (Sum.rec m₁ m) (Sum.rec m₁ m) ∧
        L.IsHopfPart F U (i '' {q ∈ i.source | q.2 ∈ range .inl})
          (Sum.rec (fun j p => i (p.1 - far, .inl (a₁ j p.2))) fun j => j.elim)
          (Sum.rec (fun j p => i (p.1 + far, .inl (a₁ j p.2))) fun _ p =>
            r ((e (k p.2)).1, (Real.exp (2 * Real.pi * -(1 + p.1)⁻¹) : ℝ) * (e (k p.2)).2))
          (Sum.rec m₁ fun j => j.elim) (Sum.rec m₁ fun _ => n) ∧
        R.IsHopfPart F U (i '' {q ∈ i.source | q.2 ∈ range .inr})
          (Sum.rec (fun j p => i (p.1 - far, .inr (a j p.2))) fun _ p =>
            r ((e (k p.2)).1, (Real.exp (2 * Real.pi * (1 - p.1)⁻¹) : ℝ) * (e (k p.2)).2))
          (Sum.rec (fun j p => i (p.1 + far, .inr (a j p.2))) fun j => j.elim)
          (Sum.rec m fun _ => n) (Sum.rec m fun j => j.elim) := by
  have hfar : 1 < far := Real.one_lt_exp_iff.2 (by positivity)
  have hT := h.isTimed hΨ hfar.le
  obtain ⟨c₀, hc₀, hcs, hcs', hco, hc⟩ := h.exists_ring hΨ hq he
  have hD : IsClopen (range (.inr : Y → Y₁ ⊕ Y)) := isClopen_range_inr
  have hw (x : ℝ × K₀) : ((Real.exp (2 * Real.pi * x.1) : ℝ) * (e x.2).2 : ℂ) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (Circle.coe_ne_zero _)
  let c := c₀.restrOpen (Ioo (-1) 1 ×ˢ univ) (isOpen_Ioo.prod isOpen_univ)
  have hs : c.source = Ioo (-1) 1 ×ˢ univ := by
    rw [c₀.restrOpen_source, hc₀, univ_inter]
  have hcut := h.isCut_ring hΨ hD (fun s x => ⟨_, rfl⟩) (fun s x hx => by simp at hx) hs hc
    (fun j => j.elim : ∀ j : Empty, OpenPartialHomeomorph (ℝ × (noSlice j : FloerSlice).Space) Z)
  have hmem {s : ℝ} (hs : far < |s|) (y : Y₁ ⊕ Y) : (s, y) ∈ i.source := hT.mem_source _ hs
  have hneg {s : ℝ} (hs : s < -far) : far < |s| := lt_abs.2 (.inr (lt_neg.1 hs))
  have hpos {s : ℝ} (hs : far < s) : far < |s| := lt_abs.2 (.inl hs)
  have hl {s : ℝ} (hs : far < |s|) (y : Y₁) :
      i (s, .inl y) ∈ i '' {q ∈ i.source | q.2 ∉ range (.inr : Y → Y₁ ⊕ Y)} :=
    ⟨_, ⟨hmem hs _, by simp⟩, rfl⟩
  have hr {s : ℝ} (hs : far < |s|) (y : Y) :
      i (s, .inr y) ∈ i '' {q ∈ i.source | q.2 ∈ range (.inr : Y → Y₁ ⊕ Y)} :=
    ⟨_, ⟨hmem hs _, _, rfl⟩, rfl⟩
  have hct (x) (hx : x ∈ c.source) : |t (c x)| ≤ far := by
    refine (congrArg (|t ·|) (hc x)).trans_le ?_
    rw [h.time_right hΨ.isReglued.isOpenEmbedding_source.injective _ (hw x)]
    have h1 := abs_lt.2 (hs.le hx).1
    have h2 : ‖((Real.exp (2 * Real.pi * x.1) : ℝ) * (e x.2).2 : ℂ)‖ =
        Real.exp (2 * Real.pi * x.1) := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg (Real.exp_pos _).le]
    have h3 {s : ℝ} (hs : |s| < 1) : Real.exp (2 * Real.pi * s) ≤ far := Real.exp_le_exp.2 (by
      nlinarith [Real.pi_pos, (le_abs_self s).trans hs.le])
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [fold, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_inv, h2, ← Real.exp_neg, ← mul_neg, mul_two]
    exact add_le_add (h3 h1) (h3 (by rwa [abs_neg]))
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨X, L, R, left, right, d, d', h1, h2, h3, h4⟩ := exists_isHopfPart (N₁ := N₁) (N₂ := N)
    (N₁' := N₁) (N₂' := N) (K := K) (a₁ := fun j x => Sum.inl (a₁ j x))
    (a₂ := fun j x => Sum.inr (a j x)) (a₁' := fun j x => Sum.inl (a₁ j x))
    (a₂' := fun j x => Sum.inr (a j x)) hZ hF hT (zero_le_one.trans hfar.le)
    (fun p hp => hφ p (hT.mem_source p hp)) (fun V => exists_time_gt h
      hΨ.isReglued.isOpenEmbedding_source.injective hF.isHopfSpace hφ hφ' far)
    (ha₁.sum ha) (ha₁.sum ha) hK hk hs
    (hcs.mono inter_subset_left) (hcs'.mono inter_subset_left) (fun p _ => hco p)
    (fun x _ => (congrArg φ (hc x)).trans (hφ' _ _ (hw x))) hct hcut
    ⟨_, hl (hpos (lt_add_one far)) (u₁ (s₀, 0))⟩ ⟨_, hr (hpos (lt_add_one far)) (u (s₀, 0))⟩
    (fun j s y hs => hl (hneg hs) _) (fun j s y hs => hr (hneg hs) _)
    (fun j s y hs => hl (hpos hs) _) fun j s y hs => hr (hpos hs) _
  refine ⟨X, L, R, left, right, d, d', h1, h2.congr rfl ?_ ?_, h3.congr ?_ ?_ ?_,
    h4.congr rfl ?_ ?_⟩
  · exact Sum.rec (fun _ _ _ => rfl) fun _ _ _ => rfl
  · exact Sum.rec (fun _ _ _ => rfl) fun _ _ _ => rfl
  · congr! 3 with x
    rcases x.2 with y | y <;> simp
  · exact Sum.rec (fun _ _ _ => rfl) fun j => j.elim
  · exact Sum.rec (fun _ _ _ => rfl) fun _ p _ => hc _
  · exact Sum.rec (fun _ _ _ => rfl) fun _ p _ => hc _
  · exact Sum.rec (fun _ _ _ => rfl) fun j => j.elim

end Ring

section Tube

variable {S Y K₀ : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [Nonempty S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [CompactSpace Y] [T2Space Y]
  [TopologicalSpace K₀] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K₀] [IsManifold (𝓡 3) ∞ K₀]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)]
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {oK : Manifold.Orientation (𝓡 3) K₀} {u : S × ℝ → Y}
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y) 4} {F : QuaternionBundle T}
  {U : ℝ × Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {ψ : Y → ℂ × ℂ} {p : S → ℂ × ℂ}
  {q : S × ℝ → K₀} {e : K₀ ≃ₜ S × Circle}

/-- **A cylinder is cut along the boundary of a tube**, that is, along the product `K` of the
surface and the circle. -/
theorem exists_isComposite_tube (hu : IsOpenEmbedding u)
    (hus : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ u) (huo : (oS.prod realLine).Preserves o u)
    (hZ : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y))
    (hF : F.IsHopfOver (realLine.prod o) (fun x => ψ x.2) U) (hp : ∀ s x, ψ (u (s, x)) = p s)
    (hq : Manifold3.IsMappingTorusMap oS (Diffeomorph.refl (𝓡 2) S ∞) oK q)
    (he : ∀ s x, e (q (s, x)) = (s, Circle.exp (-(2 * Real.pi * x)))) {ι : Type} [Finite ι]
    {N : ι → FloerSlice} {a : ∀ i, (N i).Space → Y} {m : ∀ i, (N i).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (ha : IsHopfDivision N o ψ a m) {K : FloerSlice} {k : K.Space → K₀}
    {n : K.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hK : K.IsHopf oK (fun y => p (e y).1) k n)
    (hk : Bijective k) :
    ∃ (X : Bordism (Sum.elim N noSlice) (Sum.elim N noSlice))
      (L : Bordism (Sum.elim N noSlice) (Sum.elim N fun _ : Unit => K))
      (R : Bordism (Sum.elim noSlice fun _ : Unit => K) (Sum.elim noSlice noSlice)) (left : _)
      (right : _) (d : _) (d' : _), X.IsComposite L R left right d d' ∧
        (X.reindex (Equiv.sumEmpty _ _).symm (Equiv.sumEmpty _ _).symm).IsHopfPart F U univ
          (fun j p => (p.1 - far, a j p.2)) (fun j p => (p.1 + far, a j p.2)) m m ∧
        L.IsHopfPart F U (collarTube u '' {x | ‖x.2‖ ≤ 1})ᶜ
          (Sum.rec (fun j p => (p.1 - far, a j p.2)) fun j => j.elim)
          (Sum.rec (fun j p => (p.1 + far, a j p.2)) fun _ p => collarTube u ((e (k p.2)).1,
            -((Real.exp (2 * Real.pi * -(1 + p.1)⁻¹) : ℝ) * (e (k p.2)).2 : ℂ)⁻¹))
          (Sum.rec m fun j => j.elim) (Sum.rec m fun _ => n) := by
  have hfar : 1 < far := Real.one_lt_exp_iff.2 (by positivity)
  obtain ⟨c, hs, hcs, hcs', hco, hct, hc, hcut⟩ := exists_innerNeck hu hus huo hq he
    (fun j => j.elim : ∀ j : Empty,
      OpenPartialHomeomorph (ℝ × (noSlice j : FloerSlice).Space) (ℝ × Y))
  have hl {s : ℝ} (hs : far < |s|) (y : Y) : (s, y) ∈ (collarTube u '' {x | ‖x.2‖ ≤ 1})ᶜ := by
    rintro ⟨x, hx, h⟩
    have h1 : x.2.im = s := congrArg Prod.fst h
    exact ((h1 ▸ Complex.abs_im_le_norm x.2).trans hx).not_gt (hfar.trans hs)
  have hneg {s : ℝ} (hs : s < -far) : far < |s| := lt_abs.2 (.inr (lt_neg.1 hs))
  have hpos {s : ℝ} (hs : far < s) : far < |s| := lt_abs.2 (.inl hs)
  obtain ⟨s₀⟩ := ‹Nonempty S›
  obtain ⟨X, L, R, left, right, d, d', h1, h2, h3, -⟩ := exists_isHopfPart (N₁ := N) (N₂ := noSlice)
    (N₁' := N) (N₂' := noSlice) (K := K) hZ hF (isTimed_refl o far) (zero_le_one.trans hfar.le)
    (fun _ _ => rfl) (fun V hV ⟨z, hz⟩ => ⟨(far + 1, z.2), hF.isHopfSpace.subset_of_isPreconnected
      hV (isPreconnected_univ.prod isPreconnected_singleton) (x := z) ⟨trivial, rfl⟩ hz
      (fun y hy => congrArg ψ hy.2) ⟨trivial, rfl⟩, lt_abs.2 (.inl (lt_add_one far))⟩)
    ha.elim_noSlice ha.elim_noSlice hK hk hs hcs hcs' hco
    (fun x _ => (congrArg (fun x => ψ x.2) (hc x)).trans (hp _ _)) hct hcut
    ⟨_, hl (hpos (lt_add_one far)) (u (s₀, 0))⟩ ⟨_, (s₀, 0), by simp, rfl⟩
    (fun j s y hs => hl (hneg hs) _) (fun j => j.elim) (fun j s y hs => hl (hpos hs) _)
    fun j => j.elim
  refine ⟨X, L, R, left, right, d, d', h1,
    h2.reindex (Equiv.sumEmpty _ _).symm (Equiv.sumEmpty _ _).symm, h3.congr rfl ?_ ?_⟩
  · exact Sum.rec (fun _ _ _ => rfl) fun j => j.elim
  · exact Sum.rec (fun _ _ _ => rfl) fun _ p _ => hc _

end Tube

end FurtherProofs.Orbifold
