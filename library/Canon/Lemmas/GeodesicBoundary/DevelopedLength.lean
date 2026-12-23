/-
The path distance of a half-space atlas as an infimum of lengths of developed paths.
-/
import Canon.Lemmas.GeodesicBoundary.CoverDeveloping
import Canon.Lemmas.GeodesicBoundary.PathDistance

/-!
# Lengths of developed paths

A path `γ` of a space `M` with half-space charts is developed into hyperbolic space by a path `δ`
that is near each parameter a chart after `γ`, followed by an isometry.  The length of `γ` is the
total variation of `δ`.  The infimum of the lengths of the paths that join two points is the path
distance of the atlas.

* `ComparisonTheorems.GeodesicBoundary.IsDeveloping.exists_trans`: a concatenation of two developed paths
  is developed by a path whose length is at most the sum of the lengths.
* `ComparisonTheorems.GeodesicBoundary.IsHalfSpaceAtlas.isPathDistance_iInf`: the path distance.
-/

open Set Filter Topology unitInterval Hyperbolic
open scoped ENNReal

namespace ComparisonTheorems.GeodesicBoundary

/-- The first half of a concatenation of two paths. -/
theorem trans_apply_of_le {X : Type*} [TopologicalSpace X] {a b c : X} (γ : Path a b)
    (γ' : Path b c) {t : I} (ht : (t : ℝ) ≤ 1 / 2) :
    (γ.trans γ') t = γ (projIcc 0 1 zero_le_one (2 * (t : ℝ))) := by
  rw [← Path.extend_extends', Path.extend_trans_of_le_half _ _ ht]
  rfl

/-- The second half of a concatenation of two paths. -/
theorem trans_apply_of_ge {X : Type*} [TopologicalSpace X] {a b c : X} (γ : Path a b)
    (γ' : Path b c) {t : I} (ht : 1 / 2 ≤ (t : ℝ)) :
    (γ.trans γ') t = γ' (projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)) := by
  rw [← Path.extend_extends', Path.extend_trans_of_half_le _ _ ht]
  rfl

variable {M : Type*} [TopologicalSpace M] {A : Set (PartialHomeomorph M UpperHalfSpace)}

/-- A developing map of half-space charts is continuous. -/
theorem IsDeveloping.continuous {E : Type*} [TopologicalSpace E] {p : E → M}
    {dev : E → UpperHalfSpace} (hA : IsHalfSpaceAtlas A) (hp : Continuous p)
    (h : IsDeveloping A p dev) : Continuous dev := by
  refine continuous_iff_continuousAt.2 fun e => ?_
  obtain ⟨φ, hφ, he⟩ := hA.exists_mem_source (p e)
  obtain ⟨g, hg⟩ := h φ hφ e he
  have hc : ContinuousAt φ (p e) :=
    φ.continuousOn.continuousAt ((hA.isOpen_source φ hφ).mem_nhds he)
  exact (g.continuous.continuousAt.comp
    (ContinuousAt.comp (g := φ) hc hp.continuousAt)).congr (hg.mono fun _ hq => hq.symm)

/-- A concatenation of two developed paths is developed by a path whose length is at most the sum of
the lengths. -/
theorem IsDeveloping.exists_trans (hA : IsHalfSpaceAtlas A) {x y z : M} {γ : Path x y}
    {γ' : Path y z} {δ δ' : I → UpperHalfSpace} (h : IsDeveloping A γ δ)
    (h' : IsDeveloping A γ' δ') : ∃ ε : I → UpperHalfSpace, IsDeveloping A (γ.trans γ') ε ∧
      eVariationOn ε univ ≤ eVariationOn δ univ + eVariationOn δ' univ := by
  obtain ⟨φ, hφ, hy⟩ := hA.exists_mem_source y
  obtain ⟨g, hg⟩ := h φ hφ 1 (by rwa [γ.target])
  obtain ⟨g', hg'⟩ := h' φ hφ 0 (by rwa [γ'.source])
  set k := g * g'⁻¹
  have hk : ∀ p, k (g' p) = g p := fun p => by
    rw [IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]
  let α : Path (δ 0) (δ 1) := ⟨⟨δ, h.continuous hA γ.continuous⟩, rfl, rfl⟩
  let β : Path (δ 1) (k (δ' 1)) := ⟨⟨fun t => k (δ' t), k.continuous.comp
    (h'.continuous hA γ'.continuous)⟩, by
      change k (δ' 0) = δ 1
      rw [hg'.self_of_nhds, hg.self_of_nhds, hk, γ.target, γ'.source], rfl⟩
  have ha : Continuous fun t : I => projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ)) := by fun_prop
  have hb : Continuous fun t : I => projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1) := by fun_prop
  refine ⟨α.trans β, fun ψ hψ t ht => ?_, (Path.eVariationOn_trans_le α β).trans_eq ?_⟩
  · rcases lt_trichotomy (t : ℝ) (1 / 2) with hlt | heq | hgt
    · have hev : ∀ᶠ s : I in 𝓝 t, (s : ℝ) < 1 / 2 :=
        continuous_subtype_val.continuousAt.eventually (gt_mem_nhds hlt)
      rw [trans_apply_of_le γ γ' hlt.le] at ht
      obtain ⟨f, hf⟩ := h ψ hψ _ ht
      refine ⟨f, ?_⟩
      filter_upwards [hev, ha.continuousAt.eventually hf] with s hs hfs
      rw [trans_apply_of_le α β hs.le, trans_apply_of_le γ γ' hs.le]
      exact hfs
    · have hyψ : y ∈ ψ.source := by
        rw [trans_apply_of_le γ γ' heq.le, heq] at ht
        norm_num at ht
        exact ht
      obtain ⟨f, hf⟩ := hA.transition ψ hψ φ hφ y ⟨hyψ, hy⟩
      have ha1 : projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ)) = 1 := by
        rw [heq]
        norm_num
      have hb0 : projIcc (0 : ℝ) 1 zero_le_one (2 * (t : ℝ) - 1) = 0 := by
        rw [heq]
        norm_num
      have h1 := (ha.tendsto t).eventually (p := fun q => δ q = g (φ (γ q)))
        (by rw [ha1]; exact hg)
      have h2 := (hb.tendsto t).eventually (p := fun q => δ' q = g' (φ (γ' q)))
        (by rw [hb0]; exact hg')
      have h3 : ∀ᶠ s in 𝓝 t, φ ((γ.trans γ') s) = f (ψ ((γ.trans γ') s)) :=
        (γ.trans γ').continuous.continuousAt.eventually (by
          rw [trans_apply_of_le γ γ' heq.le, ha1, γ.target]
          exact hf)
      refine ⟨f.trans g, ?_⟩
      filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
      change _ = g (f _)
      rw [← hs3]
      rcases le_total (s : ℝ) (1 / 2) with hs | hs
      · rw [trans_apply_of_le α β hs, trans_apply_of_le γ γ' hs]
        exact hs1
      · rw [trans_apply_of_ge α β hs, trans_apply_of_ge γ γ' hs]
        change k (δ' _) = _
        rw [hs2, hk]
    · have hev : ∀ᶠ s : I in 𝓝 t, 1 / 2 < (s : ℝ) :=
        continuous_subtype_val.continuousAt.eventually (lt_mem_nhds hgt)
      rw [trans_apply_of_ge γ γ' hgt.le] at ht
      obtain ⟨f, hf⟩ := h' ψ hψ _ ht
      refine ⟨f.trans k, ?_⟩
      filter_upwards [hev, hb.continuousAt.eventually hf] with s hs hfs
      rw [trans_apply_of_ge α β hs.le, trans_apply_of_ge γ γ' hs.le]
      change k (δ' _) = k (f _)
      rw [hfs]
  · congr 1
    simp only [eVariationOn]
    refine iSup_congr fun p => Finset.sum_congr rfl fun i _ => ?_
    exact k.isometry.edist_eq _ _

/-- **The infimum of the lengths of the developed paths is the path distance of the atlas.** -/
theorem IsHalfSpaceAtlas.isPathDistance_iInf (hA : IsHalfSpaceAtlas A) :
    IsPathDistance A fun x y => ⨅ (γ : Path x y) (δ : I → UpperHalfSpace)
      (_ : IsDeveloping A γ δ), eVariationOn δ univ := by
  refine ⟨fun x y z => ?_, fun φ hφ x hx => ?_, fun e htri hloc x y => ?_⟩
  · simp only [ENNReal.iInf_add, ENNReal.add_iInf]
    refine le_iInf fun γ' => le_iInf fun δ' => le_iInf fun h' => le_iInf fun γ => le_iInf fun δ =>
      le_iInf fun h => ?_
    obtain ⟨ε, hε, hle⟩ := h.exists_trans hA h'
    exact (iInf_le_of_le (γ.trans γ') (iInf_le_of_le ε (iInf_le _ hε))).trans hle
  · obtain ⟨k, hk, r, hr, hrk⟩ := hA.exists_closedBall_subset hφ (φ.map_source hx)
    have hc : ContinuousAt φ x := φ.continuousOn.continuousAt ((hA.isOpen_source φ hφ).mem_nhds hx)
    refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ x) r, inter_mem ((hA.isOpen_source φ hφ).mem_nhds hx)
      (hc.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)), fun y hy z hz => ?_⟩
    obtain ⟨c, hcs, hle⟩ := exists_path_of_segment hy.1 hz.1 fun w hw =>
      mem_target_of_dist_add_eq hk hrk (φ.map_source hy.1) hy.2 (φ.map_source hz.1) hz.2 hw
    have hdev : IsDeveloping A c fun t => φ (c t) := fun ψ hψ t ht => by
      obtain ⟨g, hg⟩ := hA.transition ψ hψ φ hφ (c t) ⟨ht, hcs t⟩
      exact ⟨g, c.continuous.continuousAt.eventually hg⟩
    exact (iInf_le_of_le c (iInf₂_le_of_le _ hdev le_rfl)).trans hle
  · refine le_iInf fun γ => le_iInf fun δ => le_iInf fun h => ?_
    have key := le_eVariationOn htri (c := γ) (f := δ) fun t => by
      obtain ⟨φ, hφ, ht⟩ := hA.exists_mem_source (γ t)
      obtain ⟨W, hW, hle⟩ := hloc φ hφ (γ t) ht
      obtain ⟨g, hg⟩ := h φ hφ t ht
      refine ⟨_, inter_mem hg (γ.continuous.continuousAt.preimage_mem_nhds hW),
        fun s hs s' hs' => ?_⟩
      have e1 : δ s = g (φ (γ s)) := hs.1
      have e2 : δ s' = g (φ (γ s')) := hs'.1
      rw [e1, e2, g.isometry.edist_eq]
      exact hle _ hs.2 _ hs'.2
    rwa [γ.source, γ.target] at key

end ComparisonTheorems.GeodesicBoundary
