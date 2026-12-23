/-
Built pieces along families of fields.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Side

/-!
# Built pieces along families of fields

The pieces built from a corner depend only on its functions, not on the field.  So along a family
of fields with a common level, built pieces are carried as long as the orbits to zeros of index
two start in moving sides of the level.

## Main results

* `HandleCalculus.Trisect.IsBuilt.isCarried_fields`: one corner of two fields.
* `HandleCalculus.Trisect.IsBuilt.isCarried_fieldFamily`: a family of fields with moving sides.
-/

noncomputable section

open Set Filter Canon Bridge.HeegaardStable
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]

/-- Pieces built from one corner for two fields are carried into each other. -/
theorem IsBuilt.isCarried_fields {X Y : M → EuclideanSpace ℝ (Fin 4)} {φ ψ : ℝ → M → M}
    {A : Corner M} {T T' : Fin 3 → Set M} (hT : IsBuilt X φ A T) (hT' : IsBuilt Y ψ A T')
    (o : Manifold.Orientation (𝓡 4) M) : IsCarried o T T' := by
  obtain ⟨hA, δ, η, hs, rfl⟩ := hT
  obtain ⟨hA', δ', η', hs', rfl⟩ := hT'
  have hd : 0 < min δ δ' := lt_min hs.scale_pos hs'.scale_pos
  obtain ⟨ε, h0, h1⟩ := ((IsScale.isCarried (o := o) hA hs ⟨hd, min_le_left _ _⟩).and
    (IsScale.isCarried (o := o) hA' hs' ⟨hd, min_le_right _ _⟩)).exists
  exact h0.trans h1.symm

/-- **Built pieces are carried along a family of fields with moving sides of one level.** -/
theorem IsBuilt.isCarried_fieldFamily {W : ℝ → M → EuclideanSpace ℝ (Fin 4)}
    {φ : ℝ → ℝ → M → M} {h k : M → ℝ} {N : ℝ → M → ℝ}
    (hW : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) (𝓡 4).tangent ∞
      (fun q : ℝ × M => (⟨q.2, W q.1 q.2⟩ : TangentBundle (𝓡 4) M)))
    (hN : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => N q.1 q.2))
    (hflow : ∀ u ∈ Icc (0 : ℝ) 1, IsConvergentFlow (W u) (φ u))
    (hh : ∀ u ∈ Icc (0 : ℝ) 1, IsFlowCut (W u) h)
    (hk : ∀ u ∈ Icc (0 : ℝ) 1, IsFlowCut (W u) k)
    (hzero : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p i, IsLinearZero (W u) p i → IsLinearZero (W 0) p i)
    (hzero' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p i, IsLinearZero (W 0) p i → IsLinearZero (W u) p i)
    (hneg : ∀ p i, IsLinearZero (W 0) p i → (h p < 0 ↔ i ≤ 1) ∧ (k p < 0 ↔ i ≤ 2))
    (hindep : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, h x = 0 → N u x = 0 → LinearIndependent ℝ
      ![differential (𝓡 4) 𝓘(ℝ, ℝ) h x, differential (𝓡 4) 𝓘(ℝ, ℝ) (N u) x])
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, ∀ y q, h y = 0 → IsLinearZero (W u) q 2 →
      Tendsto (fun t => φ u t y) atTop (𝓝 q) → N u y < 0)
    {v w : M → ℝ} {T T' : Fin 3 → Set M} (hT : IsBuilt (W 0) (φ 0) ⟨h, N 0, v⟩ T)
    (hT' : IsBuilt (W 1) (φ 1) ⟨h, N 1, w⟩ T') (o : Manifold.Orientation (𝓡 4) M) :
    IsCarried o T T' := by
  have hNu : ∀ u, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (N u) := fun u =>
    hN.comp (contMDiff_const.prodMk contMDiff_id)
  have hn1 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ q i, IsLinearZero (W u) q i → (h q < 0 ↔ i ≤ 1) :=
    fun u hu q i hq => (hneg q i (hzero u hu q i hq)).1
  have hn2 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ q i, IsLinearZero (W u) q i → (k q < 0 ↔ i ≤ 2) :=
    fun u hu q i hq => (hneg q i (hzero u hu q i hq)).2
  -- at each time there is a corner
  have hex : ∀ u ∈ Icc (0 : ℝ) 1, ∃ v, (Corner.mk h (N u) v).IsOf (W u) (φ u) := by
    intro u hu
    obtain ⟨S, hS⟩ := exists_isCornerFamily (P := Unit) (hflow u hu)
      (isCutFamily_const (hflow u hu).contMDiff_field (hh u hu))
      (isRatedFamily_const (hflow u hu).contMDiff_field (hNu u)) (fun _ => hn1 u hu) (hk u hu)
      (hn2 u hu) (fun _ => hindep u hu) fun _ => hK u hu
    exact ⟨_, hS S le_rfl⟩
  let P : ℝ → ℝ → Prop := fun a b => ∀ v w T T', IsBuilt (W a) (φ a) ⟨h, N a, v⟩ T →
    IsBuilt (W b) (φ b) ⟨h, N b, w⟩ T' → IsCarried o T T'
  refine isPreconnected_Icc.induction₂ P ?_ ?_ (fun a b _ _ hab v w T T' hT hT' =>
    (hab w v T' T hT' hT).symm) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    v w T T' hT hT'
  · intro a ha
    obtain ⟨v₀, hv₀⟩ := hex a ha
    have hcv : IsFlowCut (W a) v₀ := hv₀.cut_top.isFlowCut ()
    have hrate : Continuous fun q : ℝ × M =>
        differential (𝓡 4) 𝓘(ℝ, ℝ) v₀ q.2 (W q.1 q.2) :=
      (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).continuous.comp
        ((hcv.contMDiff.continuous_tangentMap (by simp)).comp hW.continuous)
    have hpos : ∀ᶠ b in 𝓝 a, ∀ x, h x = 0 → 0 ≤ N b x → 0 < v₀ x := by
      refine (isCompact_univ.eventually_forall_of_forall_eventually
        (P := fun b x => h x = 0 → 0 ≤ N b x → 0 < v₀ x) fun x _ => ?_).mono
          fun b hb x => hb x (mem_univ x)
      rcases eq_or_ne (h x) 0 with h0 | h0
      · rcases le_or_gt 0 (N a x) with hn | hn
        · filter_upwards [((hcv.contMDiff.continuous.comp continuous_snd).tendsto (a, x)).eventually
            (eventually_gt_nhds (hv₀.top_pos () x h0 hn))] with z hz
          exact fun _ _ => hz
        · filter_upwards [(hN.continuous.tendsto (a, x)).eventually
            (eventually_lt_nhds hn)] with z hz
          exact fun _ hz' => absurd hz' hz.not_ge
      · filter_upwards [(((hh a ha).contMDiff.continuous.comp continuous_snd).tendsto
          (a, x)).eventually (eventually_ne_nhds h0)] with z hz
        exact fun hz' => absurd hz' hz
    obtain ⟨ε, hε, hball⟩ :=
      Metric.eventually_nhds_iff.1 ((hcv.eventually_of_continuous hrate).and hpos)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds a hε), self_mem_nhdsWithin]
      with b hb hbI
    intro v w T T' hT hT'
    have hcorner : ∀ c, dist c a < ε → (∀ x, h x = 0 → N c x = 0 → LinearIndependent ℝ
        ![differential (𝓡 4) 𝓘(ℝ, ℝ) h x, differential (𝓡 4) 𝓘(ℝ, ℝ) (N c) x]) →
        (Corner.mk h (N c) v₀).IsOf (W b) (φ b) := fun c hc hi =>
      { flow := fun _ => hflow b hbI
        cut_level := isCutFamily_const (hflow b hbI).contMDiff_field (hh b hbI)
        rated_side := isRatedFamily_const (hflow b hbI).contMDiff_field (hNu c)
        cut_top := isCutFamily_const (hflow b hbI).contMDiff_field (hball hb).1
        level_neg_iff := fun _ => hn1 b hbI
        top_neg_iff := fun _ q i hq =>
          hv₀.top_neg_iff () q i (hzero' a ha q i (hzero b hbI q i hq))
        indep := fun _ => hi
        top_pos := fun _ => (hball hc).2 }
    have hA := hcorner a (by simpa using hε) (hindep a ha)
    obtain ⟨δ₀, hδ₀, hb0⟩ := hv₀.exists_isBuilt
    obtain ⟨η, -, hS⟩ := hb0 δ₀ ⟨hδ₀, le_rfl⟩
    obtain ⟨δ₁, hδ₁, hb1⟩ := hA.exists_isBuilt
    obtain ⟨η', -, hS'⟩ := hb1 δ₁ ⟨hδ₁, le_rfl⟩
    -- the sides move within one field
    have hc : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ∈ Icc (0 : ℝ) 1 ∧
        dist (a + t * (b - a)) a < ε := fun t ht => by
      refine ⟨(convex_Icc (0 : ℝ) 1).add_smul_sub_mem ha hbI ht, ?_⟩
      rw [Metric.mem_ball, Real.dist_eq] at hb
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hb
    have hN' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞
        fun q : ℝ × M => N (a + q.1 * (b - a)) q.2 :=
      hN.comp ((contMDiff_const.add (contMDiff_fst.mul contMDiff_const)).prodMk contMDiff_snd)
    refine ((hT.isCarried_upper hS o).trans (hS.isCarried_fields hS' o)).trans
      (IsBuilt.isCarried_family (H := fun _ => h) (N := fun t => N (a + t * (b - a)))
        ((hh a ha).contMDiff.comp contMDiff_snd) hN' (fun _ _ => hh b hbI)
        (fun _ _ => hn1 b hbI) (fun t ht => hindep _ (hc t ht).1)
        (fun t ht y q => (hcorner _ (hc t ht).2 (hindep _ (hc t ht).1)).side_neg)
        (v := v₀) (w := w) (by simpa using hS') (by simpa using hT') o)
  · intro a b c _ hb _ hab hbc v w T T' hT hT'
    obtain ⟨v₀, hv₀⟩ := hex b hb
    obtain ⟨δ₀, hδ₀, hb0⟩ := hv₀.exists_isBuilt
    obtain ⟨η, -, hS⟩ := hb0 δ₀ ⟨hδ₀, le_rfl⟩
    exact (hab v v₀ T _ hT hS).trans (hbc v₀ w _ T' hS hT')

end HandleCalculus.Trisect

end
