/-
Sheets of an embedded surface do not cross.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Lasagna.Cutting.Ball

/-!
# Sheets of a surface

An injective continuous map of an open set of a plane into a surface has an open image in it, off
the boundary: this is invariance of domain.  So nothing else of the surface comes near its points.
In particular no surface consists of the annulus `ρ • T i (t, p)` over a parallel of a link, of a
second annulus over an arc that runs through `p`, and of further points, even if a ball that meets
the two in a disc of the second annulus is taken out.

## Main results

* `Lasagna.Surface.image_mem_nhdsWithin`: sheets are open.
* `Lasagna.Surface.false_of_crossing`: sheets do not cross.
* `Lasagna.Surface.false_of_arc_through`: an annulus over an arc that runs through the coordinate
  of a parallel is not embedded together with the annulus of the parallel.
-/

open scoped Manifold ContDiff Topology
open Module Set Function Metric Filter

noncomputable section

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W]

/-- **Sheets are open.**  An injective continuous map of an open set of a plane into a surface has
an open image in the surface, without boundary points. -/
theorem Surface.image_mem_nhdsWithin (S : Surface I W) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hF : finrank ℝ F = 2) {U : Set F} (hU : IsOpen U)
    {f : F → W} (hf : ContinuousOn f U) (hi : InjOn f U) (hS : MapsTo f U S.carrier) {p : F}
    (hp : p ∈ U) : f p ∉ S.boundary ∧ f '' U ∈ 𝓝[S.carrier] (f p) := by
  obtain ⟨X, _, _, _, _, _, -, j, -, hj, hji, -, -, -, -, hc, hb, -⟩ := S.exists_parametrization'
  have hemb : Topology.IsEmbedding j := (hj.continuous.isClosedEmbedding hji).isEmbedding
  have hX : Nonempty X := ⟨(hc.subset (hS hp)).choose⟩
  have hΦ : ∀ x ∈ U, j (invFun j (f x)) = f x := fun x hx => invFun_eq (hc.subset (hS hx))
  set Φ : F → X := fun x => invFun j (f x)
  have hΦc : ContinuousOn Φ U := hemb.continuousOn_iff.2 (hf.congr fun x hx => hΦ x hx)
  set e := extChartAt (𝓡∂ 2) (Φ p)
  have hV : IsOpen (U ∩ Φ ⁻¹' e.source) :=
    hΦc.isOpen_inter_preimage hU (isOpen_extChartAt_source (Φ p))
  have hpV : p ∈ U ∩ Φ ⁻¹' e.source := ⟨hp, mem_extChartAt_source (Φ p)⟩
  have hopen : IsOpen ((e ∘ Φ) '' (U ∩ Φ ⁻¹' e.source)) := by
    refine Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp [hF]) hV
      ((continuousOn_extChartAt (Φ p)).comp (hΦc.mono inter_subset_left) fun x hx => hx.2) ?_
    intro x hx y hy h
    exact hi hx.1 hy.1 ((hΦ x hx.1).symm.trans
      ((congrArg j (e.injOn hx.2 hy.2 h)).trans (hΦ y hy.1)))
  have hint : (𝓡∂ 2).IsInteriorPoint (Φ p) := by
    refine interior_maximal ?_ hopen (mem_image_of_mem _ hpV)
    rintro _ ⟨x, hx, rfl⟩
    exact extChartAt_target_subset_range (Φ p) (e.map_source hx.2)
  refine ⟨?_, ?_⟩
  · rw [hb]
    rintro ⟨s, hs, hsp⟩
    rw [hji (hsp.trans (hΦ p hp).symm)] at hs
    exact (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 hint hs
  · rw [hc, ← hΦ p hp, ← hemb.map_nhds_eq, mem_map]
    have h := (continuousOn_extChartAt (I := 𝓡∂ 2) (Φ p)).isOpen_inter_preimage
      (isOpen_extChartAt_source (Φ p)) hopen
    filter_upwards [h.mem_nhds ⟨mem_extChartAt_source (Φ p), mem_image_of_mem _ hpV⟩]
      with x ⟨hx, y, hy, hyx⟩
    exact ⟨y, hy.1, (hΦ y hy.1).symm.trans (congrArg j (e.injOn hy.2 hx hyx))⟩

variable {o : Manifold.Orientation I W}

/-- **Sheets do not cross.**  Let a surface consist of two sets `C` and `A` without the interior of
a ball, which meets them within `A`, and only in boundary points on its sphere.  Let a sheet of `C`
have no open part in `A`.  Then no path in `A` runs into the sheet from outside. -/
theorem Surface.false_of_crossing [FiniteDimensional ℝ E] (S : Surface I W) (b : Ball o)
    {C A : Set W} (hS : S.carrier = (C ∪ A) \ b.toFun '' ball 0 1) (hA : b.image ∩ (C ∪ A) ⊆ A)
    (hb : b.toFun '' sphere 0 1 ∩ (C ∪ A) ⊆ S.boundary) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hF : finrank ℝ F = 2) {U : Set F} (hU : IsOpen U)
    {f : F → W} (hf : ContinuousOn f U) (hi : InjOn f U) (hC : MapsTo f U C)
    (hd : ∀ x ∈ U, x ∈ closure {y ∈ U | f y ∉ A}) {p : F} (hp : p ∈ U) {γ : ℝ → W} {s₀ : ℝ}
    (hγ : ContinuousAt γ s₀) (hγ₀ : γ s₀ = f p)
    (hγA : ∀ᶠ s in 𝓝[≠] s₀, γ s ∈ A ∧ γ s ∉ f '' U) : False := by
  have hout : ∀ x ∈ U, f x ∉ b.toFun '' ball 0 1 := fun x hx hxb => by
    have h1 : f ⁻¹' (b.toFun '' ball 0 1) ∈ 𝓝 x :=
      (hf.continuousAt (hU.mem_nhds hx)).preimage_mem_nhds (b.isOpen_image_ball.mem_nhds hxb)
    obtain ⟨y, hy, hyU, hyA⟩ := mem_closure_iff_nhds.1 (hd x hx) _ h1
    exact hyA (hA ⟨image_mono ball_subset_closedBall hy, Or.inl (hC hyU)⟩)
  obtain ⟨h1, h2⟩ := S.image_mem_nhdsWithin hF hU hf hi
    (fun x hx => hS ▸ ⟨Or.inl (hC hx), hout x hx⟩) hp
  have h3 : f p ∉ b.image := by
    rintro ⟨y, hy, hyp⟩
    rcases (mem_closedBall.1 hy).lt_or_eq with h | h
    · exact hout p hp ⟨y, mem_ball.2 h, hyp⟩
    · exact h1 (hb ⟨⟨y, mem_sphere.2 h, hyp⟩, Or.inl (hC hp)⟩)
  have h4 : IsClosed b.image := by
    obtain ⟨V, hV, hcV, hbV, -⟩ := b.exists_open'
    exact ((isCompact_closedBall _ _).image_of_continuousOn (hbV.continuousOn.mono hcV)).isClosed
  have h5 : ∀ᶠ s in 𝓝[≠] s₀, γ s ∉ b.image := (hγ.eventually
    (hγ₀ ▸ h4.isOpen_compl.mem_nhds h3)).filter_mono nhdsWithin_le_nhds
  have h6 : Tendsto γ (𝓝[≠] s₀) (𝓝[S.carrier] (f p)) := tendsto_nhdsWithin_iff.2
    ⟨hγ₀ ▸ hγ.tendsto.mono_left nhdsWithin_le_nhds, (hγA.and h5).mono fun s hs =>
      hS ▸ ⟨Or.inr hs.1.1, fun h => hs.2 (image_mono ball_subset_closedBall h)⟩⟩
  obtain ⟨s, hs, hs'⟩ := ((h6.eventually h2).and hγA).exists
  exact hs'.2 hs

/-- **An arc through a parallel.**  Let `α` be an arc of the disc that runs through `p` at one
inner time `s₀`, and `β` its radius, less than `1` and more than `1/2` at that time.  Then no
surface consists of a set with the annulus `ρ • T i (t, p)`, `1/2 ≤ ρ ≤ 1`, and of the annulus
`β s • T i (t, α s)`, without a ball that meets them in a disc `D` of the second annulus, with the
rim of `D` in the boundary. -/
theorem Surface.false_of_arc_through {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L) (i : Fin m)
    {p : ℂ} {α : ℝ → ℂ} {β : ℝ → ℝ} (hα : Continuous α) (hβ : Continuous β)
    (hβ₀ : ∀ s, 0 < β s) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) (hp : α s₀ = p)
    (hp' : ∀ s, α s = p → s = s₀) (h₁ : β s₀ ∈ Ioo (1 / 2 : ℝ) 1)
    {C A D : Set (EuclideanSpace ℝ (Fin 4))}
    (hA : A = {x | ∃ t : ℝ, ∃ s ∈ Icc (0 : ℝ) 1,
      x = β s • (T i (t, α s) : EuclideanSpace ℝ (Fin 4))})
    (hC : ∀ t : ℝ, ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, ρ • (T i (t, p) : EuclideanSpace ℝ (Fin 4)) ∈ C)
    (S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4))) (b : Ball (Manifold.Orientation.euclidean 4))
    (hS : S.carrier = (C ∪ A) \ b.toFun '' ball 0 1)
    (hD : b.toFun '' closedBall 0 1 ∩ (C ∪ A) = b.toFun '' D) (hDA : b.toFun '' D ⊆ A)
    (hb : b.toFun '' D \ b.toFun '' ball 0 1 ⊆ S.boundary) : False := by
  have hnorm : ∀ (q : ℝ × ℂ) {ρ : ℝ}, 0 < ρ → ‖ρ • (T i q : EuclideanSpace ℝ (Fin 4))‖ = ρ :=
    fun q ρ h => by rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg h.le]
  have key : ∀ {q q' : ℝ × ℂ} {ρ ρ' : ℝ}, 0 < ρ → 0 < ρ' →
      ρ • (T i q : EuclideanSpace ℝ (Fin 4)) = ρ' • (T i q' : EuclideanSpace ℝ (Fin 4)) →
      ρ = ρ' ∧ T i q = T i q' := fun {q q' ρ ρ'} h h' e => by
    have e1 : ρ = ρ' := (hnorm q h).symm.trans ((congrArg norm e).trans (hnorm q' h'))
    subst e1
    exact ⟨rfl, Subtype.ext (smul_right_injective _ h.ne' e)⟩
  have hpos : ∀ {x : ℝ × ℝ}, x ∈ Ioo (-Real.pi) Real.pi ×ˢ Ioo (1 / 2 : ℝ) 1 → 0 < x.2 :=
    fun hx => lt_trans (by norm_num) hx.2.1
  have hTc : Continuous fun q : ℝ × ℂ => (T i q : EuclideanSpace ℝ (Fin 4)) :=
    continuous_subtype_val.comp (T.contMDiff i).continuous
  refine S.false_of_crossing b hS (hD.trans_subset hDA) (fun x hx => hb ?_)
    (F := ℝ × ℝ) (by simp) (U := Ioo (-Real.pi) Real.pi ×ˢ Ioo (1 / 2 : ℝ) 1)
    (isOpen_Ioo.prod isOpen_Ioo) (f := fun x => x.2 • (T i (x.1, p) : EuclideanSpace ℝ (Fin 4)))
    (continuous_snd.smul (hTc.comp (continuous_fst.prodMk continuous_const))).continuousOn
    (fun x hx y hy h => ?_) (fun x hx => hC _ _ (Ioo_subset_Icc_self hx.2)) (fun x hx => ?_)
    (p := (0, β s₀)) ⟨by simp [Real.pi_pos], h₁⟩
    (γ := fun s => β s • (T i (0, α s) : EuclideanSpace ℝ (Fin 4))) (s₀ := s₀)
    (hβ.smul (hTc.comp (continuous_const.prodMk hα))).continuousAt (by simp only [hp]) ?_
  · obtain ⟨⟨y, hy, rfl⟩, hx⟩ := hx
    refine ⟨hD.subset ⟨mem_image_of_mem _ (sphere_subset_closedBall hy), hx⟩, ?_⟩
    exact b.sphereMap_notMem_image_ball ⟨y, hy⟩
  · obtain ⟨h1, h2⟩ := key (hpos hx) (hpos hy) h
    obtain ⟨-, -, k, hk⟩ := T.injective h2
    have h3 : k = 0 := by
      have h4 : |(k : ℝ)| < 1 := by
        have h5 : |(k : ℝ) * (2 * Real.pi)| < 1 * (2 * Real.pi) := by
          rw [← hk, abs_lt]
          constructor <;> linarith [hx.1.1, hx.1.2, hy.1.1, hy.1.2]
        rw [abs_mul, abs_of_pos Real.two_pi_pos] at h5
        exact lt_of_mul_lt_mul_right h5 Real.two_pi_pos.le
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
    rw [h3, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    exact Prod.ext hk h1
  · refine closure_mono ?_ (((dense_compl_singleton (β s₀)).preimage isOpenMap_snd
      ).open_subset_closure_inter (isOpen_Ioo.prod isOpen_Ioo) hx)
    rintro y ⟨hy, hy'⟩
    refine ⟨hy, fun h => hy' ?_⟩
    rw [hA] at h
    obtain ⟨t, s, -, h⟩ := h
    obtain ⟨h1, h2⟩ := key (hpos hy) (hβ₀ s) h
    exact h1.trans (congrArg β (hp' s (T.injective h2).2.1.symm))
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hs₀)]
      with s hs hs'
    refine ⟨hA ▸ ⟨0, s, Ioo_subset_Icc_self hs', rfl⟩, ?_⟩
    rintro ⟨x, hx, h⟩
    exact hs (hp' s (T.injective (key (hpos hx) (hβ₀ s) h).2).2.1.symm)

end Lasagna

end
