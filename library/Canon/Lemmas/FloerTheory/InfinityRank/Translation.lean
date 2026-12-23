/-
The transition class of a tuple when the base point moves across an upper circle.
-/
import Canon.Lemmas.FloerApplications.Cosmetic.TransitionTwist
import Canon.Lemmas.FloerTheory.InfinityRank.BandRow
import Canon.Lemmas.FloerAnalysis.HAT.Generators

/-!
# Moving the base point across an upper circle

Two base points close to each other on the two sides of an upper circle give each tuple two
classes whose transition classes differ, up to a class of degree zero along the lower circles, by
one class of degree `±1` along that circle and zero along the other upper circles: the sign does
not depend on the tuple.

Ozsváth–Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, Lemma
2.19.

## Main results

* `FloerTheory.InfinityRank.exists_translation_class`: the two base points and the class.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect HeegaardFloer HeegaardFloer.CurveFamily
  HeegaardFloer.IsGeneratorSpinClass FloerAnalysis FloerAnalysis.SpinClass
  FloerAnalysis.SpinClass.LowerFlow

noncomputable section

namespace FloerTheory.InfinityRank

/-- A family of points against itself has no turning function. -/
theorem turn_self {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
    [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} {F : LowerFlow w g}
    {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : LowerFlow.Bands F L) (θ : Fin g → ℝ)
    (q : M) : B.turn θ θ q = 0 := by
  by_cases h : ∃ i, q ∈ B.band i
  · obtain ⟨i, p, hp, rfl⟩ := h
    exact (B.turn_param i θ θ hp).trans (by simp [bandTurn, crossCount])
  · exact B.turn_of_forall_notMem θ θ fun i hi => h ⟨i, hi⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {g : ℕ} {H₁ H₂ : Set M}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [PreconnectedSpace S]
  {ι : S → M} {a b : Fin g → Circle → S} {w : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **Translation of the base point.**  There are points `z`, `z'` on the two sides of the upper
circle `j` and a sign such that, for every tuple, the transition classes of its fields at `z` and
at `z'` differ, up to a class of degree zero along the lower circles, by a class of that degree
along the circle `j` and zero along the others. -/
theorem exists_translation_class [Nonempty S]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hrange : range ι = H₁ ∩ H₂)
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hw : IsCompatibleField H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ b j) w)
    (F : LowerFlow w g) (G : LowerFlow (fun q => -w q) g)
    (hFl : F.level = H₁ ∩ H₂) (hFc : ∀ i, F.circle i = range (ι ∘ a i))
    (hGl : G.level = H₂ ∩ H₁) (hGc : ∀ j, G.circle j = range (ι ∘ b j))
    {a' b' : Fin g → C(Circle, F.level)} (ha' : ∀ i r, (a' i r : M) = ι (a i r))
    (hb' : ∀ j r, (b' j r : M) = ι (b j r)) (j : Fin g) :
    ∃ (z z' : S) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧
      (∀ i, z ∉ range (a i) ∧ z ∉ range (b i)) ∧ (∀ i, z' ∉ range (a i) ∧ z' ∉ range (b i)) ∧
      ∀ (σ : Equiv.Perm (Fin g)) (x : Fin g → S), (∀ k, x k ∈ range (a k)) →
        (∀ k, x (σ k) ∈ range (b k)) →
        ∀ {v v' : ∀ q : M, TangentSpace (𝓡 3) q}
          (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
          (hv' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v'),
          SpinBalls.IsBallChange w (ι z) (ι ∘ x) v → SpinBalls.IsBallChange w (ι z') (ι ∘ x) v' →
          ∃ (u u' : ∀ q : M, TangentSpace (𝓡 3) q)
            (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
            (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u'),
            Manifold.VectorFieldClass.mk u hu = Manifold.VectorFieldClass.mk v hv ∧
            Manifold.VectorFieldClass.mk u' hu' = Manifold.VectorFieldClass.mk v' hv' ∧
            ∀ {s₁ s₂ t₁ t₂ : M → ℂ × ℂ}, ContinuousOn s₁ F.below → ContinuousOn s₂ G.below →
              ContinuousOn t₁ F.below → ContinuousOn t₂ G.below →
              (∀ q ∈ F.below, IsSpinor (frameCoord he q (u q)) (s₁ q) ∧ s₁ q ≠ 0) →
              (∀ q ∈ G.below, IsSpinor (frameCoord he q (u q)) (s₂ q) ∧ s₂ q ≠ 0) →
              (∀ q ∈ F.below, IsSpinor (frameCoord he q (u' q)) (t₁ q) ∧ t₁ q ≠ 0) →
              (∀ q ∈ G.below, IsSpinor (frameCoord he q (u' q)) (t₂ q) ∧ t₂ q ≠ 0) →
              ∀ c c' : C(F.level, Circle),
                (∀ q : F.level, spinorFactor (s₁ q) (s₂ q) =
                  ‖spinorFactor (s₁ q) (s₂ q)‖ * c q) →
                (∀ q : F.level, spinorFactor (t₁ q) (t₂ q) =
                  ‖spinorFactor (t₁ q) (t₂ q)‖ * c' q) →
                ∃ xA ∈ degreeKer a', ∀ k,
                  Bruschlinsky.degree (b' k) (Bruschlinsky.cls c - Bruschlinsky.cls c' - xA) =
                    if k = j then ε else 0 := by
  classical
  have hlev : G.level = F.level := by rw [hGl, hFl, inter_comm]
  have hLi : ∀ q, Injective (frameMap he q) := injective_frameMap he
  have hLc := continuous_frameMap he
  set L₂ : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ := fun q => -frameMap he q with hL₂def
  have hLi₂ : ∀ q, Injective (L₂ q) := fun q => neg_injective.comp (hLi q)
  have hL₂ : ∀ q (v : TangentSpace (𝓡 3) q), L₂ q (-v) = frameMap he q v := fun q v => by
    simp [L₂]
  have hrange' : range ι = F.level := hrange.trans hFl.symm
  obtain ⟨τ, hτ, hsign⟩ := exists_surfaceSign hι hdι hLc hLi F.f_smooth
    (fun p => show ι p ∈ F.level from hrange'.le (mem_range_self p))
    (V := w) (continuous_frame hLc hw.1.continuous)
    fun p => (F.increasing _ (F.ne_zero_of_level (hrange'.le (mem_range_self p)))).ne'
  have hsign₂ : ∀ p₀ : S, ∀ u ∈ (chartAt ℂ p₀).target,
      0 < (τ : ℝ) * surfaceTriple ι L₂ (fun q => -w q) (chartAt ℂ p₀) u := fun p₀ u hu => by
    refine (hsign p₀ u hu).trans_eq ?_
    have hneg : ∀ c : ℂ, chartVel ι L₂ (chartAt ℂ p₀) u c =
        -chartVel ι (frameMap he) (chartAt ℂ p₀) u c := fun c => rfl
    have htn : ∀ N A B : ℝ × ℂ, triple N (-A) (-B) = triple N A B := fun N A B => by
      simp [triple]
      ring
    simp only [surfaceTriple, hneg, L₂, LinearMap.neg_apply, map_neg, neg_neg]
    exact congrArg _ (htn _ _ _).symm
  have hC : ∀ i, IsCompact (F.circle i) := fun i =>
    hFc i ▸ isCompact_range (hemb.continuous.comp (ha.continuous i))
  have hne : ∀ i, (F.circle i).Nonempty := fun i => hFc i ▸ range_nonempty _
  have hC' : ∀ k, IsCompact (G.circle k) := fun k =>
    hGc k ▸ isCompact_range (hemb.continuous.comp (hb.continuous k))
  have hne' : ∀ k, (G.circle k).Nonempty := fun k => hGc k ▸ range_nonempty _
  have hcd : Pairwise fun i k => Disjoint (F.circle i) (F.circle k) := fun i k hik =>
    disjoint_left.2 fun q hqi hqk => hik (F.injective (tendsto_nhds_unique hqi.2 hqk.2))
  have hcd' : Pairwise fun i k => Disjoint (G.circle i) (G.circle k) := fun i k hik =>
    disjoint_left.2 fun q hqi hqk => hik (G.injective (tendsto_nhds_unique hqi.2 hqk.2))
  -- bands of the upper circles and the point where the base point crosses
  obtain ⟨V', hV', hCV', -, hVd'⟩ := exists_pairwise_separated hC' isCompact_empty hcd'
    fun k => disjoint_empty _
  obtain ⟨B', -⟩ := G.exists_bands (L := L₂) hLc.neg hLi₂ hC' hne' hV' hCV' hVd'
  choose Φ' ρ' hρ' hsurj' hper' hmono' hΦ' _ using fun k => B'.exists_surface_angle hι hemb hdι
    (hrange'.trans hlev.symm) hLc.neg hLi₂ k hτ hsign₂ (hb.injective k) (hb.contMDiff k)
    (hb.velocity_ne_zero k) (hGc k).symm
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : Circle, b j s₀ ∉ ⋃ i, range (a i) := by
    by_contra hall
    push Not at hall
    have : Infinite (Ioo (0 : ℝ) 1) := (Ioo_infinite zero_lt_one).to_subtype
    have : Infinite Circle := Infinite.of_injective
      (fun x : Ioo (0 : ℝ) 1 => Circle.exp (x : ℝ)) fun x y h => Subtype.ext (by
        obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
        have hx := x.2
        have hy := y.2
        have h1 : (n : ℝ) * (2 * π) < 1 * (2 * π) := by nlinarith [Real.pi_gt_three, hx.2, hy.1]
        have h2 : (-1 : ℝ) * (2 * π) < n * (2 * π) := by nlinarith [Real.pi_gt_three, hx.1, hy.2]
        have h1' : n < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
        have h2' : -1 < n := by exact_mod_cast lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
        obtain rfl : n = 0 := by omega
        simpa using hn)
    exact infinite_range_of_injective (hb.injective j) ((finite_curves_inter ha hb hab).subset
      (range_subset_iff.2 fun s => ⟨hall s, mem_iUnion.2 ⟨j, mem_range_self s⟩⟩))
  obtain ⟨θ₀, hθ₀⟩ := (B'.mem_circle_iff_param hC' hne').1
    ((hGc j).ge ⟨s₀, rfl⟩ : ι (b j s₀) ∈ G.circle j)
  set p := B'.param j (0, θ₀) with hp
  have h0 : ∀ θ, ((0 : ℝ), θ) ∈ B'.strip j := fun θ =>
    ⟨⟨by linarith [B'.ε_pos j], (B'.ε_pos j).le⟩, mem_univ _⟩
  set m : ℝ := B'.ε j / 2 with hm
  have hm0 : 0 < m := half_pos (B'.ε_pos j)
  have hmε : m < B'.ε j := half_lt_self (B'.ε_pos j)
  have hstrip : ∀ {δ : ℝ} θ, |δ| ≤ B'.ε j → (δ, θ) ∈ B'.strip j := fun θ h =>
    ⟨abs_le.1 h, mem_univ _⟩
  have hrowc : ∀ δ, |δ| ≤ B'.ε j → IsCompact (range fun θ => B'.param j (δ, θ)) := fun δ hδ =>
    Periodic.compact_of_continuous (fun θ => by simpa using B'.param_add_int j δ θ 1)
      Real.two_pi_pos.ne' ((B'.continuousOn_param j).comp_continuous (by fun_prop)
        fun θ => hstrip θ hδ)
  have hmabs : |m| ≤ B'.ε j := by rw [abs_of_pos hm0]; exact hmε.le
  -- the lower disc about that point
  set V : Set M := ((⋃ i, F.circle i) ∪ (⋃ k : {k // k ≠ j}, B'.band k) ∪
    range fun θ => B'.param j (m, θ))ᶜ
  have hpl : p ∈ F.level := hlev.le ((B'.band_spec j (θ := 0) one_pos
    (by linarith [Real.pi_gt_three])).2.1 (mem_image_of_mem _ (h0 θ₀)))
  have hpV : p ∈ V := by
    rintro ((h | h) | ⟨θ, h⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      rw [hFc, hθ₀] at hi
      obtain ⟨r, hr⟩ := hi
      exact hs₀ (mem_iUnion.2 ⟨i, r, hemb.injective hr⟩)
    · obtain ⟨⟨k, hk⟩, hpk⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (B'.disjoint hk) hpk (mem_image_of_mem _ (h0 θ₀))
    · exact hm0.ne' (B'.eq_of_param j (hstrip θ hmabs) (h0 θ₀) h).1
  have hband' : ∀ k, IsCompact (B'.band k) := fun k =>
    (B'.band_spec k (θ := 0) one_pos (by linarith [Real.pi_gt_three])).1
  have hVo : IsOpen V := (((isCompact_iUnion hC).union
    (isCompact_iUnion fun k : {k // k ≠ j} => hband' k)).union (hrowc m hmabs)).isClosed.isOpen_compl
  obtain ⟨O₁, D₁, hpO₁, hOD₁, hD₁, hD₁c, hO₁, -, -, -, hext₁⟩ :=
    F.exists_sourceDisc hpl ((F.tendsto_atBot_of_level hpl).resolve_right
      fun ⟨i, hi⟩ => hpV (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hi⟩)))) hVo hpV
  have hOV : O₁ ⊆ V := fun q hq => (hD₁ (hOD₁ hq)).2
  -- the two base points
  obtain ⟨d, hd0, hdm, hd⟩ : ∃ d > (0 : ℝ), d < m ∧
      ∀ δ, |δ| ≤ d → B'.param j (δ, θ₀) ∈ O₁ := by
    obtain ⟨U, hU, hUe⟩ := hO₁
    have hc : ContinuousAt (fun δ => B'.param j (δ, θ₀)) 0 :=
      ((B'.continuousOn_param j).continuousAt (prod_mem_nhds (Icc_mem_nhds
        (by linarith [B'.ε_pos j]) (B'.ε_pos j)) univ_mem)).comp (f := fun δ : ℝ => (δ, θ₀))
        (by fun_prop)
    obtain ⟨r, hr, hrU⟩ := Metric.eventually_nhds_iff.1
      (hc.eventually_mem (hU.mem_nhds ((hUe.le hpO₁).1)))
    refine ⟨min (r / 2) (m / 2), lt_min (half_pos hr) (half_pos hm0),
      (min_le_right _ _).trans_lt (half_lt_self hm0), fun δ hδ => hUe.ge ⟨hrU ?_, hlev.le
        ((B'.band_spec j (θ := 0) one_pos (by linarith [Real.pi_gt_three])).2.1
          (mem_image_of_mem _ (hstrip θ₀ (hδ.trans ((min_le_right _ _).trans
            (by linarith))))))⟩⟩
    rw [Real.dist_eq, sub_zero]
    exact hδ.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr))
  have hdε : |d| ≤ B'.ε j ∧ |(-d)| ≤ B'.ε j := by
    rw [abs_neg, abs_of_pos hd0]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨B'', hR'', ho'', hsub'', hε''⟩ := B'.exists_shrink (half_pos hd0)
  have hparam : ∀ k, B''.param k = B'.param k := fun k => by
    simp only [LowerFlow.Bands.param, hR'']
  set Band : Set M := ⋃ k, B''.band k
  have hband'' : ∀ k, IsCompact (B''.band k) := fun k =>
    (B''.band_spec k (θ := 0) one_pos (by linarith [Real.pi_gt_three])).1
  have hpt : ∀ {δ : ℝ}, |δ| ≤ B'.ε j → B''.ε j < |δ| → B'.param j (δ, θ₀) ∉ Band := by
    intro δ hδ hlt h
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    rcases eq_or_ne k j with rfl | hkj
    · obtain ⟨⟨δ', θ'⟩, ⟨hδ', -⟩, e⟩ := hk
      change B''.param k (δ', θ') = _ at e
      rw [hparam] at e
      have h1 : |δ'| ≤ B''.ε k := abs_le.2 hδ'
      have := (B'.eq_of_param k (hstrip θ' (by linarith [hε'' k])) (hstrip θ₀ hδ) e).1
      simp only at this
      rw [this] at h1
      linarith
    · exact disjoint_left.1 (B'.disjoint hkj) (hsub'' k hk) (mem_image_of_mem _ (hstrip θ₀ hδ))
  have hεd : B''.ε j < d := (hε'' j).trans_lt (half_lt_self hd0)
  set q := B'.param j (d, θ₀) with hq
  set q' := B'.param j (-d, θ₀) with hq'
  have hqO : q ∈ O₁ := hd d (abs_of_pos hd0).le
  have hq'O : q' ∈ O₁ := hd (-d) (by rw [abs_neg, abs_of_pos hd0])
  have hOl : O₁ ⊆ F.level := fun r hr => (hD₁ (hOD₁ hr)).1
  have hql : q ∈ F.level := hOl hqO
  have hq'l : q' ∈ F.level := hOl hq'O
  have hoff : ∀ {δ : ℝ}, |δ| ≤ B'.ε j → δ ≠ 0 → B'.param j (δ, θ₀) ∈ O₁ →
      (∀ i, B'.param j (δ, θ₀) ∉ F.circle i) ∧ ∀ k, B'.param j (δ, θ₀) ∉ G.circle k := by
    refine fun {δ} hδ h0' hO => ⟨fun i hi => hOV hO (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hi⟩))),
      fun k hk => ?_⟩
    obtain ⟨θ', e⟩ := (B'.mem_circle_iff_param hC' hne').1 hk
    rcases eq_or_ne k j with rfl | hkj
    · exact h0' (B'.eq_of_param k (h0 θ') (hstrip θ₀ hδ) e).1.symm
    · exact disjoint_left.1 (B'.disjoint hkj)
        (mem_image_of_mem _ ⟨⟨by linarith [B'.ε_pos k], (B'.ε_pos k).le⟩, mem_univ θ'⟩)
        (show B'.param k (0, θ') ∈ B'.band j from e ▸ mem_image_of_mem _ (hstrip θ₀ hδ))
  obtain ⟨hqF, hqG⟩ := hoff hdε.1 hd0.ne' hqO
  obtain ⟨hq'F, hq'G⟩ := hoff hdε.2 (neg_ne_zero.2 hd0.ne') hq'O
  -- the upper discs and the set flowed to the source
  set An : Set M := B'.param j '' (Icc (B''.ε j) m ×ˢ univ) with hAn
  have hAnc : IsCompact An := by
    have hcopy : An = B'.param j '' (Icc (B''.ε j) m ×ˢ Icc 0 (2 * π)) := by
      refine (image_subset_iff.2 fun r hr => ?_).antisymm
        (image_mono (prod_mono le_rfl (subset_univ _)))
      have hper : Periodic (fun θ => B'.param j (r.1, θ)) (2 * π) := fun θ => by
        simpa using B'.param_add_int j r.1 θ 1
      obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos r.2
      exact ⟨(r.1, y), ⟨hr.1, Ico_subset_Icc_self hy⟩, e.symm⟩
    rw [hcopy]
    exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((B'.continuousOn_param j).mono fun r hr =>
        ⟨⟨by linarith [hr.1.1, B''.ε_pos j, B'.ε_pos j], hr.1.2.trans hmε.le⟩, mem_univ _⟩)
  obtain ⟨O₂, D₂, hqO₂, hOD₂, hD₂, -, hO₂, -, -, -, -⟩ := G.exists_sourceDisc (hlev.ge hql)
    ((G.tendsto_atBot_of_level (hlev.ge hql)).resolve_right fun ⟨k, hk⟩ => hqG k hk)
    (V := (Band ∪ range fun θ => B'.param j (m, θ))ᶜ)
    ((isCompact_iUnion hband'').union (hrowc m hmabs)).isClosed.isOpen_compl (by
      rintro (h | ⟨θ, h⟩)
      · exact hpt hdε.1 (by rw [abs_of_pos hd0]; exact hεd) h
      · exact hdm.ne' (B'.eq_of_param j (hstrip θ hmabs) (hstrip θ₀ hdε.1) h).1)
  obtain ⟨O₂', D₂', hqO₂', hOD₂', hD₂', -, hO₂', -, -, -, -⟩ := G.exists_sourceDisc (hlev.ge hq'l)
    ((G.tendsto_atBot_of_level (hlev.ge hq'l)).resolve_right fun ⟨k, hk⟩ => hq'G k hk)
    (V := (Band ∪ An)ᶜ) ((isCompact_iUnion hband'').union hAnc).isClosed.isOpen_compl (by
      rintro (h | ⟨⟨δ', θ'⟩, ⟨hδ', -⟩, e⟩)
      · exact hpt hdε.2 (by rw [abs_neg, abs_of_pos hd0]; exact hεd) h
      · have := (B'.eq_of_param j (hstrip θ' (abs_le.2 ⟨by
          linarith [hδ'.1, B''.ε_pos j, B'.ε_pos j], hδ'.2.trans hmε.le⟩))
          (hstrip θ₀ hdε.2) e).1
        simp only at this
        linarith [hδ'.1, B''.ε_pos j])
  obtain ⟨P, hP, hPs, hPW⟩ := exists_row_winds B' j hC' hne' hLc.neg hLi₂ (θ₀ := θ₀) hd0 hdm hmε
  -- lower bands beside the lower disc, and the rows
  obtain ⟨W, hW, hCW, hWD, hWd⟩ := exists_pairwise_separated hC hD₁c hcd fun i =>
    disjoint_left.2 fun r hr hrD => (hD₁ hrD).2 (Or.inl (Or.inl (mem_iUnion.2 ⟨i, hr⟩)))
  obtain ⟨B₀, hB₀W⟩ := F.exists_bands (L := frameMap he) hLc hLi hC hne hW hCW hWd
  choose Φ ρ hρ hsurj hper hmono hΦ _ using fun i => B₀.exists_surface_angle hι hemb hdι hrange'
    hLc hLi i hτ hsign (ha.injective i) (ha.contMDiff i) (ha.velocity_ne_zero i) (hFc i).symm
  set E : Set M := (⋃ k : {k // k ≠ j}, range fun θ => B'.param k (B''.ε k, θ)) ∪
    range fun θ => B'.param j (m, θ)
  have hεB : ∀ k, |B''.ε k| ≤ B'.ε k := fun k => by
    rw [abs_of_pos (B''.ε_pos k)]
    by_contra hlt
    obtain ⟨⟨δ, θ⟩, ⟨hδ, -⟩, e⟩ := hsub'' k (mem_image_of_mem (B''.param k)
      (show ((B''.ε k), (0 : ℝ)) ∈ B''.strip k from
        ⟨⟨by linarith [B''.ε_pos k], le_rfl⟩, mem_univ _⟩))
    obtain ⟨he1, -⟩ := B''.eq_of_param k (p := (δ, θ)) (p' := (B''.ε k, 0))
      ⟨⟨by linarith [hδ.1, not_le.1 hlt], by linarith [hδ.2, not_le.1 hlt]⟩, mem_univ _⟩
      ⟨⟨by linarith [B''.ε_pos k], le_rfl⟩, mem_univ _⟩ (by rw [hparam] at e ⊢; exact e)
    simp only at he1
    linarith [hδ.2, not_le.1 hlt]
  have hEc : IsClosed E := ((isCompact_iUnion fun k : {k // k ≠ j} =>
    Periodic.compact_of_continuous (fun θ => by simpa using B'.param_add_int k _ θ 1)
      Real.two_pi_pos.ne' ((B'.continuousOn_param k).comp_continuous (by fun_prop)
        fun θ => ⟨abs_le.1 (hεB k), mem_univ _⟩)).union (hrowc m hmabs)).isClosed
  have hrowcirc : ∀ k δ, |δ| ≤ B'.ε k → δ ≠ 0 → ∀ θ l, B'.param k (δ, θ) ∉ G.circle l := by
    intro k δ hδ h0' θ l hl
    obtain ⟨θ', e⟩ := (B'.mem_circle_iff_param hC' hne').1 hl
    have hs' : ((0 : ℝ), θ') ∈ B'.strip l :=
      ⟨⟨by linarith [B'.ε_pos l], (B'.ε_pos l).le⟩, mem_univ _⟩
    rcases eq_or_ne l k with rfl | hlk
    · exact h0' (B'.eq_of_param l hs' ⟨abs_le.1 hδ, mem_univ _⟩ e).1.symm
    · exact disjoint_left.1 (B'.disjoint hlk) (mem_image_of_mem _ hs')
        (show B'.param l (0, θ') ∈ B'.band k from
          e ▸ mem_image_of_mem _ ⟨abs_le.1 hδ, mem_univ _⟩)
  have hEG : ∀ k, ∀ r ∈ G.circle k, r ∉ E := by
    intro k r hr h
    rcases h with h | ⟨θ, rfl⟩
    · obtain ⟨⟨l, hl⟩, θ, rfl⟩ := mem_iUnion.1 h
      exact hrowcirc l _ (hεB l) (B''.ε_pos l).ne' θ k hr
    · exact hrowcirc j m hmabs hm0.ne' θ k hr
  -- the statement
  have hι_inv : ∀ r ∈ F.level, ι (invFun ι r) = r := fun r hr => invFun_eq (hrange'.ge hr)
  refine ⟨invFun ι q, invFun ι q', ρ' j * B'.o j, ?_, fun i => ⟨?_, ?_⟩, fun i => ⟨?_, ?_⟩, ?_⟩
  · rcases hρ' j with h | h <;> rcases B'.o_eq j with h' | h' <;> simp [h, h']
  · rintro ⟨r, hr⟩
    exact hqF i ((hFc i).ge ⟨r, (congrArg ι hr).trans (hι_inv q hql)⟩)
  · rintro ⟨r, hr⟩
    exact hqG i ((hGc i).ge ⟨r, (congrArg ι hr).trans (hι_inv q hql)⟩)
  · rintro ⟨r, hr⟩
    exact hq'F i ((hFc i).ge ⟨r, (congrArg ι hr).trans (hι_inv q' hq'l)⟩)
  · rintro ⟨r, hr⟩
    exact hq'G i ((hGc i).ge ⟨r, (congrArg ι hr).trans (hι_inv q' hq'l)⟩)
  intro σ x hxa hxb v v' hv hv' h h'
  rw [hι_inv q hql] at h
  rw [hι_inv q' hq'l] at h'
  have hθx : ∀ k, ∃ θ, B₀.param k (0, θ) = ι (x k) := fun k =>
    (B₀.mem_circle_iff_param hC hne).1 ((hFc k).ge (by
      obtain ⟨r, hr⟩ := hxa k
      exact ⟨r, congrArg ι hr⟩))
  choose θx hθx using hθx
  have hxG : ∀ k, ι (x (σ k)) ∈ G.circle k := fun k => (hGc k).ge (by
    obtain ⟨r, hr⟩ := hxb k
    exact ⟨r, congrArg ι hr⟩)
  choose θx' hθx' using fun k => (B''.mem_circle_iff_param hC' hne').1 (hxG k)
  obtain ⟨r, hr0, hr⟩ : ∃ r > (0 : ℝ), ∀ i δ t, |δ| ≤ r → |t - θx i| ≤ r →
      B₀.param i (δ, t) ∈ Eᶜ := by
    obtain ⟨r, h1, h2⟩ := ((eventually_all.2 fun i => B₀.eventually_rect_subset i hEc.isOpen_compl
      (θ := θx i) (by
        rw [hθx i, show x i = x (σ (σ.symm i)) by rw [Equiv.apply_symm_apply]]
        exact hEG _ _ (hxG _))).and (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    exact ⟨r, h2, h1⟩
  obtain ⟨B, hR, -, hsubB, hεr⟩ := B₀.exists_shrink hr0
  have hparamB : ∀ i, B.param i = B₀.param i := fun i => by simp only [LowerFlow.Bands.param, hR]
  set η := min r 1
  have hη0 : 0 < η := lt_min hr0 one_pos
  have hη : η < π := (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])
  have hrect : ∀ i, Disjoint E (B.openRect i (θx i) η) := fun i => disjoint_left.2 fun y hy hy' => by
    obtain ⟨⟨δ, t⟩, ⟨hδ, ht⟩, rfl⟩ := hy'
    change B.param i (δ, t) ∈ E at hy
    rw [hparamB] at hy
    exact hr i δ t ((abs_lt.2 hδ).le.trans (hεr i))
      (abs_le.2 ⟨by linarith [ht.1, min_le_left r 1], by linarith [ht.2, min_le_left r 1]⟩) hy
  have hOb : ∀ i, Disjoint O₁ (B.band i) := fun i =>
    (hWD i).symm.mono hOD₁ ((hsubB i).trans (hB₀W i))
  have hOb' : ∀ k, Disjoint O₂ (B''.band k) ∧ Disjoint O₂' (B''.band k) := fun k =>
    ⟨disjoint_left.2 fun y hy hy' => (hD₂ (hOD₂ hy)).2 (Or.inl (mem_iUnion.2 ⟨k, hy'⟩)),
      disjoint_left.2 fun y hy hy' => (hD₂' (hOD₂' hy)).2 (Or.inl (mem_iUnion.2 ⟨k, hy'⟩))⟩
  -- the fields
  set K₁ := (⋃ i, B.caps i) ∪ F.level \ (O₁ ∪ ⋃ i, B.openRect i (θx i) η) with hK₁
  set K₂ : Set M → Set M := fun O =>
    (⋃ k, B''.caps k) ∪ G.level \ (O ∪ ⋃ k, B''.openRect k (θx' k) 1) with hK₂
  have h1π : (1 : ℝ) < π := by linarith [Real.pi_gt_three]
  have hxB : ∀ k, B.param k (0, θx k) = (ι ∘ x) k := fun k => by rw [hparamB]; exact hθx k
  have hxβ : ∀ k, (ι ∘ x) k ∈ G.circle (σ.symm k) := fun k => by
    have := hxG (σ.symm k)
    rwa [Equiv.apply_symm_apply] at this
  have hdisj : ∀ (z : M) (O : Set M), z ∈ O₁ → z ∈ O → (∀ k, Disjoint O (B''.band k)) →
      ∀ γ : ℝ → M, IsMIntegralCurve γ w → (γ 0 = z ∨ ∃ k, γ 0 = (ι ∘ x) k) →
        Disjoint (K₁ ∪ K₂ O) (closure (range γ)) := by
    intro z O hz₁ hz₂ hzb γ hγ h0
    refine (B.disjoint_trajectory_liftSet hC hne hz₁ (hOl hz₁)
      (fun i hi => disjoint_left.1 (hOb i) hz₁ hi) hη0 hγ
      (h0.imp id fun ⟨k, hk⟩ => ⟨k, hk.trans (hxB k).symm⟩)).union_left ?_
    rw [← (neg_surjective (G := ℝ)).range_comp γ]
    exact B''.disjoint_trajectory_liftSet hC' hne' hz₂ (hlev.ge (hOl hz₁))
      (fun k hk => disjoint_left.1 (hzb k) hz₂ hk) one_pos (isMIntegralCurve_comp_neg hγ) (by
        simpa using h0.imp id fun ⟨k, hk⟩ => ⟨σ.symm k, by
          rw [hk, hθx', Equiv.apply_symm_apply]
          rfl⟩)
  have hPdisj : ∀ γ : ℝ → M, IsMIntegralCurve γ w → (γ 0 = q ∨ ∃ k, γ 0 = (ι ∘ x) k) →
      Disjoint P (closure (range γ)) := by
    intro γ hγ h0
    have hγl : γ 0 ∈ G.level := h0.elim (fun e => e ▸ hlev.ge hql)
      fun ⟨k, e⟩ => e ▸ (hxβ k).1
    rw [← (neg_surjective (G := ℝ)).range_comp γ]
    refine G.disjoint_trajectory (isMIntegralCurve_comp_neg hγ) (by simpa using hγl) fun y hy =>
      ⟨(hPs y hy).2.1, fun hc e => ?_⟩
    simp only [Function.comp_apply, neg_zero] at e
    rcases h0 with h0 | ⟨k, h0⟩ <;> rw [h0] at e
    · exact ((hPs y hy).2.2 hc).1 e
    · exact ((hPs y hy).2.2 hc).2 _ (e ▸ hxβ k)
  have hz₀ : q ∈ H₁ ∩ H₂ := hFl ▸ hql
  have hz₀' : q' ∈ H₁ ∩ H₂ := hFl ▸ hq'l
  have hxα : ∀ k, (ι ∘ x) k ∈ range ((fun i => ι ∘ a i) ((1 : Equiv.Perm (Fin g)) k)) := fun k => by
    obtain ⟨r, hr⟩ := hxa k
    exact ⟨r, congrArg ι hr⟩
  have hxβ' : ∀ k, (ι ∘ x) k ∈ range ((fun i => ι ∘ b i) (σ.symm k)) := fun k =>
    (hGc _).le (hxβ k)
  have hK₂c : ∀ O : Set M, (∃ U, IsOpen U ∧ O = U ∩ G.level) → IsCompact (K₂ O) := fun O hO =>
    B''.isCompact_liftSet hC' hne' hO one_pos h1π θx'
  obtain ⟨u, hu, hueq, huK⟩ := SpinBalls.exists_eqOn_compact hw 1 σ.symm hxα hxβ' hz₀ hv h
    (((B.isCompact_liftSet hC hne hO₁ hη0 hη θx).union (hK₂c O₂ hO₂)).union hP)
    fun γ hγ h0 => (hdisj q O₂ hqO hqO₂ (fun k => (hOb' k).1) γ hγ h0).union_left (hPdisj γ hγ h0)
  obtain ⟨u', hu', hueq', huK'⟩ := SpinBalls.exists_eqOn_compact hw 1 σ.symm hxα hxβ' hz₀' hv' h'
    ((B.isCompact_liftSet hC hne hO₁ hη0 hη θx).union (hK₂c O₂' hO₂'))
    fun γ hγ h0 => hdisj q' O₂' hq'O hqO₂' (fun k => (hOb' k).2) γ hγ h0
  refine ⟨u, u', hu, hu', hueq, hueq',
    fun {s₁ s₂ t₁ t₂} hs₁ hs₂ ht₁ ht₂ hs₁p hs₂p ht₁p ht₂p c c' hc hc' => ?_⟩
  set n : M → ℝ × ℂ := fun r => frameCoord he r (u r)
  set n' : M → ℝ × ℂ := fun r => frameCoord he r (u' r)
  have hn0 : ∀ r, n r ≠ 0 := fun r => frameCoord_ne_zero he (hu.2.1 r)
  have hn0' : ∀ r, n' r ≠ 0 := fun r => frameCoord_ne_zero he (hu'.2.1 r)
  have hn : ∀ r ∈ K₁ ∪ K₂ O₂ ∪ P, n r = frameMap he r (w r) := fun r hr => by
    show frameCoord he r (u r) = _
    rw [huK r hr]
    exact (frameMap_apply he r _).symm
  have hn' : ∀ r ∈ K₁ ∪ K₂ O₂', n' r = frameMap he r (w r) := fun r hr => by
    show frameCoord he r (u' r) = _
    rw [huK' r hr]
    exact (frameMap_apply he r _).symm
  have hFlb : F.level ⊆ F.below := fun r hr => F.mem_below_of_level hr
  have hGlb : F.level ⊆ G.below := fun r hr => G.mem_below_of_level (hlev.ge hr)
  have hK₁b : K₁ ⊆ F.below :=
    union_subset (iUnion_subset fun i y hy => ((B.caps_spec i (hC i) (hne i)).2 y hy).1)
      fun y hy => hFlb hy.1
  have hK₂b : ∀ O, K₂ O ⊆ G.below := fun O =>
    union_subset (iUnion_subset fun k y hy => ((B''.caps_spec k (hC' k) (hne' k)).2 y hy).1)
      fun y hy => G.mem_below_of_level hy.1
  have hs₁' : ∀ r ∈ K₁, IsSpinor (frameMap he r (w r)) (s₁ r) ∧ s₁ r ≠ 0 :=
    fun r hr => hn r (Or.inl (Or.inl hr)) ▸ hs₁p r (hK₁b hr)
  have ht₁' : ∀ r ∈ K₁, IsSpinor (frameMap he r (w r)) (t₁ r) ∧ t₁ r ≠ 0 :=
    fun r hr => hn' r (Or.inl hr) ▸ ht₁p r (hK₁b hr)
  have hs₂' : ∀ r ∈ K₂ O₂ ∪ P, IsSpinor (L₂ r (-w r)) (s₂ r) ∧ s₂ r ≠ 0 := fun r hr => by
    rw [hL₂]
    exact hn r (hr.elim (fun h => Or.inl (Or.inr h)) Or.inr) ▸
      hs₂p r (hr.elim (fun h => hK₂b O₂ h) fun h => (hPs r h).1)
  have ht₂' : ∀ r ∈ K₂ O₂', IsSpinor (L₂ r (-w r)) (t₂ r) ∧ t₂ r ≠ 0 := fun r hr => by
    rw [hL₂]; exact hn' r (Or.inr hr) ▸ ht₂p r (hK₂b O₂' hr)
  have hcaps : ∀ i, B.caps i ⊆ K₁ := fun i => (subset_iUnion B.caps i).trans subset_union_left
  obtain ⟨A₁, h₁, hA₁, hA₁0, hh₁, he₁⟩ := B.exists_twist_extension hLc hLi hC hne hO₁ hOb hext₁
    hη0 hη θx θx (hs₁.mono (subset_union_right.trans hK₁b))
    (ht₁.mono (subset_union_right.trans hK₁b)) (fun r hr => hs₁' r (Or.inr hr))
    (fun r hr => ht₁' r (Or.inr hr))
    (fun i => B.hasEdgeTurns_of_caps i hLc hLi (hs₁.mono ((hcaps i).trans hK₁b))
      fun r hr => hs₁' r (hcaps i hr))
    fun i => B.hasEdgeTurns_of_caps i hLc hLi (ht₁.mono ((hcaps i).trans hK₁b))
      fun r hr => ht₁' r (hcaps i hr)
  have hcaps' : ∀ O k, B''.caps k ⊆ K₂ O := fun O k =>
    (subset_iUnion B''.caps k).trans subset_union_left
  have hedge : ∀ k, Winds (fun θ => normal (s₂ (B'.param k (B''.ε k, θ)))
      (G.levelVector k L₂ (sideLoop (B'.R k) (B''.ε k) θ) (sideVel (B'.R k) θ))) (-B'.o k) ∧
      Winds (fun θ => normal (t₂ (B'.param k (B''.ε k, θ)))
      (G.levelVector k L₂ (sideLoop (B'.R k) (B''.ε k) θ) (sideVel (B'.R k) θ))) (-B'.o k) :=
    fun k => by
      have hs := B''.hasEdgeTurns_of_caps k hLc.neg hLi₂ (hs₂.mono ((hcaps' O₂ k).trans (hK₂b _)))
        (fun r hr => hs₂' r (Or.inl (hcaps' _ k hr))) 1 (Or.inl rfl)
      have ht := B''.hasEdgeTurns_of_caps k hLc.neg hLi₂ (ht₂.mono ((hcaps' O₂' k).trans (hK₂b _)))
        (fun r hr => ht₂' r (hcaps' _ k hr)) 1 (Or.inl rfl)
      simp only [Int.cast_one, one_mul, hparam, hR'', ho''] at hs ht
      exact ⟨hs, ht⟩
  -- the class killed by the lower side
  let vA : C(F.level, Circle) := ⟨fun r => ⟨A₁ r / (‖A₁ r‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 (hA₁0 r (hFlb r.2)))])⟩, by
    have h := (hA₁.mono hFlb).domRestrict
    exact (h.div (Complex.continuous_ofReal.comp h.norm) fun r =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hA₁0 r (hFlb r.2)))).subtype_mk _⟩
  have hvA : ∀ r : F.level, A₁ r = ‖A₁ r‖ * vA r := fun r => (mul_div_cancel₀ _
    (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hA₁0 r (hFlb r.2))))).symm
  have hΦB : ∀ i θ, (a' i (Circle.exp (Φ i θ)) : M) = B.param i (0, θ) := fun i θ => by
    rw [ha', hparamB, hΦ]
  refine ⟨Bruschlinsky.cls vA, mem_degreeKer.2 fun i => ?_, ?_⟩
  · have h1 := FarFloer.Cosmetic.winds_edge_of_degree B i (B.band_spec i (θ := 0) hη0 hη).2.1
      (a' i) (hρ i) (hsurj i) (hper i) (hmono i) (hΦB i) (hA₁.mono hFlb)
      (fun r hr => hA₁0 r (hFlb hr)) hvA (le_of_eq (abs_of_pos (B.ε_pos i)))
    have h2 := FarFloer.Cosmetic.winds_edge_eq_zero B i (hC i) (hne i) hA₁ hA₁0
      (abs_of_pos (B.ε_pos i))
    exact (mul_eq_zero.1 (Winds.unique h1 h2)).resolve_left
      (by rcases hρ i with e | e <;> simp [e])
  set φ : M → ℂ := fun r => spinorFactor (s₁ r) (s₂ r)
  set φ' : M → ℂ := fun r => spinorFactor (t₁ r) (t₂ r)
  have hφe : ∀ r ∈ F.level, s₂ r = (φ r * (s₁ r).1, φ r * (s₁ r).2) := fun r hr =>
    eq_spinorFactor (hn0 r) (hs₁p r (hFlb hr)).1 (hs₁p r (hFlb hr)).2 (hs₂p r (hGlb hr)).1
  have hφe' : ∀ r ∈ F.level, t₂ r = (φ' r * (t₁ r).1, φ' r * (t₁ r).2) := fun r hr =>
    eq_spinorFactor (hn0' r) (ht₁p r (hFlb hr)).1 (ht₁p r (hFlb hr)).2 (ht₂p r (hGlb hr)).1
  have hφ0 : ∀ r ∈ F.level, φ r ≠ 0 := fun r hr e =>
    (hs₂p r (hGlb hr)).2 (by rw [hφe r hr, e]; simp)
  have hφ0' : ∀ r ∈ F.level, φ' r ≠ 0 := fun r hr e =>
    (ht₂p r (hGlb hr)).2 (by rw [hφe' r hr, e]; simp)
  set f : M → ℂ := fun r => φ' r / φ r * A₁ r
  have hfc : ContinuousOn f F.level :=
    ((continuousOn_spinorFactor (ht₁.mono hFlb) (ht₂.mono hGlb)
      fun r hr => (ht₁p r (hFlb hr)).2).div (continuousOn_spinorFactor (hs₁.mono hFlb)
      (hs₂.mono hGlb) fun r hr => (hs₁p r (hFlb hr)).2) hφ0).mul (hA₁.mono hFlb)
  have hf0 : ∀ r ∈ F.level, f r ≠ 0 := fun r hr =>
    mul_ne_zero (div_ne_zero (hφ0' r hr) (hφ0 r hr)) (hA₁0 r (hFlb hr))
  -- the degree read along a row
  have key : ∀ k δ (t : ℤ), |δ| ≤ B'.ε k →
      (∀ θ, B'.param k (δ, θ) ∈ E ∧ B'.param k (δ, θ) ∉ O₁ ∧ B'.param k (δ, θ) ∉ O₂ ∧
        B'.param k (δ, θ) ∉ O₂' ∧ ∀ l, B'.param k (δ, θ) ∉ B''.openRect l (θx' l) 1) →
      Winds (fun θ => normal (s₂ (B'.param k (δ, θ)))
        (G.levelVector k L₂ (sideLoop (B'.R k) δ θ) (sideVel (B'.R k) θ))) t →
      Winds (fun θ => normal (t₂ (B'.param k (δ, θ)))
        (G.levelVector k L₂ (sideLoop (B'.R k) δ θ) (sideVel (B'.R k) θ))) (-B'.o k) →
      2 * (ρ' k * Bruschlinsky.degree (b' k)
        (Bruschlinsky.cls c - Bruschlinsky.cls c' - Bruschlinsky.cls vA)) = t + B'.o k := by
    intro k δ t hδ hrow hs ht
    set γ : ℝ → M := fun θ => B'.param k (δ, θ)
    have hγc : Continuous γ := (B'.continuousOn_param k).comp_continuous (by fun_prop)
      fun θ => ⟨abs_le.1 hδ, mem_univ _⟩
    have hγp : Periodic γ (2 * π) := fun θ => by simpa using B'.param_add_int k δ θ 1
    have hγl : ∀ θ, γ θ ∈ F.level := fun θ => hlev.le ((B'.band_spec k (θ := 0) one_pos h1π).2.1
      (mem_image_of_mem _ ⟨abs_le.1 hδ, mem_univ _⟩))
    have hγ₁ : ∀ θ, γ θ ∈ F.level \ (O₁ ∪ ⋃ i, (B.openRect i (θx i) η ∪ B.openRect i (θx i) η)) :=
      fun θ => ⟨hγl θ, fun h => h.elim (hrow θ).2.1 fun h => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (hrect i) (hrow θ).1 (hi.elim id id)⟩
    have hγK : ∀ θ, γ θ ∈ K₂ O₂ ∧ γ θ ∈ K₂ O₂' := fun θ =>
      ⟨Or.inr ⟨hlev.ge (hγl θ), fun h => h.elim (hrow θ).2.2.1 fun h => by
        obtain ⟨l, hl⟩ := mem_iUnion.1 h
        exact (hrow θ).2.2.2.2 l hl⟩,
      Or.inr ⟨hlev.ge (hγl θ), fun h => h.elim (hrow θ).2.2.2.1 fun h => by
        obtain ⟨l, hl⟩ := mem_iUnion.1 h
        exact (hrow θ).2.2.2.2 l hl⟩⟩
    obtain ⟨i, hi, hμ⟩ := exists_winds_spinorFactor (n := fun θ => L₂ (γ θ) (-w (γ θ)))
      (s := fun θ => s₂ (γ θ)) (t := fun θ => t₂ (γ θ))
      (fun θ e' => F.ne_zero_of_level (hγl θ)
        (hLi _ (((hL₂ _ _).symm.trans e').trans (map_zero _).symm)))
      (hs₂.comp_continuous hγc fun θ => hGlb (hγl θ))
      (ht₂.comp_continuous hγc fun θ => hGlb (hγl θ))
      (fun θ => congrArg s₂ (hγp θ)) (fun θ => congrArg t₂ (hγp θ))
      (fun θ => hs₂' _ (Or.inl (hγK θ).1)) (fun θ => ht₂' _ (hγK θ).2) hs ht
    have hfe : ∀ θ, f (γ θ) * Complex.exp (h₁ (γ θ)) = spinorFactor (s₂ (γ θ)) (t₂ (γ θ)) := by
      intro θ
      set y := γ θ
      have hl : y ∈ F.level := hγl θ
      have hy₁ : y ∈ K₁ := Or.inr ⟨hl, fun h => (hγ₁ θ).2 (h.imp id
        fun h => iUnion_mono (fun _ => subset_union_left) h)⟩
      have hs1 := hs₁p y (hFlb hl)
      have hnn : n y = n' y := (hn y (Or.inl (Or.inl hy₁))).trans (hn' y (Or.inl hy₁)).symm
      have e₁ := eq_spinorFactor (hn0 y) hs1.1 hs1.2
        (show IsSpinor (n y) (t₁ y) by rw [hnn]; exact (ht₁p y (hFlb hl)).1)
      have e₂ := eq_spinorFactor (hn0 y) (hs₂p y (hGlb hl)).1 (hs₂p y (hGlb hl)).2
        (show IsSpinor (n y) (t₂ y) by rw [hnn]; exact (ht₂p y (hGlb hl)).1)
      rw [he₁ y (hγ₁ θ), turn_self] at e₁
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at e₁
      generalize hν : spinorFactor (s₂ y) (t₂ y) = ν at e₂ ⊢
      have h3 := hφe' y hl
      rw [e₁, e₂, hφe y hl] at h3
      simp only [← mul_assoc] at h3
      have h4 := spinorFactor_mul hs1.2
      have hkey : ν * φ y = φ' y * (A₁ y * Complex.exp (h₁ y)) := by
        rw [← h4 (ν * φ y), h3, ← mul_assoc]
        exact h4 _
      have := hφ0 y hl
      show φ' y / φ y * A₁ y * _ = _
      field_simp
      linear_combination -hkey
    have hexp : Winds (fun θ => Complex.exp (h₁ (γ θ))) 0 := by
      refine ⟨fun θ => h₁ (γ θ), hh₁.comp_continuous hγc hγ₁, fun θ => rfl, ?_⟩
      have := hγp 0
      rw [zero_add] at this
      simp [this]
    have hmk := FarFloer.Cosmetic.winds_edge_of_degree B' k
      (fun y hy => hlev.le ((B'.band_spec k (θ := 0) one_pos h1π).2.1 hy)) (b' k) (hρ' k)
      (hsurj' k) (hper' k) (hmono' k) (fun θ => by rw [hb', hΦ'])
      hfc hf0 (v := c' / c * vA) (fun r => by
        show φ' r / φ r * A₁ r = _
        simp only [f, ContinuousMap.mul_apply, ContinuousMap.div_apply, Circle.coe_mul,
          Circle.coe_div, norm_mul, norm_div, Complex.ofReal_mul, Complex.ofReal_div]
        conv_lhs => rw [show φ' r = ‖φ' r‖ * (c' r : ℂ) from hc' r,
          show φ r = ‖φ r‖ * (c r : ℂ) from hc r, hvA r]
        ring) hδ
    have hfi : ρ' k * Circle.degree ((c' / c * vA).comp (b' k)) + 0 = i :=
      Winds.unique (hmk.mul hexp) (by simpa only [← hfe] using hμ)
    have hdeg : Circle.degree ((c' / c * vA).comp (b' k)) = -Bruschlinsky.degree (b' k)
        (Bruschlinsky.cls c - Bruschlinsky.cls c' - Bruschlinsky.cls vA) := by
      rw [← Bruschlinsky.degree_cls, Bruschlinsky.cls_mul, Bruschlinsky.cls_div, map_add, map_sub,
        map_sub, map_sub]
      ring
    rw [hdeg] at hfi
    linarith [show ρ' k * -Bruschlinsky.degree (b' k)
      (Bruschlinsky.cls c - Bruschlinsky.cls c' - Bruschlinsky.cls vA) = -(ρ' k *
        Bruschlinsky.degree (b' k)
          (Bruschlinsky.cls c - Bruschlinsky.cls c' - Bruschlinsky.cls vA)) from mul_neg _ _]
  have hnr : ∀ k δ θ, B''.ε k ≤ δ → δ ≤ B'.ε k → ∀ l,
      B'.param k (δ, θ) ∉ B''.openRect l (θx' l) 1 := by
    rintro k δ θ h1 h2 l ⟨⟨δ', t⟩, ⟨hδ', -⟩, e⟩
    change B''.param l (δ', t) = _ at e
    rw [hparam] at e
    have hsl : (δ', t) ∈ B'.strip l := ⟨abs_le.1 ((abs_lt.2 hδ').le.trans
      ((le_abs_self _).trans (hεB l))), mem_univ _⟩
    have hsk : (δ, θ) ∈ B'.strip k := ⟨⟨by linarith [B''.ε_pos k, B'.ε_pos k], h2⟩, mem_univ _⟩
    rcases eq_or_ne l k with rfl | hlk
    · have := (B'.eq_of_param l hsl hsk e).1
      simp only at this
      linarith [hδ'.2]
    · exact disjoint_left.1 (B'.disjoint hlk) (mem_image_of_mem _ hsl)
        (show B'.param l (δ', t) ∈ B'.band k from e ▸ mem_image_of_mem _ hsk)
  intro k
  rcases eq_or_ne k j with rfl | hkj
  · rw [if_pos rfl]
    have hmB : B''.ε k ≤ m := by linarith
    have hmem : ∀ θ, B'.param k (m, θ) ∈ An := fun θ =>
      mem_image_of_mem _ ⟨⟨hmB, le_rfl⟩, mem_univ θ⟩
    have hAnK : An ⊆ K₂ O₂' := by
      rintro _ ⟨⟨δ, θ⟩, hs', rfl⟩
      refine Or.inr ⟨(B'.band_spec k (θ := 0) one_pos h1π).2.1 (mem_image_of_mem _
        ⟨⟨by linarith [hs'.1.1, B''.ε_pos k, B'.ε_pos k], hs'.1.2.trans hmε.le⟩, mem_univ _⟩),
        fun h => h.elim (fun h => (hD₂' (hOD₂' h)).2 (Or.inr (mem_image_of_mem _ hs'))) fun h => ?_⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 h
      exact hnr k δ θ hs'.1.1 (hs'.1.2.trans hmε.le) l hl
    have hts := winds_row_of_annulus B' k hLc.neg hLi₂ hmB
      (by linarith [B''.ε_pos k, B'.ε_pos k]) hmε.le (ht₂.mono (hAnK.trans (hK₂b _)))
      (fun r hr => ht₂' r (hAnK hr)) (hedge k).2
    have hss := hPW s₂ (hs₂.mono fun r hr => (hPs r hr).1) fun r hr => hs₂' r (Or.inr hr)
    have := key k m _ hmabs (fun θ => ⟨Or.inr ⟨θ, rfl⟩, fun h => hOV h (Or.inr ⟨θ, rfl⟩),
      fun h => (hD₂ (hOD₂ h)).2 (Or.inr ⟨θ, rfl⟩), fun h => (hD₂' (hOD₂' h)).2 (Or.inr (hmem θ)),
      hnr k m θ hmB hmε.le⟩) hss hts
    rcases hρ' k with e | e <;> rw [e] at this ⊢ <;> linarith
  · rw [if_neg hkj]
    have hmemB : ∀ θ, B'.param k (B''.ε k, θ) ∈ B''.band k := fun θ => by
      rw [← hparam]
      exact mem_image_of_mem _ ⟨⟨by linarith [B''.ε_pos k], le_rfl⟩, mem_univ _⟩
    have := key k _ _ (hεB k) (fun θ => ⟨Or.inl (mem_iUnion.2 ⟨⟨k, hkj⟩, θ, rfl⟩),
      fun h => hOV h (Or.inl (Or.inr (mem_iUnion.2 ⟨⟨k, hkj⟩, hsub'' k (hmemB θ)⟩))),
      fun h => disjoint_left.1 (hOb' k).1 h (hmemB θ),
      fun h => disjoint_left.1 (hOb' k).2 h (hmemB θ),
      hnr k _ θ le_rfl ((le_abs_self _).trans (hεB k))⟩) (hedge k).1 (hedge k).2
    rcases hρ' k with e | e <;> rw [e] at this <;> linarith

end FloerTheory.InfinityRank

end
