/-
The linearised equations of discs near the levels of a building.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.MatchedTargets
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearProblems
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarCalculus

/-!
# Levels of a building

Near a building discs converge, in suitable coordinates and with scaled covectors, to the disc of
each level.  Their targets match that of the level there, and so their linearised equations are near
that of the disc of the level.

## Main definition

* `KnotContact.FramedTarget.TendstoLevel`: convergence to the disc of a level.

## Main results

* `KnotContact.FramedTarget.TendstoLevel.eventually_isNearOn`

Role: lemma.
-/

open Set Filter Topology Metric

noncomputable section

namespace KnotContact

open Compactness
open ScaledHalfPlane (scale)

variable {F G : FramedTarget} {L : Set Phase} {R C : ℝ}

/-- Where the targets match, a curve seen at another scale is a curve. -/
theorem FramedTarget.isBoundedCurve_of_matchesAt {S T : Target} {s α β : ℝ}
    (hS : EqOn S.acs F.acs punctured)
    (hT : EqOn T.acs G.acs punctured) (hL : IsLagrangianCone L) {u : ℂ → Phase} {D B : Set ℂ}
    (hu : IsBoundedCurve S L R upperHalf D u) (hs : 0 < s) (hα : 0 < α) (hB : IsOpen B)
    (h : ∀ z ∈ B ∩ upperHalf, (β + α * z : ℂ) ∈ D ∧ F.MatchesAt L G s (u (β + α * z))) :
    IsBoundedCurve T L R upperHalf B fun z => scaleFibre s (u (β + α * z)) := by
  have hA : ∀ z ∈ upperHalf, (β + α * z : ℂ) ∈ upperHalf := fun z hz => by
    have := mul_nonneg hα.le hz
    simpa [upperHalf] using this
  have h0 : ∀ z ∈ B ∩ upperHalf, (u (β + α * z)).2 ≠ 0 := fun z hz =>
    hu.mapsTo ⟨(h z hz).1, hA z hz.2⟩
  refine ⟨⟨hB, ?_, fun z hz => smul_ne_zero hs.ne' (h0 z hz), fun z hz => ?_, fun z hz => ?_⟩,
    fun z hz => hu.norm_le _ ⟨(h z hz).1, hA z hz.2⟩⟩
  · exact (fibreScaling s).contDiff.comp_contDiffOn (hu.contDiffOn.comp (by fun_prop)
      fun z hz => ⟨(h z hz).1, hA z hz.2⟩)
  · have h1 : DifferentiableWithinAt ℝ u upperHalf (β + α * z) :=
      ((hu.contDiffOn _ ⟨(h z hz).1, hA z hz.2⟩).mono_of_mem_nhdsWithin (inter_mem
        (mem_nhdsWithin_of_mem_nhds (hu.isOpen.mem_nhds (h z hz).1))
        self_mem_nhdsWithin)).differentiableWithinAt (by simp)
    have h2 := hu.holomorphic _ ⟨(h z hz).1, hA z hz.2⟩
    rw [hS (h0 z hz)] at h2
    rw [(hasFDerivWithinAt_scaleFibre_affine hα h1 s).fderivWithin (uniqueDiffOn_upperHalf z hz.2),
      hT (smul_ne_zero hs.ne' (h0 z hz))]
    refine (congrArg (_ + ·) ((h z hz).2.self_of_nhds.1
      (α • fderivWithin ℝ u upperHalf (β + α * z) Complex.I))).trans ?_
    have h3 := congrArg (fibreScaling s) (congrArg (α • ·) h2)
    simp only [smul_add, smul_zero, map_add, map_zero] at h3
    rw [map_smul]
    exact h3
  · have h1 := h z ⟨hz.1, isClosed_upperHalf.frontier_subset hz.2⟩
    have h2 : z.im = 0 := by simpa [frontier_upperHalf] using hz.2
    exact hL.scale_mem _ (hu.boundary ⟨h1.1, by simp [frontier_upperHalf, h2]⟩) _ hs

namespace DiscProblem.IsNearOn

variable {P : DiscProblem} {X : Finset ℂ} {O : Set ℂ} {t η η' : ℝ} {a : Fin P.arity → ℝ}
  {F F' : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B B' : ℂ → Vec →L[ℝ] Vec}

/-- Only the data near the part and off the punctures matter. -/
theorem congr (h : P.IsNearOn X O t η a F B) (hη : η < t)
    (ha : ∀ i j, i ≠ j → 2 * t < |a i - a j|)
    (hF : ∀ s : ℝ, (s : ℂ) ∈ O → (∀ i, s ≠ a i) → F' =ᶠ[𝓝 s] F)
    (hB : ∀ z ∈ O ∩ upperHalf, (∀ i, z ≠ a i) → B' z = B z) : P.IsNearOn X O t η a F' B' := by
  have h1 : ∀ z : ℂ, (∀ i, t ≤ ‖z - P.puncture i‖) → ∀ i, z ≠ a i := fun z hz i h1 => by
    have h2 := hz i
    rw [h1, ← Complex.ofReal_sub, Complex.norm_real] at h2
    exact (h2.trans (h.abs_sub_le i)).not_gt hη
  have h2 : ∀ i, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 2 * t → ∀ j, z + a i ≠ a j := fun i z hz hz' j h2 => by
    rcases eq_or_ne j i with rfl | hj
    · exact hz (by simpa using h2)
    · have h3 : z = ((a j - a i : ℝ) : ℂ) := by
        push_cast
        linear_combination h2
      rw [h3, Complex.norm_real] at hz'
      exact (ha j i hj).not_ge hz'
  have h1' : ∀ s : ℝ, (∀ i, t ≤ ‖(s : ℂ) - P.puncture i‖) → ∀ i, s ≠ a i := fun s hs i h3 =>
    h1 s hs i (congrArg _ h3)
  refine ⟨h.abs_sub_le, ⟨fun s hs => ?_, fun s hs => ?_, fun z hz => ?_⟩, fun i => ?_⟩
  · rw [(hF s hs.1.1 (h1' s hs.1.2)).self_of_nhds]
    exact h.away.frame s hs
  · rw [(hF s hs.1.1 (h1' s hs.1.2)).deriv_eq]
    exact h.away.deriv s hs
  · rw [hB z ⟨hz.1.1.1, hz.1.2⟩ (h1 z hz.1.1.2)]
    exact h.away.potential z hz
  have h3 : ∀ s : ℝ, (s : ℂ) ∈ {z : ℂ | ‖z‖ ≤ 2 * t ∧ z + a i ∈ O} \ ({0} : Finset ℂ) →
      F' =ᶠ[𝓝 (s + a i)] F := fun s hs => by
    refine hF _ (by simpa using hs.1.2) fun j hj => h2 i s (by simpa using hs.2) hs.1.1 j ?_
    rw [← hj, Complex.ofReal_add]
  have h4 : ∀ s : ℝ, (s : ℂ) ∈ {z : ℂ | ‖z‖ ≤ 2 * t ∧ z + a i ∈ O} \ ({0} : Finset ℂ) →
      (fun s => F' (s + a i)) =ᶠ[𝓝 s] fun s => F (s + a i) := fun s hs =>
    (continuous_add_const (a i)).continuousAt.eventually (h3 s hs)
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun z hz => ?_⟩
  · rw [(h3 s hs).self_of_nhds]
    exact (h.near i).frame s hs
  · rw [(h4 s hs).deriv_eq]
    exact (h.near i).deriv s hs
  · rw [hB _ ⟨hz.1.1.2, by simpa [upperHalf] using hz.1.2⟩
      (h2 i z (by simpa using hz.2) hz.1.1.1)]
    exact (h.near i).potential z hz

end DiscProblem.IsNearOn

/-- In the coordinates `(z - β n) / α n`, with the covectors multiplied by `σ n`, the maps `u n`
with the punctures `x n` converge to the map `w` with the punctures `b`.  On the parts `O n` of the
half plane, at the scale of the points `a n i` that tend to these, the target `F` of the maps
matches the target `G`. -/
structure FramedTarget.TendstoLevel (F G : FramedTarget) (L : Set Phase) {K k : ℕ}
    (x : ℕ → Fin K → ℝ) (u : ℕ → ℂ → Phase) (α β σ : ℕ → ℝ) (O : ℕ → Set ℂ) (a : ℕ → Fin k → ℝ)
    (b : Fin k → ℝ) (w : ℂ → Phase) : Prop where
  pos : ∀ n, 0 < α n ∧ 0 < σ n
  exists_tendstoDisc : ∃ D,
    TendstoDisc D a (fun n z => scaleFibre (σ n) (u n (β n + α n * z))) b w ∧
      ∃ c > 0, ∀ᶠ n in atTop, ∀ z ∈ O n ∩ upperHalf, ∀ ρ, 0 < ρ → ρ ≤ 1 + ‖z‖ →
        (∀ i, ρ ≤ ‖z - a n i‖) → ∀ y ∈ ball z (c * ρ) ∩ upperHalf, y ∈ D n ∧
          (∀ j, (β n + α n * y : ℂ) ≠ x n j) ∧ F.MatchesAt L G (σ n) (u n (β n + α n * y))

namespace FramedTarget.TendstoLevel

variable {K k : ℕ} {x : ℕ → Fin K → ℝ} {u : ℕ → ℂ → Phase} {α β σ : ℕ → ℝ} {O : ℕ → Set ℂ}
  {a : ℕ → Fin k → ℝ} {b : Fin k → ℝ} {w : ℂ → Phase}

/-- Off the points `a n i` there is room about the points of the level. -/
theorem eventually_room (h : F.TendstoLevel G L x u α β σ O a b w) :
    ∀ᶠ n in atTop, ∀ z ∈ O n ∩ upperHalf, (∀ i, z ≠ a n i) → ∃ ε > 0, ∀ y ∈ ball z ε ∩ upperHalf,
      (∀ j, (β n + α n * y : ℂ) ≠ x n j) ∧ F.MatchesAt L G (σ n) (u n (β n + α n * y)) := by
  obtain ⟨D, -, c, hc, h1⟩ := h.exists_tendstoDisc
  filter_upwards [h1] with n hn z hz hza
  have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≤ 1 + ‖z‖ ∧ ∀ i, ρ ≤ ‖z - a n i‖ :=
    ((eventually_le_nhds (by positivity)).and (eventually_all.2 fun i =>
      eventually_le_nhds (norm_pos_iff.2 (sub_ne_zero.2 (hza i))))).filter_mono nhdsWithin_le_nhds
  obtain ⟨ρ, ⟨h3, h4⟩, hρ⟩ := (h2.and self_mem_nhdsWithin).exists
  exact ⟨c * ρ, mul_pos hc hρ, fun y hy => (hn z hz ρ hρ h3 h4 y hy).2⟩

variable {𝒯 : Set Target} {S T : Target} {v : Vec} {X : Finset ℂ}

/-- **The linearised equations near a level** are near that of its disc, and so are the velocities
of translation. -/
theorem eventually_isNearOn (h : F.TendstoLevel G L x u α β σ O a b w) (hF : F.IsComplex)
    (hG : G.IsTame L) (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L) (hS : EqOn S.acs F.acs punctured)
    (hu : ∀ n, IsBoundedCurve S L R upperHalf {z | ∀ j, z ≠ x n j} (u n)) (hT : T ∈ 𝒯)
    (hTG : EqOn T.acs G.acs punctured) (hb : Function.Injective b)
    (hw : IsBoundedCurve T L R upperHalf {z | ∀ i, z ≠ b i} w)
    (hX : (G.problem b w v).IsMarkedBy X) (hwX : IsBoundedMap L X C w) :
    ∃ t₀ > 0, ∀ t ∈ Ioo 0 t₀, ∀ η > 0, ∀ᶠ n in atTop,
      (G.problem b w v).IsNearOn X (O n) t η (a n) (fun s => F.boundaryFrame (u n) (β n + α n * s))
        (fun z => α n • F.potential (u n) (β n + α n * z)) ∧
      ∀ z ∈ O n ∩ upperHalf, (∀ i, t ≤ ‖z - b i‖) →
        scale X z * ‖α n • F.translationField (x n) (u n) (β n + α n * z) -
          G.translationField b w z‖ ≤ η := by
  obtain ⟨D, h1, c, hc, h2⟩ := h.exists_tendstoDisc
  obtain ⟨t₀, ht₀, h3⟩ := h1.eventually_isNearOn hG h𝒯 hL hT hTG hX hb hw hwX hc (O := O)
    (h2.mono fun n hn z hz ρ hρ h4 h5 => ⟨fun y hy => (hn z hz ρ hρ h4 h5 y hy).1,
      F.isBoundedCurve_of_matchesAt hS hTG hL (hu n) (h.pos n).2 (h.pos n).1 isOpen_ball
        fun y hy => (hn z hz ρ hρ h4 h5 y hy).2⟩)
  obtain ⟨t₁, h4, ht₁⟩ : ∃ t₁ : ℝ, (∀ i j, i ≠ j → 2 * t₁ < |b i - b j|) ∧ 0 < t₁ := by
    have h4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j → 2 * t < |b i - b j| :=
      eventually_all.2 fun i => eventually_all.2 fun j => by
        by_cases hij : i = j
        · exact .of_forall fun t h => absurd hij h
        · have h5 : Tendsto (fun t : ℝ => 2 * t) (𝓝 0) (𝓝 0) :=
            (continuous_const_mul 2).tendsto' 0 0 (mul_zero 2)
          exact ((h5.eventually_lt_const (abs_pos.2 (sub_ne_zero.2 (hb.ne hij)))).filter_mono
            nhdsWithin_le_nhds).mono fun t ht _ => ht
    exact (h4.and self_mem_nhdsWithin).exists
  have h5 : ∀ᶠ n in atTop, ∀ i j, i ≠ j → 2 * t₁ < |a n i - a n j| :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact .of_forall fun t h => absurd hij h
      · exact (((h1.tendsto_point i).sub (h1.tendsto_point j)).abs.eventually_const_lt
          (h4 i j hij)).mono fun n hn _ => hn
  have hA : ∀ n, ∀ z ∈ upperHalf, (β n + α n * z : ℂ) ∈ upperHalf := fun n z hz => by
    have := mul_nonneg (h.pos n).1.le hz
    simpa [upperHalf] using this
  have hd : ∀ n, ∀ z ∈ upperHalf, (∀ j, (β n + α n * z : ℂ) ≠ x n j) →
      DifferentiableWithinAt ℝ (u n) upperHalf (β n + α n * z) ∧ (u n (β n + α n * z)).2 ≠ 0 :=
    fun n z hz hzx => ⟨(((hu n).contDiffOn _ ⟨hzx, hA n z hz⟩).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds ((hu n).isOpen.mem_nhds hzx))
        self_mem_nhdsWithin)).differentiableWithinAt (by simp), (hu n).mapsTo ⟨hzx, hA n z hz⟩⟩
  refine ⟨min t₀ t₁, lt_min ht₀ ht₁, fun t ht η hη => ?_⟩
  have ht0 : 0 < t := ht.1
  filter_upwards [h3 t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ (min η (t / 2)) (by positivity),
    h.eventually_room, h5] with n ⟨h6, h7⟩ h8 h9
  have hα := (h.pos n).1
  have hσ := (h.pos n).2
  refine ⟨(h6.congr ((min_le_right _ _).trans_lt (half_lt_self ht0)) (fun i j hij => ?_)
    (fun s hs hsa => ?_) fun z hz hza => ?_).mono (min_le_left _ _), fun z hz hzb => ?_⟩
  · linarith [h9 i j hij, ht.2.trans_le (min_le_right _ _)]
  · obtain ⟨ε, hε, h10⟩ := h8 s ⟨hs, by simp [upperHalf]⟩ fun i hi => hsa i (by exact_mod_cast hi)
    filter_upwards [ball_mem_nhds s hε] with s' hs'
    obtain ⟨h11, h12⟩ := h10 s' ⟨by simpa [dist_eq_norm, ← Complex.ofReal_sub] using hs',
      by simp [upperHalf]⟩
    have h13 := (hu n).boundary ⟨h11, by simp [frontier_upperHalf]⟩
    simp only [FramedTarget.boundaryFrame]
    push_cast
    exact (h12.boundaryFrame_eq hF hG.toIsComplex hσ (hd n s' (by simp [upperHalf]) h11).2 h13).symm
  · obtain ⟨ε, hε, h10⟩ := h8 z hz hza
    obtain ⟨h11, h12⟩ := h10 z ⟨mem_ball_self hε, hz.2⟩
    obtain ⟨h13, h14⟩ := hd n z hz.2 h11
    have h15 := (hu n).holomorphic _ ⟨h11, hA n z hz.2⟩
    rw [hS h14] at h15
    exact (h12.potential_eq hF hG.toIsComplex hσ hα hz.2 h13 h14 h15).symm
  · have hza : ∀ i, z ≠ a n i := fun i hi => by
      have h10 := hzb i
      rw [hi, ← Complex.ofReal_sub, Complex.norm_real] at h10
      exact (h10.trans (h6.abs_sub_le i)).not_gt ((min_le_right _ _).trans_lt (half_lt_self ht0))
    obtain ⟨ε, hε, h10⟩ := h8 z hz hza
    obtain ⟨h11, h12⟩ := h10 z ⟨mem_ball_self hε, hz.2⟩
    obtain ⟨h13, h14⟩ := hd n z hz.2 h11
    have h15 := (h7 z hz hzb).trans (min_le_left _ _)
    rw [h12.inverse_fderivWithin hF hG.toIsComplex hσ hα hz.2 h13 h14] at h15
    have hzb' : ∀ i, z ≠ b i := fun i hi => by
      have h16 := hzb i
      rw [hi, sub_self, norm_zero] at h16
      exact h16.not_gt ht0
    rw [FramedTarget.translationField, FramedTarget.translationField, FramedTarget.field,
      FramedTarget.field, if_pos ⟨hA n z hz.2, h11⟩, if_pos ⟨hz.2, hzb'⟩]
    exact h15

end FramedTarget.TendstoLevel

end KnotContact

end
