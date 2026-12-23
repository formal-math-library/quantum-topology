/-
The field of an inserted bend is compatible with the bent diagram.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.BendField
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Heegaard.Stable.BendStabilisation

/-!
# Compatible fields through a bend

Let a compatible field of the side `U` have a function which is the flat model in a chart, and let
every trajectory through the ball of radius `100` of the chart meet the surface off a closed set
which holds the circles.  The field with the bend inserted is compatible with the bent side and
the circles with the two ovals added: a trajectory to an old zero never meets that ball.

## Main results

* `FloerAnalysis.SpinClass.circle_eq_of_eq_off`: circles are kept by a change off their
  trajectories.
* `FloerAnalysis.SpinClass.exists_isCompatibleField_bend`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function HeegaardFloer.IsGeneratorSpinClass Canon Canon.BirthModel
  FloerAnalysis.BendLevel

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis.SpinClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {w Z : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **Old circles stay.**  Let `Z` be `w` off a closed set `K`, and let every trajectory of `w`
through `K` meet the level off a set `S` which holds the circle of a zero `p` outside `K`.  Then
the circle of `p` for `Z` and a function equal to that of `w` off `K` is the same. -/
theorem circle_eq_of_eq_off {K S C : Set M} (hK : IsClosed K)
    (hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M))
    (hZw : ∀ q ∉ K, Z q = w q) {f f' : M → ℝ} {c : ℝ} (hf' : ∀ q ∉ K, f' q = f q)
    (hmeet : ∀ γ : ℝ → M, IsMIntegralCurve γ w → γ 0 ∈ K → ∃ t, f (γ t) = c ∧ γ t ∉ S)
    {p : M} (hp : p ∉ K) (hCS : C ⊆ S)
    (hC : C = {q | f q = c ∧ ∃ γ : ℝ → M, IsMIntegralCurve γ w ∧ γ 0 = q ∧
      Tendsto γ atBot (𝓝 p)}) :
    C = {q | f' q = c ∧ ∃ γ : ℝ → M, IsMIntegralCurve γ Z ∧ γ 0 = q ∧ Tendsto γ atBot (𝓝 p)} := by
  -- a trajectory of `w` that comes from `p` meets the level only in the circle
  have havoid : ∀ η : ℝ → M, IsMIntegralCurve η w → Tendsto η atBot (𝓝 p) → ∀ t, η t ∉ K := by
    intro η hη hlim t ht
    obtain ⟨s, hs, hsS⟩ := hmeet (η ∘ fun r => r + t) (hη.comp_add t) (by simpa using ht)
    refine hsS (hCS ?_)
    rw [hC]
    exact ⟨hs, fun r => η (r + (s + t)), hη.comp_add _, by simp,
      hlim.comp (tendsto_atBot_add_const_right _ _ tendsto_id)⟩
  ext q
  constructor
  · intro hq
    rw [hC] at hq
    obtain ⟨hqc, γ, hγ, rfl, hlim⟩ := hq
    have hout := havoid γ hγ hlim
    refine ⟨(hf' _ (hout 0)).trans hqc, γ, fun t => (hγ t).congr_mfderiv ?_, rfl, hlim⟩
    rw [hZw _ (hout t)]
  · rintro ⟨hqc, γ, hγ, rfl, hlim⟩
    have hout : ∀ t, γ t ∉ K := by
      by_contra! hmem
      obtain ⟨t₁, ht₁⟩ := hmem
      obtain ⟨T, hT⟩ := eventually_atBot.1 (hlim.eventually (hK.isOpen_compl.mem_nhds hp))
      -- the first time in `K`
      set A := {t | γ t ∈ K}
      have hAb : BddBelow A := ⟨T, fun t ht => le_of_not_ge fun h => hT t h ht⟩
      set t₀ := sInf A
      have ht₀ : t₀ ∈ A := (hK.preimage hγ.continuous).csInf_mem ⟨t₁, ht₁⟩ hAb
      have hbefore : ∀ t < t₀, γ t ∉ K := fun t ht h => (csInf_le hAb h).not_gt ht
      obtain ⟨Θ, -, hΘ0, hint, -, -⟩ := FloerAnalysis.SpinClass.exists_flow hw
      set η : ℝ → M := fun t => Θ (t + -(t₀ - 1)) (γ (t₀ - 1))
      have hη : IsMIntegralCurve η w := (hint _).comp_add (-(t₀ - 1))
      have heq : EqOn η γ (Iio t₀) := fun t ht => by
        have hloc : IsMIntegralCurveOn γ w (Iio t₀) := fun r hr =>
          ((hγ r).congr_mfderiv (by rw [hZw _ (hbefore r hr)])).hasMFDerivWithinAt
        obtain ⟨a, ha⟩ := exists_lt (min t (t₀ - 1))
        exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := t₀ - 1)
          ⟨ha.trans_le (min_le_right _ _), by linarith⟩ (hw.of_le (by simp))
          (hη.isMIntegralCurveOn _) (hloc.mono fun r hr => hr.2) (by simp [η, hΘ0])
          ⟨ha.trans_le (min_le_left _ _), ht⟩
      refine havoid η hη (hlim.congr' ?_) t₀ ?_
      · filter_upwards [eventually_lt_atBot t₀] with t ht using (heq ht).symm
      · rwa [show η t₀ = γ t₀ from heq.of_subset_closure hη.continuous.continuousOn
          hγ.continuous.continuousOn (Iio_subset_Iic_self) (by rw [closure_Iio]) self_mem_Iic]
    rw [hC]
    exact ⟨(hf' _ (hout 0)).symm.trans hqc, γ, fun t => (hγ t).congr_mfderiv (by
      rw [hZw _ (hout t)]), rfl, hlim⟩

variable {g g' : ℕ} {U V S : Set M} {α β : Fin g → Circle → M} {α' β' : Fin g' → Circle → M}
  {ψ : OpenPartialHomeomorph M Space}

/-- **Compatible through a bend.**  The field with the bend inserted is compatible with the bent
side and the circles with the ovals added, and it is the given one outside the chart ball. -/
theorem exists_isCompatibleField_bend (hw : IsCompatibleField (closure U) Uᶜ α β w)
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hball : closedBall (0 : Space) 128 ⊆ ψ.target)
    (hin : ∀ x ∈ ψ.source, (x ∈ U ↔ flat 1 (-1) (ψ x) < 0) ∧
      (x ∈ V ↔ height 1 (-1) 0 (ψ x) < 0))
    (hout : ∀ x ∉ ψ.source, (x ∈ V ↔ x ∈ U)) {f : M → ℝ} {c a : ℝ} (ha : 0 < a)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hinc : ∀ q, w q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (w q)))
    (hlev : ∀ q, (q ∈ U ↔ f q < c) ∧ (q ∈ closure U ↔ f q ≤ c))
    (hflat : ∀ y ∈ closedBall (0 : Space) 128, f (ψ.symm y) = c + a * flat 1 (-1) y)
    (hmeet : ∀ γ : ℝ → M, IsMIntegralCurve γ w → γ 0 ∈ ψ.symm '' closedBall (0 : Space) 128 →
      ∃ t, f (γ t) = c ∧ γ t ∉ S)
    (hαS : ∀ i, range (α i) ⊆ S) (hβS : ∀ j, range (β j) ⊆ S)
    (e e' : Fin g' ≃ Option (Fin g))
    (hα' : ∀ k, range (α' k) =
      (e k).elim (ψ.symm '' range (ovalLoop 1 1)) fun i => range (α i))
    (hβ' : ∀ k, range (β' k) =
      (e' k).elim (ψ.symm '' range (ovalLoop (-1) 2)) fun j => range (β j)) :
    ∃ Y : ∀ q : M, TangentSpace (𝓡 3) q, IsCompatibleField (closure V) Vᶜ α' β' Y ∧
      (∀ q ∉ ψ.symm '' closedBall (0 : Space) 100, Y q = w q) ∧
      ∀ y ∈ closedBall (0 : Space) 46,
        (mfderiv (𝓡 3) (𝓡 3) ψ (ψ.symm y) (Y (ψ.symm y)) : Space) = climb y := by
  obtain ⟨hws, a₀, b₀, za, zb, f₀, c₀, hza, hzb, hzai, hzbi, ha₀, hb₀, hZ, ⟨hs0, hs1, hs2, hs3⟩,
    -, -, -, hα, hβ⟩ := hw
  -- the level and the zeros
  have hlevel : ∀ q, f q = c ↔ q ∈ closure U ∩ Uᶜ := fun q => by
    rw [mem_inter_iff, (hlev q).2, mem_compl_iff, (hlev q).1, not_lt]
    exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
  have hzlt : ∀ q ∈ insert a₀ (range za), f q < c := fun q hq =>
    (hlev q).1.1 (by_contra fun h => (hza hq).2 h)
  have hzgt : ∀ q ∈ insert b₀ (range zb), c < f q := fun q hq =>
    not_le.1 fun h => (hzb hq).2 ((hlev q).2.2 h)
  have hne0 : ∀ q, f q = c → w q ≠ 0 := fun q hq h0 => by
    rcases (hZ q).1 h0 with h | h
    exacts [(hzlt q h).ne hq, (hzgt q h).ne' hq]
  have hne : ∀ q ∈ ψ.symm '' closedBall (0 : Space) 128, w q ≠ 0 := fun q hq h0 => by
    obtain ⟨t, ht, -⟩ := hmeet (fun _ => q) (isMIntegralCurve_const h0) hq
    exact hne0 q ht h0
  obtain ⟨Y, f', hY, hf', hYw, hf'f, hread, hf'y, hYZ, hY'⟩ :=
    exists_bendField hψ hball hws hf hinc ha hflat hne
  set K : Set M := ψ.symm '' closedBall (0 : Space) 100
  have hK128 : K ⊆ ψ.symm '' closedBall (0 : Space) 128 :=
    image_mono (closedBall_subset_closedBall (by norm_num))
  have h46K : ψ.symm '' closedBall (0 : Space) 46 ⊆ K :=
    image_mono (closedBall_subset_closedBall (by norm_num))
  have hclosed : ∀ r ≤ (128 : ℝ), IsClosed (ψ.symm '' closedBall (0 : Space) r) := fun r hr =>
    ((isCompact_closedBall _ _).image_of_continuousOn
      (ψ.continuousOn_symm.mono ((closedBall_subset_closedBall hr).trans hball))).isClosed
  have hzK : ∀ q, w q = 0 → q ∉ K := fun q h0 hq => hne q (hK128 hq) h0
  have hzf : ∀ q, w q = 0 → f' q = f q := fun q h0 => hf'f q fun h => hzK q h0 (h46K h)
  -- the two sides
  have hout46 : ∀ q, q ∉ ψ.symm '' closedBall (0 : Space) 46 → (q ∈ V ↔ q ∈ U) := fun q hq => by
    by_cases hqs : q ∈ ψ.source
    · rw [(hin q hqs).1, (hin q hqs).2, height_zero_eq_flat 1 (-1) (by
        nlinarith [not_le.1 fun h => hq ⟨ψ q, mem_closedBall_zero_iff.2 h, ψ.left_inv hqs⟩])]
    · exact hout q hqs
  have hside : ∀ q, (q ∈ V ↔ f' q < c) ∧ (q ∈ closure V ↔ f' q ≤ c) := fun q => by
    by_cases hq : q ∈ ψ.symm '' closedBall (0 : Space) 46
    · obtain ⟨y, hy, rfl⟩ := hq
      have hy' := closedBall_subset_closedBall (show (46 : ℝ) ≤ 128 by norm_num) hy
      have hs := ψ.map_target (hball hy')
      rw [(hin _ hs).2, Bridge.Stable.mem_closure_iff_nonpos hψ (contDiff_height 1 (-1) 0)
        (fun p hp => Bridge.Stable.fderiv_height_ne_zero hp) (fun z hz => (hin z hz).2) hs,
        ψ.right_inv (hball hy'), hf'y y hy']
      constructor <;> constructor <;> intro h <;> nlinarith
    · rw [hf'f q hq, ← (hlev q).1, ← (hlev q).2, hout46 q hq]
      refine ⟨Iff.rfl, ?_⟩
      have hev : ∀ᶠ x in 𝓝 q, x ∈ V ↔ x ∈ U := by
        filter_upwards [(hclosed 46 (by norm_num)).isOpen_compl.mem_nhds hq] with x hx
        exact hout46 x hx
      simp only [mem_closure_iff_frequently]
      exact frequently_congr hev
  have hlevel' : ∀ q, f' q = c ↔ q ∈ closure V ∩ Vᶜ := fun q => by
    rw [mem_inter_iff, (hside q).2, mem_compl_iff, (hside q).1, not_lt]
    exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
  -- the critical points of the bend
  have hax : ∀ σ : ℝ, σ ^ 2 = 1 → axisPoint σ ∈ closedBall (0 : Space) 46 ∧
      ψ.symm (axisPoint σ) ∈ K ∧ f' (ψ.symm (axisPoint σ)) = c + a * (-2 / 3 * σ) := fun σ hσ => by
    have h : ‖axisPoint σ‖ ^ 2 = 1 := by
      simp [axisPoint, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hσ]
    have h46 : axisPoint σ ∈ closedBall (0 : Space) 46 :=
      mem_closedBall_zero_iff.2 (by nlinarith [norm_nonneg (axisPoint σ)])
    refine ⟨h46, h46K ⟨_, h46, rfl⟩, ?_⟩
    rw [hf'y _ (closedBall_subset_closedBall (by norm_num) h46), height, coeff,
      cutoff_eq_one (by linarith)]
    simp [axisPoint]
    left
    linear_combination (σ / 3) * hσ
  obtain ⟨h1b, h1K, h1f⟩ := hax 1 (one_pow 2)
  obtain ⟨h2b, h2K, h2f⟩ := hax (-1) (by norm_num)
  set za' : Fin g' → M := fun k => (e k).elim (ψ.symm (axisPoint 1)) za
  set zb' : Fin g' → M := fun k => (e' k).elim (ψ.symm (axisPoint (-1))) zb
  have hrange : ∀ {x : M} {z : Fin g → M} (e : Fin g' ≃ Option (Fin g)),
      range (fun k => (e k).elim x z) = insert x (range z) := fun {x z} e => by
    ext y
    constructor
    · rintro ⟨k, rfl⟩
      cases h : e k with
      | none => exact Or.inl (by simp [h])
      | some i => exact Or.inr ⟨i, by simp [h]⟩
    · rintro (rfl | ⟨i, rfl⟩)
      exacts [⟨e.symm none, by simp⟩, ⟨e.symm (some i), by simp⟩]
  have hinj : ∀ {x : M} {z : Fin g → M} (e : Fin g' ≃ Option (Fin g)), Injective z → x ∉ range z →
      Injective fun k => (e k).elim x z := fun {x z} e hz hx => by
    have h : Injective fun o : Option (Fin g) => o.elim x z := by
      rintro (_ | i) (_ | j) hij
      exacts [rfl, absurd ⟨j, hij.symm⟩ hx, absurd ⟨i, hij⟩ hx, congrArg some (hz hij)]
    exact h.comp e.injective
  have hwz : ∀ q, q ∈ insert a₀ (range za) ∪ insert b₀ (range zb) → w q = 0 := fun q => (hZ q).2
  have hzero' : ∀ {p : M} {k : ℕ}, w p = 0 → HasStandardZero w p k → HasStandardZero Y p k := by
    rintro p k h0 ⟨χ, hχ, hp, hp0, hlin⟩
    have hO : IsOpen Kᶜ := (hclosed 100 (by norm_num)).isOpen_compl
    refine ⟨χ.restrOpen Kᶜ hO, (χ.restrOpen Kᶜ hO).mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hχ).mono inter_subset_left)
      ((contMDiffOn_symm_of_mem_maximalAtlas hχ).mono inter_subset_left),
      ⟨hp, hzK p h0⟩, hp0, fun q hq => ?_⟩
    rw [hYw q hq.2]
    exact hlin q hq.1
  obtain ⟨hnew1, hnew2⟩ := hasStandardZero_axisPoint hψ
    ((closedBall_subset_closedBall (by norm_num)).trans hball) hread
  have hmem' : ∀ q, q ∈ closure V ∩ Vᶜ ↔ f' q = c := fun q => (hlevel' q).symm
  have hlev' : ∀ q, f' q = c → Y q ≠ 0 := fun q hq h0 => by
    rcases (hYZ q).1 h0 with h | rfl | rfl
    · exact hne0 q (hzf q h ▸ hq) h
    · rw [h1f] at hq; linarith
    · rw [h2f] at hq; linarith
  have hfy : ∀ y ∈ closedBall (0 : Space) 32,
      (f' (ψ.symm y) = c ↔ height 1 (-1) 0 y = 0) := fun y hy => by
    rw [hf'y y (closedBall_subset_closedBall (by norm_num) hy), add_eq_left, mul_eq_zero,
      or_iff_right ha.ne']
  have h46 : closedBall (0 : Space) 46 ⊆ ψ.target :=
    (closedBall_subset_closedBall (by norm_num)).trans hball
  refine ⟨Y, ⟨hY, a₀, b₀, za', zb', f', c, ?_, ?_, hinj e hzai ?_, hinj e' hzbi ?_, ?_, ?_,
    fun q => ?_, ⟨hzero' (hwz _ (.inl (.inl rfl))) hs0, fun k => ?_, fun k => ?_,
      hzero' (hwz _ (.inr (.inl rfl))) hs3⟩, hf', hY', ⟨fun q hq => (hlevel' q).2 hq, ?_, ?_⟩,
    fun k => ?_, fun k => ?_⟩, hYw, hread⟩
  · intro q hq
    have hlt : f' q < c := by
      rcases hq with rfl | hq
      · rw [hzf _ (hwz _ (.inl (.inl rfl)))]
        exact hzlt _ (.inl rfl)
      rw [hrange e] at hq
      rcases hq with rfl | hq
      · rw [h1f]; linarith
      · rw [hzf _ (hwz _ (.inl (.inr hq)))]
        exact hzlt _ (.inr hq)
    exact ⟨subset_closure ((hside q).1.2 hlt), not_not.2 ((hside q).1.2 hlt)⟩
  · intro q hq
    have hgt : c < f' q := by
      rcases hq with rfl | hq
      · rw [hzf _ (hwz _ (.inr (.inl rfl)))]
        exact hzgt _ (.inl rfl)
      rw [hrange e'] at hq
      rcases hq with rfl | hq
      · rw [h2f]; linarith
      · rw [hzf _ (hwz _ (.inr (.inr hq)))]
        exact hzgt _ (.inr hq)
    exact ⟨fun h => hgt.not_ge ((hside q).1.1 h).le, fun h => hgt.not_ge ((hside q).2.1 h)⟩
  · exact fun h => hzK _ (hwz _ (.inl (.inr h))) h1K
  · exact fun h => hzK _ (hwz _ (.inr (.inr h))) h2K
  · rw [hrange e]
    rintro (h | h)
    exacts [hzK _ (hwz _ (.inl (.inl rfl))) (h ▸ h1K), ha₀ h]
  · rw [hrange e']
    rintro (h | h)
    exacts [hzK _ (hwz _ (.inr (.inl rfl))) (h ▸ h2K), hb₀ h]
  · rw [hYZ q, hZ q, hrange e, hrange e']
    simp only [mem_union, mem_insert_iff]
    tauto
  · cases h : e k with
    | none => simpa [za', h] using hnew1
    | some i => simpa [za', h] using hzero' (hwz _ (.inl (.inr (mem_range_self i)))) (hs1 i)
  · cases h : e' k with
    | none => simpa [zb', h] using hnew2
    | some j => simpa [zb', h] using hzero' (hwz _ (.inr (.inr (mem_range_self j)))) (hs2 j)
  · exact fun q hq => (hside q).1.1 (not_not.1 hq.2)
  · exact fun q hq => not_le.1 fun h => hq.2 ((hside q).2.2 h)
  · rw [hα']
    simp only [hmem']
    cases h : e k with
    | none =>
      simp only [za', h, Option.elim_none]
      exact image_ovalLoop_eq hψ h46 hY (σ := 1)
        (fun y hy => (hread y hy).trans (one_smul ℝ _).symm) (.inl ⟨rfl, rfl⟩) hf' hY' hlev' hfy
    | some i =>
      simp only [za', h, Option.elim_some]
      exact circle_eq_of_eq_off (hclosed 100 (by norm_num)) hws hYw
        (fun q hq => hf'f q fun h => hq (h46K h))
        (fun γ hγ hγ0 => hmeet γ hγ (hK128 hγ0)) (hzK _ (hwz _ (.inl (.inr (mem_range_self i)))))
        (hαS i) (by rw [hα i]; simp only [← hlevel])
  · rw [hβ']
    simp only [hmem']
    -- read the other family for the opposite field
    have hflip : ∀ (u : ∀ q : M, TangentSpace (𝓡 3) q) (F : M → ℝ) (d : ℝ) (p : M),
        {q | F q = d ∧ ∃ γ : ℝ → M, IsMIntegralCurve γ u ∧ γ 0 = q ∧ Tendsto γ atTop (𝓝 p)} =
          {q | -F q = -d ∧ ∃ γ : ℝ → M, IsMIntegralCurve γ (fun q => -u q) ∧ γ 0 = q ∧
            Tendsto γ atBot (𝓝 p)} := fun u F d p => by
      ext q
      simp only [mem_ofPred_eq, neg_inj]
      refine and_congr_right fun _ => ⟨?_, ?_⟩
      · rintro ⟨γ, hγ, h0, hl⟩
        exact ⟨fun t => γ (-t), isMIntegralCurve_comp_neg hγ, by simpa using h0,
          hl.comp tendsto_neg_atBot_atTop⟩
      · rintro ⟨γ, hγ, h0, hl⟩
        exact ⟨fun t => γ (-t), by simpa only [neg_neg] using isMIntegralCurve_comp_neg hγ,
          by simpa using h0, hl.comp tendsto_neg_atTop_atBot⟩
    have hneg : ∀ {F : M → ℝ} {u : ∀ q : M, TangentSpace (𝓡 3) q} (q : M),
        0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F q (u q)) →
          0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => -F x) q (-u q)) := fun {F u} q h => by
      have h' : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (-F) q (-u q)) =
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F q (u q)) := by
        rw [mfderiv_neg]
        exact (congrArg Neg.neg (map_neg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F q) (u q))).trans (neg_neg _)
      exact h'.symm ▸ h
    rw [hflip Y f' c]
    cases h : e' k with
    | none =>
      simp only [zb', h, Option.elim_none]
      refine image_ovalLoop_eq (Z := fun q => -Y q) hψ h46 (ContMDiff.neg_section hY) (σ := -1)
        (fun y hy => ?_) (.inr ⟨rfl, rfl⟩) hf'.neg (fun q hq => hneg q (hY' q (neg_ne_zero.1 hq)))
        (fun q hq => neg_ne_zero.2 (hlev' q (neg_inj.1 hq)))
        fun y hy => neg_inj.trans (hfy y hy)
      rw [neg_one_smul]
      exact (map_neg _ _).trans (congrArg Neg.neg (hread y hy))
    | some j =>
      simp only [zb', h, Option.elim_some]
      refine circle_eq_of_eq_off (w := fun q => -w q) (Z := fun q => -Y q) (f := fun q => -f q)
        (c := -c) (hclosed 100 (by norm_num)) (ContMDiff.neg_section hws)
        (fun q hq => by rw [hYw q hq]) (fun q hq => by rw [hf'f q fun h => hq (h46K h)])
        (fun γ hγ hγ0 => ?_)
        (hzK _ (hwz _ (.inr (.inr (mem_range_self j))))) (hβS j)
        (by rw [hβ j, ← hflip w f c]; simp only [← hlevel])
      obtain ⟨t, ht, htS⟩ := hmeet (fun t => γ (-t))
        (by simpa only [neg_neg] using isMIntegralCurve_comp_neg hγ)
        (hK128 (by rw [neg_zero]; exact hγ0))
      exact ⟨-t, by rw [ht], htS⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
