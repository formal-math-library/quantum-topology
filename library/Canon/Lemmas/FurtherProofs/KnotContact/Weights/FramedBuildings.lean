/-
Words of buildings in a framed setting.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Words
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.BuildingWord
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.LargerHalfDiscs

/-!
# Words of buildings in a framed setting

Discs that converge to a building have its word, if their punctures are positive or negative.  The
words are read from the small half discs to the large ones.

## Main definitions

* `KnotContact.LinkCoordinates.IsEndClass`: the classes of the discs of a setting.

## Main results

* `KnotContact.Compactness.IsFramedSetting.eventually_carries`
-/

open Set Filter Topology Metric Quaternion
open scoped Quaternion

noncomputable section

namespace KnotContact

open Compactness LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 𝒯' : Set Target}
  {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord}

variable (S) in
/-- Some disc of the setting for a target in `𝒯`, with the cylinder `c` at infinity and the
cylinders `e i` at its punctures, has the classes `A`. -/
def LinkCoordinates.IsEndClass (𝒯 : Set Target) (L : Set Phase) (R : ℝ) (V : Cylinders ι)
    (F : ι → S.FramedChord) (c : ι) (k : ℕ) (e : Fin k → ι) (A : Fin (k + 1) → Fin 3 → ℤ) : Prop :=
  ∃ T ∈ 𝒯, ∃ (b : Fin k → ℝ) (w : ℂ → Phase), StrictMono b ∧ IsEndDisc T L R V b c e w ∧
    S.HasClasses w b (fun i => F (e i)) (F c) A

namespace Compactness

/-- A cluster that converges to a building is one. -/
private theorem IsBuilding.isCluster {κ : Type} {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ}
    {c : ι} {p r : ℕ → κ → ℝ} {e : κ → ι} (h : IsBuilding 𝒯 L R V T u x ρ c p r e) :
    IsCluster 𝒯 L R V T u x ρ c p r e := by
  cases h <;> assumption

namespace IsFramedSetting

/-- Near a translate of a cylinder the unit covectors are near those of its chord. -/
private theorem dist_le (h : IsFramedSetting 𝒯 L R V F) {i : ι} {u : ℂ → Phase} {η x r r' : ℝ}
    (hu : IsNearTranslate (V.map i) η u x r r') (hr : 0 < r) {z : ℂ} (hz : z ∈ upperHalf)
    (h1 : r ≤ ‖z - x‖) (h2 : ‖z - x‖ ≤ r') :
    dist (unitCovector (u z)) ((F i).curve (z - x).arg) ≤ 2 * η := by
  obtain ⟨s, hs, H⟩ := hu
  obtain ⟨h3, h4⟩ := h.curve_eq i (z - x) (by simpa [upperHalf] using hz)
    (norm_pos_iff.1 (hr.trans_le h1))
  rw [← h4, ← unitCovector_scaleFibre hs (V.map i (z - x))]
  exact (dist_unitCovector_le_relDist (smul_ne_zero hs.ne' h3)).trans
    (mul_le_mul_of_nonneg_left (H z hz h1 h2) zero_le_two)

/-- **The words of buildings on large half discs**, from those on small ones. -/
theorem eventually_carries (h : IsFramedSetting 𝒯 L R V F) {Q : ℕ → Set Target}
    (hscale : ∀ n, ∀ T ∈ Q n, ∀ s, 0 < s → T.scale s ∈ Q n)
    (hlim : ∀ (T : ℕ → Target) (T' : Target), (∀ n, T n ∈ Q n) → TendstoTarget T T' → T' ∈ 𝒯')
    {W : Type} [Monoid W] {κ : Multiplicative (Fin 3 → ℤ) →* W} {letter : ι → W} {α : Type}
    {E : α → S.FramedChord} {letter' : α → W} {κ' : Type} {T : ℕ → Target} {u : ℕ → ℂ → Phase}
    {x ρ : ℕ → ℝ} {c : ι} {q r : ℕ → κ' → ℝ} {e : κ' → ι}
    (hb : IsBuilding 𝒯 L R V T u x ρ c q r e) (hfin : Finite κ') {y : ℕ → α → ℝ}
    (hT : ∀ n, T n ∈ Q n) (hu : ∀ n, ∀ t : ℝ, (∀ j, t ≠ y n j) → u n t ∈ L)
    (hy : ∀ᶠ n in atTop, ∀ j, |y n j - x n| ≤ ρ n → ∃ i, |y n j - q n i| < r n i)
    (hw : ∀ i, ∀ᶠ n in atTop, ∃ w, IsBuildingWord κ letter (S.IsEndClass 𝒯' L R V F) (e i) w ∧
      S.Carries κ (u n) (y n) E letter' (q n i) (r n i) (F (e i)) w) :
    ∀ᶠ n in atTop, ∃ w, IsBuildingWord κ letter (S.IsEndClass 𝒯' L R V F) c w ∧
      S.Carries κ (u n) (y n) E letter' (x n) (ρ n) (F c) w := by
  induction hb generalizing y with
  | @cylinder κ' T u x ρ c q r e hcl i eq end_eq near =>
    obtain ⟨η, hη, Λ, H⟩ := (F c).exists_carries_larger
    obtain ⟨Λ', hΛ'⟩ := exists_dist_curve_le (F c) (half_pos hη)
    filter_upwards [hw i, hy, near (η / 4) (by positivity), hcl.inside i Λ, hcl.inside i 2,
      hcl.inside i |Λ'|, hcl.top 2 one_le_two (η / 4) (by positivity)]
      with n ⟨w, hw, hw'⟩ hy hn h1 h2 h3 h4
    rw [end_eq] at hw hw'
    have hr := hcl.size_pos n i
    refine ⟨w, hw, H κ _ _ _ _ _ _ _ _ _ hr h1 (fun t ht => h.subset (hu n t ht)) (fun j hj => ?_)
      (fun z hz hz1 hz2 => ?_) hw'⟩
    · obtain ⟨i', hi'⟩ := hy j hj
      rwa [eq i'] at hi'
    · obtain h5 | h5 := le_or_gt ‖z - q n i‖ (ρ n)
      · exact (h.dist_le hn hr hz hz2 h5).trans (by linarith)
      · have h6 : ‖z - q n i‖ ≤ ‖z - x n‖ + |q n i - x n| := by
          simpa [← Complex.ofReal_sub, abs_sub_comm] using
            norm_sub_le_norm_sub_add_norm_sub z (x n : ℂ) (q n i)
        have h7 := h.dist_le h4 (half_pos (hcl.radius_pos n)) hz (by linarith)
          (hz1.trans (by linarith [hcl.radius_pos n]))
        have h8 := hΛ' (q n i - x n) (z - q n i) (by simpa [upperHalf] using hz) (by
          nlinarith [abs_nonneg (q n i - x n), le_abs_self Λ', abs_nonneg Λ'])
        rw [Complex.ofReal_sub, add_comm, sub_add_sub_cancel] at h8
        linarith [dist_triangle (unitCovector (u n z)) ((F c).curve (z - x n).arg)
          ((F c).curve (z - q n i).arg)]
  | @disc κ' T u x ρ c q r e hcl y' σ s t T' mem Z e' w hlim' f hf pos hb ih =>
    have hσ n := (hlim'.scale_pos n).1
    have hs n := (hlim'.scale_pos n).2
    have hTs n := hscale n _ (hT n) _ (inv_pos.2 (hs n))
    -- the limit
    set a := Z.orderEmbOfFin rfl
    have haZ (j) : a j ∈ Z := Z.orderEmbOfFin_mem rfl j
    have hZ : range a = Z := Z.range_orderEmbOfFin rfl
    have hD : IsEndDisc T' L R V a c (fun j => e' (a j)) w :=
      ⟨a.injective, Z, e', hZ, fun _ => rfl, hlim'.hasCylinderEnds⟩
    have hD' := h.isFramedDisc hD
    obtain ⟨A, hA⟩ := hD'.exists_hasClasses a.strictMono
    obtain ⟨η, hη, s₀, hs₀, R₀, H⟩ := hA.exists_carries a.strictMono hD'
    -- the small half discs
    have ht0 (j) (n : ℕ) : 0 < t n := (hb (a j) (haZ j)).isCluster.radius_pos n
    have hin : ∀ᶠ n in atTop, ∀ i, 2 * (|(q n i - y' n) / σ n - f i| + r n i / σ n) ≤ t n :=
      eventually_all.2 fun i => (hb (f i) (hf i)).isCluster.inside ⟨i, rfl⟩ 2
    have hy' : ∀ᶠ n in atTop, ∀ j, |y n j - x n| ≤ ρ n →
        ∃ i, |(y n j - y' n) / σ n - (q n i - y' n) / σ n| < r n i / σ n ∧
          |(y n j - y' n) / σ n - f i| < t n := by
      filter_upwards [hy, hin] with n hy hn j hj
      obtain ⟨i, hi⟩ := hy j hj
      have h1 : |(y n j - y' n) / σ n - (q n i - y' n) / σ n| < r n i / σ n := by
        rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (hσ n)]
        exact div_lt_div_of_pos_right hi (hσ n)
      refine ⟨i, h1, ?_⟩
      have h2 := abs_sub_le ((y n j - y' n) / σ n) ((q n i - y' n) / σ n) (f i)
      linarith [hn i, abs_nonneg ((q n i - y' n) / σ n - f i), div_pos (hcl.size_pos n i) (hσ n)]
    have hu' (n : ℕ) (τ : ℝ) (hτ : ∀ j, τ ≠ (y n j - y' n) / σ n) :
        scaleFibre (s n) (u n (y' n + σ n * τ)) ∈ L := by
      have h1 := hu n (y' n + σ n * τ) fun j hj => hτ j (by
        rw [← hj, add_sub_cancel_left, mul_div_cancel_left₀ _ (hσ n).ne'])
      exact h.isLagrangianCone.scale_mem _ (by simpa using h1) _ (hs n)
    have hsub (j) : ∀ᶠ n in atTop, ∃ v,
        IsBuildingWord κ letter (S.IsEndClass 𝒯' L R V F) (e' (a j)) v ∧
          S.Carries κ (fun z => scaleFibre (s n) (u n (y' n + σ n * z)))
            (fun j => (y n j - y' n) / σ n) E letter' (a j) (t n) (F (e' (a j))) v := by
      refine ih (a j) (haZ j) inferInstance hTs hu' ?_ fun i => (hw i).mono fun n ⟨v, hv, hv'⟩ =>
          ⟨v, hv, (carries_affine (hσ n) (hs n)).2 hv'⟩
      have hsep : ∀ᶠ n in atTop, ∀ b ∈ Z, b ≠ a j → t n < |b - a j| / 2 :=
        (eventually_all_finset Z).2 fun b _ => eventually_all.2 fun hbj =>
          hlim'.tendsto_radius.eventually_lt_const (half_pos (abs_pos.2 (sub_ne_zero.2 hbj)))
      filter_upwards [hy', hlim'.inside (|a j| + 1),
        hlim'.tendsto_radius.eventually_le_const one_pos, hsep] with n hy h1 h2 h3 l hl
      have h4 : |y n l - y' n| = σ n * |(y n l - y' n) / σ n| := by
        rw [abs_div, abs_of_pos (hσ n), mul_div_cancel₀ _ (hσ n).ne']
      have h5 : |(y n l - y' n) / σ n| ≤ |a j| + 1 := by
        linarith [abs_sub_abs_le_abs_sub ((y n l - y' n) / σ n) (a j)]
      obtain ⟨i, hi, hi'⟩ := hy l (by
        nlinarith [abs_sub_le (y n l) (y' n) (x n), mul_le_mul_of_nonneg_left h5 (hσ n).le,
          abs_nonneg (a j), abs_nonneg (y' n - x n)])
      refine ⟨⟨i, by_contra fun hij => ?_⟩, hi⟩
      have h6 := abs_sub_le (f i) ((y n l - y' n) / σ n) (a j)
      rw [abs_sub_comm (f i) ((y n l - y' n) / σ n)] at h6
      linarith [h3 _ (hf i) hij]
    filter_upwards [eventually_all.2 hsub, hy', hlim'.near (η / 2) (half_pos hη),
      hlim'.inside (max 1 R₀), hlim'.tendsto_radius.eventually_le_const hs₀]
      with n hn hy hnear hin ht
    choose v hv hv' using hn
    refine ⟨arcWord κ A v, .disc ⟨T', hlim _ _ hTs hlim'.tendsto_target, a, w, a.strictMono, hD, hA⟩
      hv, (carries_affine (s := y' n) (hσ n) (hs n)).1 (H κ _ _ _ _ (fun _ => t n) v _ _
        (fun j => ⟨ht0 j n, ht⟩) ?_ (fun τ hτ => h.subset (hu' n τ hτ)) (fun j hj => ?_)
          (fun z hz hz1 hz2 => ?_) hv')⟩
    · rw [le_div_iff₀ (hσ n), add_mul, abs_div, abs_of_pos (hσ n), div_mul_cancel₀ _ (hσ n).ne',
        abs_sub_comm]
      nlinarith [mul_le_mul_of_nonneg_right (le_max_right 1 R₀) (hσ n).le,
        le_mul_of_one_le_left (abs_nonneg (y' n - x n)) (le_max_left 1 R₀)]
    · rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (hσ n),
        div_le_div_iff_of_pos_right (hσ n)] at hj
      obtain ⟨i, -, hi⟩ := hy j hj
      obtain ⟨k, hk⟩ : f i ∈ range a := hZ ▸ hf i
      exact ⟨k, hk ▸ hi⟩
    · have h1 (i) : t n ≤ ‖z - a i‖ := hz2 i
      refine (dist_unitCovector_le_relDist (hD'.fibre_ne_zero z hz fun i hi => ?_)).trans ?_
      · have h2 := (ht0 i n).trans_le (h1 i)
        rw [hi, sub_self, norm_zero] at h2
        exact h2.false
      · rw [norm_sub_affine (hσ n), div_le_div_iff_of_pos_right (hσ n)] at hz1
        have h2 := hnear z hz hz1 fun b hb' => by
          obtain ⟨k, rfl⟩ : b ∈ range a := hZ ▸ hb'
          exact h1 k
        linarith

end IsFramedSetting

end Compactness

end KnotContact
