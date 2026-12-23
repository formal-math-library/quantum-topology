/-
Words of discs for structures near a given one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Building
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylindricalFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscOfEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.EndDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Convergence
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.BuildingWord
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.CylinderWords
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Letter
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Unique

/-!
# Words of discs for near structures

Discs for structures that converge tend to buildings of discs for the limit.  Read from the small
half discs to the large ones their words are words of buildings; and they are the words of the discs
themselves, as a half disc carries one word.

## Main results

* `KnotContact.Compactness.IsBuilding.eventually_carries`: the words of clusters that converge to
  buildings.
* `KnotContact.StructureTendsto.eventually_isBuildingWord`: the words of discs for near structures.
-/

open Set Filter Topology Metric Quaternion
open scoped Quaternion

noncomputable section

namespace KnotContact

open Compactness LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {L : Set Phase} {R : ℝ}
  {𝒯 : Set Target}

/-- A cluster that converges to a building is one. -/
private theorem Compactness.IsBuilding.isCluster {ι : Type*} {V : Cylinders ι} {κ : Type}
    {T : ℕ → Target} {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : ι} {p r : ℕ → κ → ℝ} {e : κ → ι}
    (h : IsBuilding 𝒯 L R V T u x ρ c p r e) : IsCluster 𝒯 L R V T u x ρ c p r e := by
  cases h <;> assumption

/-- A disc with boundary on a part of the link is a framed disc. -/
private theorem IsDisc.isFramedDisc_of_subset {J : Phase → Phase →L[ℝ] Phase}
    (hL : L ⊆ conormalCone K ∪ fibreCone p) {F : Chord L → S.FramedChord}
    (hF : ∀ c, (F c).IsOver (stripCylinder (c, false))) {k : ℕ} {x : Fin k → ℝ} {c : Chord L}
    {e : Fin k → Chord L} {u : ℂ → Phase}
    (hu : IsDisc L J x u (stripCylinder (c, false)) fun i => stripCylinder (e i, false)) :
    S.IsFramedDisc u x (fun i => F (e i)) (F c) :=
  ({ hu with boundary := fun t ht => hL (hu.boundary t ht) } : IsDisc _ _ _ _ _ _).isFramedDisc
    (hF c) fun i => hF (e i)

/-- The words of buildings on large half discs, from those on small ones. -/
theorem Compactness.IsBuilding.eventually_carries {J : ℕ → Phase → Phase →L[ℝ] Phase}
    {J₀ : Phase → Phase →L[ℝ] Phase} (hL : L ⊆ conormalCone K ∪ fibreCone p)
    (hJ : ∀ n, IsCylindrical (J n)) (hJ₀ : IsCylindrical J₀)
    (hlim : ∀ (T : ℕ → Target) (T' : Target), (∀ n, T n ∈ cylindricalTargets (J n)) →
      TendstoTarget T T' → T' ∈ cylindricalTargets J₀)
    (h : IsSetting 𝒯 L R (chordCylinders L)) (hnd : ∀ c : Chord L, c.IsNondegenerate)
    {F : Chord L → S.FramedChord} (hF : ∀ c, (F c).IsOver (stripCylinder (c, false)))
    {W : Type} [Monoid W] {κ : Multiplicative (Fin 3 → ℤ) →* W} {letter : Chord L → W}
    {ι : Type} {E : ι → S.FramedChord} {letter' : ι → W} {κ' : Type} {T : ℕ → Target}
    {u : ℕ → ℂ → Phase} {x ρ : ℕ → ℝ} {c : Chord L × Bool} {q r : ℕ → κ' → ℝ}
    {e : κ' → Chord L × Bool} (hb : IsBuilding 𝒯 L R (chordCylinders L) T u x ρ c q r e)
    (hfin : Finite κ') {y : ℕ → ι → ℝ} (hT : ∀ n, T n ∈ cylindricalTargets (J n))
    (hu : ∀ n, ∀ t : ℝ, (∀ j, t ≠ y n j) → u n t ∈ L)
    (hc : c.2 = false) (he : ∀ i, (e i).2 = false)
    (hy : ∀ᶠ n in atTop, ∀ j, |y n j - x n| ≤ ρ n → ∃ i, |y n j - q n i| < r n i)
    (hw : ∀ i, ∀ᶠ n in atTop, ∃ w, IsBuildingWord κ letter (S.IsDiscClass J₀ F) (e i).1 w ∧
      S.Carries κ (u n) (y n) E letter' (q n i) (r n i) (F (e i).1) w) :
    ∀ᶠ n in atTop, ∃ w, IsBuildingWord κ letter (S.IsDiscClass J₀ F) c.1 w ∧
      S.Carries κ (u n) (y n) E letter' (x n) (ρ n) (F c.1) w := by
  induction hb generalizing y with
  | @cylinder κ' T u x ρ c q r e hcl i eq end_eq near =>
    obtain ⟨c, b⟩ := c
    obtain rfl : b = false := hc
    obtain ⟨η, hη, Λ, H⟩ := (hF c).exists_carries hL h
    obtain ⟨Λ', hΛ'⟩ := exists_dist_curve_le (F c) (half_pos hη)
    filter_upwards [hw i, hy, near (η / 4) (by positivity), hcl.inside i Λ, hcl.inside i 2,
      hcl.inside i |Λ'|, hcl.top 2 one_le_two (η / 4) (by positivity)]
      with n ⟨w, hw, hw'⟩ hy hn h1 h2 h3 h4
    rw [end_eq] at hw hw'
    have hr := hcl.size_pos n i
    refine ⟨w, hw, H κ _ _ _ _ _ _ _ _ _ hr h1 (hu n) (fun j hj => ?_)
      (fun z hz hz1 hz2 => ?_) hw'⟩
    · obtain ⟨i', hi'⟩ := hy j hj
      rwa [eq i'] at hi'
    · obtain h5 | h5 := le_or_gt ‖z - q n i‖ (ρ n)
      · exact ((hF c).dist_le hn hr hz hz2 h5).trans (by linarith)
      · have h6 : ‖z - q n i‖ ≤ ‖z - x n‖ + |q n i - x n| := by
          simpa [← Complex.ofReal_sub, abs_sub_comm] using
            norm_sub_le_norm_sub_add_norm_sub z (x n : ℂ) (q n i)
        have h7 := (hF c).dist_le h4 (half_pos (hcl.radius_pos n)) hz (by linarith)
          (hz1.trans (by linarith [hcl.radius_pos n]))
        have h8 := hΛ' (q n i - x n) (z - q n i) (by simpa [upperHalf] using hz) (by
          nlinarith [abs_nonneg (q n i - x n), le_abs_self Λ', abs_nonneg Λ'])
        rw [Complex.ofReal_sub, add_comm, sub_add_sub_cancel] at h8
        linarith [dist_triangle (unitCovector (u n z)) ((F c).curve (z - x n).arg)
          ((F c).curve (z - q n i).arg)]
  | @disc κ' T u x ρ c q r e hcl y' σ s t T' mem Z e' w hlim' f hf pos hb ih =>
    obtain ⟨c, b⟩ := c
    obtain rfl : b = false := hc
    have hσ n := (hlim'.scale_pos n).1
    have hs n := (hlim'.scale_pos n).2
    have hpos : ∀ a ∈ Z, e' a = ((e' a).1, false) := fun a ha => by
      have h1 := (pos a ha).resolve_right fun ⟨i, _, hi⟩ => by
        simp only [chordCylinders, he i, cond_false] at hi
        exact hi.not_gt (e i).1.length_pos
      revert h1
      obtain ⟨d, _ | _⟩ := e' a
      · exact fun _ => rfl
      · exact fun h1 => absurd h1 (neg_neg_of_pos d.length_pos).not_gt
    have hTs n := (isFamily_cylindricalTargets (hJ n)).scale_mem _ (hT n) _ (inv_pos.2 (hs n))
    -- the limit
    set a := Z.orderEmbOfFin rfl
    have haZ (j) : a j ∈ Z := Z.orderEmbOfFin_mem rfl j
    have hZ : Finset.univ.image a = Z := Finset.coe_injective (by simp [a])
    have hD : IsDisc L J₀ a w (stripCylinder (c, false)) fun j =>
        stripCylinder ((e' (a j)).1, false) := by
      have h1 := HasCylinderEnds.isDisc hJ₀ h.isLagrangianCone hnd (hlim _ T' hTs
        hlim'.tendsto_target) a.strictMono (hZ ▸ hlim'.hasCylinderEnds)
      simpa only [← hpos _ (haZ _)] using h1
    have hD' := hD.isFramedDisc_of_subset hL hF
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
        IsBuildingWord κ letter (S.IsDiscClass J₀ F) (e' (a j)).1 v ∧
          S.Carries κ (fun z => scaleFibre (s n) (u n (y' n + σ n * z)))
            (fun j => (y n j - y' n) / σ n) E letter' (a j) (t n) (F (e' (a j)).1) v := by
      refine ih (a j) (haZ j) inferInstance hTs hu' (congrArg Prod.snd (hpos _ (haZ j)))
        (fun i => he i) ?_ fun i => (hw i).mono fun n ⟨v, hv, hv'⟩ =>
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
    refine ⟨arcWord κ A v, .disc ⟨a, w, hD, hA⟩ hv, (carries_affine (s := y' n) (hσ n) (hs n)).1
      (H κ _ _ _ _ (fun _ => t n) v _ _ (fun j => ⟨ht0 j n, ht⟩) ?_ (fun τ hτ => hL (hu' n τ hτ))
        (fun j hj => ?_) (fun z hz hz1 hz2 => ?_) hv')⟩
    · rw [le_div_iff₀ (hσ n), add_mul, abs_div, abs_of_pos (hσ n), div_mul_cancel₀ _ (hσ n).ne',
        abs_sub_comm]
      nlinarith [mul_le_mul_of_nonneg_right (le_max_right 1 R₀) (hσ n).le,
        le_mul_of_one_le_left (abs_nonneg (y' n - x n)) (le_max_left 1 R₀)]
    · rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (hσ n),
        div_le_div_iff_of_pos_right (hσ n)] at hj
      obtain ⟨i, -, hi⟩ := hy j hj
      obtain ⟨k, hk⟩ : f i ∈ range a := by simp [a, hf i]
      exact ⟨k, hk ▸ hi⟩
    · have h1 (i) : t n ≤ ‖z - a i‖ := hz2 i
      refine (dist_unitCovector_le_relDist (hD.fibre_ne_zero z ⟨hz, fun i hi => ?_⟩)).trans ?_
      · have h2 := (ht0 i n).trans_le (h1 i)
        rw [hi, sub_self, norm_zero] at h2
        exact h2.false
      · rw [norm_sub_affine (hσ n), div_le_div_iff_of_pos_right (hσ n)] at hz1
        have h2 := hnear z hz hz1 fun b hb' => by
          obtain ⟨k, rfl⟩ : b ∈ range a := by simp [a, hb']
          exact h1 k
        linarith

/-- Small half discs about the punctures of a disc carry their letters. -/
private theorem LinkCoordinates.IsFramedDisc.eventually_carries {u : ℂ → Phase} {k : ℕ}
    {x : Fin k → ℝ} {e : Fin k → S.FramedChord} {c : S.FramedChord} (hx : StrictMono x)
    (hu : S.IsFramedDisc u x e c) {W : Type} [Monoid W] (κ : Multiplicative (Fin 3 → ℤ) →* W)
    (letter : Fin k → W) (i : Fin k) :
    ∀ᶠ s in 𝓝[>] 0, S.Carries κ u x e letter (x i) s (e i) (letter i) := by
  obtain ⟨η, hη, H⟩ := (e i).exists_carries
  obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhdsWithin_iff.1 ((hu.tendsto i).eventually_le_const hη)
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j, j ≠ i → s < |x j - x i| := eventually_all.2 fun j =>
    eventually_all.2 fun hj => nhdsWithin_le_nhds (gt_mem_nhds
      (abs_pos.2 (sub_ne_zero.2 (hx.injective.ne hj))))
  filter_upwards [h1, self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hε)] with s hs hs0 hsε
  exact H κ u x e letter i (x i) s rfl (by simpa using hs0) hs hu.boundary fun z hz hzs hne =>
    hε' ⟨mem_ball_iff_norm.2 (hzs.trans_lt hsε), hz, hne⟩

/-- A disc for a structure that is standard far away has cylinders at its ends. -/
private theorem IsDisc.exists_hasCylinderEnds {J : Phase → Phase →L[ℝ] Phase}
    (hR : ∀ x ∈ L, ‖x.1‖ ≤ R) (h₀ : 0 ≤ R)
    (hstd : ∀ x : Phase, x.2 ≠ 0 → R < ‖x.1‖ → ∀ v : Phase,
      J x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)))
    {k : ℕ} {x : Fin k → ℝ} {c : Chord L} {e : Fin k → Chord L} {u : ℂ → Phase}
    (hu : IsDisc L J x u (stripCylinder (c, false)) fun i => stripCylinder (e i, false)) :
    ∃ e' : ℝ → Chord L × Bool, (∀ i, e' (x i) = (e i, false)) ∧ HasCylinderEnds
      ⟨J, fun x => ‖x.2‖⁻¹⟩ L R (chordCylinders L) (Finset.univ.image x) (c, false) e' u := by
  have he i : Function.extend x (fun i => (e i, false)) (fun _ => (c, false)) (x i) =
    (e i, false) := hu.strictMono.injective.extend_apply _ _ i
  exact ⟨_, he, hasCylinderEnds_of_isDisc ⟨eqOn_refl _ _, eqOn_refl _ _⟩ hR h₀ hstd hu he⟩

/-- Large half discs carry the word of a disc, and small ones about its punctures their letters. -/
private theorem LinkCoordinates.HasClasses.eventually_forall_carries {u : ℂ → Phase} {k : ℕ}
    {x : Fin k → ℝ} {e : Fin k → S.FramedChord} {c : S.FramedChord} {A : Fin (k + 1) → Fin 3 → ℤ}
    (hA : S.HasClasses u x e c A) (hx : StrictMono x) (hu : S.IsFramedDisc u x e c) {W : Type}
    [Monoid W] (κ : Multiplicative (Fin 3 → ℤ) →* W) (letter : Fin k → W) :
    ∀ᶠ N : ℝ in atTop, (∀ r ≥ N, S.Carries κ u x e letter 0 r c (arcWord κ A letter)) ∧
      ∀ i s, 0 < s → s ≤ N⁻¹ → S.Carries κ u x e letter (x i) s (e i) (letter i) := by
  have hs i := mem_nhdsGT_iff_exists_Ioo_subset.1 (hu.eventually_carries hx κ letter i)
  choose ε hε hε' using hs
  obtain ⟨η, hη, s₀, hs₀, R₀, H⟩ := hA.exists_carries hx hu
  have h1 : ∀ᶠ N : ℝ in atTop, N⁻¹ ≤ s₀ ∧ ∀ i, N⁻¹ < ε i :=
    (tendsto_inv_atTop_zero.eventually_le_const hs₀).and
      (eventually_all.2 fun i => tendsto_inv_atTop_zero.eventually_lt_const (hε i))
  filter_upwards [h1, eventually_ge_atTop R₀, eventually_gt_atTop 0] with N ⟨hN, hN'⟩ hR hN0
  have h2 i s (h0 : 0 < s) (hs : s ≤ N⁻¹) := hε' i ⟨h0, hs.trans_lt (hN' i)⟩
  refine ⟨fun r hr => ?_, h2⟩
  have hN0' := inv_pos.2 hN0
  exact H κ u x e letter (fun _ => N⁻¹) letter 0 r (fun _ => ⟨hN0', hN⟩)
    (by simpa using hR.trans hr) hu.boundary (fun j _ => ⟨j, by simpa using hN0'⟩)
    (fun z _ _ _ => by simpa using hη.le) fun i => h2 i _ hN0' le_rfl

/-- Discs have few punctures. -/
private theorem Compactness.IsSetting.exists_arity_le (h : IsSetting 𝒯 L R (chordCylinders L)) :
    ∃ B : ℝ, ∀ T ∈ 𝒯, ∀ (k : ℕ) (x : Fin k → ℝ) (c : Chord L) (e : Fin k → Chord L)
      (e' : ℝ → Chord L × Bool) (u : ℂ → Phase), StrictMono x → (∀ i, e' (x i) = (e i, false)) →
      HasCylinderEnds T L R (chordCylinders L) (Finset.univ.image x) (c, false) e' u →
        k ≤ ⌊B * c.length⌋₊ := by
  have hfin := h.finite
  obtain ⟨B, hB⟩ := (finite_range fun c : Chord L × Bool => c.1.length⁻¹).bddAbove
  have hB' (c : Chord L) : c.length⁻¹ ≤ B := hB (mem_range_self (c, false))
  refine ⟨B, fun T hT k x c e e' u hx he hu => ?_⟩
  have h1 := hu.sum_action_le h hT
  rw [Finset.sum_image hx.injective.injOn] at h1
  simp only [he] at h1
  refine Nat.le_floor ?_
  calc (k : ℝ) = ∑ i : Fin k, 1 := by simp
    _ ≤ ∑ i, B * (e i).length := Finset.sum_le_sum fun i _ =>
      (inv_le_iff_one_le_mul₀ (e i).length_pos).1 (hB' _)
    _ = B * ∑ i, (e i).length := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 ((inv_pos.2 c.length_pos).le.trans (hB' c))

/-- Limits of targets of converging structures belong to the limit. -/
private theorem StructureTendsto.mem_cylindricalTargets {J : ℕ → Phase → Phase →L[ℝ] Phase}
    {J₀ : Phase → Phase →L[ℝ] Phase} (hJ : StructureTendsto R J J₀) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {T : ℕ → Target} {T' : Target}
    (hT : ∀ n, T n ∈ cylindricalTargets (J (φ n))) (h : TendstoTarget T T') :
    T' ∈ cylindricalTargets J₀ := by
  have h1 {x : Phase} (hx : x ∈ punctured) : Tendsto (fun n => J n x) atTop (𝓝 (J₀ x)) :=
    ((continuousMultilinearCurryFin0 ℝ Phase _).continuous.tendsto _).comp
      ((hJ.tendsto 0 {x} isCompact_singleton (singleton_subset_iff.2 hx)).tendsto_at rfl)
  exact ⟨fun x hx => tendsto_nhds_unique
      (h.1.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩)
      (((h1 hx).comp hφ).congr fun n => ((hT n).1 hx).symm),
    fun x hx => tendsto_nhds_unique (h.2.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩)
      (tendsto_const_nhds.congr fun n => ((hT n).2 hx).symm)⟩

/-- **The words of discs for near structures are words of buildings.** -/
theorem StructureTendsto.eventually_isBuildingWord {K : SpaceKnot} {p : Space}
    {S : LinkCoordinates K p} {L : Set Phase} {R : ℝ} {J : ℕ → Phase → Phase →L[ℝ] Phase}
    {J₀ : Phase → Phase →L[ℝ] Phase} (hL : L ⊆ conormalCone K ∪ fibreCone p)
    (hR : ∀ x ∈ L, ‖x.1‖ ≤ R) (h₀ : 0 ≤ R) (hJ : StructureTendsto R J J₀)
    (hJn : ∀ n, IsCylindrical (J n)) (hJ₀ : IsCylindrical J₀)
    (hstd : ∀ x : Phase, x.2 ≠ 0 → R < ‖x.1‖ → ∀ v : Phase,
      J₀ x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)))
    (h : IsSetting {T | T ∈ cylindricalTargets J₀ ∨ ∃ n, T ∈ cylindricalTargets (J n)} L R
      (chordCylinders L)) (hnd : ∀ c : Chord L, c.IsNondegenerate) {F : Chord L → S.FramedChord}
    (hF : ∀ c, (F c).IsOver (stripCylinder (c, false))) {W : Type} [Monoid W]
    {κ : Multiplicative (Fin 3 → ℤ) →* W}
    (hκ : ∀ (n : ℤ) (w : W), Commute (κ (Multiplicative.ofAdd ![0, 0, n])) w)
    (hp : (∀ n : ℤ, κ (Multiplicative.ofAdd ![0, 0, n]) = 1) ∨ ∀ x ∈ L, x.1 ≠ p)
    (letter : Chord L → W) :
    ∀ᶠ n in atTop, ∀ (c : Chord L) (k : ℕ) (e : Fin k → Chord L) (A : Fin (k + 1) → Fin 3 → ℤ),
      S.IsDiscClass (J n) F c k e A →
        IsBuildingWord κ letter (S.IsDiscClass J₀ F) c (arcWord κ A fun i => letter (e i)) := by
  have hfin : Finite (Chord L) := by
    have := h.finite
    exact Finite.of_injective (fun c : Chord L => (c, false)) fun c c' h => congrArg Prod.fst h
  have hT n : (⟨J n, fun x => ‖x.2‖⁻¹⟩ : Target) ∈
      {T | T ∈ cylindricalTargets J₀ ∨ ∃ n, T ∈ cylindricalTargets (J n)} :=
    Or.inr ⟨n, eqOn_refl _ _, eqOn_refl _ _⟩
  have hstd' n (x : Phase) (hx : x.2 ≠ 0) (hxR : R < ‖x.1‖) (v : Phase) :
      J n x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)) := by
    rw [hJ.far n x hx hxR.le, hstd x hx hxR]
  have key (c : Chord L) (k : ℕ) (e : Fin k → Chord L) : ∀ᶠ n in atTop, ∀ A,
      S.IsDiscClass (J n) F c k e A →
        IsBuildingWord κ letter (S.IsDiscClass J₀ F) c (arcWord κ A fun i => letter (e i)) := by
    by_contra hcon
    obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    simp only [not_forall] at hbad
    choose A hA hbad using hbad
    choose x u hu hA using hA
    choose e' he' hu' using fun n => (hu n).exists_hasCylinderEnds hR h₀ (hstd' (φ n))
    have hfr n := (hu n).isFramedDisc_of_subset hL hF
    choose N hN hN' using fun n : ℕ => ((eventually_ge_atTop (n + 1 : ℝ)).and
      ((hA n).eventually_forall_carries (hu n).strictMono (hfr n) κ fun i => letter (e i))).exists
    obtain ⟨ρ, r, hcl, hρ⟩ := IsCluster.of_isDisc_of_le (fun n => hT (φ n))
      (fun n => (hu n).strictMono) he' hu' hN
    obtain ⟨ψ, hψ, hb⟩ := hcl.exists_isBuilding h c.length_pos fun i => (e i).length_pos
    obtain ⟨n, w, hw, hw'⟩ := (hb.eventually_carries (J := fun n => J (φ (ψ n))) hL (fun n => hJn _)
      hJ₀ (fun T T' hT hT' => hJ.mem_cylindricalTargets (hφ.comp hψ).tendsto_atTop hT hT') h hnd hF
      (κ := κ) (letter := letter) (E := fun i => F (e i)) (letter' := fun i => letter (e i))
      (y := fun n => x (ψ n)) inferInstance (fun n => ⟨eqOn_refl _ _, eqOn_refl _ _⟩)
      (fun n => (hu (ψ n)).boundary) rfl (fun _ => rfl)
      (.of_forall fun n j _ => ⟨j, by simpa using hcl.size_pos (ψ n) j⟩)
      fun i => .of_forall fun n => ⟨letter (e i), .letter _,
        (hN' (ψ n)).2 i _ (hcl.size_pos _ i) ((hρ _).2 i)⟩).exists
    refine hbad (ψ n) ?_
    rwa [((hN' (ψ n)).1 _ (hρ _).1).eq (hcl.radius_pos _).le (hfr _) hκ
      (hp.imp_right fun hp t ht => hp _ ((hu _).boundary t ht)) hw']
  obtain ⟨B, hB⟩ := h.exists_arity_le
  have hk {n c k e A} (hA : S.IsDiscClass (J n) F c k e A) : k ≤ ⌊B * c.length⌋₊ := by
    obtain ⟨x, u, hu, -⟩ := hA
    obtain ⟨e', he', hu'⟩ := hu.exists_hasCylinderEnds hR h₀ (hstd' n)
    exact hB _ (hT n) k x c e e' u hu.strictMono he' hu'
  have key' : ∀ᶠ n in atTop, ∀ (c : Chord L), ∀ k ∈ Finset.range (⌊B * c.length⌋₊ + 1),
      ∀ (e : Fin k → Chord L) A, S.IsDiscClass (J n) F c k e A →
        IsBuildingWord κ letter (S.IsDiscClass J₀ F) c (arcWord κ A fun i => letter (e i)) :=
    eventually_all.2 fun c => (eventually_all_finset _).2 fun k _ => eventually_all.2 (key c k)
  exact key'.mono fun n hn c k e A hA => hn c k (Finset.mem_range_succ_iff.2 (hk hA)) e A hA

end KnotContact
