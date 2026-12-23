/-
The birth of a component at a minimum of the height of a slab map.
-/
import Canon.Lemmas.Knot.Concordance.CriticalEllipse
import Canon.Lemmas.Knot.Concordance.CriticalShift
import Canon.Lemmas.Knot.Concordance.ClearDirections
import Canon.Lemmas.Knot.Concordance.FlatSlab
import Canon.Lemmas.Knot.Concordance.RegularSlab
import Canon.Lemmas.Diagram.BirthDiagram

/-!
# The birth of a component at a minimum

Let `F` be a slab map in `ℝ³` over a set of heights which contains the interval `[a, b]`, for
example a concordance, and let the height of `F` have, in the slab between the two regular
levels `a < b`, only one critical point `c` up to deck translations, a nondegenerate minimum.
Then the level `b` is the level `a` together with one more component, and the two levels have
plane diagrams which differ by the birth of this component in a round disc
(`Knot.IsSlabMap.exists_birth`).

The proof first treats a slab map which is in normal form near `c`, affine in space and
quadratic in the height (`Knot.IsSlabMap.exists_birth_of_flat`): pushing the critical value
above a level `h` slightly above the critical value makes the slab between `a` and `h` regular,
so that the level `h` of the pushed map is isotopic to the level `a`; the level `h` of the slab
map itself consists of this link and a small ellipse about `c` in the flat piece, and it is
isotopic to the level `b`.  The general case follows since every slab map can be brought into
normal form near `c` without changing the levels `a` and `b` (`Knot.IsSlabMap.exists_flat_slab`).
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace Knot

/-- The square of the norm of a point of the plane is at most the sum of the squares of its
coordinates. -/
theorem norm_sq_le_sq_add_sq (w : ℝ × ℝ) : ‖w‖ ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total |w.1| |w.2| with h | h
  · rw [max_eq_right h, sq_abs]
    nlinarith [sq_nonneg w.1]
  · rw [max_eq_left h, sq_abs]
    nlinarith [sq_nonneg w.2]

variable {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {S : Set ℝ}

/-- **Birth at a minimum in normal form.**  Let the slab map `F` over a set of heights containing
`[a, b]` be affine in space and quadratic in the height, with positive definite second order
part, on a square about the point `c`, and let `c` be, up to deck translations, the only
critical point of the height with value in `[a, b]`, with value strictly between `a` and `b`.
Then for every level link at the height `a` there are a level link at the height `b` with one
more component and plane diagrams of the two links which differ by the birth of the last
component in a round disc; the old components are joined inside the slab to the corresponding
new ones, and `c` to the new component. -/
theorem IsSlabMap.exists_birth_of_flat (hF : IsSlabMap F S) {a b : ℝ} (hS : Icc a b ⊆ S)
    {c : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ) {A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hA : Function.Injective A) {B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ} (hBs : ∀ v w, B v w = B w v)
    (hB : ∀ v, v ≠ 0 → 0 < B v v)
    (hflat : ∀ w : ℝ × ℝ, ‖w‖ ≤ ρ → F (c + w) = ((F c).1 + A w, (F c).2 + B w w / 2))
    (hac : a < (F c).2) (hcb : (F c).2 < b)
    (huniq : ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 → (F p).2 ∈ Icc a b → ∃ k : ℤ, p = c + deck k)
    {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {γ : Fin n → ℝ → ℝ × ℝ} (hL : IsLevelLink F a L γ) :
    ∃ (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1))
      (γ' : Fin (n + 1) → ℝ → ℝ × ℝ) (D : Diagram.PlaneDiagram n)
      (D' : Diagram.PlaneDiagram (n + 1)) (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      IsLevelLink F b L' γ' ∧ D.IsDiagramOf L ∧ D'.IsDiagramOf L' ∧
      D.IsBirthIn D' (Fin.last n) x r ∧
      (∀ j, SlabJoined (fun p => (F p).2) a b (γ j 0) (γ' j.castSucc 0)) ∧
      SlabJoined (fun p => (F p).2) a b c (γ' (Fin.last n) 0) := by
  wlog hρ1 : ρ ≤ 1 generalizing ρ
  · exact this one_pos (fun w hw => hflat w (hw.trans (not_le.1 hρ1).le)) le_rfl
  have hcS : (F c).2 ∈ S := hS ⟨hac.le, hcb.le⟩
  have hcS' : S ∈ 𝓝 (F c).2 := mem_of_superset (Icc_mem_nhds hac hcb) hS
  have hgdeck : ∀ x (k : ℤ), (F (x + deck k)).2 = (F x).2 := fun x k => by
    rw [hF.apply_add_deck]
  -- the quadratic form
  obtain ⟨hα, hD⟩ := discr_pos_of_pos hB
  have hγ : 0 < B (0, 1) (0, 1) := hB (0, 1) (by simp)
  have hBinj : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).2 fun v hv => ?_
    by_contra hne
    have h1 := hB v hne
    rw [hv] at h1
    simp at h1
  have hBnonneg : ∀ w, 0 ≤ B w w := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · exact (hB w hw).le
  set lam : ℝ := discr B / (B (1, 0) (1, 0) + B (0, 1) (0, 1)) with hlam
  have hlam0 : 0 < lam := div_pos hD (add_pos hα hγ)
  have hlow : ∀ w : ℝ × ℝ, lam * (w.1 ^ 2 + w.2 ^ 2) ≤ B w w := fun w => by
    rw [hlam, div_mul_eq_mul_div, div_le_iff₀ (add_pos hα hγ)]
    linarith [discr_mul_le B w]
  have hlow' : ∀ w : ℝ × ℝ, lam * ‖w‖ ^ 2 ≤ B w w := fun w =>
    (mul_le_mul_of_nonneg_left (norm_sq_le_sq_add_sq w) hlam0.le).trans (hlow w)
  -- a radius on which the flat piece stays below `b`
  obtain ⟨ρs, hρs, hρsρ, hbelow⟩ : ∃ ρs : ℝ, 0 < ρs ∧ ρs < ρ ∧
      ∀ w : ℝ × ℝ, ‖w‖ ≤ ρs → (F c).2 + B w w / 2 < b := by
    have hb0 : 0 < (b - (F c).2) / (‖B‖ + 1) := div_pos (sub_pos.2 hcb) (by positivity)
    refine ⟨min (ρ / 2) (min 1 ((b - (F c).2) / (‖B‖ + 1))), lt_min (by positivity)
      (lt_min one_pos hb0), lt_of_le_of_lt (min_le_left _ _) (by linarith), fun w hw => ?_⟩
    have hw1 : ‖w‖ ≤ 1 := hw.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hw2 : ‖w‖ ≤ (b - (F c).2) / (‖B‖ + 1) :=
      hw.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h1 : B w w ≤ ‖B‖ * ‖w‖ * ‖w‖ := (le_abs_self _).trans (B.le_opNorm₂ w w)
    have h2 : ‖B‖ * ‖w‖ * ‖w‖ ≤ ‖B‖ * ‖w‖ := by
      have := mul_le_mul_of_nonneg_left hw1 (mul_nonneg (norm_nonneg B) (norm_nonneg w))
      linarith
    have h3 : (‖B‖ + 1) * ‖w‖ ≤ b - (F c).2 := by
      rw [le_div_iff₀ (by positivity)] at hw2
      linarith
    nlinarith [norm_nonneg w, norm_nonneg B]
  -- the shift
  obtain ⟨ρ₁, hρ₁, hρ₁s, hρ₁1, hshift⟩ :=
    hF.exists_shift hcS' hρs hBs hBinj fun w hw => hflat w (hw.trans hρsρ.le)
  have hρ₁ρ : ρ₁ < ρ := lt_of_le_of_lt hρ₁s hρsρ
  obtain ⟨βc, -, hβc, hβc0, -, hβc1, hβcz, -, -⟩ := exists_plane_cutoff
  set β₀ : ℝ × ℝ → ℝ := fun w => βc (ρ₁⁻¹ • w) with hβ₀
  have hβ₀sm : ContDiff ℝ ∞ β₀ := hβc.comp (contDiff_id.const_smul ρ₁⁻¹)
  have hβ₀nn : ∀ w, 0 ≤ β₀ w := fun w => hβc0 _
  have hβ₀one : ∀ w : ℝ × ℝ, ‖w‖ ≤ ρ₁ / 2 → β₀ w = 1 := fun w hw => hβc1 _ (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ₁.le, inv_mul_le_iff₀ hρ₁]
    linarith)
  have hβ₀zero : ∀ w : ℝ × ℝ, ρ₁ ≤ ‖w‖ → β₀ w = 0 := fun w hw => hβcz _ (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ₁.le, le_inv_mul_iff₀ hρ₁]
    linarith)
  obtain ⟨β, η₀, hη₀, hβsm, hβdeck, hβloc, hβoff, hτ⟩ := hshift β₀ hβ₀sm hβ₀zero
    ⟨ρ₁ / 2, by positivity, fun w hw => hβ₀one w hw.le⟩
  -- clear directions
  obtain ⟨v₀, δ, hδ, hdir⟩ := hF.exists_clear_directions hcS hρ A fun p hp hpc =>
    huniq p hp (by rw [hpc]; exact ⟨hac.le, hcb.le⟩)
  -- the height of the new level above the critical value
  obtain ⟨η, hη, hη₀', hηδ, hηb, hηρ, hηδ2⟩ : ∃ η : ℝ, 0 < η ∧ 2 * η ≤ η₀ ∧ η ≤ δ ∧
      (F c).2 + η < b ∧ 2 * η < lam * (ρ₁ / 2) ^ 2 ∧ 2 * η < lam * δ ^ 2 := by
    have h1 : 0 < lam * (ρ₁ / 2) ^ 2 / 4 := by positivity
    have h2 : 0 < lam * δ ^ 2 / 4 := by positivity
    have h3 : 0 < (b - (F c).2) / 2 := by linarith
    refine ⟨min (η₀ / 2) (min δ (min ((b - (F c).2) / 2)
      (min (lam * (ρ₁ / 2) ^ 2 / 4) (lam * δ ^ 2 / 4)))),
      lt_min (by positivity) (lt_min hδ (lt_min h3 (lt_min h1 h2))), ?_, ?_, ?_, ?_, ?_⟩
    · linarith [min_le_left (η₀ / 2) (min δ (min ((b - (F c).2) / 2)
        (min (lam * (ρ₁ / 2) ^ 2 / 4) (lam * δ ^ 2 / 4))))]
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · have := (min_le_right (η₀ / 2) _).trans ((min_le_right δ _).trans
        (min_le_left ((b - (F c).2) / 2) (min (lam * (ρ₁ / 2) ^ 2 / 4) (lam * δ ^ 2 / 4))))
      linarith
    · have := (min_le_right (η₀ / 2) _).trans ((min_le_right δ _).trans
        ((min_le_right ((b - (F c).2) / 2) _).trans
          (min_le_left (lam * (ρ₁ / 2) ^ 2 / 4) (lam * δ ^ 2 / 4))))
      linarith
    · have := (min_le_right (η₀ / 2) _).trans ((min_le_right δ _).trans
        ((min_le_right ((b - (F c).2) / 2) _).trans
          (min_le_right (lam * (ρ₁ / 2) ^ 2 / 4) (lam * δ ^ 2 / 4))))
      linarith
  -- the pushed slab map
  obtain ⟨hFτ, hcritτ⟩ := hτ (2 * η) (by rw [abs_of_pos (by positivity)]; exact hη₀')
  set Fτ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun p => ((F p).1, (F p).2 + 2 * η * β p)
    with hFτdef
  have hβk : ∀ p (k : ℤ), β (p + deck k) = β p := apply_add_deck_of_forall hβdeck
  have hβc' : ∀ w : ℝ × ℝ, ‖w‖ ≤ 1 → β (c + w) = β₀ w := fun w hw =>
    hβloc w (lt_of_le_of_lt ((norm_fst_le w).trans hw) (by linarith [Real.two_le_pi]))
  have hβsq : ∀ p (k : ℤ), ‖p - (c + deck k)‖ ≤ 1 → β p = β₀ (p - (c + deck k)) := by
    intro p k hk
    have e : p = c + (p - (c + deck k)) + deck k := by abel
    conv_lhs => rw [e]
    rw [hβk, hβc' _ hk]
  have hFsq : ∀ p (k : ℤ), ‖p - (c + deck k)‖ ≤ ρ → F p = ((F c).1 + A (p - (c + deck k)),
      (F c).2 + B (p - (c + deck k)) (p - (c + deck k)) / 2) := by
    intro p k hk
    have e : p = c + (p - (c + deck k)) + deck k := by abel
    conv_lhs => rw [e]
    rw [hF.apply_add_deck, hflat _ hk]
  -- on the small squares the height lies in `[F c, b)` and is not lowered by the push
  have hQ1 : ∀ p (k : ℤ), ‖p - (c + deck k)‖ ≤ ρ₁ → (F c).2 ≤ (F p).2 ∧ (F p).2 < b := by
    intro p k hk
    rw [hFsq p k (hk.trans hρ₁ρ.le)]
    exact ⟨by linarith [hBnonneg (p - (c + deck k))], hbelow _ (hk.trans hρ₁s)⟩
  have hQ2 : ∀ p (k : ℤ), ‖p - (c + deck k)‖ ≤ ρ₁ → (F p).2 ≤ (Fτ p).2 := by
    intro p k hk
    have h1 := hβ₀nn (p - (c + deck k))
    rw [← hβsq p k (hk.trans hρ₁1)] at h1
    have h2 : 0 ≤ 2 * η * β p := by positivity
    show (F p).2 ≤ (F p).2 + 2 * η * β p
    linarith
  have hQ3 : ∀ p, (∀ k : ℤ, ρ₁ < ‖p - (c + deck k)‖) → Fτ p = F p := by
    intro p hp
    have h1 : β p = 0 := hβoff p fun k => (hp k).le
    show ((F p).1, (F p).2 + 2 * η * β p) = F p
    rw [h1, mul_zero, add_zero]
  have hgab : ∀ x, (Fτ x).2 ∈ Icc a ((F c).2 + η) → (F x).2 ∈ Icc a b := by
    intro x hx
    by_cases hsq : ∃ k : ℤ, ‖x - (c + deck k)‖ ≤ ρ₁
    · obtain ⟨k, hk⟩ := hsq
      exact ⟨hac.le.trans (hQ1 x k hk).1, (hQ1 x k hk).2.le⟩
    · rw [hQ3 x fun k => not_le.1 fun h => hsq ⟨k, h⟩] at hx
      exact ⟨hx.1, hx.2.trans hηb.le⟩
  have hcτ : (Fτ c).2 = (F c).2 + 2 * η := by
    have h1 : β c = 1 := by
      have h2 := hβc' 0 (by simp)
      rw [add_zero] at h2
      rw [h2]
      exact hβ₀one 0 (by simp; positivity)
    show (F c).2 + 2 * η * β c = (F c).2 + 2 * η
    rw [h1, mul_one]
  -- the slab below the new level is regular for the pushed slab map
  have hregτ : ∀ p, (Fτ p).2 ∈ Icc a ((F c).2 + η) → fderiv ℝ (fun p => (Fτ p).2) p ≠ 0 := by
    intro p hp hcr
    obtain ⟨k, rfl⟩ := huniq p ((hcritτ p).1 hcr) (hgab p hp)
    have h1 : (Fτ (c + deck k)).2 = (F c).2 + 2 * η := by rw [hFτ.apply_add_deck, hcτ]
    linarith [hp.2]
  have hLτ : IsLevelLink Fτ a L γ := hL.of_eq_off_squares (c := c) (ρ := ρ₁) hQ3
    (fun p k hk h => by linarith [(hQ1 p k hk).1])
    (fun p k hk h => by linarith [(hQ1 p k hk).1, hQ2 p k hk])
  obtain ⟨L₁, γ₁, hL₁, hiso₁, hpath₁⟩ :=
    hLτ.exists_isLevelLink_of_regular hFτ (by linarith : a ≤ (F c).2 + η)
      (fun h hh => hS ⟨hh.1, hh.2.trans hηb.le⟩) hregτ
  -- the pushed slab map has no point of the new level in the flat square
  have hempty : ∀ w : ℝ × ℝ, ‖w‖ ≤ ρ → (Fτ (c + w)).2 ≠ (F c).2 + η := by
    intro w hw
    show (F (c + w)).2 + 2 * η * β (c + w) ≠ (F c).2 + η
    rw [hflat w hw, hβc' w (hw.trans hρ1)]
    show (F c).2 + B w w / 2 + 2 * η * β₀ w ≠ (F c).2 + η
    rcases le_or_gt ‖w‖ (ρ₁ / 2) with h | h
    · rw [hβ₀one w h]
      linarith [hBnonneg w]
    · have h1 : lam * (ρ₁ / 2) ^ 2 < B w w :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h (by positivity) two_ne_zero)
          hlam0) (hlow' w)
      have h2 : 0 ≤ 2 * η * β₀ w := mul_nonneg (by positivity) (hβ₀nn w)
      linarith
  -- the ellipse
  have hcon : ∀ θ, B (conic B η θ) (conic B η θ) = 2 * η := apply_conic hD (div_pos hη hα)
  have hsmallρ : ∀ θ, ‖conic B η θ‖ < ρ₁ / 2 := by
    intro θ
    have h1 := hlow' (conic B η θ)
    rw [hcon θ] at h1
    have h2 : ‖conic B η θ‖ ^ 2 < (ρ₁ / 2) ^ 2 := lt_of_mul_lt_mul_left (by linarith) hlam0.le
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h2
  have hsmallδ : ∀ θ, (conic B η θ).1 ^ 2 + (conic B η θ).2 ^ 2 < δ ^ 2 := by
    intro θ
    have h1 := hlow (conic B η θ)
    rw [hcon θ] at h1
    exact lt_of_mul_lt_mul_left (by linarith) hlam0.le
  obtain ⟨L₂, h₁₂, hL₂w, hL₂⟩ := hL₁.exists_insertNth_conic hF hFτ.apply_add_deck hρ₁ρ hA
    (hS ⟨by linarith, hηb.le⟩) hflat hQ3 hempty hD (div_pos hη hα)
    (fun θ => (hsmallρ θ).trans (by linarith)) (Fin.last n)
  -- the slab above the new level is regular
  have hreg : ∀ p, (F p).2 ∈ Icc ((F c).2 + η) b → fderiv ℝ (fun p => (F p).2) p ≠ 0 := by
    intro p hp hcr
    obtain ⟨k, rfl⟩ := huniq p hcr ⟨by linarith [hp.1], hp.2⟩
    have h1 := hgdeck c k
    linarith [hp.1]
  obtain ⟨L', γ', hL', hiso₂, hpath₂⟩ := hL₂.exists_isLevelLink_of_regular hF hηb.le
    (fun h hh => hS ⟨by linarith [hh.1], hh.2⟩) hreg
  -- the lifts of the level of the pushed slab map stay away from the flat squares
  have hout : ∀ i t (k : ℤ), ρ < ‖γ₁ i t - (c + deck k)‖ := by
    intro i t k
    by_contra hle
    rw [not_lt] at hle
    apply hempty _ hle
    have e : c + (γ₁ i t - (c + deck k)) = γ₁ i t + deck (-k) := by
      rw [deck_neg]
      abel
    rw [e, hFτ.apply_add_deck, hL₁.snd_apply]
  -- the diagrams
  obtain ⟨D, D', x, hD₁, hD₂, hbirth⟩ := Link.exists_isBirthIn_of_flat L₁ L₂ (Fin.last n) h₁₂
    (F c).1 A hA (conic B η) hL₂w hδ hsmallδ (Metric.ball v₀ δ) Metric.isOpen_ball
    ⟨v₀, Metric.mem_ball_self hδ⟩ (fun v hv => by
      obtain ⟨-, hvA, hvclear⟩ := hdir v (mem_ball_iff_norm.1 hv)
      refine ⟨hvA, fun i t u τ hu => ?_⟩
      have h1 : Fτ (γ₁ i t) = F (γ₁ i t) := hQ3 _ fun k => hρ₁ρ.trans (hout i t k)
      have h2 : (F (γ₁ i t)).2 = (F c).2 + η := by rw [← h1, hL₁.snd_apply]
      have h3 : (F (γ₁ i t)).1 = L₁ i t := by rw [← h1, hL₁.fst_apply]
      have h4 : ‖u‖ ≤ δ := (pow_le_pow_iff_left₀ (norm_nonneg u) hδ.le two_ne_zero).1
        ((norm_sq_le_sq_add_sq u).trans hu)
      rw [← h3]
      exact hvclear (γ₁ i t) (fun k => (hout i t k).le)
        (by rw [h2, add_sub_cancel_left, abs_of_pos hη]; exact hηδ) u τ h4)
  refine ⟨L', γ', D, D', x, δ, hL', ?_, ?_, hbirth, fun j => ?_, ?_⟩
  · obtain ⟨L'', h1, h2⟩ := hD₁
    exact ⟨L'', hiso₁.trans h1, h2⟩
  · obtain ⟨L'', h1, h2⟩ := hD₂
    exact ⟨L'', hiso₂.symm.trans h1, h2⟩
  · obtain ⟨δ₁, hδ₁c, hδ₁m, hδ₁0, hδ₁1⟩ := hpath₁ j 0
    obtain ⟨δ₂, hδ₂c, hδ₂m, hδ₂0, hδ₂1⟩ := hpath₂ j.castSucc 0
    have s1 : SlabJoined (fun p => (F p).2) a b (γ j 0) (γ₁ j 0) :=
      (SlabJoined.of_path (g := fun p => (Fτ p).2) hδ₁c hδ₁m hδ₁0 hδ₁1).of_forall_mem hgab
    have e : (Fin.last n).insertNth (α := fun _ => ℝ → ℝ × ℝ) (fun t => c + conic B η t) γ₁
        j.castSucc = γ₁ j := by
      rw [← Fin.succAbove_last_apply, Fin.insertNth_apply_succAbove]
    rw [e] at hδ₂0
    have s2 : SlabJoined (fun p => (F p).2) a b (γ₁ j 0) (γ' j.castSucc 0) :=
      (SlabJoined.of_path (g := fun p => (F p).2) hδ₂c hδ₂m hδ₂0 hδ₂1).mono
        (by linarith) le_rfl
    exact s1.trans hgdeck s2
  · obtain ⟨δ₂, hδ₂c, hδ₂m, hδ₂0, hδ₂1⟩ := hpath₂ (Fin.last n) 0
    rw [Fin.insertNth_apply_same] at hδ₂0
    have s1 : SlabJoined (fun p => (F p).2) a b c (c + conic B η 0) := by
      refine SlabJoined.of_path (δ := fun r : ℝ => c + r • conic B η 0) (by fun_prop)
        (fun r hr => ?_) (by simp) (by simp)
      have h1 : ‖r • conic B η 0‖ ≤ ρ := by
        rw [norm_smul, Real.norm_of_nonneg hr.1]
        have := (hsmallρ 0).le
        nlinarith [norm_nonneg (conic B η 0), hr.2]
      show (F (c + r • conic B η 0)).2 ∈ Icc a b
      rw [hflat _ h1]
      show (F c).2 + B (r • conic B η 0) (r • conic B η 0) / 2 ∈ Icc a b
      have h4 : B (r • conic B η 0) (r • conic B η 0) = r * r * (2 * η) := by
        simp only [map_smul, smul_apply, smul_eq_mul, hcon 0]
        ring
      rw [h4]
      have h2 : 0 ≤ r * r := mul_nonneg hr.1 hr.1
      have h3 : r * r ≤ 1 := by nlinarith [hr.1, hr.2]
      constructor
      · nlinarith
      · nlinarith
    have s2 : SlabJoined (fun p => (F p).2) a b (c + conic B η 0) (γ' (Fin.last n) 0) :=
      (SlabJoined.of_path (g := fun p => (F p).2) hδ₂c hδ₂m hδ₂0 hδ₂1).mono
        (by linarith) le_rfl
    exact s1.trans hgdeck s2

/-- **Birth at a minimum of a slab map.**  Let `F` be a slab map in `ℝ³` over a set of heights
containing `[a, b]`, and let the point `c` be a nondegenerate minimum of its height and, up to
deck translations, the only critical point with value in `[a, b]`, with value strictly between
`a` and `b`.  Then for every level link at the height `a` there are a level link at the height
`b` with one more component and plane diagrams of the two links which differ by the birth of
the last component in a round disc; the old components are joined inside the slab to the
corresponding new ones, and `c` to the new component. -/
theorem IsSlabMap.exists_birth (hF : IsSlabMap F S) {a b : ℝ} (hS : Icc a b ⊆ S) {c : ℝ × ℝ}
    (hc : IsMinAt (fun p => (F p).2) c) (hac : a < (F c).2) (hcb : (F c).2 < b)
    (huniq : ∀ p, fderiv ℝ (fun p => (F p).2) p = 0 → (F p).2 ∈ Icc a b → ∃ k : ℤ, p = c + deck k)
    {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {γ : Fin n → ℝ → ℝ × ℝ} (hL : IsLevelLink F a L γ) :
    ∃ (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1))
      (γ' : Fin (n + 1) → ℝ → ℝ × ℝ) (D : Diagram.PlaneDiagram n)
      (D' : Diagram.PlaneDiagram (n + 1)) (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
      IsLevelLink F b L' γ' ∧ D.IsDiagramOf L ∧ D'.IsDiagramOf L' ∧
      D.IsBirthIn D' (Fin.last n) x r ∧
      (∀ j, SlabJoined (fun p => (F p).2) a b (γ j 0) (γ' j.castSucc 0)) ∧
      SlabJoined (fun p => (F p).2) a b c (γ' (Fin.last n) 0) := by
  obtain ⟨hcrit, hpos⟩ := hc
  have hcS : (F c).2 ∈ S := hS ⟨hac.le, hcb.le⟩
  have hgsm : ContDiff ℝ ∞ fun p => (F p).2 := hF.isAnnulusHeight.contDiff
  -- the second derivative of the height and the first derivative of the space coordinate
  have hBs : ∀ v w, fderiv ℝ (fderiv ℝ fun p => (F p).2) c v w =
      fderiv ℝ (fderiv ℝ fun p => (F p).2) c w v := fun v w =>
    ((hgsm.contDiffAt (x := c)).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eq v w
  have hBinj : Function.Injective (fderiv ℝ (fderiv ℝ fun p => (F p).2) c) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    by_contra hne
    have h1 := hpos v hne
    rw [hv] at h1
    simp at h1
  have hA : Function.Injective (fderiv ℝ (fun p => (F p).1) c) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    by_contra hne
    apply hF.fderiv_fst_ne_zero hcS hne (show fderiv ℝ (fun q => (F q).2) c v = 0 by
      rw [hcrit]
      rfl)
    rw [← hv, fderiv.fst (hF.contDiff.differentiable (by simp) c)]
    rfl
  -- the slab map in normal form near `c` satisfies the hypotheses of the flat case
  obtain ⟨FN, ρ, hFN, -, hρ, hFNc, hflatN, huniqN, hIcc, hup, hdown⟩ :=
    hF.exists_flat_slab (mem_of_superset (Icc_mem_nhds hac hcb) hS) hcrit hBinj hac hcb huniq
  obtain ⟨L', γ', D, D', x, r, hL', hD, hD', hbirth, hjoin, hjoinc⟩ :=
    hFN.exists_birth_of_flat hS hρ hA hBs hpos (by rw [hFNc]; exact hflatN)
      (by rw [hFNc]; exact hac) (by rw [hFNc]; exact hcb) huniqN (hup hL)
  exact ⟨L', γ', D, D', x, r, hdown hL', hD, hD', hbirth,
    fun j => (hjoin j).of_forall_mem hIcc, hjoinc.of_forall_mem hIcc⟩

end Knot
