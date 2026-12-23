/-
Cables with a finger that nearly closes up, drawn.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.RibbonPicture
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TurnedPicture

/-!
# Pictures of fingers

In a narrow ribbon tube a cable runs along parallels, and a finger round the core of one component
nearly closes up.  Its mirror image runs along parallels of which two turn back.

## Main results

* `FoamCat.isTurnedPicture_mirrorDrawn`: the picture.
-/

noncomputable section

open Diagram KhRTwo Set
open scoped Manifold

namespace FoamCat

variable {r : ℕ}

/-- The point over a parallel moves continuously with its level and its parameter. -/
private theorem continuous_ribbonPoint {D : PlaneDiagram r} {z : Fin r → ℝ → ℝ} {i : Fin r}
    (hz : Continuous (z i)) {s : ℝ → ℝ} (hs : Continuous s) :
    Continuous fun θ => ribbonPoint D z i (s θ) θ := by
  have hp : Continuous fun θ => parallel (D i) (s θ) θ :=
    (contDiff_parallel (D.contDiff i)).continuous.comp (hs.prodMk continuous_id)
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  fin_cases j
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hp
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp hp
  · exact hz

/-- An end of a finger is connected: the two branches `α = ±√(v θ)` over an interval meet where `v`
vanishes. -/
private theorem isPreconnected_end {D : PlaneDiagram r} {z : Fin r → ℝ → ℝ} {i : Fin r}
    (hz : Continuous (z i)) (ε : ℝ) {v : ℝ → ℝ} (hv : Continuous v) {J : Set ℝ}
    (hJ : IsPreconnected J) (hJv : ∀ θ ∈ J, 0 ≤ v θ) {a : ℝ} (ha : a ∈ J) (hva : v a = 0) :
    IsPreconnected {P | ∃ θ ∈ J, ∃ α : ℝ, α ^ 2 = v θ ∧ ribbonPoint D z i (-(ε * α)) θ = P} := by
  have h : ∀ σ : ℝ, IsPreconnected
      ((fun θ => ribbonPoint D z i (-(ε * (σ * Real.sqrt (v θ)))) θ) '' J) := fun σ =>
    hJ.image _ (continuous_ribbonPoint hz (by fun_prop)).continuousOn
  have hmem : ∀ σ : ℝ, ribbonPoint D z i 0 a ∈
      (fun θ => ribbonPoint D z i (-(ε * (σ * Real.sqrt (v θ)))) θ) '' J := fun σ =>
    ⟨a, ha, by simp [hva]⟩
  convert (h 1).union _ (hmem 1) (hmem (-1)) (h (-1)) using 1
  ext P
  constructor
  · rintro ⟨θ, hθ, α, hα, rfl⟩
    rcases le_total 0 α with h0 | h0
    · exact Or.inl ⟨θ, hθ, by simp only [one_mul, ← hα, Real.sqrt_sq h0]⟩
    · refine Or.inr ⟨θ, hθ, ?_⟩
      simp only [← hα, Real.sqrt_sq_eq_abs, abs_of_nonpos h0]
      ring_nf
  · rintro (⟨θ, hθ, rfl⟩ | ⟨θ, hθ, rfl⟩)
    · exact ⟨θ, hθ, _, by rw [one_mul, Real.sq_sqrt (hJv θ hθ)], rfl⟩
    · exact ⟨θ, hθ, _, by rw [mul_pow, Real.sq_sqrt (hJv θ hθ)]; norm_num, rfl⟩

/-- **A drawn cable with a finger in a ribbon tube**: the finger `arctan² x = v θ` has the constant
half width `ρ` off the interval from `θ₁ - δ / 2` to `θ₁`, in which it ends at `a` and at `b`. -/
theorem isTurnedPicture_mirrorDrawn {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r}
    {D : PlaneDiagram r} (hD : D.IsProjectionOf L) {ε₀ δ : ℝ}
    (hg : IsFamilyGrid D (fun i t => L i t 2) ε₀ δ) {T : Knot.Tube L.mirror} {ε : ℝ}
    (hT : T.IsRibbon ε) (hε : 2 * ε ≤ ε₀) {m : Fin r → ℕ} {y : Fin r → ℕ → ℝ}
    (hy : ∀ i a b, a < b → b < m i → y i a < y i b) {i₀ : Fin r} {g : ℕ} (hgm : g + 1 < m i₀)
    {ρ : ℝ} (hρ : ρ ∈ Ioo 0 (Real.pi / 2)) (hyg : y i₀ g = -Real.tan ρ)
    (hyg' : y i₀ (g + 1) = Real.tan ρ) {θ₁ : ℝ}
    (hθ₁ : ∀ θ ∈ Ioo (θ₁ - δ / 2) θ₁, ∀ j b c, D.IsCrossingParam i₀ j b c → δ < |θ - b|)
    (hδ : δ < 4 * Real.pi) {v : ℝ → ℝ} (hv : Continuous v)
    (hper : Function.Periodic v (2 * Real.pi))
    (hvρ : ∀ θ ∈ Icc θ₁ (θ₁ - δ / 2 + 2 * Real.pi), v θ = ρ ^ 2) (hvle : ∀ θ, v θ ≤ ρ ^ 2) {a b : ℝ}
    (ha : θ₁ - δ / 2 < a) (hab : a < b) (hb : b < θ₁) (hva : v a = 0) (hvb : v b = 0)
    (hv₁ : ∀ θ ∈ Icc (θ₁ - δ / 2) a, 0 ≤ v θ) (hv₂ : ∀ θ ∈ Ioo a b, v θ < 0)
    (hv₃ : ∀ θ ∈ Icc b θ₁, 0 ≤ v θ) {X : DrawnLink}
    (hX : ∀ P, P ∈ X.link.carrier ↔
      (∃ i, ∃ n < m i, ¬(i = i₀ ∧ (n = g ∨ n = g + 1)) ∧ ∃ θ, T i (θ, (y i n : ℂ)) = P) ∨
        ∃ θ x : ℝ, Real.arctan x ^ 2 = v θ ∧ T i₀ (θ, (x : ℂ)) = P) :
    IsTurnedPicture (mirrorDrawn X) D (fun i t => L i t 2) ε₀ δ m
      (fun i a => -(ε * Real.arctan (y i a))) i₀ g θ₁ := by
  have hδ₀ := hg.δ_pos
  have hπ := Real.pi_pos
  have harc : Real.arctan (Real.tan ρ) = ρ :=
    Real.arctan_tan (by linarith [hρ.1]) hρ.2
  -- outside the gap the finger has its full width
  have hfull : ∀ θ, (∀ k : ℤ, θ + k * (2 * Real.pi) ∉ Ioo (θ₁ - δ / 2) θ₁) → v θ = ρ ^ 2 := by
    intro θ hθ
    obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico (Real.two_pi_pos) θ θ₁
    rw [zsmul_eq_mul] at hk
    rw [← hper.int_mul k θ]
    refine hvρ _ ⟨hk.1, ?_⟩
    by_contra hlt
    refine hθ (k - 1) ⟨?_, ?_⟩ <;> push_cast <;> [linarith [not_le.1 hlt]; linarith [hk.2]]
  have hag : Real.arctan (y i₀ g) = -ρ := by rw [hyg, Real.arctan_neg, harc]
  have hag' : Real.arctan (y i₀ (g + 1)) = ρ := by rw [hyg', harc]
  have hIcc : ∀ x : ℝ, |Real.arctan x| ≤ ρ → x ∈ Icc (y i₀ g) (y i₀ (g + 1)) := fun x hx =>
    ⟨Real.arctan_strictMono.le_iff_le.1 (hag.trans_le (abs_le.1 hx).1),
      Real.arctan_strictMono.le_iff_le.1 ((abs_le.1 hx).2.trans_eq hag'.symm)⟩
  have habs : ∀ θ α : ℝ, α ^ 2 = v θ → |α| ≤ ρ := fun θ α h =>
    abs_le_of_sq_le_sq (h.trans_le (hvle θ)) hρ.1.le
  have htan : ∀ α : ℝ, |α| ≤ ρ → Real.arctan (Real.tan α) = α := fun α h =>
    Real.arctan_tan (by linarith [(abs_le.1 h).1, hρ.2]) (by linarith [(abs_le.1 h).2, hρ.2])
  have hP : ∀ α θ : ℝ, |α| ≤ ρ → (ribbonPoint D (fun i t => L i t 2) i₀ (-(ε * α)) θ ∈
      (mirrorDrawn X).link.image ↔ T i₀ (θ, (Real.tan α : ℂ)) ∈ X.link.carrier) := fun α θ h => by
    rw [mem_image_mirrorDrawn_iff, ← mirrorMap_ribbonPoint hD hT, htan α h]
  refine ⟨isParallelPicture_mirrorDrawn hD hg hT hε hy ?_ ?_ ?_, hgm, hδ, ?_⟩
  · rintro i n θ ⟨rfl, -, k, hk⟩ j q c h
    have := hθ₁ _ hk j (q + k * (2 * Real.pi)) c
      ⟨((D.periodic i).int_mul k q).trans h.1, fun ⟨e, l, hl⟩ =>
        h.2 ⟨e, l - k, by push_cast; linarith⟩⟩
    rwa [add_sub_add_right_eq_sub] at this
  · intro i n hn θ hθ
    by_cases hs : i = i₀ ∧ (n = g ∨ n = g + 1)
    · obtain ⟨rfl, hn'⟩ := hs
      refine (hX _).2 (Or.inr ⟨θ, y i n, ?_, rfl⟩)
      rw [hfull θ fun k hk => hθ ⟨rfl, hn', k, hk⟩]
      rcases hn' with rfl | rfl
      · rw [hag, neg_sq]
      · rw [hag']
    · exact (hX _).2 (Or.inl ⟨i, n, hn, hs, θ, rfl⟩)
  · intro P hP
    rcases (hX P).1 hP with ⟨i, n, hn, -, θ, h⟩ | ⟨θ, x, hx, h⟩
    · exact ⟨i, n, hn, y i n, θ, h, Or.inl rfl⟩
    · by_cases hθ : ∃ k : ℤ, θ + k * (2 * Real.pi) ∈ Ioo (θ₁ - δ / 2) θ₁
      · exact ⟨i₀, g, by omega, x, θ, h, Or.inr ⟨hgm, hIcc x (habs θ _ hx),
          ⟨rfl, Or.inl rfl, hθ⟩, ⟨rfl, Or.inr rfl, hθ⟩⟩⟩
      · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hx.trans (hfull θ (not_exists.1 hθ))) with hx | hx
        · exact ⟨i₀, g + 1, hgm, x, θ, h, Or.inl (Real.arctan_injective (hx.trans hag'.symm))⟩
        · exact ⟨i₀, g, by omega, x, θ, h, Or.inl (Real.arctan_injective (hx.trans hag.symm))⟩
  have hC : ∀ (J : Set ℝ) (c θ' : ℝ), IsPreconnected J → J ⊆ Icc (θ₁ - δ / 2) θ₁ →
      (∀ θ ∈ J, 0 ≤ v θ) → c ∈ J → v c = 0 → θ' ∈ J → v θ' = ρ ^ 2 →
      let C := {P | ∃ θ ∈ J, ∃ α : ℝ, α ^ 2 = v θ ∧
        ribbonPoint D (fun i t => L i t 2) i₀ (-(ε * α)) θ = P}
      IsPreconnected C ∧ C ⊆ (mirrorDrawn X).link.image ∧
        (∀ P ∈ C, ∃ s θ, |s| ≤ ε₀ ∧ θ ∈ Icc (θ₁ - δ / 2) θ₁ ∧
          ribbonPoint D (fun i t => L i t 2) i₀ s θ = P) ∧
        ∀ n, n = g ∨ n = g + 1 →
          ribbonPoint D (fun i t => L i t 2) i₀ (-(ε * Real.arctan (y i₀ n))) θ' ∈ C := by
    intro J c θ' hJ hJ' hv₀ hc hvc hθ' hvθ'
    refine ⟨isPreconnected_end (contDiff_euclidean.1 (L.contDiff i₀) 2).continuous ε hv hJ hv₀ hc
      hvc, ?_, ?_, fun n hn => ⟨θ', hθ', _, ?_, rfl⟩⟩
    · rintro _ ⟨θ, hθ, α, hα, rfl⟩
      have h := habs θ α hα
      exact (hP α θ h).2 ((hX _).2 (Or.inr ⟨θ, Real.tan α, by rw [htan α h, hα], rfl⟩))
    · rintro _ ⟨θ, hθ, α, hα, rfl⟩
      refine ⟨_, θ, ?_, hJ' hθ, rfl⟩
      rw [abs_neg, abs_mul, abs_of_pos hT.1]
      refine le_trans ?_ hε
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [habs θ α hα, hρ.2, Real.pi_le_four]) hT.1.le
    · rw [hvθ']
      rcases hn with rfl | rfl
      · rw [hag, neg_sq]
      · rw [hag']
  refine ⟨fun e => {P | ∃ θ ∈ if e then Icc b θ₁ else Icc (θ₁ - δ / 2) a, ∃ α : ℝ, α ^ 2 = v θ ∧
    ribbonPoint D (fun i t => L i t 2) i₀ (-(ε * α)) θ = P}, fun e => ?_, ?_⟩
  · cases e
    · exact hC (Icc (θ₁ - δ / 2) a) a (θ₁ - δ / 2) isPreconnected_Icc
        (Icc_subset_Icc_right (by linarith)) hv₁ ⟨ha.le, le_rfl⟩ hva ⟨le_rfl, ha.le⟩
        ((hper _).symm.trans (hvρ _ ⟨by linarith, le_rfl⟩))
    · exact hC (Icc b θ₁) b θ₁ isPreconnected_Icc (Icc_subset_Icc_left (by linarith)) hv₃
        ⟨le_rfl, hb.le⟩ hvb ⟨hb.le, le_rfl⟩ (hvρ _ ⟨le_rfl, by linarith⟩)
  · intro s hs θ hθ hmem
    have hε₀ := hT.1
    obtain ⟨α, rfl⟩ : ∃ α, s = -(ε * α) := ⟨-s / ε, by field_simp⟩
    simp only [hag, hag'] at hs
    have hα : |α| ≤ ρ := abs_le.2
      ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩
    have hv₀ : α ^ 2 = v θ := by
      rcases (hX _).1 ((hP α θ hα).1 hmem) with ⟨i, n, hn, hne, θ', h⟩ | ⟨θ', x, hx, h⟩
      · obtain ⟨rfl, hx, -⟩ := T.injective h
        obtain ⟨h₁, h₂⟩ := hIcc (Real.tan α) (by rwa [htan α hα])
        rw [← Complex.ofReal_inj.1 hx] at h₁ h₂
        refine absurd ⟨rfl, ?_⟩ hne
        by_contra hn'
        obtain ⟨hn₁, hn₂⟩ := not_or.1 hn'
        rcases lt_or_gt_of_ne hn₁ with hlt | hlt
        · exact (hy i n g hlt (by omega)).not_ge h₁
        · exact (hy i (g + 1) n (by omega) hn).not_ge h₂
      · obtain ⟨-, hx', k, hk⟩ := T.injective h
        rw [Complex.ofReal_inj.1 hx', htan α hα, eq_add_of_sub_eq' hk, hper.int_mul k θ] at hx
        exact hx
    have h0 : ¬(a < θ ∧ θ < b) := fun h => (hv₂ θ h).not_ge (hv₀ ▸ sq_nonneg α)
    rcases le_or_gt θ a with h | h
    · exact ⟨false, θ, ⟨hθ.1.le, h⟩, α, hv₀, rfl⟩
    · exact ⟨true, θ, ⟨not_lt.1 fun h' => h0 ⟨h, h'⟩, hθ.2.le⟩, α, hv₀, rfl⟩

end FoamCat

end
