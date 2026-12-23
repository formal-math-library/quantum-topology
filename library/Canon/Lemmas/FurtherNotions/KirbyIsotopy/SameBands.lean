/-
Two families of bands that sweep out one framed link.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.BandTurn
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.GermBridge

/-!
# Families of bands that sweep out one framed link

In an oriented three-manifold the families of bands that sweep out a given framed link are all
isotopic, up to the numbers of the components and the directions of their cores.

## Main results

* `FurtherNotions.KirbyIsotopy.exists_germIsotopic_of_bandSet_eq`.
-/

open Set Function Skein Skein.Fibred
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n n' : ℕ}

/-- A change of parameter that goes once round is joined to the identity or to the inversion. -/
theorem exists_straighten_param {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (h0 : ∀ s, deriv ρ s ≠ 0)
    (h1 : (∀ s, ρ (s + 1) = ρ s + 1) ∨ ∀ s, ρ (s + 1) = ρ s - 1) :
    ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ s, deriv (fun s => (1 - u) * ρ s + u * (κ * s)) s ≠ 0) ∧
      ((∀ s, (1 - u) * ρ (s + 1) + u * (κ * (s + 1)) = (1 - u) * ρ s + u * (κ * s) + 1) ∨
        ∀ s, (1 - u) * ρ (s + 1) + u * (κ * (s + 1)) = (1 - u) * ρ s + u * (κ * s) - 1) := by
  have hd : Differentiable ℝ ρ := hρ.differentiable (by simp)
  have hsign : (∀ s, deriv ρ s < 0) ∨ ∀ s, 0 < deriv ρ s := by
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (s := univ) convex_univ
      (fun x _ => (hd x).hasDerivAt.hasDerivWithinAt) (fun x _ => h0 x) with h | h
    · exact Or.inl fun s => h s (mem_univ s)
    · exact Or.inr fun s => h s (mem_univ s)
  have hder : ∀ u κ s : ℝ, deriv (fun s => (1 - u) * ρ s + u * (κ * s)) s =
      (1 - u) * deriv ρ s + u * κ := fun u κ s => by
    have := ((hd s).hasDerivAt.const_mul (1 - u)).add
      (((hasDerivAt_id s).const_mul κ).const_mul u)
    rw [mul_one] at this
    exact this.deriv
  have hpos : ∀ {a u : ℝ}, 0 < a → u ∈ Icc (0 : ℝ) 1 → 0 < (1 - u) * a + u := by
    intro a u ha hu
    rcases hu.1.eq_or_lt with rfl | h
    · simpa using ha
    · have := mul_nonneg (sub_nonneg.2 hu.2) ha.le
      linarith
  rcases h1 with h1 | h1
  · have hs : ∀ s, 0 < deriv ρ s := hsign.resolve_left fun h => by
      have := (strictAnti_of_deriv_neg h) (show (0 : ℝ) < 0 + 1 by norm_num)
      rw [h1] at this
      linarith
    refine ⟨1, Or.inl rfl, fun u hu => ⟨fun s => ?_, Or.inl fun s => ?_⟩⟩
    · rw [hder, mul_one]
      exact (hpos (hs s) hu).ne'
    · rw [h1]
      ring
  · have hs : ∀ s, deriv ρ s < 0 := hsign.resolve_right fun h => by
      have := (strictMono_of_deriv_pos h) (show (0 : ℝ) < 0 + 1 by norm_num)
      rw [h1] at this
      linarith
    refine ⟨-1, Or.inr rfl, fun u hu => ⟨fun s => ?_, Or.inr fun s => ?_⟩⟩
    · rw [hder]
      have := hpos (neg_pos.2 (hs s)) hu
      intro h
      linarith
    · rw [h1]
      ring

/-- **Families of bands that sweep out one framed link** in an oriented three-manifold are isotopic,
up to the numbers of the components and the directions of their cores. -/
theorem exists_germIsotopic_of_bandSet_eq [IsManifold I ∞ M] [T2Space M]
    (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3) {g : Fin n → ℝ × ℝ → M}
    {g' : Fin n' → ℝ × ℝ → M} (hg : IsBandFamily I g) (hg' : IsBandFamily I g')
    (h : bandSet g = bandSet g') :
    ∃ (e : Fin n ≃ Fin n') (κ : Fin n → ℝ), (∀ i, κ i = 1 ∨ κ i = -1) ∧
      GermIsotopic I g fun i q => g' (e i) (κ i * q.1, q.2) := by
  obtain ⟨e, ε, ρ, hε, hρs, hρ0, hdeg, G, G', hG, hG', rfl, hG'0, hG'1⟩ :=
    exists_germs_reparam hg hg' h
  choose κ hκ hu using fun i => exists_straighten_param (hρs i) (hρ0 i) (hdeg i)
  have hc : ∀ i (u : ℝ), ContDiff ℝ ∞ fun s => (1 - u) * ρ i s + u * (κ i * s) := fun i u =>
    (contDiff_const.mul (hρs i)).add (contDiff_const.mul (contDiff_const.mul contDiff_id))
  have hK : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily I fun i (p : ℝ × ℝ) =>
      g' (e i) ((1 - u) * ρ i p.1 + u * (κ i * p.1), ε i * p.2) := fun u hu' => by
    have hb := fun i => bijective_mod_int (hc i u) (hu i u hu').1 (hu i u hu').2
    exact (isBandFamily_reparam hg' e (fun i => hc i u) (fun i => (hu i u hu').1)
      (fun i => (hb i).1) fun i => (hb i).2.1).comp_sign hε
  have h1 : GermIsotopic I (fun i (p : ℝ × ℝ) => g' (e i) (ρ i p.1, ε i * p.2))
      fun i p => g' (e i) (κ i * p.1, ε i * p.2) := by
    refine ⟨fun u i (p : ℝ × ℝ) => g' (e i) ((1 - u) * ρ i p.1 + u * (κ i * p.1), ε i * p.2),
      ⟨fun i => ?_, fun u hu' => (hK u hu').isBandGerm⟩, ?_, ?_⟩
    · refine (hg'.1 (e i)).comp (ContDiff.contMDiff ?_)
      have := hρs i
      fun_prop
    · funext i p
      simp
    · funext i p
      simp
  refine ⟨e, κ, hκ, .trans ⟨G, hG, rfl, rfl⟩ (.trans ⟨G', hG', hG'0, hG'1⟩ (h1.trans ?_))⟩
  have h2 := germIsotopic_reflect o hE h1.isBandGerm_right hε
  convert h2 using 3 with i p
  rcases hε i with e1 | e1 <;> simp [e1]

end FurtherNotions.KirbyIsotopy

end
