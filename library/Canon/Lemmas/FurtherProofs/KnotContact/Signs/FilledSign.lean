/-
The signs of problems with pieces put in at small scales.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FilledFramed
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.HasSignRule

/-!
# The signs of filled problems

The sign of a problem with pieces put in at its punctures does not depend on the scale, if this is
small, and does not change when the pieces move in families of framed problems.

## Main results

* `KnotContact.DiscProblem.filled_eq_of_family`: the sign does not change in families.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.DiscProblem

variable {P : DiscProblem} {k : ℤ} {top : EndOperator} {C : Fin P.arity → EndOperator}
  {r : Fin P.arity → Vec} {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ} {s : EndProblem → ℤˣ}

/-- Between framed filled problems the sign does not change. -/
theorem filled_eq_of_forall (hs : IsSignRule top P.radial s) (hP : P.HasIndex k)
    (htop : top.IsCap P.radial) (hends : P.HasEnds top C) (hQ : P.IsFramedBy Q)
    (Z : ∀ i, EndFamily (C i)) {K I : Set ℝ} (hK : Convex ℝ K) (hI : Convex ℝ I)
    (hI0 : ∀ ε ∈ I, 0 < ε ∧ IsApart P.puncture (fun _ => ε) ε)
    (h : ∀ t ∈ K, ∀ ε ∈ I, (P.filled top Q (fun i => (Z i).at t) ε).IsComparable top P.radial)
    {t t' ε ε' : ℝ} (ht : t ∈ K) (ht' : t' ∈ K) (hε : ε ∈ I) (hε' : ε' ∈ I) :
    s (P.filled top Q (fun i => (Z i).at t) ε) = s (P.filled top Q (fun i => (Z i).at t') ε') := by
  have hm {a a' : ℝ} {J : Set ℝ} (hJ : Convex ℝ J) (ha : a ∈ J) (ha' : a' ∈ J) (u : ℝ) :
      a + Real.smoothTransition u * (a' - a) ∈ J :=
    hJ.add_smul_sub_mem ha ha' ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hd (a a' : ℝ) : ContDiff ℝ ∞ fun u => a + Real.smoothTransition u * (a' - a) :=
    contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  have h1 u := h _ (hm hK ht ht' u) _ (hm hI hε hε' u)
  obtain ⟨-, himg, Φ, T, m, hg, -⟩ := hP
  obtain ⟨Y, hY⟩ := exists_filledFamily (Q := Q) hends hg.contDiffOn_potential himg htop.isFramed
    hQ.2.1 (fun i => (Z i).comp (hd t t')) (hd ε ε') (lt_min (hI0 ε hε).1 (hI0 ε' hε').1)
    (hm (J := Ici (min ε ε')) (convex_Ici _) (mem_Ici.2 (min_le_left _ _))
      (mem_Ici.2 (min_le_right _ _))) (fun u => (hI0 _ (hm hI hε hε' u)).2)
    fun u => (h1 u).isOver.totallyReal
  have h2 := hs.family Y fun u _ => (hY u).symm ▸ h1 u
  rw [hY, hY] at h2
  simpa [EndFamily.comp, EndFamily.at] using h2

/-- Near every time filled problems are framed at small scales, and have one sign. -/
theorem exists_eventually_filled_eq (hs : IsSignRule top P.radial s) (hP : P.HasIndex k)
    (htop : top.IsCap P.radial) (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C)
    (hQ : P.IsFramedBy Q) (hn : n + ∑ i, (C i).index = P.unknowns + top.index)
    (Z : ∀ i, EndFamily (C i)) {K : Set ℝ} (hK : Convex ℝ K)
    (hZ : ∀ i, ∀ t ∈ K, ((Z i).at t).IsComparable (C i) (r i)) {t₀ : ℝ} (ht₀ : t₀ ∈ K) :
    ∃ σ, ∀ᶠ t in 𝓝[K] t₀, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (P.filled top Q (fun i => (Z i).at t) ε).IsComparable top P.radial ∧
        s (P.filled top Q (fun i => (Z i).at t) ε) = σ := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_isComparable_filled hP htop hC hends hQ hn Z hZ ht₀
  obtain ⟨ε₁, hε₁, hsep⟩ : ∃ ε₁ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₁, IsApart P.puncture (fun _ => ε) ε := by
    obtain ⟨-, -, Φ, T, m, hg, -⟩ := hP
    exact exists_isApart hg.injective_puncture
  obtain ⟨ρ, hρ, h1⟩ := Metric.mem_nhdsWithin_iff.1 h
  have h2 : Ioo (0 : ℝ) (min ε₀ ε₁) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (lt_min hε₀ hε₁)
  obtain ⟨ε₂, hε₂⟩ := Filter.nonempty_of_mem h2
  have h3 : ∀ t ∈ Metric.ball t₀ ρ ∩ K, ∀ ε ∈ Ioo (0 : ℝ) (min ε₀ ε₁),
      (P.filled top Q (fun i => (Z i).at t) ε).IsComparable top P.radial :=
    fun t ht ε hε => h1 ht ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  have ht₀' : t₀ ∈ Metric.ball t₀ ρ ∩ K := ⟨Metric.mem_ball_self hρ, ht₀⟩
  refine ⟨s (P.filled top Q (fun i => (Z i).at t₀) ε₂), ?_⟩
  filter_upwards [inter_mem_nhdsWithin K (Metric.ball_mem_nhds t₀ hρ)] with t ht
  filter_upwards [h2] with ε hε
  exact ⟨h3 t ht.symm ε hε, filled_eq_of_forall hs hP htop hends hQ Z
    ((convex_ball t₀ ρ).inter hK) (convex_Ioo _ _)
    (fun ε hε => ⟨hε.1, hsep ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩⟩) h3 ht.symm ht₀' hε hε₂⟩

/-- Framed pieces put in at small scales give framed problems with one sign. -/
theorem exists_filled_eq (hs : IsSignRule top P.radial s) (hP : P.HasIndex k)
    (htop : top.IsCap P.radial) (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C)
    (hQ : P.IsFramedBy Q) (hn : n + ∑ i, (C i).index = P.unknowns + top.index)
    {Z : Fin P.arity → EndProblem} (hZ : ∀ i, (Z i).IsComparable (C i) (r i)) :
    ∃ σ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), (P.filled top Q Z ε).IsComparable top P.radial ∧
      s (P.filled top Q Z ε) = σ := by
  obtain ⟨σ, hσ⟩ := exists_eventually_filled_eq hs hP htop hC hends hQ hn (fun i => .const (Z i)
    (hZ i).isOver (hZ i).isFramed.1 (hZ i).image_far (hZ i).isFramed.2.1) convex_univ
    (fun i t _ => hZ i) (mem_univ 0)
  exact ⟨σ, hσ.self_of_nhdsWithin (mem_univ 0)⟩

/-- The limit of signs that are equal at small scales. -/
theorem limUnder_eq_of_eventually {f : ℝ → ℤˣ} {σ : ℤˣ} (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε = σ) :
    limUnder (𝓝[>] (0 : ℝ)) f = σ :=
  (tendsto_const_nhds.congr' (h.mono fun _ h => h.symm)).limUnder_eq

/-- **Families.**  When the pieces move in families of framed problems, the sign at small scales
does not change. -/
theorem filled_eq_of_family (hs : IsSignRule top P.radial s) (hP : P.HasIndex k)
    (htop : top.IsCap P.radial) (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C)
    (hQ : P.IsFramedBy Q) (hn : n + ∑ i, (C i).index = P.unknowns + top.index)
    (Z : ∀ i, EndFamily (C i)) {K : Set ℝ} (hK : Convex ℝ K)
    (hZ : ∀ i, ∀ t ∈ K, ((Z i).at t).IsComparable (C i) (r i)) {t t' : ℝ} (ht : t ∈ K)
    (ht' : t' ∈ K) {σ σ' : ℤˣ}
    (h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), s (P.filled top Q (fun i => (Z i).at t) ε) = σ)
    (h' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), s (P.filled top Q (fun i => (Z i).at t') ε) = σ') : σ = σ' := by
  let f (t : ℝ) : ℤˣ := limUnder (𝓝[>] 0) fun ε => s (P.filled top Q (fun i => (Z i).at t) ε)
  have hf : ContinuousOn f K := fun t ht => by
    obtain ⟨τ, hτ⟩ := exists_eventually_filled_eq hs hP htop hC hends hQ hn Z hK hZ ht
    have h1 : ∀ᶠ u in 𝓝[K] t, f u = τ := hτ.mono fun u hu =>
      limUnder_eq_of_eventually (hu.mono fun _ h => h.2)
    rw [ContinuousWithinAt, h1.self_of_nhdsWithin ht]
    exact tendsto_const_nhds.congr' (h1.mono fun _ h => h.symm)
  rw [← limUnder_eq_of_eventually h, ← limUnder_eq_of_eventually h']
  exact hK.isPreconnected.constant hf ht ht'

end KnotContact.DiscProblem

end
