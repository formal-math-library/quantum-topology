/-
Maps with embedded cores deformed in windows on the left of the column level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Isotopy
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Patch

/-!
# Deformations in windows

Pieces in windows which move, keep their cores apart from each other and from the rest and stay on
the left, give germs isotopic on the left.  Pieces near finitely many points off the rest of the
cores stay off it in narrow windows.

## Main results

* `HandleCalculus.Calculus.IsColumnLevel.eventually_isLeftIsotopic_patch`,
  `HandleCalculus.Calculus.Windows.exists_width`.
-/

noncomputable section

open Set Metric Function Real
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k n d N : ℕ} {c : Fin n → ℂ} {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4}
  {A : E4 ≃ₗᵢ[ℝ] E4} {ψ : SphereThree → Y.carrier} {σ : Fin n → ℝ × ℂ → Y.carrier}
  {α β m : ℝ → ℝ} {T : Fin d → ℝ × ℂ → Y.carrier} (W : Windows d N)

namespace Windows

/-- The parameters outside the inner windows form a closed set. -/
theorem isClosed_isOutside (i : Fin d) : IsClosed {s | W.IsOutside i s} := by
  simp only [IsOutside, ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun z => isClosed_iInter fun _ =>
    isClosed_le continuous_const (by fun_prop)

/-- Pieces whose middles are apart and off the cores outside stay so in narrow windows. -/
theorem exists_width (hT : ∀ i, Continuous (T i)) (hper : ∀ i t w, T i (t + 2 * π, w) = T i (t, w))
    {g : Fin N → ℝ × ℝ → Y.carrier} (hg : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, ContinuousAt (g a) (u, 0))
    (hout : ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s, W.IsOutside i s → g a (u, 0) ≠ T i (s, 0))
    (hne : ∀ a a', a ≠ a' → ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, g a (u, 0) ≠ g a' (v, 0)) :
    ∃ η > (0 : ℝ), ∀ a, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |t| ≤ η →
      (∀ i s, W.IsOutside i s → g a (u, t) ≠ T i (s, 0)) ∧
        ∀ a', a ≠ a' → ∀ v ∈ Icc (0 : ℝ) 1, ∀ t', |t'| ≤ η → g a (u, t) ≠ g a' (v, t') := by
  set K := ⋃ i, (fun s : ℝ => T i (s, 0)) '' (Icc 0 (2 * π) ∩ {s | W.IsOutside i s})
  have hK : IsClosed K := (isCompact_iUnion fun i => (isCompact_Icc.inter_right
    (W.isClosed_isOutside i)).image
      ((hT i).comp (continuous_id.prodMk continuous_const))).isClosed
  have hmem : ∀ i s, W.IsOutside i s → T i (s, 0) ∈ K := fun i s hs => by
    obtain ⟨z, hz⟩ := Cerf.exists_add_int_mem_Icc s
    refine mem_iUnion.2 ⟨i, s + z * (2 * π), ⟨hz, fun a z' ha => ?_⟩, ?_⟩
    · have := hs a (z' - z) ha
      rwa [show s + z * (2 * π) - W.mid a - z' * (2 * π) =
        s - W.mid a - ((z' - z : ℤ) : ℝ) * (2 * π) by push_cast; ring]
    · exact Cerf.apply_add_int (hper i) z s 0
  have h1 : ∀ a, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, g a (u, t) ∉ K := fun a =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun u hu => by
      have hnot : g a (u, 0) ∉ K := fun hm => by
        obtain ⟨i, s, ⟨-, hs⟩, e⟩ := mem_iUnion.1 hm
        exact hout a u hu i s hs e.symm
      have hc : ContinuousAt (fun z : ℝ × ℝ => g a (z.2, z.1)) (0, u) :=
        (hg a u hu).comp_of_eq (by fun_prop) rfl
      exact hc.eventually_mem (hK.isOpen_compl.mem_nhds hnot)
  have h2 : ∀ a a', a ≠ a' → ∀ᶠ t in 𝓝 ((0 : ℝ), (0 : ℝ)),
      ∀ u ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g a (u.1, t.1) ≠ g a' (u.2, t.2) := fun a a' ha =>
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun u hu => by
      have hc1 : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ => (z.2.1, z.1.1) := by fun_prop
      have hc2 : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ => (z.2.2, z.1.2) := by fun_prop
      have hc : ContinuousAt (fun z : (ℝ × ℝ) × ℝ × ℝ =>
          (g a (z.2.1, z.1.1), g a' (z.2.2, z.1.2))) ((0, 0), u) :=
        ((hg a u.1 hu.1).comp_of_eq (x := (((0 : ℝ), (0 : ℝ)), u)) hc1.continuousAt rfl).prodMk
          ((hg a' u.2 hu.2).comp_of_eq (x := (((0 : ℝ), (0 : ℝ)), u)) hc2.continuousAt rfl)
      exact hc.eventually_mem (isClosed_diagonal.isOpen_compl.mem_nhds
        (show (g a (u.1, 0), g a' (u.2, 0)) ∈ (diagonal Y.carrier)ᶜ from
          fun e => hne a a' ha u.1 hu.1 u.2 hu.2 e))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 h1)
  obtain ⟨r', hr', hball'⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 fun a =>
    Filter.eventually_all.2 fun a' => Filter.eventually_imp_distrib_left.2 (h2 a a'))
  refine ⟨min r r' / 2, by positivity, fun a u hu t ht => ⟨fun i s hs e => ?_,
    fun a' ha v hv t' ht' => ?_⟩⟩
  · refine hball (y := t) (by rw [Real.dist_eq, sub_zero]; linarith [min_le_left r r']) a u hu ?_
    rw [e]
    exact hmem i s hs
  · exact hball' (y := (t, t')) (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_lt_iff]
      constructor <;> linarith [min_le_right r r']) a a' ha (u, v) ⟨hu, hv⟩

/-- Where the pieces are the old maps the patch changes nothing. -/
theorem patch_eq_self {G : Fin N → ℝ × ℂ → Y.carrier}
    (hper : ∀ i t w, T i (t + 2 * π, w) = T i (t, w))
    (hG : ∀ a t w, |t| < W.outer a → G a (t, w) = T (W.comp a) (W.mid a + t, w)) :
    W.patch T G = T := by
  funext i p
  obtain ⟨s, w⟩ := p
  rcases W.exists_or_isOutside i s with ⟨a, t, z, rfl, ht, rfl⟩ | hs
  · rw [W.patch_eq a z (ht.trans (W.inner_lt a)), hG a t w (ht.trans (W.inner_lt a)),
      Cerf.apply_add_int (hper _)]
  · exact W.patch_eq_of_isOutside (fun a t w _ ht => hG a t w ht) hper hs w

end Windows

/-- Moving pieces in windows give germs isotopic on the left. -/
theorem IsColumnLevel.eventually_isLeftIsotopic_patch (h : IsColumnLevel k c Y j A ψ σ α β m)
    (hT : Cerf.IsCores T) (hleft : ∀ i s, T i (s, 0) ∈ leftRegion j (1 / 32))
    {G : ℝ → Fin N → ℝ × ℂ → Y.carrier}
    (hs : ∀ a, ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
      (fun q : ℝ × ℝ × ℂ => G q.1 a q.2) {q | |q.2.1| < W.outer a})
    (hagree : ∀ u a t w, W.inner a ≤ |t| → |t| < W.outer a →
      G u a (t, w) = T (W.comp a) (W.mid a + t, w))
    (hbij : ∀ u ∈ Icc (0 : ℝ) 1, ∀ a t, |t| < W.outer a →
      Bijective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (G u a) (t, 0)))
    (hGG : ∀ u ∈ Icc (0 : ℝ) 1, ∀ a a' t t', |t| < W.inner a → |t'| < W.inner a' →
      G u a (t, 0) = G u a' (t', 0) → a = a' ∧ t = t')
    (hGT : ∀ u ∈ Icc (0 : ℝ) 1, ∀ a t i s, |t| < W.inner a → W.IsOutside i s →
      G u a (t, 0) ≠ T i (s, 0))
    (hGleft : ∀ u ∈ Icc (0 : ℝ) 1, ∀ a t, |t| < W.inner a →
      G u a (t, 0) ∈ leftRegion j (1 / 32)) :
    (∀ u ∈ Icc (0 : ℝ) 1, Cerf.IsCores (W.patch T (G u)) ∧
        ∀ i s, W.patch T (G u) i (s, 0) ∈ leftRegion j (1 / 32)) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), IsLeftIsotopic k c j (Cerf.shrink r (W.patch T (G 0)))
        (Cerf.shrink r (W.patch T (G 1))) := by
  have hsm := fun i => W.contMDiff_patch hT.contMDiff hT.periodic hs hagree i
  have hone : ∀ u a t, |t| < W.outer a →
      MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (G u a) (t, 0) := fun u a t ht => by
    have hop : IsOpen {q : ℝ × ℝ × ℂ | |q.2.1| < W.outer a} :=
      isOpen_lt (continuous_fst.comp continuous_snd).abs continuous_const
    exact (((hs a).contMDiffAt (hop.mem_nhds (show (u, t, (0 : ℂ)) ∈ _ from ht))).comp (t, (0 : ℂ))
      ((contMDiff_const.prodMk contMDiff_id).contMDiffAt)).mdifferentiableAt (by simp)
  have hall : ∀ u ∈ Icc (0 : ℝ) 1, Cerf.IsCores (W.patch T (G u)) ∧
      ∀ i s, W.patch T (G u) i (s, 0) ∈ leftRegion j (1 / 32) := by
    refine fun u hu => ⟨⟨fun i => (hsm i).comp (contMDiff_const.prodMk contMDiff_id),
      W.patch_periodic (hagree u) hT.periodic,
      fun i s => W.bijective_mfderiv_patch (hagree u) hT.periodic
        (fun a t ht => ⟨hone u a t ht, hbij u hu a t ht⟩) (hT.mfderiv_bijective i s),
      fun i l s t e => ?_⟩, fun i s => ?_⟩
    · obtain ⟨hil, -, hz⟩ := W.injective_patch (hagree u) hT.periodic (S := {0})
        (fun i l s t w hw w' hw' e => by
          rw [mem_singleton_iff] at hw hw'
          subst hw hw'
          exact ⟨(hT.injective i l s t e).1, rfl, (hT.injective i l s t e).2⟩)
        (fun a a' t t' ht ht' w hw w' hw' e => by
          rw [mem_singleton_iff] at hw hw'
          subst hw hw'
          exact ⟨(hGG u hu a a' t t' ht ht' e).1, (hGG u hu a a' t t' ht ht' e).2, rfl⟩)
        (fun a t i s ht ho w hw w' hw' => by
          rw [mem_singleton_iff] at hw hw'
          subst hw hw'
          exact hGT u hu a t i s ht ho) i l s t 0 rfl 0 rfl e
      exact ⟨hil, hz⟩
    · rcases W.exists_or_isOutside i s with ⟨a, t, z, rfl, ht, rfl⟩ | ho
      · rw [W.patch_eq a z (ht.trans (W.inner_lt a))]
        exact hGleft u hu a t ht
      · rw [W.patch_eq_of_isOutside (hagree u) hT.periodic ho]
        exact hleft i s
  refine ⟨hall, h.eventually_isLeftIsotopic (K := fun u => W.patch T (G u)) hsm
    (fun u => W.patch_periodic (hagree u) hT.periodic) (fun u hu => (hall u hu).1)
    fun u hu => (hall u hu).2⟩

end HandleCalculus.Calculus

end
