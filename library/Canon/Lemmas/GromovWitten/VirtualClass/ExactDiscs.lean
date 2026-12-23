/-
Maps of curves that are exact on discs at the marked points.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.DiscExtension
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Body
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Plane

/-!
# Exact discs

Let nodal curves be nearly within nodal marked data by maps that are, on rings round the marked
points, holomorphic and near the identity of given discs.  Then there are such maps that are the
identity of these discs inside the rings.

## Main results

* `StableMappingClass.Moduli.NodalCurve.exists_exact_of_rings`: maps that are exact on discs.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- Small discs of coordinates lie in given neighbourhoods of their centres. -/
theorem IsCoordinateSystem.eventually_subset {X σ : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {p : σ → X} {z : σ → OpenPartialHomeomorph X ℂ} (hz : IsCoordinateSystem p z) {s : σ}
    {V : Set X} (hV : V ∈ 𝓝 (p s)) : ∀ᶠ r in 𝓝[>] (0 : ℝ), (z s).symm '' closedBall 0 r ⊆ V := by
  obtain ⟨-, hs, h0, ht⟩ := hz.1 s
  have hc : ContinuousAt (z s).symm 0 :=
    (z s).continuousAt_symm (ht (mem_closedBall_self zero_le_one))
  have h1 : (z s).symm 0 = p s := by rw [← h0, (z s).left_inv hs]
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds (h1.symm ▸ hV))
  filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
  exact image_subset_iff.2 ((closedBall_subset_ball hr.2).trans hρV)

namespace NodalCurve

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  {ι : Type*} [Finite ι] {n : ℕ} {z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ} {r ε : ℝ}

/-- **Exact discs.**  Let a surface have discs `D₀ i` round its marked points, and let nodal curves
be nearly within it by maps `h`.  If on the rings `a i < |u| < b i` these are, in discs `D i` of the
curves, holomorphic and close enough to the identity, they may be changed on the discs so that they
carry the parameter `u` to itself for `|u| ≤ a i`. -/
theorem exists_exact_of_rings (hr : 0 < r) (hz : ∀ σ, closedBall 0 r ⊆ (z σ).target)
    (hzd : Pairwise (Disjoint on fun σ => (z σ).symm '' closedBall 0 r)) {D₀ : Fin n → ℂ → X}
    {a b : Fin n → ℝ} (ha : ∀ i, 0 < a i) (hab : ∀ i, a i < b i)
    (hD₀ : ∀ i, ∀ u ∈ ball 0 (b i), IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (D₀ i) u)
    (hD₀i : ∀ i, InjOn (D₀ i) (ball 0 (b i)))
    (hD₀d : Pairwise (Disjoint on fun i => D₀ i '' ball 0 (b i)))
    (hD₀n : ∀ i k, Disjoint (D₀ i '' ball 0 (b i)) ((z (.inl k)).symm '' closedBall 0 r))
    (hD₀r : ∀ i, (z (.inr i)).symm '' closedBall 0 r ⊆ D₀ i '' closedBall 0 (a i)) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (C : NodalCurve n) (h : X → C.carrier) (D : Fin n → ℂ → C.carrier),
      C.IsNearlyWithinBy z r ε h →
      (∀ i, ∀ u ∈ ball 0 (b i), IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (D i) u) →
      (∀ i, InjOn (D i) (ball 0 (b i))) → (∀ i, D i 0 = C.mark i) →
      (∀ i, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g {u | a i < ‖u‖ ∧ ‖u‖ < b i} ∧
        ∀ u, a i < ‖u‖ → ‖u‖ < b i → ‖g u - u‖ ≤ δ ∧ h (D₀ i u) = D i (g u)) →
      ∃ h', C.unmarked.IsNearlyWithinBy (Sum.elim (fun k => z (.inl k)) Fin.elim0) r ε h' ∧
        (∀ i u, ‖u‖ ≤ a i → h' (D₀ i u) = D i u) ∧
          ∀ x, (∀ i, x ∉ D₀ i '' ball 0 (b i)) → h' x = h x := by
  let m : ℝ → Fin n → ℝ := fun k i => a i + k * (b i - a i)
  have hm : ∀ i {k l : ℝ}, k < l → m k i < m l i := fun i k l hkl => by
    have := mul_lt_mul_of_pos_right hkl (sub_pos.2 (hab i))
    simp only [m]
    linarith
  have hma : ∀ i {k : ℝ}, 0 < k → a i < m k i := fun i k hk => by simpa [m] using hm i hk
  have hmb : ∀ i {k : ℝ}, k < 1 → m k i < b i := fun i k hk => by simpa [m] using hm i hk
  choose χ hχ hχ1 hχc hχs using fun i => exists_annulus_cutoff (a := m (1 / 5) i) (b := m (2 / 5) i)
    (c := m (3 / 5) i) (d := m (4 / 5) i) ((ha i).trans (hma i (by norm_num)))
    (hm i (by norm_num)) (hm i (by norm_num)).le (hm i (by norm_num))
  have hring : ∀ i, tsupport (χ i) ⊆ {u | a i < ‖u‖} ∩ {u | ‖u‖ < b i} := fun i u hu =>
    ⟨(hma i (by norm_num)).trans_le (hχs i hu).1, (hχs i hu).2.trans_lt (hmb i (by norm_num))⟩
  have hχ0 : ∀ i u, ‖u‖ ≤ a i → χ i u = 0 := fun i u hu =>
    image_eq_zero_of_notMem_tsupport fun h => (hring i h).1.not_ge hu
  choose δ hδ hG using fun i => exists_interpolation
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)) (hχ i) (hχc i) (hring i) hε
    (sub_pos.2 (hmb i (show (3 / 5 : ℝ) < 1 by norm_num)))
  obtain ⟨δ₀, hδ₀, hδ₀0⟩ : ∃ δ₀ : ℝ, (∀ i, δ₀ ≤ δ i) ∧ 0 < δ₀ := by
    have h1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i, d ≤ δ i := eventually_all.2 fun i =>
      mem_of_superset (Ioc_mem_nhdsGT (hδ i)) fun _ h => h.2
    exact (h1.and self_mem_nhdsWithin).exists
  refine ⟨δ₀, hδ₀0, fun C h D hC hD hDi hD0 hg => ?_⟩
  choose g hg hgh using hg
  choose G hGd hG1 hG0 hGη hGε using fun i => hG i (g i) (hg i) fun u hu =>
    (hgh i u hu.1 hu.2).1.trans (hδ₀ i)
  set t := m (3 / 5)
  have htb : ∀ i, ball (0 : ℂ) (t i) ⊆ ball 0 (b i) := fun i =>
    ball_subset_ball (hmb i (by norm_num)).le
  have hGb : ∀ i, ∀ u ∈ ball (0 : ℂ) (t i), G i u ∈ ball (0 : ℂ) (b i) := fun i u hu => by
    rw [mem_ball_zero_iff] at hu ⊢
    linarith [norm_le_norm_add_norm_sub' (G i u) u, hGη i u]
  have hEd : ∀ i, ∀ u ∈ ball (0 : ℂ) (t i), ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (D i ∘ G i) u ∧
      HasDilatationLE (D i ∘ G i) {u} ε := fun i u hu => by
    have h1 := contMDiffAt_real_of_contMDiffAt (hD i _ (hGb i u hu)).contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (G i) u := (hGd i).contMDiff.contMDiffAt
    refine ⟨h1.comp u h2, ?_⟩
    have h3 := HasDilatationLE.comp (k := D i) (h := G i) (K := {u}) (δ := 0)
      (by rw [image_singleton]; exact hasDilatationLE_of_isLocalDiffeomorphAt (hD i _ (hGb i u hu)))
      ((hGε i).mono (subset_univ _) le_rfl)
      (fun v hv => by rw [hv]; exact h2.mdifferentiableAt one_ne_zero)
      (fun v hv => by rw [hv]; exact h1.mdifferentiableAt one_ne_zero) (by simp)
    simpa using h3
  obtain ⟨h', h1, h2, h3⟩ := hC.exists_eqOn_discs (D := D₀) (E := fun i => D i ∘ G i)
    (s := m (2 / 5)) (t := t) hr hz hzd (fun i => hm i (by norm_num))
    (fun i u hu => hD₀ i u (htb i hu)) (fun i => (hD₀i i).mono (htb i))
    (fun i j hij => (hD₀d hij).mono (image_mono (htb i)) (image_mono (htb j)))
    (fun i k => (hD₀n i k).mono_left (image_mono (htb i)))
    (fun i => (hD₀r i).trans (image_mono (closedBall_subset_ball (hma i (by norm_num)))))
    (fun i u hu => (hEd i u hu).1) (fun i u hu => (hEd i u hu).2 u rfl)
    (fun i u hu v hv he => (G i).injective (hDi i (hGb i u hu) (hGb i v hv) he))
    (fun i => ⟨0, mem_ball_self ((ha i).trans (hma i (by norm_num))), by
      rw [comp_apply, hG0 i 0 (hχ0 i 0 (norm_zero.trans_le (ha i).le)), hD0]⟩)
    fun i u hu hut => by
      rw [(hgh i u ((hma i (by norm_num)).trans_le hu) (hut.trans (hmb i (by norm_num)))).2,
        comp_apply, hG1 i u (hχ1 i u hu hut.le)]
  refine ⟨h', h1, fun i u hu => ?_, fun x hx => h3 x fun i hi => hx i (image_mono ?_ hi)⟩
  · rw [h2 i u (mem_ball_zero_iff.2 (hu.trans_lt (hma i (by norm_num)))), comp_apply,
      hG0 i u (hχ0 i u hu)]
  · exact ball_subset_ball (hmb i (by norm_num)).le

end NodalCurve

end StableMappingClass.Moduli
