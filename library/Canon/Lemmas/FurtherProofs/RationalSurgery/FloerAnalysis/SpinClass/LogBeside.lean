/-
Logarithms on the level off the circles of functions which do not turn beside them.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerLog
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.PuncturedTurns
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Compactness.Paracompact

/-!
# Logarithms beside the circles

A function without zeros on the level off the circles and an open disc, which turns zero times
along the edges of bands about the circles, has logarithms on the two halves of each band.
Divided by their exponentials near the circles it becomes `1` there, so it extends over the
handlebody, and it has a logarithm on the level off the circles.

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.exists_log_beside`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function PoleDegree

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis.SpinClass
open FurtherProofs.RationalSurgery

/-- A function continuous on the parts of a set in two closed sets covering it is continuous. -/
theorem continuousOn_of_closed_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {S C C' : Set X} (hC : IsClosed C) (hC' : IsClosed C') (hS : S ⊆ C ∪ C')
    (h : ContinuousOn f (S ∩ C)) (h' : ContinuousOn f (S ∩ C')) : ContinuousOn f S := by
  have key : ∀ {D : Set X}, IsClosed D → ContinuousOn f (S ∩ D) → ∀ x ∈ S,
      ContinuousWithinAt f (S ∩ D) x := fun {D} hD hf x hx => by
    by_cases hxD : x ∈ D
    · exact hf x ⟨hx, hxD⟩
    · exact continuousWithinAt_of_notMem_closure fun hc =>
        hxD (hD.closure_subset_iff.2 inter_subset_right hc)
  exact fun x hx => ((key hC h x hx).union (key hC' h' x hx)).mono fun q hq =>
    (hS hq).imp (And.intro hq) (And.intro hq)

/-- A map out of the image of a compact set is continuous if its composite is. -/
theorem continuousOn_image_of_comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [T2Space Y] {K : Set X} (hK : IsCompact K) {A : X → Y}
    (hA : ContinuousOn A K) {f : Y → Z} (hf : ContinuousOn (f ∘ A) K) :
    ContinuousOn f (A '' K) := by
  refine continuousOn_iff_isClosed.2 fun C hC => ?_
  obtain ⟨C', hC', e⟩ := continuousOn_iff_isClosed.1 hf C hC
  refine ⟨A '' (C' ∩ K),
    ((hK.inter_left hC').image_of_continuousOn (hA.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, a, ha, rfl⟩
    exact ⟨⟨a, e ▸ ⟨hy, ha⟩, rfl⟩, a, ha, rfl⟩
  · rintro ⟨⟨a, ha, rfl⟩, hy⟩
    exact ⟨(e ▸ ha : a ∈ f ∘ A ⁻¹' C ∩ K).1, hy⟩

/-- **Logarithms on a punctured strip.**  A periodic function without zeros which turns zero times
along both edges has a periodic logarithm off the middle line. -/
theorem exists_log_strip {ε : ℝ} (hε : 0 < ε) {f : ℝ × ℝ → ℂ}
    (hf : ContinuousOn f {p | p.1 ≠ 0 ∧ |p.1| ≤ ε}) (h0 : ∀ p : ℝ × ℝ, p.1 ≠ 0 → |p.1| ≤
      ε → f p ≠ 0)
    (hper : ∀ δ θ, f (δ, θ + 2 * π) = f (δ, θ))
    (hw : ∀ δ, |δ| = ε → Winds (fun θ => f (δ, θ)) 0) :
    ∃ L : ℝ × ℝ → ℂ, ContinuousOn L {p | p.1 ≠ 0 ∧ |p.1| ≤ ε} ∧
      (∀ p : ℝ × ℝ, p.1 ≠ 0 → |p.1| ≤ ε → Complex.exp (L p) = f p) ∧
      ∀ δ, δ ≠ 0 → |δ| ≤ ε → Periodic (fun θ => L (δ, θ)) (2 * π) := by
  have side : ∀ σ : ℝ, |σ| = 1 → ∃ L : ℝ × ℝ → ℂ, ContinuousOn L {p | 0 < σ * p.1} ∧
      (∀ p : ℝ × ℝ, 0 < σ * p.1 → σ * p.1 ≤ ε → Complex.exp (L p) = f p) ∧
      ∀ δ θ, L (δ, θ + 2 * π) = L (δ, θ) := by
    intro σ hσ
    have hσσ : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, mul_one]
    set P : ℝ × ℝ → ℝ × ℝ := fun p => (σ * (ε * Real.exp (-max p.1 0)), p.2) with hP
    have hPm : ∀ p, P p ∈ {p : ℝ × ℝ | p.1 ≠ 0 ∧ |p.1| ≤ ε} := fun p => by
      refine ⟨mul_ne_zero (fun e => by simp [e] at hσ)
        (mul_ne_zero hε.ne' (Real.exp_pos _).ne'), ?_⟩
      show |σ * (ε * Real.exp (-max p.1 0))| ≤ ε
      rw [abs_mul, hσ, one_mul, abs_of_pos (mul_pos hε (Real.exp_pos _))]
      exact mul_le_of_le_one_right hε.le (Real.exp_le_one_iff.2 (by simp))
    obtain ⟨l, hl, hle⟩ := CircleLog.exists_continuous_log (fun p => f (P p))
      (hf.comp_continuous (by fun_prop) hPm) fun p => h0 _ (hPm p).1 (hPm p).2
    have hlper : ∀ q : ℝ × ℝ, l (q.1, q.2 + 2 * π) = l q := fun q => by
      have h00 : l (0, 0 + 2 * π) = l (0, 0) := by
        have e := winds_eq_of_log (g := fun θ => f (σ * ε, θ)) (fun θ => hper _ θ)
          (hw _ (by rw [abs_mul, hσ, one_mul, abs_of_pos hε])) (b := 0)
          (L := fun θ => l (0, θ)) (hl.comp (by fun_prop)) fun θ _ => by
            rw [hle]
            simp [hP]
        simpa [sub_eq_zero] using e
      have e := congrFun (Complex.eq_of_forall_exp_eq_exp (f := fun q : ℝ × ℝ =>
        l (q.1, q.2 + 2 * π))
        (g := l) (hl.comp (by fun_prop)) hl (fun q => by
          rw [hle, hle]
          exact hper _ _) (x₀ := (0, 0)) h00) q
      exact e
    refine ⟨fun p => l (Real.log (ε / (σ * p.1)), p.2), ?_, fun p hp hpε => ?_,
      fun δ θ => hlper (_, θ)⟩
    · refine hl.comp_continuousOn (ContinuousOn.prodMk (ContinuousOn.log
        (continuousOn_const.div (by fun_prop) fun p hp => ne_of_gt hp) fun p hp =>
          (div_pos hε hp).ne') continuousOn_snd)
    · rw [hle]
      congr 1
      refine Prod.ext ?_ rfl
      show σ * (ε * Real.exp (-max (Real.log (ε / (σ * p.1))) 0)) = p.1
      rw [max_eq_left (Real.log_nonneg ((one_le_div hp).2 hpε)), Real.exp_neg,
        Real.exp_log (div_pos hε hp)]
      field_simp
      linear_combination p.1 * hσσ
  obtain ⟨L, hL, hLe, hLp⟩ := side 1 (by norm_num)
  obtain ⟨L', hL', hLe', hLp'⟩ := side (-1) (by norm_num)
  refine ⟨fun p => if 0 < p.1 then L p else L' p, fun p hp => ?_, fun p hne hle => ?_,
    fun δ _ _ θ => ?_⟩
  · rcases lt_or_gt_of_ne hp.1 with hlt | hgt
    · have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 < 0 :=
        continuous_fst.continuousAt.eventually_mem (Iio_mem_nhds hlt)
      exact ((hL'.continuousAt (mem_of_superset (hev.mono fun q hq => hq) fun q hq => by
        show 0 < -1 * q.1
        linarith [show q.1 < 0 from hq])).congr
          (hev.mono fun q hq => (if_neg (not_lt.2 (le_of_lt hq))).symm)).continuousWithinAt
    · have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 0 < q.1 :=
        continuous_fst.continuousAt.eventually_mem (Ioi_mem_nhds hgt)
      exact ((hL.continuousAt (mem_of_superset hev fun q hq => by
        show 0 < 1 * q.1
        linarith [show 0 < q.1 from hq])).congr
          (hev.mono fun q hq => (if_pos hq).symm)).continuousWithinAt
  · simp only
    split_ifs with h
    · exact hLe p (by simpa using h) (by simpa using (le_abs_self _).trans hle)
    · exact hLe' p (by simp; exact lt_of_le_of_ne (not_lt.1 h) hne)
        (by simpa using (neg_le_abs _).trans hle)
  · show (if 0 < δ then _ else _) = (if 0 < δ then _ else _)
    split_ifs
    exacts [hLp δ θ, hLp' δ θ]

namespace LowerFlow

open _root_.FloerAnalysis.SpinClass.LowerFlow

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} (F : LowerFlow w g)

/-- A band less its circle has a logarithm of a function which turns zero times along the edges. -/
theorem exists_log_half_bands (i : Fin g) {R ε : ℝ} (hR : F.IsRadius i R)
    (hC : IsCompact (F.circle i)) (hne : (F.circle i).Nonempty) (hε0 : 0 < ε) (hε : ε ≤ R / 2)
    (hcr : ∀ δ θ, |δ| ≤ ε → F.cyl i R (δ, θ) ∈ F.crossing)
    (hinj : ∀ δ θ δ' θ', |δ| ≤ ε → |δ'| ≤ ε → F.annulus i R (δ, θ) = F.annulus i R (δ', θ') →
      cylPoint R δ θ = cylPoint R δ' θ')
    {h : M → ℂ} (hh : ContinuousOn h (F.band i R ε \ F.circle i))
    (h0 : ∀ q ∈ F.band i R ε \ F.circle i, h q ≠ 0)
    (hw : ∀ δ, |δ| = ε → Winds (fun θ => h (F.annulus i R (δ, θ))) 0) :
    ∃ l : M → ℂ, ContinuousOn l (F.band i R ε \ F.circle i) ∧
      ∀ q ∈ F.band i R ε \ F.circle i, Complex.exp (l q) = h q := by
  classical
  set A := F.annulus i R with hA
  set S : Set (ℝ × ℝ) := {p | p.1 ≠ 0 ∧ |p.1| ≤ ε} with hS
  have hAc : ContinuousOn A {p : ℝ × ℝ | |p.1| ≤ ε} := fun p hp =>
    ((F.continuousAt_exit (hcr p.1 p.2 hp)).comp (f := F.cyl i R) (x := p)
      (continuousAt_cyl hR (le_trans hp (by linarith [hR.1])))).continuousWithinAt
  have hper : ∀ δ θ, A (δ, θ + 2 * π) = A (δ, θ) := fun δ θ => by
    simpa using F.annulus_add_int i (R := R) δ θ 1
  have hperI : ∀ (δ θ : ℝ) (n : ℤ), A (δ, θ + n * (2 * π)) = A (δ, θ) := fun δ θ n =>
    F.annulus_add_int i δ θ n
  have hfib : ∀ {p q : ℝ × ℝ}, |p.1| ≤ ε → |q.1| ≤ ε → A p = A q →
      p.1 = q.1 ∧ ∃ n : ℤ, q.2 = p.2 + n * (2 * π) := fun {p q} hp hq e =>
    cylPoint_eq_iff hR.1.ne' (hinj p.1 p.2 q.1 q.2 hp hq e)
  have hcirc : ∀ {p : ℝ × ℝ}, |p.1| ≤ ε → (A p ∈ F.circle i ↔ p.1 = 0) := fun {p} hp => by
    rw [mem_circle_iff hR hC hne]
    refine ⟨fun ⟨θ, e⟩ => ((hfib (p := (0, θ)) (by simpa using hε0.le) hp e).1).symm,
      fun e => ⟨p.2, by rw [← e]⟩⟩
  have hAS : MapsTo A S (F.band i R ε \ F.circle i) := fun p hp =>
    ⟨⟨p, ⟨abs_le.1 hp.2, mem_univ _⟩, rfl⟩, fun hc => hp.1 ((hcirc hp.2).1 hc)⟩
  obtain ⟨L, hL, hLe, hLp⟩ := exists_log_strip hε0 (f := h ∘ A)
    (hh.comp (hAc.mono fun p hp => hp.2) hAS) (fun p h1 h2 => h0 _ (hAS ⟨h1, h2⟩))
    (fun δ θ => congrArg h (hper δ θ)) hw
  let l : M → ℂ := fun q => if hq : ∃ p ∈ S, A p = q then L hq.choose else 0
  have hlA : ∀ p ∈ S, l (A p) = L p := fun p hp => by
    have hq : ∃ p' ∈ S, A p' = A p := ⟨p, hp, rfl⟩
    simp only [l, dif_pos hq]
    obtain ⟨e1, n, e2⟩ := hfib hq.choose_spec.1.2 hp.2 hq.choose_spec.2
    generalize hq.choose = r at e1 e2 ⊢
    obtain ⟨δ, θ⟩ := p
    obtain ⟨δ', θ'⟩ := r
    simp only at e1 e2
    subst e1 e2
    exact ((hLp _ hp.1 hp.2).int_mul n _).symm
  refine ⟨l, fun q hq => ?_, fun q hq => ?_⟩
  swap
  · obtain ⟨⟨p, ⟨hp, -⟩, rfl⟩, hpc⟩ := hq
    have hpS : p ∈ S := ⟨fun e => hpc ((hcirc (abs_le.2 hp)).2 e), abs_le.2 hp⟩
    rw [hlA p hpS]
    exact hLe p hpS.1 hpS.2
  obtain ⟨⟨p, ⟨hp, -⟩, rfl⟩, hpc⟩ := hq
  have hp' : |p.1| ≤ ε := abs_le.2 hp
  have hp0 : 0 < |p.1| := abs_pos.2 fun e => hpc ((hcirc hp').2 e)
  set η := |p.1| / 2 with hη
  have hη0 : 0 < η := by positivity
  set K : Set (ℝ × ℝ) := (Icc (-ε) (-η) ∪ Icc η ε) ×ˢ Icc 0 (2 * π)
  have hKS : K ⊆ S := by
    rintro ⟨a, b⟩ ⟨(ha | ha), -⟩ <;>
      exact ⟨fun e => by simp only at e; linarith [ha.1, ha.2],
        abs_le.2 ⟨by linarith [ha.1, ha.2], by linarith [ha.1, ha.2]⟩⟩
  set I : Set M := A '' (Icc (-η) η ×ˢ Icc 0 (2 * π))
  have hI : IsClosed I := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hAc.mono
    fun a ha => (abs_le.2 ha.1).trans (by linarith [show η ≤ ε by linarith]))).isClosed
  have hnot : A p ∉ I := by
    rintro ⟨a, ⟨ha, -⟩, e⟩
    have := (hfib ((abs_le.2 ha).trans (by linarith)) hp' e).1
    rw [this] at ha
    linarith [abs_le.2 ha]
  have hsub : (F.band i R ε \ F.circle i) ∩ Iᶜ ⊆ A '' K := by
    rintro _ ⟨⟨⟨⟨a, b⟩, ⟨ha, -⟩, rfl⟩, -⟩, hI'⟩
    obtain ⟨b', hb', e⟩ : ∃ b' ∈ Icc 0 (2 * π), A (a, b') = A (a, b) := by
      refine ⟨toIcoMod Real.two_pi_pos 0 b, ⟨(toIcoMod_mem_Ico _ 0 b).1,
        by simpa using (toIcoMod_mem_Ico Real.two_pi_pos 0 b).2.le⟩, ?_⟩
      conv_rhs => rw [← toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 b]
      rw [zsmul_eq_mul]
      exact (hperI a _ _).symm
    refine ⟨(a, b'), ⟨?_, hb'⟩, e⟩
    by_contra hout
    simp only [mem_union, mem_Icc, not_or, not_and, not_le] at hout
    refine hI' ⟨(a, b'), ⟨⟨?_, ?_⟩, hb'⟩, e⟩
    · exact (hout.1 ha.1).le
    · by_contra hgt
      linarith [hout.2 (not_le.1 hgt).le, ha.2]
  refine (continuousOn_image_of_comp (f := l)
    ((isCompact_Icc.union isCompact_Icc).prod isCompact_Icc)
    (hAc.mono fun a ha => (hKS ha).2) ((hL.mono hKS).congr fun a ha => hlA a (hKS ha)) _
      (hsub ⟨⟨⟨p, ⟨hp, mem_univ _⟩, rfl⟩, hpc⟩, hnot⟩)).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.2 ⟨Iᶜ, hI.isOpen_compl, hnot, fun q hq => hsub ⟨hq.2, hq.1⟩⟩

variable [CompactSpace M]

/-- **A logarithm beside the circles.**  A function without zeros on the level off the circles
and an open disc, which turns zero times along the edges of bands about the circles, has a
logarithm which is defined on the whole level off the circles. -/
theorem exists_log_beside (hC : ∀ i, IsCompact (F.circle i)) (hne : ∀ i, (F.circle i).Nonempty)
    {R ε : Fin g → ℝ} (hR : ∀ i, F.IsRadius i (R i)) (hε0 : ∀ i, 0 < ε i)
    (hε : ∀ i, ε i ≤ R i / 2) (hcr : ∀ i δ θ, |δ| ≤ ε i → F.cyl i (R i) (δ, θ) ∈ F.crossing)
    (hinj : ∀ i δ θ δ' θ', |δ| ≤ ε i → |δ'| ≤ ε i →
      F.annulus i (R i) (δ, θ) = F.annulus i (R i) (δ', θ') →
        cylPoint (R i) δ θ = cylPoint (R i) δ' θ')
    (hbd : Pairwise fun i j => Disjoint (F.band i (R i) (ε i)) (F.band j (R j) (ε j)))
    {z : M} (hz : z ∈ F.level) (hzc : ∀ i, z ∉ F.circle i) {O D : Set M} (hOD : O ⊆ D)
    (hD : IsClosed D) (hDb : ∀ i, Disjoint D (F.band i (R i) (ε i)))
    (hext : ∀ (q : M → ℂ) (W : Set M), IsOpen W → (∀ i, F.circle i ⊆ W) →
      ContinuousOn q (F.level \ O) → (∀ p ∈ F.level \ O, q p ≠ 0) →
      (∀ p ∈ (F.level \ O) ∩ W, q p = 1) →
      ∃ A : M → ℂ, ContinuousOn A F.below ∧ (∀ p ∈ F.below, A p ≠ 0) ∧
        ∀ p ∈ F.level \ O, A p = q p)
    {h : M → ℂ} (hh : ContinuousOn h (F.level \ (O ∪ ⋃ i, F.circle i)))
    (h0 : ∀ q ∈ F.level \ (O ∪ ⋃ i, F.circle i), h q ≠ 0)
    (hw : ∀ i δ, |δ| = ε i → Winds (fun θ => h (F.annulus i (R i) (δ, θ))) 0) :
    ∃ l : M → ℂ, ContinuousOn l (F.level \ ⋃ i, F.circle i) ∧
      ∀ q ∈ F.level \ (O ∪ ⋃ i, F.circle i), Complex.exp (l q) = h q := by
  classical
  have hmem0 : ∀ i θ, F.annulus i (R i) (0, θ) ∈ F.band i (R i) (ε i) := fun i θ =>
    mem_image_of_mem _ ⟨⟨by linarith [hε0 i], (hε0 i).le⟩, mem_univ _⟩
  have hcb : ∀ i, F.circle i ⊆ F.band i (R i) (ε i) := fun i q hq => by
    obtain ⟨θ, rfl⟩ := (mem_circle_iff (hR i) (hC i) (hne i)).1 hq
    exact hmem0 i θ
  have hbc : ∀ i, IsCompact (F.band i (R i) (ε i)) := fun i =>
    (exists_band_disc F i (hR i) (hε0 i) (hε i) (hcr i) (hinj i) (θ₀ := 0) one_pos
      (by linarith [Real.pi_gt_three])).1
  have hbl : ∀ i, F.band i (R i) (ε i) ⊆ F.level := fun i => by
    rintro _ ⟨⟨δ, θ⟩, ⟨hδ, -⟩, rfl⟩
    exact F.exit_mem_level (hcr i δ θ (abs_le.2 hδ))
  have hopen : ∀ (i : Fin g) (e : ℝ), 0 < e → e ≤ ε i → ∃ U, IsOpen U ∧
      F.openBand i (R i) e = U ∩ F.level := fun i e he hei =>
    (exists_band_disc F i (hR i) he (hei.trans (hε i)) (fun δ θ hδ => hcr i δ θ (hδ.trans hei))
      (fun δ θ δ' θ' a b => hinj i δ θ δ' θ' (a.trans hei) (b.trans hei)) (θ₀ := 0) one_pos
      (by linarith [Real.pi_gt_three])).2.2.1
  choose U hUo hUe using fun i => hopen i (ε i) (hε0 i) le_rfl
  choose U' hUo' hUe' using fun i => hopen i (ε i / 2) (half_pos (hε0 i)) (half_le_self (hε0 i).le)
  set S := F.level \ (O ∪ ⋃ i, F.circle i)
  set T := F.level \ ⋃ i, F.circle i
  have hbS : ∀ i, F.band i (R i) (ε i) \ F.circle i ⊆ S := fun i q hq => ⟨hbl i hq.1, fun h' => by
    rcases h' with h' | h'
    · exact disjoint_left.1 (hDb i) (hOD h') hq.1
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h'
      by_cases e : i = j
      exacts [hq.2 (e ▸ hj), disjoint_left.1 (hbd e) hq.1 (hcb j hj)]⟩
  choose l hl hle using fun i => F.exists_log_half_bands i (hR i) (hC i) (hne i) (hε0 i) (hε i)
    (hcr i) (hinj i) (hh.mono (hbS i)) (fun q hq => h0 q (hbS i hq)) (hw i)
  -- the cut-off
  set inner : Set M := ⋃ i, F.band i (R i) (ε i / 2)
  have hinner : IsClosed inner := isClosed_iUnion_of_finite fun i =>
    ((exists_band_disc F i (hR i) (half_pos (hε0 i)) ((half_le_self (hε0 i).le).trans (hε i))
      (fun δ θ hδ => hcr i δ θ (hδ.trans (half_le_self (hε0 i).le)))
      (fun δ θ δ' θ' a b => hinj i δ θ δ' θ' (a.trans (half_le_self (hε0 i).le))
        (b.trans (half_le_self (hε0 i).le))) (θ₀ := 0) one_pos
      (by linarith [Real.pi_gt_three])).1).isClosed
  have hinU : inner ⊆ ⋃ i, U i := iUnion_mono fun i => by
    rintro q ⟨a, ⟨ha, -⟩, rfl⟩
    exact (hUe i ▸ mem_image_of_mem _ ⟨⟨by linarith [ha.1, hε0 i], by linarith [ha.2, hε0 i]⟩,
      mem_univ _⟩ : F.annulus i (R i) a ∈ U i ∩ F.level).1
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_iUnion hUo).isClosed_compl hinner (disjoint_compl_left_iff_subset.2 hinU)
  set k : M → ℂ := fun q => ∑ i, if q ∈ F.band i (R i) (ε i) then (χ q : ℂ) * l i q else 0
  have hzero : ∀ i, ∀ q ∈ F.level, q ∉ F.openBand i (R i) (ε i) → q ∈ F.band i (R i) (ε i) →
      χ q = 0 := fun i q hq hqo hqb => hχ1 fun h' => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h'
    have hjb : q ∈ F.openBand j (R j) (ε j) := hUe j ▸ ⟨hj, hq⟩
    by_cases e : i = j
    exacts [hqo (e ▸ hjb), disjoint_left.1 (hbd e) hqb
      (image_mono (Set.prod_mono Ioo_subset_Icc_self le_rfl) hjb)]
  have hk : ContinuousOn k T := continuousOn_finsetSum _ fun i _ => by
    refine continuousOn_of_closed_cover (hbc i).isClosed
      (F.isClosed_level.sdiff (hUo i)) (fun q hq => (em (q ∈ F.band i (R i) (ε i))).imp id fun h' =>
        ⟨hq.1, fun hqU => h' (image_mono (Set.prod_mono Ioo_subset_Icc_self le_rfl)
          (hUe i ▸ ⟨hqU, hq.1⟩ : q ∈ F.openBand i (R i) (ε i)))⟩) ?_ ?_
    · refine (((Complex.continuous_ofReal.comp χ.continuous).continuousOn.mul (hl i)).mono
        fun q hq => ?_).congr fun q hq => if_pos hq.2
      exact ⟨hq.2, fun hc => hq.1.2 (mem_iUnion.2 ⟨i, hc⟩)⟩
    · refine (continuousOn_const (c := (0 : ℂ))).congr fun q hq => ?_
      show (if _ then _ else _) = (0 : ℂ)
      split_ifs with hb
      · rw [hzero i q hq.1.1 (fun ho => hq.2.2 (hUe i ▸ ho : q ∈ U i ∩ F.level).1) hb]
        simp
      · rfl
  -- one near the circles
  set W : Set M := ⋃ i, U' i
  have hW1 : ∀ q ∈ S, q ∈ W → h q * Complex.exp (-k q) = 1 := fun q hq hqW => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hqW
    have hb : q ∈ F.openBand i (R i) (ε i / 2) := hUe' i ▸ ⟨hi, hq.1⟩
    have hb' : q ∈ F.band i (R i) (ε i / 2) :=
      image_mono (Set.prod_mono Ioo_subset_Icc_self le_rfl) hb
    have hbb : q ∈ F.band i (R i) (ε i) := image_mono (Set.prod_mono
      (Icc_subset_Icc (by linarith [hε0 i]) (half_le_self (hε0 i).le)) le_rfl) hb'
    have hk' : k q = l i q := by
      refine (Finset.sum_eq_single i (fun j _ hj => if_neg fun hjb =>
        disjoint_left.1 (hbd hj) hjb hbb) (by simp)).trans ?_
      rw [if_pos hbb, hχ0 (mem_iUnion.2 ⟨i, hb'⟩)]
      simp
    rw [hk', Complex.exp_neg, hle i q ⟨hbb, fun hc => hq.2 (Or.inr (mem_iUnion.2 ⟨i, hc⟩))⟩,
      mul_inv_cancel₀ (h0 q hq)]
  have hWc : ∀ i, F.circle i ⊆ W := fun i q hq => by
    obtain ⟨θ, rfl⟩ := (mem_circle_iff (hR i) (hC i) (hne i)).1 hq
    exact mem_iUnion.2 ⟨i, (hUe' i ▸ mem_image_of_mem _ ⟨⟨by linarith [hε0 i],
      half_pos (hε0 i)⟩, mem_univ _⟩ : F.annulus i (R i) (0, θ) ∈ U' i ∩ F.level).1⟩
  let q : M → ℂ := fun p => if p ∈ ⋃ i, F.circle i then 1 else h p * Complex.exp (-k p)
  have hWopen : IsOpen W := isOpen_iUnion hUo'
  have hq1 : ∀ p ∈ (F.level \ O) ∩ W, q p = 1 := fun p hp => by
    simp only [q]
    split_ifs with hc
    exacts [rfl, hW1 p ⟨hp.1.1, fun h' => h'.elim hp.1.2 hc⟩ hp.2]
  have hST : ∀ p ∈ F.level \ O, p ∉ ⋃ i, F.circle i → p ∈ S := fun p hp hc =>
    ⟨hp.1, fun h' => h'.elim hp.2 hc⟩
  have hqc : ContinuousOn q (F.level \ O) := fun p hp => by
    by_cases hc : p ∈ ⋃ i, F.circle i
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hc
      refine (continuousWithinAt_const (b := (1 : ℂ))).congr_of_eventuallyEq ?_ (if_pos hc)
      filter_upwards [inter_mem_nhdsWithin _ (hWopen.mem_nhds (hWc i hi))] with r hr
      exact hq1 r hr
    · have hcl : IsClosed (⋃ i, F.circle i) := isClosed_iUnion_of_finite fun i => (hC i).isClosed
      have hn : (⋃ i, F.circle i)ᶜ ∈ 𝓝[F.level \ O] p :=
        mem_nhdsWithin_of_mem_nhds (hcl.isOpen_compl.mem_nhds hc)
      refine ContinuousWithinAt.congr_of_eventuallyEq ?_ (f := fun r => h r * Complex.exp (-k r))
        (eventually_of_mem hn fun r hr => if_neg hr) (if_neg hc)
      refine ((hh.mul (Complex.continuous_exp.comp_continuousOn
        ((hk.mono fun r hr => ⟨hr.1, fun h' => hr.2 (Or.inr h')⟩).neg))) p
          (hST p hp hc)).mono_of_mem_nhdsWithin ?_
      filter_upwards [hn, self_mem_nhdsWithin] with r hr hr'
      exact hST r hr' hr
  have hq0 : ∀ p ∈ F.level \ O, q p ≠ 0 := fun p hp => by
    simp only [q]
    split_ifs with hc
    exacts [one_ne_zero, mul_ne_zero (h0 p (hST p hp hc)) (Complex.exp_ne_zero _)]
  obtain ⟨A, hA, hA0, hAq⟩ := hext q W hWopen hWc hqc hq0 hq1
  have hlb : F.level ⊆ F.below := fun p hp => F.mem_below_of_level hp
  obtain ⟨lq, hlq, hlqe⟩ := F.exists_log_off_circles (fun i => (hC i).isClosed) hz hzc
    (hA.mono hlb) (fun p hp => hA0 p (hlb hp)) (V := W ∩ Dᶜ) (hWopen.inter hD.isOpen_compl)
    (fun i p hp => ⟨hWc i hp, fun hpD => disjoint_left.1 (hDb i) hpD (hcb i hp)⟩)
    fun p hp => by
      have hpO : p ∈ F.level \ O := ⟨hp.1, fun h' => hp.2.2 (hOD h')⟩
      exact (hAq p hpO).trans (hq1 p ⟨hpO, hp.2.1⟩)
  refine ⟨fun p => lq p + k p, hlq.add hk, fun p hp => ?_⟩
  have hpc : p ∉ ⋃ i, F.circle i := fun h' => hp.2 (Or.inr h')
  rw [Complex.exp_add, hlqe p ⟨hp.1, hpc⟩, hAq p ⟨hp.1, fun h' => hp.2 (Or.inl h')⟩]
  show (if _ then _ else _) * _ = _
  rw [if_neg hpc, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

end LowerFlow

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
