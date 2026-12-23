/-
The degrees of two systems of loops which agree off a set where the map to the circle lifts.
-/
import Canon.Lemmas.Homfly.FramedSkein.AnnulusDegree
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.TietzeExtension

/-!
# Total degrees of systems of loops

Two families of bands whose centre lines are the same oriented arcs off a compact set `S`, on
which the map `p` to the circle has a continuous lift, have the same total degree.

## Main results

* `Homfly.sub_eq_sum_gaps`: the growth of a function is the sum of its growths over gaps.
* `Homfly.sum_degree_eq_of_runsAlong`: the two total degrees agree.
-/

noncomputable section

namespace Homfly

open scoped Manifold ContDiff
open Set Function Skein Real

/-- A continuous function with values in `2π ℤ` off finitely many disjoint intervals grows over
`[t, t + 1]` as much as over the intervals together. -/
theorem sub_eq_sum_gaps {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) {t : ℝ} {K : Type*} [Fintype K]
    (a b : K → ℝ) (hab : ∀ k, a k < b k)
    (hd : ∀ k l s, s ∈ Ioo (a k) (b k) → s ∈ Ioo (a l) (b l) → k = l)
    (hmem : ∀ k, Ioo (a k) (b k) ⊆ Ioo t (t + 1))
    (hcov : ∀ s ∈ Icc t (t + 1), (∃ k, s ∈ Ioo (a k) (b k)) ∨ ∃ m : ℤ, ℓ s = m * (2 * π)) :
    ℓ (t + 1) - ℓ t = ∑ k, (ℓ (b k) - ℓ (a k)) := by
  classical
  set G : ℝ → ℝ := fun u => ℓ u - ∑ k, ℓ (max (a k) (min (b k) u)) with hG
  have hGc : Continuous G := by fun_prop
  set C : Set ℝ := range fun q : ℤ × Finset K × (K → Bool) =>
    (q.1 : ℝ) * (2 * π) - ∑ k ∈ q.2.1, ℓ (if q.2.2 k then b k else a k) with hC
  have hcl : ∀ k u, u ∉ Ioo (a k) (b k) →
      ℓ (max (a k) (min (b k) u)) = ℓ (if decide (b k ≤ u) then b k else a k) := by
    intro k u hu
    by_cases h : b k ≤ u
    · simp [h, (hab k).le]
    · have h' : u ≤ a k := by
        by_contra hc
        exact hu ⟨not_le.1 hc, not_le.1 h⟩
      simp [h, min_eq_right (not_le.1 h).le, max_eq_left h']
  have hval : ∀ u ∈ Icc t (t + 1), G u ∈ C := by
    intro u hu
    by_cases hin : ∃ k, u ∈ Ioo (a k) (b k)
    · obtain ⟨k, hk⟩ := hin
      refine ⟨(0, Finset.univ.erase k, fun l => decide (b l ≤ u)), ?_⟩
      simp only [hG]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), max_eq_right (le_min (hab k).le hk.1.le),
        min_eq_right hk.2.le, Finset.sum_congr rfl fun l hl => hcl l u fun hl' =>
          Finset.ne_of_mem_erase hl (hd l k u hl' hk)]
      push_cast
      ring
    · obtain ⟨m, hm⟩ := (hcov u hu).resolve_left hin
      refine ⟨(m, Finset.univ, fun l => decide (b l ≤ u)), ?_⟩
      simp only [hG, hm]
      rw [Finset.sum_congr rfl fun l _ => hcl l u fun hl' => hin ⟨l, hl'⟩]
  have heq : G t = G (t + 1) := by
    by_contra hne
    have hsub : uIcc (G t) (G (t + 1)) ⊆ C := (intermediate_value_uIcc hGc.continuousOn).trans
      (image_subset_iff.2 fun u hu => hval u (by rwa [uIcc_of_le (by linarith)] at hu))
    have hcnt : (Icc (min (G t) (G (t + 1))) (max (G t) (G (t + 1)))).Countable :=
      ((countable_range _).mono hsub)
    exact absurd (Cardinal.Real.Icc_countable_iff.1 hcnt) (not_le.2 (min_lt_max.2 hne))
  have hbd : ∀ k, t ≤ a k ∧ b k ≤ t + 1 := fun k => (Ioo_subset_Ioo_iff (hab k)).1 (hmem k)
  have h0 : ∀ k, max (a k) (min (b k) t) = a k := fun k =>
    max_eq_left ((min_le_right _ _).trans (hbd k).1)
  have h1 : ∀ k, max (a k) (min (b k) (t + 1)) = b k := fun k => by
    rw [min_eq_left (hbd k).2, max_eq_right (hab k).le]
  simp only [hG, h0, h1] at heq
  rw [Finset.sum_sub_distrib]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {p : M → Circle}

/-- Centre lines of a family of bands through one point differ by a period. -/
theorem IsBandFamily.eq_of_centre_eq {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {i i' : Fin n} {s t : ℝ} (h : b i (s, 0) = b i' (t, 0)) :
    i = i' ∧ ∃ m : ℤ, t = s + m := by
  obtain ⟨h1, -, h2⟩ := hb.2.2.2.1 i i' s 0 t 0 (by simp) (by simp) h
  exact ⟨h1, h2⟩

/-- An open interval whose points lie on one centre line outside `S` is run along by a centre
line of the other family, increasingly and over at most one period. -/
theorem exists_reparam_of_runsAlong [T2Space M] {n m : ℕ} {b : Fin n → ℝ × ℝ → M}
    {c : Fin m → ℝ × ℝ → M} (hb : IsBandFamily I b) (hc : IsBandFamily I c) {S : Set M}
    (h : RunsAlong S b c) (i : Fin n) {x y : ℝ} (hxy : x < y) (hlen : y ≤ x + 1)
    (hout : ∀ u ∈ Ioo x y, b i (u, 0) ∉ S) :
    ∃ (j : Fin m) (φ : ℝ → ℝ), Continuous φ ∧ StrictMonoOn φ (Icc x y) ∧
      (∀ u, c j (φ u, 0) = b i (max x (min y u), 0)) ∧ φ y ≤ φ x + 1 := by
  classical
  have hbc : Continuous fun u : ℝ => b i (u, 0) :=
    (hb.1 i).continuous.comp (Continuous.prodMk_left 0)
  have hcc : ∀ j, Continuous fun u : ℝ => c j (u, 0) := fun j =>
    (hc.1 j).continuous.comp (Continuous.prodMk_left 0)
  have hcp : ∀ j, Function.Periodic (fun u : ℝ => c j (u, 0)) 1 := fun j u => hc.2.1 j u 0
  let P : Fin m → AddCircle (1 : ℝ) → M := fun j => (hcp j).lift
  have hPc : ∀ j, Continuous (P j) := fun j =>
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 (hcc j)
  have hPi : ∀ j, Injective (P j) := by
    intro j u v huv
    induction u using QuotientAddGroup.induction_on with | _ u => ?_
    induction v using QuotientAddGroup.induction_on with | _ v => ?_
    obtain ⟨k, hk⟩ := exists_int_of_centre_eq hc (huv : c j (u, 0) = c j (v, 0))
    exact QuotientAddGroup.eq.2 ⟨k, by simp [hk]⟩
  have hclosed : ∀ j, IsClosed (range (P j)) := fun j => (isCompact_range (hPc j)).isClosed
  have hex : ∀ u ∈ Ioo x y, ∃ j, b i (u, 0) ∈ range (P j) := fun u hu => by
    obtain ⟨j, ε, ρ, hε, -, he⟩ := h i u (hout u hu)
    exact ⟨j, (ρ u : AddCircle (1 : ℝ)), he u ⟨by linarith, by linarith⟩⟩
  have huniq : ∀ {q j j'}, q ∈ range (P j) → q ∈ range (P j') → j = j' := by
    rintro q j j' ⟨u, rfl⟩ ⟨v, hv⟩
    induction u using QuotientAddGroup.induction_on with | _ u => ?_
    induction v using QuotientAddGroup.induction_on with | _ v => ?_
    exact (IsBandFamily.eq_of_centre_eq hc (hv.symm : c j (u, 0) = c j' (v, 0))).1
  obtain ⟨u₀, hu₀⟩ : (Ioo x y).Nonempty := nonempty_Ioo.2 hxy
  obtain ⟨j, hj⟩ := hex u₀ hu₀
  have hmem : ∀ u ∈ Ioo x y, b i (u, 0) ∈ range (P j) := by
    by_contra hne
    push Not at hne
    obtain ⟨u₁, hu₁, hj₁⟩ := hne
    obtain ⟨u₂, -, hA, hB⟩ := isPreconnected_closed_iff.1 (isPreconnected_Ioo (a := x) (b := y))
      ((fun u : ℝ => b i (u, 0)) ⁻¹' range (P j))
      (⋃ j' ∈ {j' | j' ≠ j}, (fun u : ℝ => b i (u, 0)) ⁻¹' range (P j'))
      ((hclosed j).preimage hbc)
      ((Set.toFinite _).isClosed_biUnion fun j' _ => (hclosed j').preimage hbc)
      (fun u hu => by
        obtain ⟨j', hj'⟩ := hex u hu
        by_cases hjj : j' = j
        · exact Or.inl (hjj ▸ hj')
        · exact Or.inr (mem_iUnion₂.2 ⟨j', hjj, hj'⟩))
      ⟨u₀, hu₀, hj⟩
      ⟨u₁, hu₁, by
        obtain ⟨j', hj'⟩ := hex u₁ hu₁
        exact mem_iUnion₂.2 ⟨j', fun hjj => hj₁ (hjj ▸ hj'), hj'⟩⟩
    obtain ⟨j', hjj, hB⟩ := mem_iUnion₂.1 hB
    exact hjj (huniq hB hA)
  have hcl : ∀ u, b i (max x (min y u), 0) ∈ range (P j) := fun u => by
    have h2 : Icc x y ⊆ (fun u : ℝ => b i (u, 0)) ⁻¹' range (P j) := by
      rw [← closure_Ioo hxy.ne]
      exact closure_minimal hmem ((hclosed j).preimage hbc)
    exact h2 ⟨le_max_left _ _, max_le hxy.le (min_le_left _ _)⟩
  set e := ((hPc j).isClosedEmbedding (hPi j)).isEmbedding.toHomeomorph with he
  set θ : ℝ → AddCircle (1 : ℝ) := fun u => e.symm ⟨_, hcl u⟩ with hθdef
  have hθc : Continuous θ := e.symm.continuous.comp
    ((hbc.comp (continuous_const.max (continuous_const.min continuous_id))).subtype_mk _)
  obtain ⟨r₀, hr₀⟩ := QuotientAddGroup.mk_surjective (θ 0)
  obtain ⟨φ, ⟨-, hφ⟩, -⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    ⟨θ, hθc⟩ 0 r₀ hr₀
  have hφe : ∀ u, c j (φ u, 0) = b i (max x (min y u), 0) := fun u => by
    have h1 : ((φ u : ℝ) : AddCircle (1 : ℝ)) = θ u := congrFun hφ u
    show P j (φ u : AddCircle (1 : ℝ)) = _
    rw [h1]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨_, hcl u⟩)
  have hclamp : ∀ u ∈ Icc x y, max x (min y u) = u := fun u hu => by
    rw [min_eq_right hu.2, max_eq_right hu.1]
  have hinj : InjOn φ (Ioo x y) := fun u hu v hv huv => by
    have h1 : b i (u, 0) = b i (v, 0) := by
      rw [← hclamp u (Ioo_subset_Icc_self hu), ← hclamp v (Ioo_subset_Icc_self hv), ← hφe, ← hφe,
        huv]
    obtain ⟨k, hk⟩ := exists_int_of_centre_eq hb h1
    have : |(k : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at this
    simp [hk, this]
  have hmono : StrictMonoOn φ (Ioo x y) := by
    refine (φ.continuous.continuousOn.strictMonoOn_of_injOn_Ioo hxy hinj).resolve_right
      fun hanti => ?_
    obtain ⟨j', ε, ρ, hε, hρ, hρe⟩ := h i u₀ (hout u₀ hu₀)
    set A := Icc (max (u₀ - ε / 2) ((x + u₀) / 2)) u₀ with hA
    have hlow : max (u₀ - ε / 2) ((x + u₀) / 2) < u₀ :=
      max_lt (by linarith) (by linarith [hu₀.1])
    have hA' : ∀ u ∈ A, u ∈ Ioo x y ∧ u ∈ Ioo (u₀ - ε) (u₀ + ε) := fun u hu =>
      ⟨⟨by linarith [hu.1, le_max_right (u₀ - ε / 2) ((x + u₀) / 2), hu₀.1], by linarith [hu.2, hu₀.2]⟩,
        by linarith [hu.1, le_max_left (u₀ - ε / 2) ((x + u₀) / 2)], by linarith [hu.2]⟩
    have hN : ∀ u ∈ A, ∃ k : ℤ, ρ u = φ u + k := fun u hu => by
      have h1 : c j (φ u, 0) = c j' (ρ u, 0) := by
        rw [hφe, hclamp u (Ioo_subset_Icc_self (hA' u hu).1), hρe u (hA' u hu).2]
      exact (IsBandFamily.eq_of_centre_eq hc h1).2
    choose N hN using hN
    let N' : ℝ → ℤ := fun u => if hu : u ∈ A then N u hu else 0
    have hN' : StrictMonoOn N' A := fun u hu v hv huv => by
      have h1 := hρ (hA' u hu).2 (hA' v hv).2 huv
      have h2 := hanti (hA' u hu).1 (hA' v hv).1 huv
      rw [hN u hu, hN v hv] at h1
      simp only [N', dif_pos hu, dif_pos hv]
      exact_mod_cast show (N u hu : ℝ) < N v hv by linarith
    have hcnt : A.Countable :=
      Set.MapsTo.countable_of_injOn (Set.mapsTo_univ N' _) hN'.injOn countable_univ
    linarith [Cardinal.Real.Icc_countable_iff.1 hcnt]
  have hIcc : StrictMonoOn φ (Icc x y) := by
    have hle : ∀ u ∈ Icc x y, ∀ v ∈ Ioo x y, (u < v → φ u ≤ φ v) ∧ (v < u → φ v ≤ φ u) := by
      intro u hu v hv
      have hu' : u ∈ closure (Ioo x y) := by rwa [closure_Ioo hxy.ne]
      constructor
      · intro huv
        have : u ∈ closure (Ioo x v) := by
          rw [closure_Ioo hv.1.ne]; exact ⟨hu.1, huv.le⟩
        exact (isClosed_le φ.continuous continuous_const).closure_subset_iff.2
          (fun w hw => (hmono ⟨hw.1, hw.2.trans hv.2⟩ hv hw.2).le) this
      · intro huv
        have : u ∈ closure (Ioo v y) := by
          rw [closure_Ioo hv.2.ne]; exact ⟨huv.le, hu.2⟩
        exact (isClosed_le continuous_const φ.continuous).closure_subset_iff.2
          (fun w hw => (hmono hv ⟨hv.1.trans hw.1, hw.2⟩ hw.1).le) this
    intro u hu v hv huv
    set p₁ := (2 * u + v) / 3 with hp₁
    set p₂ := (u + 2 * v) / 3 with hp₂
    have m₁ : p₁ ∈ Ioo x y := ⟨by linarith [hu.1], by linarith [hv.2]⟩
    have m₂ : p₂ ∈ Ioo x y := ⟨by linarith [hu.1], by linarith [hv.2]⟩
    linarith [(hle u hu p₁ m₁).1 (by linarith), hmono m₁ m₂ (by linarith),
      (hle v hv p₂ m₂).2 (by linarith)]
  refine ⟨j, φ, φ.continuous, hIcc, hφe, ?_⟩
  by_contra hgt
  push Not at hgt
  set q := φ x + (φ y - φ x - 1) / 2 with hq
  obtain ⟨u, hu, hφu⟩ := intermediate_value_Ioo hxy.le φ.continuous.continuousOn
    (show q ∈ Ioo (φ x) (φ y) from ⟨by linarith, by linarith⟩)
  obtain ⟨v, hv, hφv⟩ := intermediate_value_Ioo hxy.le φ.continuous.continuousOn
    (show q + 1 ∈ Ioo (φ x) (φ y) from ⟨by linarith, by linarith⟩)
  have h1 : b i (u, 0) = b i (v, 0) := by
    rw [← hclamp u (Ioo_subset_Icc_self hu), ← hclamp v (Ioo_subset_Icc_self hv), ← hφe, ← hφe,
      hφu, hφv]
    exact (hc.2.1 j q 0).symm
  obtain ⟨k, hk⟩ := exists_int_of_centre_eq hb h1
  have hk0 : |(k : ℝ)| < 1 := by
    rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hk0
  rw [hk0, Int.cast_zero, add_zero] at hk
  rw [hk] at hφv
  linarith

/-- Let the centre lines of two families of bands be the same oriented arcs off a compact set `S`
on which `p` has a continuous lift `θ`, and let those of the first meet `S` in the translates of
finitely many intervals.  The two total degrees over the circle agree. -/
theorem sum_degree_eq_of_runsAlong [T2Space M] {n m : ℕ}
    {b : Fin n → ℝ × ℝ → M} {c : Fin m → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hc : IsBandFamily I c) {S : Set M} (hS : IsCompact S) {θ : M → ℝ} (hθ : ContinuousOn θ S)
    (hθp : ∀ q ∈ S, Circle.exp (θ q) = p q) (hbc : RunsAlong S b c) (hcb : RunsAlong S c b)
    {K : Type*} [Fintype K] (ι : K → Fin n) (lo hi : K → ℝ)
    (hpre : ∀ i s, b i (s, 0) ∈ S ↔ ∃ k, ι k = i ∧ ∃ r : ℤ, lo k + r ≤ s ∧ s ≤ hi k + r)
    {d : Fin n → ℤ} {e : Fin m → ℤ} (hd : ∀ i, HasDegree (fun s => p (b i (s, 0))) (d i))
    (he : ∀ j, HasDegree (fun s => p (c j (s, 0))) (e j)) : ∑ i, d i = ∑ j, e j := by
  classical
  have hbl : ∀ i, Continuous fun u : ℝ => b i (u, 0) := fun i =>
    (hb.1 i).continuous.comp (Continuous.prodMk_left 0)
  have hcl : ∀ j, Continuous fun u : ℝ => c j (u, 0) := fun j =>
    (hc.1 j).continuous.comp (Continuous.prodMk_left 0)
  have hcz : ∀ j u (r : ℤ), c j (u + r, 0) = c j (u, 0) := fun j u r => by
    simpa using (show Function.Periodic (fun u : ℝ => c j (u, 0)) 1
      from fun u => hc.2.1 j u 0).int_mul r u
  have hbz : ∀ i u (r : ℤ), b i (u + r, 0) = b i (u, 0) := fun i u r => by
    simpa using (show Function.Periodic (fun u : ℝ => b i (u, 0)) 1
      from fun u => hb.2.1 i u 0).int_mul r u
  -- the marks of the parameters
  set B : Finset ℝ := {0, 1} ∪ (Finset.univ.image fun k => Int.fract (lo k)) ∪
    Finset.univ.image fun k => Int.fract (hi k) with hB
  have h0B : (0 : ℝ) ∈ B := by simp [hB]
  have h1B : (1 : ℝ) ∈ B := by simp [hB]
  have hB01 : ∀ y ∈ B, y ∈ Icc (0 : ℝ) 1 := fun y hy => by
    simp only [hB, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hy
    rcases hy with ((rfl | rfl) | ⟨k, rfl⟩) | ⟨k, rfl⟩
    · simp
    · simp
    · exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  let nx : ℝ → ℝ := fun x =>
    if h : (B.filter fun y => x < y).Nonempty then (B.filter fun y => x < y).min' h else 1
  have hnx : ∀ x, x < 1 → x < nx x ∧ nx x ∈ B ∧ ∀ y ∈ B, x < y → nx x ≤ y := by
    intro x hx
    have hne : (B.filter fun y => x < y).Nonempty := ⟨1, Finset.mem_filter.2 ⟨h1B, hx⟩⟩
    have hm := Finset.mem_filter.1 (Finset.min'_mem _ hne)
    simp only [nx, dif_pos hne]
    exact ⟨hm.2, hm.1, fun y hy hxy => Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hy, hxy⟩)⟩
  have hgap : ∀ s ∈ Icc (0 : ℝ) 1, s ∉ B → ∃ x ∈ B, x < 1 ∧ x < s ∧ s < nx x := by
    intro s hs hsB
    have hne : (B.filter fun y => y < s).Nonempty :=
      ⟨0, Finset.mem_filter.2 ⟨h0B, hs.1.lt_of_ne fun h => hsB (h ▸ h0B)⟩⟩
    have hm := Finset.mem_filter.1 (Finset.max'_mem _ hne)
    set x := (B.filter fun y => y < s).max' hne
    have hx1 : x < 1 := hm.2.trans_le hs.2
    refine ⟨x, hm.1, hx1, hm.2, lt_of_not_ge fun hle => ?_⟩
    rcases hle.lt_or_eq with hlt | heq
    · have hle' : nx x ≤ x := Finset.le_max' (B.filter fun y => y < s) _
        (Finset.mem_filter.2 ⟨(hnx x hx1).2.1, hlt⟩)
      linarith [(hnx x hx1).1]
    · exact hsB (heq ▸ (hnx x hx1).2.1)
  -- membership in `S` is constant on a gap
  have hconst : ∀ i x, x ∈ B → x < 1 → ∀ u ∈ Ioo x (nx x), ∀ v ∈ Ioo x (nx x),
      b i (u, 0) ∈ S → b i (v, 0) ∈ S := by
    intro i x hxB hx u hu v hv hmem
    obtain ⟨k, hk, r, h1, h2⟩ := (hpre i u).1 hmem
    have hno : ∀ w, w ∈ Ioo x (nx x) → Int.fract w ∈ B → False := by
      intro w hw hwB
      have hw0 : Int.fract w = w := Int.fract_eq_self.2
        ⟨by linarith [(hB01 x hxB).1, hw.1], by linarith [(hB01 _ (hnx x hx).2.1).2, hw.2]⟩
      rw [hw0] at hwB
      linarith [(hnx x hx).2.2 w hwB hw.1, hw.2]
    refine (hpre i v).2 ⟨k, hk, r, ?_, ?_⟩
    · by_contra hlt
      refine hno (lo k + r) ⟨hv.1.trans (not_le.1 hlt), h1.trans_lt hu.2⟩ ?_
      rw [Int.fract_add_intCast]
      simp [hB]
    · by_contra hlt
      refine hno (hi k + r) ⟨hu.1.trans_le h2, (not_le.1 hlt).trans hv.2⟩ ?_
      rw [Int.fract_add_intCast]
      simp [hB]
  -- the marked points are added to `S`
  set F : Set M := (fun q : Fin n × ℝ => b q.1 (q.2, 0)) '' (univ ×ˢ (B : Set ℝ)) \ S with hF
  have hFfin : F.Finite := ((finite_univ.prod B.finite_toSet).image _).sdiff
  set S' : Set M := S ∪ F with hS'
  let θ' : M → ℝ := fun q => if q ∈ S then θ q else Complex.arg (p q : ℂ)
  have hθ'p : ∀ q ∈ S', Circle.exp (θ' q) = p q := fun q _ => by
    by_cases hq : q ∈ S
    · simp [θ', hq, hθp q hq]
    · simp [θ', hq, Circle.exp_arg]
  have hθ' : ContinuousOn θ' S' := by
    refine ContinuousOn.union_of_isClosed (hθ.congr fun q hq => by simp [θ', hq]) ?_
      hS.isClosed hFfin.isClosed
    exact hFfin.continuousOn _
  have hS'c : IsClosed S' := hS.isClosed.union hFfin.isClosed
  have hmark : ∀ i, ∀ x ∈ B, b i (x, 0) ∈ S' := fun i x hx => by
    by_cases h : b i (x, 0) ∈ S
    · exact Or.inl h
    · exact Or.inr ⟨⟨(i, x), ⟨mem_univ _, hx⟩, rfl⟩, h⟩
  -- the gaps outside `S`
  let Γ := {q : Fin n × B // (q.2 : ℝ) < 1 ∧
    b q.1 (((q.2 : ℝ) + nx q.2) / 2, 0) ∉ S}
  let gi : Γ → Fin n := fun g => g.1.1
  let gx : Γ → ℝ := fun g => (g.1.2 : ℝ)
  let gy : Γ → ℝ := fun g => nx g.1.2
  have hgB : ∀ g, gx g ∈ B := fun g => g.1.2.2
  have hg01 : ∀ g, 0 ≤ gx g ∧ gx g < gy g ∧ gy g ≤ 1 := fun g =>
    ⟨(hB01 _ (hgB g)).1, (hnx _ g.2.1).1, (hB01 _ (hnx _ g.2.1).2.1).2⟩
  have hgS' : ∀ g, ∀ u ∈ Ioo (gx g) (gy g), b (gi g) (u, 0) ∉ S' := by
    intro g u hu
    rintro (h | ⟨⟨⟨i, w⟩, ⟨-, hw⟩, hwe⟩, -⟩)
    · exact g.2.2 (hconst _ _ (hgB g) g.2.1 u hu _ ⟨by linarith [(hg01 g).2.1],
        by linarith [(hg01 g).2.1]⟩ h)
    · obtain ⟨-, r, hr⟩ := IsBandFamily.eq_of_centre_eq hb hwe
      have hw01 := hB01 _ hw
      have hr0 : |(r : ℝ)| < 1 := by
        rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hw01.1, hw01.2, hg01 g]
      rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hr0
      rw [hr0, Int.cast_zero, add_zero] at hr
      subst hr
      linarith [(hnx _ g.2.1).2.2 _ hw hu.1, hu.2]
  have hguniq : ∀ g g', gi g = gi g' → ∀ u, u ∈ Ioo (gx g) (gy g) → u ∈ Ioo (gx g') (gy g') →
      g = g' := by
    intro g g' hi u hu hu'
    have hx : gx g = gx g' := by
      rcases lt_trichotomy (gx g) (gx g') with h | h | h
      · linarith [(hnx _ g.2.1).2.2 _ (hgB g') h, hu.2, hu'.1]
      · exact h
      · linarith [(hnx _ g'.2.1).2.2 _ (hgB g) h, hu'.2, hu.1]
    exact Subtype.ext (Prod.ext hi (Subtype.ext hx))
  have hbcover : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, b i (s, 0) ∈ S' ∨
      ∃ g, gi g = i ∧ s ∈ Ioo (gx g) (gy g) := by
    intro i s hs
    by_cases hsB : s ∈ B
    · exact Or.inl (hmark i s hsB)
    obtain ⟨x, hxB, hx, h1, h2⟩ := hgap s hs hsB
    by_cases hm : b i ((x + nx x) / 2, 0) ∈ S
    · exact Or.inl (Or.inl (hconst i x hxB hx _ ⟨by linarith, by linarith⟩ s ⟨h1, h2⟩ hm))
    · exact Or.inr ⟨⟨(i, ⟨x, hxB⟩), hx, hm⟩, rfl, h1, h2⟩
  -- the gaps on the other family
  have hrun : ∀ g : Γ, ∃ (j : Fin m) (φ : ℝ → ℝ), Continuous φ ∧
      StrictMonoOn φ (Icc (gx g) (gy g)) ∧
      (∀ u, c j (φ u, 0) = b (gi g) (max (gx g) (min (gy g) u), 0)) ∧
      φ (gy g) ≤ φ (gx g) + 1 := fun g =>
    exists_reparam_of_runsAlong hb hc hbc (gi g) (hg01 g).2.1 (by linarith [hg01 g])
      fun u hu h => hgS' g u hu (Or.inl h)
  choose J φ hφc hφm hφe hφlen using hrun
  have hclamp : ∀ g, ∀ u ∈ Icc (gx g) (gy g), c (J g) (φ g u, 0) = b (gi g) (u, 0) :=
    fun g u hu => by rw [hφe, min_eq_right hu.2, max_eq_right hu.1]
  -- every point of the second family off `S'` is in the image of a gap
  have hccover : ∀ j s, c j (s, 0) ∉ S' → ∃ g, J g = j ∧ ∃ r : ℤ,
      s + r ∈ Ioo (φ g (gx g)) (φ g (gy g)) := by
    intro j s hs
    obtain ⟨i, ε, ρ, hε, -, hρ⟩ := hcb j s fun h => hs (Or.inl h)
    have hiu : b i (Int.fract (ρ s), 0) = c j (s, 0) := by
      rw [← hρ s ⟨by linarith, by linarith⟩, Int.fract, sub_eq_add_neg, ← Int.cast_neg, hbz]
    obtain ⟨g, hg, hu⟩ := (hbcover i _ ⟨Int.fract_nonneg (ρ s), (Int.fract_lt_one _).le⟩).resolve_left
      (by rwa [hiu])
    have h1 := hclamp g _ (Ioo_subset_Icc_self hu)
    rw [hg, hiu] at h1
    obtain ⟨hj, r, hr⟩ := IsBandFamily.eq_of_centre_eq hc h1.symm
    refine ⟨g, hj.symm, r, ?_⟩
    rw [← hr]
    exact ⟨hφm g (left_mem_Icc.2 (hg01 g).2.1.le) (Ioo_subset_Icc_self hu) hu.1,
      hφm g (Ioo_subset_Icc_self hu) (right_mem_Icc.2 (hg01 g).2.1.le) hu.2⟩
  have hend : ∀ g, c (J g) (φ g (gx g), 0) ∈ S' ∧ c (J g) (φ g (gy g), 0) ∈ S' := fun g => by
    rw [hclamp g _ (left_mem_Icc.2 (hg01 g).2.1.le), hclamp g _ (right_mem_Icc.2 (hg01 g).2.1.le)]
    exact ⟨hmark _ _ (hgB g), hmark _ _ (hnx _ g.2.1).2.1⟩
  have hstart : ∀ j, ∃ t, c j (t, 0) ∈ S' := by
    intro j
    by_cases h : c j (0, 0) ∈ S'
    · exact ⟨0, h⟩
    · obtain ⟨g, rfl, -⟩ := hccover j 0 h
      exact ⟨_, (hend g).1⟩
  choose t ht using hstart
  -- one extension of the lift to all centre lines
  set X : Set M := (⋃ i, (fun u : ℝ => b i (u, 0)) '' Icc 0 1) ∪
    ⋃ j, (fun u : ℝ => c j (u, 0)) '' Icc 0 1 with hX
  have hXc : IsCompact X := (isCompact_iUnion fun i => isCompact_Icc.image (hbl i)).union
    (isCompact_iUnion fun j => isCompact_Icc.image (hcl j))
  have hbX : ∀ i u, b i (u, 0) ∈ X := fun i u =>
    Or.inl (mem_iUnion.2 ⟨i, Int.fract u, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by
      show b i (Int.fract u, 0) = _
      rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, hbz]⟩)
  have hcX : ∀ j u, c j (u, 0) ∈ X := fun j u =>
    Or.inr (mem_iUnion.2 ⟨j, Int.fract u, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, by
      show c j (Int.fract u, 0) = _
      rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, hcz]⟩)
  have := isCompact_iff_compactSpace.1 hXc
  obtain ⟨Θ, hΘ⟩ := ContinuousMap.exists_restrict_eq (Y := ℝ)
    (s := ((Subtype.val : X → M) ⁻¹' S')) (hS'c.preimage continuous_subtype_val)
    ⟨fun q => θ' (q.1 : M), hθ'.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) fun q => q.2⟩
  have hΘS : ∀ q : X, (q : M) ∈ S' → Θ q = θ' q := fun q hq =>
    DFunLike.congr_fun hΘ (⟨q, hq⟩ : ((Subtype.val : X → M) ⁻¹' S'))
  -- lifts less the extension
  choose L hL hLp hLd using hd
  choose L' hL' hLp' hLe using he
  set ℓ : Fin n → ℝ → ℝ := fun i u => L i u - Θ ⟨_, hbX i u⟩ with hℓ
  set ℓ' : Fin m → ℝ → ℝ := fun j u => L' j u - Θ ⟨_, hcX j u⟩ with hℓ'
  have hℓc : ∀ i, Continuous (ℓ i) := fun i => (hL i).sub (Θ.continuous.comp ((hbl i).subtype_mk _))
  have hℓ'c : ∀ j, Continuous (ℓ' j) := fun j =>
    (hL' j).sub (Θ.continuous.comp ((hcl j).subtype_mk _))
  have hℓS : ∀ i u, b i (u, 0) ∈ S' → ∃ r : ℤ, ℓ i u = r * (2 * π) := fun i u hu => by
    have : Circle.exp (ℓ i u) = 1 := by
      simp [hℓ, Circle.exp_sub, hΘS ⟨_, hbX i u⟩ hu, hLp, hθ'p _ hu]
    exact Circle.exp_eq_one.1 this
  have hℓ'S : ∀ j u, c j (u, 0) ∈ S' → ∃ r : ℤ, ℓ' j u = r * (2 * π) := fun j u hu => by
    have : Circle.exp (ℓ' j u) = 1 := by
      simp [hℓ', Circle.exp_sub, hΘS ⟨_, hcX j u⟩ hu, hLp', hθ'p _ hu]
    exact Circle.exp_eq_one.1 this
  have hℓper : ∀ i u, ℓ i (u + 1) = ℓ i u + d i * (2 * π) := fun i u => by
    have h : (⟨_, hbX i (u + 1)⟩ : X) = ⟨_, hbX i u⟩ := Subtype.ext (hb.2.1 i u 0)
    simp only [hℓ, hLd i u, h]
    ring
  have hℓ'per : ∀ j u, ℓ' j (u + 1) = ℓ' j u + e j * (2 * π) := fun j u => by
    have h : (⟨_, hcX j (u + 1)⟩ : X) = ⟨_, hcX j u⟩ := Subtype.ext (hc.2.1 j u 0)
    simp only [hℓ', hLe j u, h]
    ring
  -- each gap grows alike on both families
  have hgrow : ∀ g, ℓ' (J g) (φ g (gy g)) - ℓ' (J g) (φ g (gx g)) =
      ℓ (gi g) (gy g) - ℓ (gi g) (gx g) := by
    intro g
    obtain ⟨r, hr⟩ := exists_int_lift_eq (L := fun u => L' (J g) (φ g u))
      (L' := fun u => L (gi g) (max (gx g) (min (gy g) u))) ((hL' _).comp (hφc g))
      ((hL _).comp (continuous_const.max (continuous_const.min continuous_id)))
      (fun u => (hLp' _ _).trans ((congrArg p (hφe g u)).trans (hLp _ _).symm)) 0
    have hxy := (hg01 g).2.1
    have h1 := hr (gx g)
    have h2 := hr (gy g)
    rw [min_eq_right hxy.le, max_eq_right le_rfl] at h1
    rw [min_eq_right le_rfl, max_eq_right hxy.le] at h2
    have h3 : (⟨_, hcX (J g) (φ g (gx g))⟩ : X) = ⟨_, hbX (gi g) (gx g)⟩ :=
      Subtype.ext (hclamp g _ (left_mem_Icc.2 hxy.le))
    have h4 : (⟨_, hcX (J g) (φ g (gy g))⟩ : X) = ⟨_, hbX (gi g) (gy g)⟩ :=
      Subtype.ext (hclamp g _ (right_mem_Icc.2 hxy.le))
    simp only [hℓ, hℓ', h1, h2, h3, h4]
    ring
  -- the first family
  have hbsum : ∀ i, (d i : ℝ) * (2 * π) =
      ∑ g : {g : Γ // gi g = i}, (ℓ i (gy g.1) - ℓ i (gx g.1)) := by
    intro i
    rw [← sub_eq_sum_gaps (hℓc i) (t := 0) (fun g : {g : Γ // gi g = i} => gx g.1)
      (fun g => gy g.1) (fun g => (hg01 g.1).2.1)
      (fun g g' u hu hu' => Subtype.ext (hguniq _ _ (g.2.trans g'.2.symm) u hu hu'))
      (fun g => Ioo_subset_Ioo (hg01 g.1).1 (by linarith [(hg01 g.1).2.2])) ?_, hℓper]
    · ring
    · intro s hs
      rw [zero_add] at hs
      rcases hbcover i s hs with h | ⟨g, hg, hu⟩
      · exact Or.inr (hℓS i s h)
      · exact Or.inl ⟨⟨g, hg⟩, hu⟩
  -- the second family, every gap moved into the period which begins at the start
  have hcsum : ∀ j, (e j : ℝ) * (2 * π) =
      ∑ g : {g : Γ // J g = j}, (ℓ (gi g.1) (gy g.1) - ℓ (gi g.1) (gx g.1)) := by
    intro j
    set N : Γ → ℤ := fun g => ⌊φ g (gx g) - t j⌋ with hN
    have hlt : ∀ g, φ g (gx g) < φ g (gy g) := fun g =>
      hφm g (left_mem_Icc.2 (hg01 g).2.1.le) (right_mem_Icc.2 (hg01 g).2.1.le) (hg01 g).2.1
    have hinside : ∀ g : {g : Γ // J g = j}, ∀ s ∈ Ioo (φ g.1 (gx g.1) - N g.1) (φ g.1 (gy g.1) - N g.1),
        ∃ u ∈ Ioo (gx g.1) (gy g.1), φ g.1 u = s + N g.1 ∧ b (gi g.1) (u, 0) = c j (s, 0) := by
      intro g s hs
      obtain ⟨u, hu, hφu⟩ := intermediate_value_Ioo (hg01 g.1).2.1.le (hφc g.1).continuousOn
        (show s + N g.1 ∈ Ioo (φ g.1 (gx g.1)) (φ g.1 (gy g.1)) from
          ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      refine ⟨u, hu, hφu, ?_⟩
      rw [← hclamp g.1 u (Ioo_subset_Icc_self hu), g.2, hφu, hcz]
    have hmem : ∀ g : {g : Γ // J g = j},
        t j ≤ φ g.1 (gx g.1) - N g.1 ∧ φ g.1 (gy g.1) - N g.1 ≤ t j + 1 := by
      intro g
      have h1 := Int.floor_le (φ g.1 (gx g.1) - t j)
      have h2 := Int.lt_floor_add_one (φ g.1 (gx g.1) - t j)
      refine ⟨by simp only [hN]; linarith, ?_⟩
      by_contra hgt
      obtain ⟨u, hu, -, hbu⟩ := hinside g (t j + 1)
        ⟨by simp only [hN]; linarith, not_le.1 hgt⟩
      refine hgS' g.1 u hu ?_
      rw [hbu, hc.2.1]
      exact ht j
    have hstep : ∀ (g : Γ), J g = j → ∀ (r : ℤ) u, ℓ' j (u + r) = ℓ' j u + r * ((e j : ℝ) * (2 * π)) := by
      intro g _ r u
      have hf : Function.Periodic (fun u => ℓ' j u - u * ((e j : ℝ) * (2 * π))) 1 := fun u => by
        simp only [hℓ'per]
        ring
      have := hf.int_mul r u
      simp only [mul_one] at this
      linarith
    have hsum := sub_eq_sum_gaps (hℓ'c j) (t := t j)
      (fun g : {g : Γ // J g = j} => φ g.1 (gx g.1) - N g.1)
      (fun g => φ g.1 (gy g.1) - N g.1) (fun g => by linarith [hlt g.1]) ?_
      (fun g => Ioo_subset_Ioo (hmem g).1 (hmem g).2) ?_
    · rw [hℓ'per, add_sub_cancel_left] at hsum
      rw [hsum]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hg := hgrow g.1
      rw [g.2] at hg
      rw [← hg]
      simp only [sub_eq_add_neg, ← Int.cast_neg, hstep g.1 g.2]
      ring
    · intro g g' s hs hs'
      obtain ⟨u, hu, -, hbu⟩ := hinside g s hs
      obtain ⟨u', hu', -, hbu'⟩ := hinside g' s hs'
      obtain ⟨hii, r, hr⟩ := IsBandFamily.eq_of_centre_eq hb (hbu.trans hbu'.symm)
      have hr0 : |(r : ℝ)| < 1 := by
        rw [abs_lt]; constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2, hg01 g.1, hg01 g'.1]
      rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hr0
      rw [hr0, Int.cast_zero, add_zero] at hr
      subst hr
      exact Subtype.ext (hguniq _ _ hii _ hu hu')
    · intro s hs
      by_cases hsS : c j (s, 0) ∈ S'
      · exact Or.inr (hℓ'S j s hsS)
      · obtain ⟨g, hg, r, hr⟩ := hccover j s hsS
        refine Or.inl ⟨⟨g, hg⟩, ?_⟩
        have hs' : t j < s ∧ s < t j + 1 := by
          refine ⟨hs.1.lt_of_ne fun h => hsS (h ▸ ht j), hs.2.lt_of_ne fun h => hsS ?_⟩
          rw [h, hc.2.1]
          exact ht j
        have hm := hmem ⟨g, hg⟩
        have hrN : r = N g := by
          have h1 : |((r - N g : ℤ) : ℝ)| < 1 := by
            push_cast
            rw [abs_lt]; constructor <;> linarith [hr.1, hr.2, hm.1, hm.2]
          rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at h1
          omega
        exact ⟨by linarith [hr.1, congrArg (fun k : ℤ => (k : ℝ)) hrN],
          by linarith [hr.2, congrArg (fun k : ℤ => (k : ℝ)) hrN]⟩
  have key : ((∑ i, d i : ℤ) : ℝ) * (2 * π) = ((∑ j, e j : ℤ) : ℝ) * (2 * π) := by
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_congr rfl fun i _ => hbsum i,
      Finset.sum_congr rfl fun j _ => hcsum j,
      Fintype.sum_fiberwise (fun g => J g) fun g => ℓ (gi g) (gy g) - ℓ (gi g) (gx g)]
    rw [← Fintype.sum_fiberwise (fun g => gi g) fun g => ℓ (gi g) (gy g) - ℓ (gi g) (gx g)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by rw [g.2]
  exact_mod_cast mul_right_cancel₀ (by positivity) key

end Homfly

end
