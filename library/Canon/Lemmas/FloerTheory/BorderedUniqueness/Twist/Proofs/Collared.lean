/-
Collared nice diagrams from tame ones.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingConnected
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Collar
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Proofs.CarriedDiagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Proofs.TameCut
import Canon.Lemmas.Topology.SphereCone

/-!
# Collars from tame diagrams

In a tame compression body the middle discs of the slabs, turned to the parametrisations of their
rims, and the product over the axes cut the body into a ball.  The product over a strip about the
vertical axis, narrow enough to miss the slabs, is a collar of the first annulus.  So a nice
diagram carried to a tame one gives a collared diagram.

## Main results

* `FloerTheory.BorderedUniqueness.IsTameCompressionBody.exists_cut`: discs, annuli and the collar.
* `FloerTheory.BorderedUniqueness.hasCollaredDiagram_of_isTameDiagram`: **the collared diagram**.
-/

open Set Metric Topology BorderedFloer HeegaardFloer
open scoped Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- Shifting along an axis by an integer is a lattice translation. -/
private theorem exists_axisPoint_add (s : Fin 2) (t : ℝ) (n : ℤ) :
    ∃ i j : ℤ, axisPoint s (t + n) = axisPoint s t + ((i : ℝ), (j : ℝ)) := by
  fin_cases s
  · exact ⟨0, n, by simp [axisPoint]⟩
  · exact ⟨n, 0, by simp [axisPoint]⟩

/-- The turn of the base point. -/
private theorem circleTurn_one : circleTurn 1 = 0 := by
  simp [circleTurn]

/-- A point whose turn is an integer is the base point. -/
private theorem eq_one_of_circleTurn {u : Circle} {i : ℤ} (h : circleTurn u = i) : u = 1 :=
  eq_of_circleTurn_eq (i := i) (by rw [circleTurn_one, zero_add, h])

namespace IsTameCompressionBody

variable {M : Type*} [TopologicalSpace M] [T2Space M] {bd : Set M} {φ : ℝ × ℝ → M} {g : ℕ}
  {C U : Set M} {a : Fin g → Circle → M} {l : Fin 2 → Circle → M}
  {e : Fin g → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → M} {P : (ℝ × ℝ) × ℝ → M}
  (hB : IsTameCompressionBody bd φ C U a l e P)

include hB

omit [T2Space M] in
/-- The middle disc of a slab turned to the parametrisation of its rim. -/
theorem exists_disc {i : Fin g} (hai : IsEmbedding (a i)) :
    ∃ D : closedBall (0 : ℂ) 1 → M, IsEmbedding D ∧
      range D = e i '' {w | (w.2 : ℝ) = 0} ∧ (∀ z, D z ∈ U ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D z = a i u := by
  set mid : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  set F : sphere (0 : ℂ) 1 → M := fun z => e i (⟨z, sphere_subset_closedBall z.2⟩, mid)
  have hF : IsEmbedding F := (hB.slab_isEmbedding i).1.comp
    ((isEmbedding_prodMkLeft mid).comp
      (IsEmbedding.inclusion (sphere_subset_closedBall : sphere (0 : ℂ) 1 ⊆ closedBall 0 1)))
  have hex : ∀ v : sphere (0 : ℂ) 1, ∃ z, F z = a i ⟨v.1, v.2⟩ := fun v => by
    obtain ⟨⟨z, r⟩, ⟨hz, hr⟩, he⟩ := (hB.slab_rim i).ge (mem_range_self (⟨v.1, v.2⟩ : Circle))
    obtain rfl : r = mid := Subtype.ext hr
    exact ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, he⟩
  choose k hk using hex
  have hkc : Continuous k := hF.isInducing.continuous_iff.2
    ((hai.continuous.comp (continuous_subtype_val.subtype_mk _)).congr fun v => (hk v).symm)
  have hkb : Function.Bijective k := by
    refine ⟨fun v v' h => Subtype.ext
      (congrArg (Subtype.val : Circle → ℂ) (hai.injective ((hk v).symm.trans (h ▸ hk v')))),
      fun z => ?_⟩
    obtain ⟨u, hu⟩ := (hB.slab_rim i).le ⟨(⟨z, sphere_subset_closedBall z.2⟩, mid),
      ⟨mem_sphere_zero_iff_norm.1 z.2, rfl⟩, rfl⟩
    exact ⟨⟨u.1, u.2⟩, hF.injective ((hk _).trans hu)⟩
  let kh : sphere (0 : ℂ) 1 ≃ₜ sphere (0 : ℂ) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k hkb) hkc
  set ω := Homeomorph.SphereCone.coneHomeomorph kh
  refine ⟨fun z => e i (ω z, mid),
    (hB.slab_isEmbedding i).1.comp ((isEmbedding_prodMkLeft mid).comp ω.isEmbedding),
    subset_antisymm (range_subset_iff.2 fun z => ⟨_, rfl, rfl⟩) ?_, fun z => ?_, fun z u hz => ?_⟩
  · rintro _ ⟨⟨z, r⟩, hr, rfl⟩
    obtain rfl : r = mid := Subtype.ext hr
    exact ⟨ω.symm z, by simp⟩
  · rw [hB.slab_mem_iff, Homeomorph.SphereCone.coneHomeomorph_apply,
      Homeomorph.SphereCone.norm_cone]
  · have hu : ‖(z : ℂ)‖ = 1 := hz ▸ Circle.norm_coe u
    have hωz : (ω z : ℂ) = k ⟨z, mem_sphere_zero_iff_norm.2 hu⟩ :=
      Homeomorph.SphereCone.cone_of_norm_eq_one _ hu
    rw [show u = ⟨z, mem_sphere_zero_iff_norm.2 hu⟩ from Subtype.ext hz.symm,
      ← hk ⟨z, mem_sphere_zero_iff_norm.2 hu⟩]
    exact congrArg (e i) (Prod.ext (Subtype.ext hωz) rfl)

variable (hφ : IsBorderedStructure bd φ)

include hφ

/-- **The discs, the annuli and the collar of the first one.** -/
theorem exists_cut (hU : IsClosed U) (ha : ∀ i, IsEmbedding (a i)) :
    ∃ (D : Fin g → closedBall (0 : ℂ) 1 → M) (G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M) (c : ℝ),
      (∀ i, IsEmbedding (D i) ∧ range (D i) ⊆ C ∧ Disjoint (range (D i)) bd ∧
        (∀ z : closedBall (0 : ℂ) 1, D i z ∈ U ↔ ‖(z : ℂ)‖ = 1) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → D i z = a i u) ∧
      (Pairwise fun i i' => Disjoint (range (D i)) (range (D i'))) ∧
      (∀ i s, Disjoint (range (D i)) (range (G s))) ∧
      (∀ s, IsEmbedding (G s) ∧ range (G s) ⊆ C ∧ (∀ u r, G s (u, r) ∈ U ↔ r = 0) ∧
        (∀ u r, G s (u, r) ∈ bd ↔ r = 1) ∧ (∀ u, G s (u, 0) = l s u) ∧
        ∀ t : ℝ, G s (Circle.exp (2 * π * t), 1) = φ (axisPoint s t)) ∧
      (∀ x y, G 0 x = G 1 y ↔ x.1 = 1 ∧ y.1 = 1 ∧ x.2 = y.2) ∧
      Nonempty (↥(C \ (U ∪ bd ∪ (⋃ i, range (D i)) ∪ ⋃ s, range (G s))) ≃ₜ
        ball (0 : ℂ × ℝ) 1) ∧
      Nonempty (AnnulusCollar bd φ C U D G c) := by
  choose D hDe hDr hDU hDa using fun i => hB.exists_disc (ha i)
  have hDs : ∀ i, range (D i) ⊆ range (e i) := fun i => hDr i ▸ image_subset_range _ _
  obtain ⟨c, hc0, hc1, hcs⟩ := hB.exists_width hφ
  have hI : ∀ r : Icc (0 : ℝ) 1, (1 : ℝ) - r ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨sub_nonneg.2 r.2.2, sub_le_self _ r.2.1⟩
  set G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M := fun s p =>
    P (axisPoint s (circleTurn p.1), 1 - (p.2 : ℝ)) with hGdef
  set W : Circle × Icc (-1 : ℝ) 1 × Icc (0 : ℝ) 1 → M := fun p =>
    P ((c * p.2.1, circleTurn p.1), 1 - (p.2.2 : ℝ)) with hWdef
  have hGD : ∀ i s, Disjoint (range (D i)) (range (G s)) := fun i s => by
    refine disjoint_left.2 fun y hy ⟨p, hp⟩ => ?_
    exact hB.prod_axis_notMem_slab s _ (hI p.2) i (hp.symm ▸ hDs i hy)
  have hWn : ∀ p i, W p ∉ range (e i) := fun p i => hcs _ _ (by
    show |c * (p.2.1 : ℝ)| ≤ c
    rw [abs_mul, abs_of_pos hc0]
    exact mul_le_of_le_one_right hc0.le (abs_le.2 p.2.1.2)) (hI _) i
  have hG1 : ∀ s u, G s (u, 1) = φ (axisPoint s (circleTurn u)) := fun s u => by
    rw [← hB.apply_zero]
    simp [hGdef]
  have hGt : ∀ s (t : ℝ), G s (Circle.exp (2 * π * t), 1) = φ (axisPoint s t) := fun s t => by
    obtain ⟨n, hn⟩ := exists_circleTurn_exp t
    rw [hG1, hn, hφ.apply_eq_iff]
    exact exists_axisPoint_add s t n
  have hWc : Continuous W := by
    let F : ℝ × (Icc (-1 : ℝ) 1 × Icc (0 : ℝ) 1) → M := fun p =>
      P ((c * p.2.1, p.1), 1 - (p.2.2 : ℝ))
    exact continuous_comp_circleTurn (F := F)
      (hB.continuousOn.comp_continuous (by fun_prop) fun p => mk_mem_prod (mem_univ _) (hI _))
      fun t n x => (hB.prod_eq_iff hφ (hI _) (hI _)).2 ⟨rfl, 0, n, by ext <;> simp⟩
  have hGc : ∀ s, Continuous (G s) := fun s => by
    let F : ℝ × Icc (0 : ℝ) 1 → M := fun p => P (axisPoint s p.1, 1 - (p.2 : ℝ))
    have hax : Continuous (axisPoint s) := by
      fin_cases s
      · exact continuous_const.prodMk continuous_id
      · exact continuous_id.prodMk continuous_const
    exact continuous_comp_circleTurn (F := F)
      (hB.continuousOn.comp_continuous
        ((hax.comp continuous_fst).prodMk (continuous_const.sub
          (continuous_subtype_val.comp continuous_snd))) fun p => mk_mem_prod (mem_univ _) (hI _))
      fun t n x => (hB.prod_eq_iff hφ (hI _) (hI _)).2 ⟨rfl, exists_axisPoint_add s t n⟩
  have hGi : ∀ s, Function.Injective (G s) := fun s ⟨u, r⟩ ⟨u', r'⟩ he => by
    obtain ⟨hr, i, j, hij⟩ := (hB.prod_eq_iff hφ (hI r) (hI r')).1 he
    refine Prod.ext ?_ (Subtype.ext (sub_right_inj.1 hr))
    fin_cases s
    · exact eq_of_circleTurn_eq (i := j) (by simpa [axisPoint] using congrArg Prod.snd hij)
    · exact eq_of_circleTurn_eq (i := i) (by simpa [axisPoint] using congrArg Prod.fst hij)
  have hWi : Function.Injective W := fun ⟨u, x, r⟩ ⟨u', x', r'⟩ he => by
    obtain ⟨hr, i, j, hij⟩ := (hB.prod_eq_iff hφ (hI r) (hI r')).1 he
    have hx : c * (x : ℝ) = c * x' + i := congrArg Prod.fst hij
    have h1 : ((-1 : ℤ) : ℝ) < i := by push_cast; nlinarith [x.2.1, x'.2.2]
    have h2 : (i : ℝ) < (1 : ℤ) := by push_cast; nlinarith [x.2.2, x'.2.1]
    obtain rfl : i = 0 := by
      have h1' := Int.cast_lt.1 h1
      have h2' := Int.cast_lt.1 h2
      omega
    exact Prod.ext (eq_of_circleTurn_eq (i := j) (congrArg Prod.snd hij))
      (Prod.ext (Subtype.ext (mul_left_cancel₀ hc0.ne' (by simpa using hx)))
        (Subtype.ext (sub_right_inj.1 hr)))
  have hGU : ∀ s u r, G s (u, r) ∈ U ↔ r = 0 := fun s u r => by
    rw [hGdef, hB.prod_mem_upper_iff (hI r), ← Icc.coe_eq_zero]
    refine ⟨fun h => by linarith [h.1], fun h => ⟨by rw [h, sub_zero], fun i w hw =>
      absurd ⟨w, hw⟩ (hB.prod_axis_notMem_slab s _ (hI r) i)⟩⟩
  have hrange : ∀ s, range (G s) = P '' (range (axisPoint s) ×ˢ Icc (0 : ℝ) 1) := fun s => by
    refine subset_antisymm (range_subset_iff.2 fun p =>
      mem_image_of_mem P (mk_mem_prod (mem_range_self _) (hI _))) ?_
    rintro _ ⟨⟨_, r⟩, ⟨⟨t, rfl⟩, hr⟩, rfl⟩
    obtain ⟨n, hn⟩ := exists_circleTurn_exp t
    refine ⟨(Circle.exp (2 * π * t), ⟨1 - r, sub_nonneg.2 hr.2, sub_le_self _ hr.1⟩), ?_⟩
    show P (axisPoint s (circleTurn _), 1 - (1 - r)) = _
    rw [hn, sub_sub_cancel]
    exact (hB.prod_eq_iff hφ hr hr).2 ⟨rfl, exists_axisPoint_add s t n⟩
  refine ⟨D, G, c, fun i => ⟨hDe i, (hDs i).trans fun y hy => ((hB.slab_isEmbedding i).2 hy).1,
    disjoint_left.2 fun y hy => ((hB.slab_isEmbedding i).2 (hDs i hy)).2, hDU i, hDa i⟩,
    fun i j hij => (hB.slab_disjoint hij).mono (hDs i) (hDs j), hGD,
    fun s => ⟨((hGc s).isClosedEmbedding (hGi s)).isEmbedding, ?_, hGU s, fun u r => ?_,
      fun u => ?_, hGt s⟩, fun x y => ?_, ?_, ⟨?_⟩⟩
  · exact range_subset_iff.2 fun p => hB.prod_mem _ (hI _)
  · rw [hGdef, hB.prod_mem_boundary_iff hφ (hI r), ← Icc.coe_eq_one, sub_eq_zero, eq_comm]
  · show P (axisPoint s (circleTurn u), 1 - 0) = l s u
    rw [sub_zero, hB.apply_axis, exp_circleTurn]
  · refine (hB.prod_eq_iff hφ (hI _) (hI _)).trans ⟨fun ⟨hr, i, j, hij⟩ => ⟨?_, ?_, ?_⟩, ?_⟩
    · exact eq_one_of_circleTurn (i := j) (by simpa [axisPoint] using congrArg Prod.snd hij)
    · refine eq_one_of_circleTurn (i := -i) ?_
      have := congrArg Prod.fst hij
      simp only [axisPoint] at this
      norm_num at this
      push_cast
      linarith
    · exact Subtype.ext (sub_right_inj.1 hr)
    · rintro ⟨hx, hy, hr⟩
      exact ⟨by rw [hr], 0, 0, by simp [axisPoint, hx, hy, circleTurn_one]⟩
  · show Nonempty (↥(C \ (U ∪ bd ∪ (⋃ i, range (D i)) ∪ ⋃ s, range (G s))) ≃ₜ _)
    rw [iUnion_congr hDr, iUnion_congr hrange]
    exact hB.nonempty_homeomorph_cut hφ hU
  refine
    { toFun := W
      isEmbedding := (hWc.isClosedEmbedding hWi).isEmbedding
      width := ⟨hc0, hc1⟩
      subset := range_subset_iff.2 fun p => hB.prod_mem _ (hI _)
      mem_U_iff := fun p => ?_
      mem_bd_iff := fun p => ?_
      apply_zero := fun u r => ?_
      apply_one := fun x t => ?_
      exists_isOpen := ?_
      disjoint_disc := fun i => disjoint_left.2 fun y ⟨p, hp⟩ hy => hWn p i (hp ▸ hDs i hy)
      meet_one := fun u r p => ?_ }
  · rw [hWdef, hB.prod_mem_upper_iff (hI _)]
    exact ⟨fun h => by linarith [h.1], fun h => ⟨by rw [h, sub_zero], fun i w hw =>
      absurd ⟨w, hw⟩ (hWn p i)⟩⟩
  · rw [hWdef, hB.prod_mem_boundary_iff hφ (hI _), sub_eq_zero, eq_comm]
  · simp [hWdef, hGdef, axisPoint]
  · obtain ⟨n, hn⟩ := exists_circleTurn_exp t
    simp only [hWdef, hn, Icc.coe_one, sub_self, hB.apply_zero, hφ.apply_eq_iff]
    exact ⟨0, n, by simp⟩
  · -- the strip is open in the piece
    set K : Set M := (⋃ i, range (e i)) ∪ P '' ((Icc c (1 - c) ×ˢ Icc 0 1) ×ˢ Icc 0 1)
    have hK : IsClosed K := (isClosed_iUnion_of_finite fun i =>
      (isCompact_range (hB.slab_isEmbedding i).1.continuous).isClosed).union
      (((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).image_of_continuousOn
        (hB.continuousOn.mono (prod_mono (subset_univ _) Subset.rfl))).isClosed
    refine ⟨Kᶜ, hK.isOpen_compl, Subset.antisymm ?_ ?_⟩
    · rintro y ⟨hyK, hyC⟩
      simp only [K, mem_compl_iff, mem_union, not_or, mem_iUnion, not_exists] at hyK
      obtain ⟨⟨x', r⟩, ⟨-, hr⟩, rfl⟩ := hB.image_eq.ge (show y ∈ C \ _ from ⟨hyC, fun hm => by
        obtain ⟨i, w, -, he⟩ := mem_iUnion.1 hm
        exact hyK.1 i ⟨w, he⟩⟩)
      obtain ⟨z, ⟨hz1, hz2⟩, hze⟩ := hB.exists_prod_fract hφ x' hr
      have hout : z.1 ∉ Icc c (1 - c) := fun h =>
        hyK.2 ⟨(z, r), ⟨⟨h, hz2.1, hz2.2.le⟩, hr⟩, hze⟩
      obtain ⟨n, hn⟩ := exists_circleTurn_exp z.2
      obtain ⟨v, i, hv, hvi⟩ : ∃ (v : ℝ) (i : ℤ), v ∈ Ioo (-c) c ∧ z.1 = v + i := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hout
        rcases hout with h | h
        · exact ⟨z.1, 0, ⟨by linarith [hz1.1], h⟩, by simp⟩
        · exact ⟨z.1 - 1, 1, ⟨by linarith, by linarith [hz1.2]⟩, by simp⟩
      have hvc : v / c ∈ Ioo (-1 : ℝ) 1 := by
        rw [mem_Ioo, lt_div_iff₀ hc0, div_lt_iff₀ hc0]
        constructor <;> linarith [hv.1, hv.2]
      refine ⟨(Circle.exp (2 * π * z.2), ⟨v / c, Ioo_subset_Icc_self hvc⟩,
        ⟨1 - r, sub_nonneg.2 hr.2, sub_le_self _ hr.1⟩), hvc, ?_⟩
      show P ((c * (v / c), circleTurn _), 1 - (1 - r)) = _
      rw [← hze, hn, mul_div_cancel₀ _ hc0.ne', sub_sub_cancel]
      exact (hB.prod_eq_iff hφ hr hr).2 ⟨rfl, -i, n, by ext <;> simp [hvi]⟩
    · rintro _ ⟨⟨u, x, r⟩, hx, rfl⟩
      refine ⟨?_, hB.prod_mem _ (hI _)⟩
      rintro (hm | ⟨⟨z, r'⟩, ⟨⟨hz, -⟩, hr'⟩, he⟩)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
        exact hWn _ i hi
      obtain ⟨-, i, j, hij⟩ := (hB.prod_eq_iff hφ hr' (hI r)).1 he
      have hzi : z.1 = c * x + i := congrArg Prod.fst hij
      have hxc : c * (x : ℝ) ∈ Ioo (-c) c :=
        ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
      have h1 : (0 : ℝ) < i := by linarith [hz.1, hxc.2]
      have h2 : (i : ℝ) < 1 := by linarith [hz.2, hxc.1]
      have h1' : 0 < i := by exact_mod_cast h1
      have h2' : i < 1 := by exact_mod_cast h2
      omega
  · refine (hB.prod_eq_iff hφ (hI _) (hI _)).trans ⟨fun ⟨hr, i, j, hij⟩ => ?_, ?_⟩
    · have h1 : circleTurn u = c * p.2.1 + i := by simpa [axisPoint] using congrArg Prod.fst hij
      have h2 : (0 : ℝ) = circleTurn p.1 + j := by simpa [axisPoint] using congrArg Prod.snd hij
      refine ⟨eq_one_of_circleTurn (i := -j) (by push_cast; linarith),
        Subtype.ext (sub_right_inj.1 hr).symm, ?_⟩
      rw [← exp_circleTurn u, h1]
      exact Circle.exp_eq_exp.2 ⟨i, by ring⟩
    · rintro ⟨hp, hr, rfl⟩
      obtain ⟨n, hn⟩ := exists_circleTurn_exp (c * p.2.1)
      exact ⟨by rw [hr], n, 0, by simp [axisPoint, hn, hp, circleTurn_one]⟩

end IsTameCompressionBody

variable {M : Type*} [TopologicalSpace M] [T2Space M] {bd : Set M} {φ : ℝ × ℝ → M} {g m : ℕ}
  {C U C' U' : Set M} {a a' : Fin g → Circle → M} {b b' : Fin (g + 1) → Circle → M}
  {l l' : Fin 2 → Circle → M} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

/-- **A nice diagram carried to a tame one gives a collared diagram.** -/
theorem hasCollaredDiagram_of_isTameDiagram (hφ : IsBorderedStructure bd φ)
    (hd : IsBorderedDiagramOf bd φ g C U a b l) (hn : IsNiceBorderedDiagram (C ∩ U) a b l)
    (hc : IsBorderedCode (C ∩ U) a b l p₀ edge low up P)
    (hN : ∃ N : TypeD {x : Finset (Fin m) // IsBorderedGenerator p₀ low up x},
      (∀ x, N.idem x = generatorIdem low x.1) ∧ N.δ = typeDMatrix p₀ edge low up P)
    {h : ↥(C ∩ U) ≃ₜ ↥(C' ∩ U')} (ht : IsTameDiagram bd φ g C' U' a' b' l')
    (ha : IsCarried h a a') (hb : IsCarried h b b') (hl : IsCarried h l l') :
    HasCollaredDiagram bd φ := by
  have hae : ∀ i, IsEmbedding (a' i) ∧ range (a' i) ⊆ C' ∩ U' := fun i =>
    ha.isEmbedding i (hd.lower_isEmbedding.1 i).1
  obtain ⟨e, Q, hB⟩ := ht.exists_compressionBody
  obtain ⟨D, G, c, hD, hDD, hDG, hG, hGG, hball, hcollar⟩ :=
    hB.exists_cut hφ ht.isClosed.2 fun i => (hae i).1
  have hlow : ∀ y : ↥(C ∩ U), (h y : M) ∈ (⋃ i, range (a' i)) ∪ ⋃ s, range (l' s) ↔
      (y : M) ∈ (⋃ i, range (a i)) ∪ ⋃ s, range (l s) := fun y =>
    or_congr (ha.mem_iUnion_iff y) (hl.mem_iUnion_iff y)
  have hl1 : ∀ y : ↥(C ∩ U), (y : M) = l 0 1 ↔ (h y : M) = l' 0 1 := fun y => by
    rw [← hl.apply_eq 0 1 (hl.apply_mem 0 1), ← Subtype.ext_iff, h.injective.eq_iff,
      Subtype.ext_iff]
  refine ⟨g, C', U', a', b', l', m, p₀, edge, low, up, P, ?_, ha.isNiceBorderedDiagram hb hl hn,
    ha.isBorderedCode hb hl hc,
    (hB.isConnected_sdiff hφ ht.isClosed.1 ht.isClosed.2).isPreconnected, hN, D, G, c,
    fun i => (hD i).2.2.2.2,
    fun s => (hG s).2.2.2.2.1, fun s => (hG s).2.2.2.2.2, hcollar⟩
  refine .of_curves hφ ht.union_eq_univ ht.isClosed.1 ht.exists_homeomorph ht.disjoint_boundary
    (fun j => hb.isEmbedding j (hd.upper_isEmbedding j).1)
    (fun i j hij => hb.disjoint hb (hd.upper_disjoint hij)) ht.upper_bounds
    (hb.isConnected_sdiff hd.upper_connected)
    ⟨hae, fun s => hl.isEmbedding s (hd.lower_isEmbedding.2 s).1⟩
    ⟨fun i j hij => ha.disjoint ha (hd.lower_disjoint.1 hij),
      fun i s => ha.disjoint hl (hd.lower_disjoint.2.1 i s),
      hl.inter_eq_singleton hd.lower_disjoint.2.2.1, by
        rw [← hl.apply_eq 1 1 (hl.apply_mem 1 1), ← hl1]
        exact hd.lower_disjoint.2.2.2⟩
    ⟨D, G, hD, hDD, hDG, hG, hGG, hball⟩
    ⟨hl.exists_crossingChart hd.transverse.1, fun y hy => ?_⟩
    (hB.isConnected_sdiff hφ ht.isClosed.1 ht.isClosed.2)
  obtain ⟨hyA, hyB⟩ := hy
  obtain ⟨x, rfl⟩ : y ∈ range fun x : ↥(C ∩ U) => (h x : M) := by
    rw [(isEmbedding_carried h).2]
    obtain ⟨j, hj⟩ := mem_iUnion.1 hyB
    exact (hb.isEmbedding j (hd.upper_isEmbedding j).1).2 hj
  obtain ⟨hne, hch⟩ := hd.transverse.2 x ⟨(hlow x).1 hyA, (hb.mem_iUnion_iff x).1 hyB⟩
  exact ⟨fun e => hne ((hl1 x).2 e), exists_crossingChart_carried hlow hb.mem_iUnion_iff hch⟩

end FloerTheory.BorderedUniqueness

end
