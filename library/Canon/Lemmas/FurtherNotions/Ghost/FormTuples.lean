/-
The expansions at the points of a curve of the one-forms holomorphic off them.
-/
import Canon.Lemmas.ConformalBlock.GenusZero.GlobalCoordinate
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Field
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Potential

/-!
# The expansions of the one-forms of a pointed curve

On a compact curve with points and coordinates there is a one-form with any polar part without
residues at one point, and one with residues `1` and `-1` at two points of a component.  So every
tuple of Laurent series at the points is, up to power series, the sum of the expansions of a
one-form holomorphic off the points and of simple poles at one point of each component.

## Main definitions

* `FurtherNotions.Ghost.formTuples`: the expansions of the one-forms holomorphic off the points.

## Main results

* `FurtherNotions.Ghost.monomialAt_mem_formTuples_sup`: forms of the second kind.
* `FurtherNotions.Ghost.monomialAt_sub_mem_formTuples_sup`: forms of the third kind.
* `FurtherNotions.Ghost.formTuples_sup_eq_top`: the reduction of tuples.
-/

open Set Filter Topology HahnSeries LaurentSeries FarTopology.ConformalBlocks
open CFT.InsertionData (powerTuples monomialTuples monomialTuples_sup_powerTuples)
open FarTopology.ConformalBlocks.Connection (residueSum monomialAt differential)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.Ghost

variable {ι : Type*}

/-- A tuple with the terms of negative degree of another differs from it by power series. -/
theorem sub_mem_powerTuples {w y : ι → LaurentSeries ℂ}
    (h : ∀ i, ∀ n < 0, (w i).coeff n = (y i).coeff n) : w - y ∈ powerTuples ι := fun i n hn => by
  rw [Pi.sub_apply, coeff_sub, h i n hn, sub_self]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [ChartedSpace ℂ X] [RiemannSurface X]

/-- The expansions at the points of the one-forms holomorphic off them. -/
def formTuples (P : CFT.InsertionData X ι) : Submodule ℂ (ι → LaurentSeries ℂ) where
  carrier := {w | ∃ η : CovectorField X, IsHolomorphicFormOn η (range P.point)ᶜ ∧
    ∀ i, IsFormExpansion η (P.coord i) (w i)}
  zero_mem' := ⟨0, isHolomorphicFormOn_zero _, fun i => IsFormExpansion.zero (P.coord i)⟩
  add_mem' := by
    rintro w w' ⟨η, hη, hw⟩ ⟨η', hη', hw'⟩
    exact ⟨η + η', hη.add hη', fun i => (hw i).add (hw' i)⟩
  smul_mem' := by
    rintro a w ⟨η, hη, hw⟩
    exact ⟨a • η, hη.const_smul a, fun i => (hw i).smul a⟩

variable (P : CFT.InsertionData X ι)

/-- The expansions of a holomorphic one-form. -/
theorem mem_formTuples_of_mem_holomorphicForms {θ : CovectorField X} (hθ : θ ∈ holomorphicForms X)
    {w : ι → LaurentSeries ℂ} (hw : ∀ i, IsFormExpansion θ (P.coord i) (w i)) :
    w ∈ formTuples P := by
  refine ⟨θ, fun e he => ?_, hw⟩
  obtain ⟨f, hf, h⟩ := hθ e he
  exact ⟨f, hf.mono (image_mono (inter_subset_inter_right _ (subset_univ _))),
    fun y hy => h y ⟨hy.1, mem_univ y⟩⟩

variable [DecidableEq ι]

/-- **Forms of the second kind**: a pole without residue at one point. -/
theorem monomialAt_mem_formTuples_sup [CompactSpace X] (hC : HasRegularCharts X)
    (hs : ∀ e ∈ atlas ℂ X, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source) (i : ι) (m : ℕ) :
    monomialAt i (-((m : ℤ) + 2)) ∈ formTuples P ⊔ powerTuples ι := by
  obtain ⟨k, -, -, H⟩ := exists_secondKind_potential hC hs (P.2 i).1 (P.2 i).2.1 (P.2 i).2.2 m
  obtain ⟨η, d, f, hη, hd, hf, hfη, -⟩ := H 0 (Submodule.zero_mem _)
  have hsub : (range P.point)ᶜ ⊆ ({P.point i}ᶜ : Set X) := fun x hx h => hx ⟨i, h.symm⟩
  have hw : ∀ j, ∃ w : LaurentSeries ℂ, IsFormExpansion η (P.coord j) w ∧
      ∀ n < 0, w.coeff n = (monomialAt i (-((m : ℤ) + 2)) j).coeff n := fun j => by
    rcases eq_or_ne j i with rfl | hj
    · refine ⟨d, ⟨f, hf, ?_⟩, fun n hn => ?_⟩
      · rw [coord_symm_zero_eq_point P j]
        filter_upwards [mem_nhdsWithin_of_mem_nhds ((P.coord j).open_source.mem_nhds (P.2 j).2.1),
          self_mem_nhdsWithin] with y hy hne v
        exact hfη y ⟨hy, hne⟩ v
      · rw [hd n hn, monomialAt, Pi.single_eq_same, coeff_single]
        congr
    · obtain ⟨w, hw0, hw⟩ := exists_isFormExpansion_of_isHolomorphicFormOn P (i := j) hη
        isOpen_compl_singleton fun h => hj (P.point_injective h)
      exact ⟨w, hw, fun n hn => by rw [hw0 n hn, monomialAt, Pi.single_eq_of_ne hj, coeff_zero]⟩
  choose w hw hwn using hw
  have h1 : w ∈ formTuples P := ⟨η, fun e he => by
    obtain ⟨g, hg, h⟩ := hη e he
    exact ⟨g, hg.mono (image_mono (inter_subset_inter_right _ hsub)),
      fun y hy => h y ⟨hy.1, hsub hy.2⟩⟩, hw⟩
  have h2 := sub_mem (Submodule.mem_sup_left (T := powerTuples ι) h1)
    (Submodule.mem_sup_right (S := formTuples P) (sub_mem_powerTuples hwn))
  rwa [sub_sub_cancel] at h2

variable [Fintype ι]

/-- **A tuple without residues** is the expansion of a one-form up to power series. -/
theorem mem_formTuples_sup_of_coeff_eq_zero [CompactSpace X] (hC : HasRegularCharts X)
    (hs : ∀ e ∈ atlas ℂ X, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source) {y : ι → LaurentSeries ℂ}
    (hy : ∀ i, (y i).coeff (-1) = 0) : y ∈ formTuples P ⊔ powerTuples ι := by
  set z : ι → LaurentSeries ℂ := ∑ i, ∑ m ∈ Finset.range (-(y i).order).toNat,
    (y i).coeff (-((m : ℤ) + 2)) • monomialAt i (-((m : ℤ) + 2)) with hz
  have h1 : z ∈ formTuples P ⊔ powerTuples ι := sum_mem fun i _ => sum_mem fun m _ =>
    Submodule.smul_mem _ _ (monomialAt_mem_formTuples_sup P hC hs i m)
  have h2 : y - z ∈ powerTuples ι := sub_mem_powerTuples fun i n hn => by
    simp only [hz, Finset.sum_apply, Pi.smul_apply, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
      smul_eq_mul]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [monomialAt, Ne.symm hj]) (by simp)]
    rcases eq_or_ne n (-1) with rfl | hn1
    · rw [hy, Finset.sum_eq_zero fun m _ => ?_]
      rw [monomialAt, Pi.single_eq_same, coeff_single_of_ne (by omega), mul_zero]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m : ℤ) + 2) := ⟨(-n - 2).toNat, by omega⟩
    by_cases hm : m < (-(y i).order).toNat
    · rw [Finset.sum_eq_single m (fun l _ hl => by
        rw [monomialAt, Pi.single_eq_same, coeff_single_of_ne (by omega), mul_zero])
        (fun h => absurd (Finset.mem_range.2 hm) h), monomialAt, Pi.single_eq_same,
        coeff_single_same, mul_one]
    · rw [coeff_eq_zero_of_lt_order (by omega), Finset.sum_eq_zero fun l hl => ?_]
      rw [monomialAt, Pi.single_eq_same, coeff_single_of_ne
        (by have := Finset.mem_range.1 hl; omega), mul_zero]
  have h3 := add_mem (Submodule.mem_sup_right (S := formTuples P) h2) h1
  rwa [sub_add_cancel] at h3

omit [DecidableEq ι] in
/-- A function times the differential of another one. -/
theorem mul_differential_mem_formTuples (hC : HasRegularCharts X) {f g : ι → LaurentSeries ℂ}
    (hf : f ∈ P.expansions) (hg : g ∈ P.expansions) : f * differential g ∈ formTuples P := by
  obtain ⟨F, hF, hFe⟩ := hf
  obtain ⟨G, hG, hGe⟩ := hg
  have hU : IsOpen (range P.point)ᶜ := (finite_range P.point).isClosed.isOpen_compl
  refine ⟨fun y => F y • coordinateDifferential G y,
    (isHolomorphicFormOn_coordinateDifferential hC hU fun y hy => hG y hy).mul_function hC hU
      fun y hy => hF y hy, fun i => (isFormExpansion_coordinateDifferential hC (P.2 i).1
        (zero_mem_coord_target P i) ?_ (hGe i)).mul_function (hFe i) (zero_mem_coord_target P i)⟩
  rw [coord_symm_zero_eq_point P i]
  filter_upwards [eventually_notMem_of_finite (finite_range P.point) (P.point i)] with y hy
  exact hG y hy

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- **A function with its only pole at a point**, of an order divisible by a given number. -/
theorem exists_pole_of_order [CompactSpace X] (i : ι) {r : ℕ} (hr : r ≠ 0) :
    ∃ g ∈ P.expansions, (∀ j ≠ i, ∀ n < 0, (g j).coeff n = 0) ∧
      ∃ k : ℕ, k ≠ 0 ∧ (g i).order = -((k * r : ℕ) : ℤ) := by
  set W := P.expansions ⊔ powerTuples ι
  have := P.finite_quotient_expansions_sup_powerTuples
  set d := Module.finrank ℂ ((ι → LaurentSeries ℂ) ⧸ W)
  obtain ⟨a, ha, k₀, hk₀⟩ := Fintype.not_linearIndependent_iff.1
    (fun h : LinearIndependent ℂ (fun k : Fin (d + 1) =>
        W.mkQ (monomialAt i (-(((k + 1) * r : ℕ) : ℤ)))) => by
      have := h.fintype_card_le_finrank
      simp [d] at this)
  obtain ⟨k₁, hk₁, hmax⟩ := (Finset.univ.filter fun k => a k ≠ 0).exists_max_image id
    ⟨k₀, by simpa using hk₀⟩
  have ha' : (∑ k, a k • monomialAt i (-(((k + 1) * r : ℕ) : ℤ))) ∈ W := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simpa only [map_smul, Submodule.mkQ_apply] using ha
  obtain ⟨F, hF, p, hp, he⟩ := Submodule.mem_sup.1 ha'
  have hcoef : ∀ j, ∀ n < 0, (F j).coeff n =
      ∑ k : Fin (d + 1), a k * (monomialAt i (-(((k + 1) * r : ℕ) : ℤ)) j).coeff n := by
    intro j n hn
    have h1 : ((F + p) j).coeff n = _ := congrArg (fun t => (t j).coeff n) he
    simp only [Pi.add_apply, coeff_add, hp j n hn, add_zero, Finset.sum_apply, Pi.smul_apply,
      HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at h1
    exact h1
  refine ⟨F, hF, fun j hj n hn => ?_, k₁ + 1, by omega, ?_⟩
  · rw [hcoef j n hn]
    exact Finset.sum_eq_zero fun k _ => by simp [monomialAt, hj]
  have hne : (F i).coeff (-(((k₁ + 1) * r : ℕ) : ℤ)) ≠ 0 := by
    have hpos : 0 < ((k₁ : ℕ) + 1) * r := Nat.mul_pos k₁.succ_pos (Nat.pos_of_ne_zero hr)
    rw [hcoef i _ (by omega), Finset.sum_eq_single k₁ (fun k _ hk => ?_)
      (fun h => absurd (Finset.mem_univ k₁) h)]
    · simpa [monomialAt] using hk₁
    · rw [monomialAt, Pi.single_eq_same, coeff_single_of_ne fun h => hk (Fin.ext ?_), mul_zero]
      have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hr) (Int.ofNat_inj.1 (neg_inj.1 h))
      omega
  refine (order_le_of_coeff_ne_zero hne).antisymm ((le_order_iff_forall fun h => hne ?_).2
    fun n hn => ?_)
  · rw [h, coeff_zero]
  · rw [hcoef i n (by omega)]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : a k = 0
    · rw [hk, zero_mul]
    · have h1 : k ≤ k₁ := hmax k (by simpa using hk)
      have h2 : ((k : ℕ) + 1) * r ≤ (k₁ + 1) * r := Nat.mul_le_mul_right r (by gcongr; exact h1)
      rw [monomialAt, Pi.single_eq_same, coeff_single_of_ne (by omega), mul_zero]

/-- The residue of a series times the differential of another is not zero when their orders, not
zero, add up to zero. -/
theorem coeff_mul_eulerDerivation_ne_zero {x y : LaurentSeries ℂ} (hx : x ≠ 0) (hy : y.order ≠ 0)
    (hxy : x.order = -y.order) : (x * eulerDerivation ℂ y).coeff 0 ≠ 0 := by
  have hy0 : y ≠ 0 := fun h => hy (h ▸ order_zero)
  have h1 : (eulerDerivation ℂ y).coeff y.order ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.2 hy) (coeff_order_eq_zero.not.2 hy0)
  have h2 : (eulerDerivation ℂ y).order = y.order :=
    (order_le_of_coeff_ne_zero h1).antisymm ((le_order_iff_forall fun h => h1 (by rw [h]; rfl)).2
      fun n hn => by rw [coeff_eulerDerivation, coeff_eq_zero_of_lt_order hn, mul_zero])
  have h3 := coeff_mul_order_add_order x (eulerDerivation ℂ y)
  rw [h2, hxy, neg_add_cancel, leadingCoeff_eq, leadingCoeff_eq, h2] at h3
  rw [h3]
  exact mul_ne_zero (coeff_order_eq_zero.not.2 hx) h1

/-- **Forms of the third kind**: simple poles at two points of one component. -/
theorem monomialAt_sub_mem_formTuples_sup [CompactSpace X] (hC : HasRegularCharts X)
    (hs : ∀ e ∈ atlas ℂ X, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source) {i b : ι}
    (hib : P.point b ∈ connectedComponent (P.point i)) :
    monomialAt i (-1) - monomialAt b (-1) ∈ formTuples P ⊔ powerTuples ι := by
  classical
  rcases eq_or_ne i b with rfl | hne
  · rw [sub_self]
    exact zero_mem _
  obtain ⟨g, hg, hgb, n, hn, hgn⟩ := exists_pole_of_mem_connectedComponent P hib
  obtain ⟨u, hu, hub, r, hr, hur⟩ : ∃ u ∈ P.expansions, (∀ j ≠ b, ∀ n < 0, (u j).coeff n = 0) ∧
      ∃ r : ℕ, r ≠ 0 ∧ (u i).order = r := by
    have h1 : ∀ j, ∀ n ≠ 0, ((g - (g i).coeff 0 • 1) j).coeff n = (g j).coeff n := fun j n hn => by
      simp [HahnSeries.coeff_one, hn]
    have h0 : ((g - (g i).coeff 0 • 1) i).coeff 0 = 0 := by simp
    have h2 : 1 ≤ ((g - (g i).coeff 0 • 1) i).order :=
      (le_order_iff_forall fun h => hgn (by rw [← h1 i n hn, h, coeff_zero])).2 fun m hm => by
        rcases eq_or_ne m 0 with rfl | hm0
        · exact h0
        · rw [h1 i m hm0, hgb i hne m (by omega)]
    exact ⟨_, sub_mem hg (Submodule.smul_mem _ _ P.one_mem_expansions), fun j hj n hn => by
      rw [h1 j n hn.ne, hgb j hj n hn], _, by omega, (Int.toNat_of_nonneg (by omega)).symm⟩
  obtain ⟨f, hf, hfi, k, hk, hfr⟩ := exists_pole_of_order P i hr
  set w := f * differential (u ^ k)
  have hw : w ∈ formTuples P := mul_differential_mem_formTuples P hC hf (P.pow_mem_expansions hu k)
  have hres : ∀ j, (w j).coeff (-1) = (f j * eulerDerivation ℂ (u j ^ k)).coeff 0 := fun j => by
    have h := coeff_single_mul_add (r := (1 : ℂ)) (b := (-1 : ℤ)) (a := (0 : ℤ))
      (x := f j * eulerDerivation ℂ (u j ^ k))
    rw [zero_add, one_mul] at h
    rw [← h]
    exact congrArg (HahnSeries.coeff · (-1)) (mul_left_comm _ _ _)
  have hw0 : ∀ j, j ≠ i → j ≠ b → (w j).coeff (-1) = 0 := fun j hji hjb => by
    rw [hres]
    refine coeff_mul_eq_zero_of_lt (hfi j hji) (b := 1) (fun n hn => ?_) (by omega)
    rw [coeff_eulerDerivation]
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [Int.cast_zero, zero_mul]
    · have h0 : 0 ≤ (u j).order := by
        by_contra h
        have h1 := coeff_order_eq_zero.1 (hub j hjb _ (not_le.1 h))
        exact h (by rw [h1, order_zero])
      have h1 := nsmul_nonneg h0 k
      rw [← order_pow] at h1
      rw [coeff_eq_zero_of_lt_order (by omega), mul_zero]
  have hwi : (w i).coeff (-1) ≠ 0 := by
    rw [hres]
    refine coeff_mul_eulerDerivation_ne_zero (fun h => ?_) ?_ ?_
    · simp [h, hk, hr] at hfr
    · simp [order_pow, hur, hk, hr]
    · rw [order_pow, hur, hfr]
      simp
  have hsum : (w i).coeff (-1) + (w b).coeff (-1) = 0 := by
    obtain ⟨η, hη, hηw⟩ := hw
    have h := sum_coeff_neg_one_eq_zero P hC hη hηw
    rwa [Finset.sum_eq_add i b hne (fun j _ hj => hw0 j hj.1 hj.2) (by simp) (by simp)] at h
  have h1 : w - (w i).coeff (-1) • (monomialAt i (-1) - monomialAt b (-1)) ∈
      formTuples P ⊔ powerTuples ι := mem_formTuples_sup_of_coeff_eq_zero P hC hs fun j => by
    rcases eq_or_ne j i with rfl | hji
    · simp [monomialAt, hne]
    rcases eq_or_ne j b with rfl | hjb
    · simp [monomialAt, hne.symm, eq_neg_of_add_eq_zero_left hsum]
    · simp [monomialAt, hji, hjb, hw0 j hji hjb]
  have h2 := sub_mem (Submodule.mem_sup_left (T := powerTuples ι) hw) h1
  rw [sub_sub_cancel] at h2
  exact (Submodule.smul_mem_iff _ hwi).1 h2

/-- **The reduction of tuples**: up to power series a tuple is the sum of the expansions of a
one-form and of simple poles at points of all components. -/
theorem formTuples_sup_eq_top [CompactSpace X] (hC : HasRegularCharts X)
    (hs : ∀ e ∈ atlas ℂ X, ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source) {κ : Type*} {q : κ → ι}
    (hq : ∀ x, ∃ k, P.point (q k) ∈ connectedComponent x) :
    formTuples P ⊔ powerTuples ι ⊔ Submodule.span ℂ (range fun k => monomialAt (q k) (-1)) = ⊤ := by
  refine top_unique fun y _ => ?_
  have h1 : y - ∑ i, (y i).coeff (-1) • monomialAt i (-1) ∈ formTuples P ⊔ powerTuples ι :=
    mem_formTuples_sup_of_coeff_eq_zero P hC hs fun i => by
      rw [Pi.sub_apply, Finset.sum_apply, coeff_sub, HahnSeries.coeff_sum,
        Finset.sum_eq_single i (fun j _ hj => by simp [monomialAt, hj.symm]) (by simp)]
      simp [monomialAt]
  refine (Submodule.sub_mem_iff_left _ (sum_mem fun i _ => Submodule.smul_mem _ _ ?_)).1
    (Submodule.mem_sup_left h1)
  obtain ⟨k, hk⟩ := hq (P.point i)
  have h2 := add_mem (Submodule.mem_sup_left (monomialAt_sub_mem_formTuples_sup P hC hs hk))
    (Submodule.mem_sup_right (S := formTuples P ⊔ powerTuples ι)
      (Submodule.subset_span (mem_range_self (f := fun k => monomialAt (q k) (-1)) k)))
  rwa [sub_add_cancel] at h2

end FurtherNotions.Ghost

end
