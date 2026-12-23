/-
Plumbing links of U(N) with the parts of the Kirby colour.
-/
import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.Colours
import Canon.Lemmas.FurtherTheory.UnitaryPlumbing.Period

/-!
# The Kirby colour of U(N)

With a characteristic sublink, a plumbing link has the same value on all colours of an orbit of the
fermion; for even level, the other sublinks give `0`.

## Main results

* `FurtherTheory.UnitaryPlumbing.unitaryKirbySum_eq_chamber`,
  `FurtherTheory.UnitaryPlumbing.unitaryKirbySum_eq_zero`: a plumbing link with a sublink.
* `FurtherTheory.UnitaryPlumbing.unitaryKirbySum_unknot`: the unknots of framing `±1`.
-/

noncomputable section

open Finset
open scoped Real

open ChernSimons

namespace FurtherTheory.UnitaryPlumbing

variable {n k : ℕ}

/-- The summand of a plumbing link with the Kirby colour. -/
def colouredValue (N k : ℕ) {s : ℕ} (Γ : Plumbing.Graph s) (α : Fin s → Fin N → ℝ) : ℂ :=
  (∏ u, unitaryDimension N k (α u)) * unitaryLinkValue N k Γ α

/-- A coloured plumbing link does not see the order of the coordinates of a colour. -/
theorem colouredValue_comp_perm {N k s : ℕ} (Γ : Plumbing.Graph s) (α : Fin s → Fin N → ℝ)
    (v : Fin s) (σ : Equiv.Perm (Fin N)) :
    colouredValue N k Γ (Function.update α v (α v ∘ σ)) = colouredValue N k Γ α := by
  classical
  set β := Function.update α v (α v ∘ σ)
  have hne : ((-1 : ℂ)) ≠ 0 := neg_ne_zero.2 one_ne_zero
  obtain ⟨e, he⟩ : ∃ e : ℤ, ((Equiv.Perm.sign σ : ℤ) : ℂ) = (-1) ^ e := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · exact ⟨0, by simp [h]⟩
    · exact ⟨1, by simp [h]⟩
  have hβ : β v = α v ∘ σ := Function.update_self ..
  have hβ' : ∀ u, u ≠ v → β u = α u := fun u hu => Function.update_of_ne hu ..
  have hd : unitaryDimension N k (α v ∘ σ) = (-1) ^ e * unitaryDimension N k (α v) := by
    rw [unitaryDimension, unitaryDimension, unitarySMatrix_symm, unitarySMatrix_comp_perm, he,
      unitarySMatrix_symm, mul_div_assoc]
  have hθ : unitaryTwist N k (α v ∘ σ) = unitaryTwist N k (α v) := by
    rw [unitaryTwist, unitaryTwist]
    congr 4
    exact Equiv.sum_comp σ fun i => (α v i : ℂ) ^ 2
  have hdim : ∏ u, unitaryDimension N k (β u) = (-1) ^ e * ∏ u, unitaryDimension N k (α u) := by
    rw [← mul_prod_erase _ _ (mem_univ v), ← mul_prod_erase _ (fun u => unitaryDimension N k (α u))
      (mem_univ v), prod_congr rfl fun u hu => by rw [hβ' u (ne_of_mem_erase hu)], hβ, hd,
      mul_assoc]
  have hvert : (∏ u, unitaryDimension N k (β u) ^ (1 - (Γ.degree u : ℤ)) *
      unitaryTwist N k (β u) ^ Γ.weight u) = (-1) ^ (e * (1 - Γ.degree v)) *
        ∏ u, unitaryDimension N k (α u) ^ (1 - (Γ.degree u : ℤ)) *
          unitaryTwist N k (α u) ^ Γ.weight u := by
    rw [← mul_prod_erase _ _ (mem_univ v), ← mul_prod_erase _ (fun u =>
      unitaryDimension N k (α u) ^ (1 - (Γ.degree u : ℤ)) * unitaryTwist N k (α u) ^ Γ.weight u)
      (mem_univ v), prod_congr rfl fun u hu => by rw [hβ' u (ne_of_mem_erase hu)], hβ, hd, hθ,
      mul_zpow, ← _root_.zpow_mul]
    ring
  set edges := univ.filter fun e : Fin s × Fin s => e.1 < e.2 ∧ Γ.graph.Adj e.1 e.2 with hedges
  have hedge : ∏ x ∈ edges, unitarySMatrix N k (β x.1) (β x.2) /
      unitarySMatrix N k (weylVector N) (weylVector N) =
        (-1) ^ (e * Γ.degree v) * ∏ x ∈ edges, unitarySMatrix N k (α x.1) (α x.2) /
          unitarySMatrix N k (weylVector N) (weylVector N) := by
    have hdeg : e * Γ.degree v = ∑ u, if Γ.graph.Adj v u then e else 0 := by
      rw [degree_eq_sum, mul_sum]
      exact sum_congr rfl fun u _ => by split_ifs <;> simp
    rw [hdeg, ← sum_edges_at Γ (fun _ => e) v, ← hedges, ← prod_zpow_eq hne, ← prod_mul_distrib]
    refine prod_congr rfl fun x hx => ?_
    have hlt := (mem_filter.1 hx).2.1
    split_ifs with h1 h2
    · rw [h1, hβ, hβ' x.2 (by rw [← h1]; exact hlt.ne'), unitarySMatrix_comp_perm, he,
        mul_div_assoc]
    · rw [h2, hβ, hβ' x.1 h1, unitarySMatrix_symm, unitarySMatrix_comp_perm, he,
        unitarySMatrix_symm, mul_div_assoc]
    · rw [hβ' _ h1, hβ' _ h2, zpow_zero, one_mul]
  have hsign : (-1 : ℂ) ^ e * (-1) ^ (e * (1 - Γ.degree v)) * (-1) ^ (e * Γ.degree v) = 1 := by
    rw [← zpow_add₀ hne, ← zpow_add₀ hne,
      show e + e * (1 - (Γ.degree v : ℤ)) + e * Γ.degree v = 2 * e by ring, _root_.zpow_mul]
    norm_num
  rw [colouredValue, colouredValue, unitaryLinkValue, unitaryLinkValue, hdim, hvert]
  change _ * (_ * ∏ e ∈ edges, _) = _ * (_ * ∏ e ∈ edges, _)
  rw [hedge]
  linear_combination ((∏ u, unitaryDimension N k (α u)) *
    (∏ u, unitaryDimension N k (α u) ^ (1 - (Γ.degree u : ℤ)) *
      unitaryTwist N k (α u) ^ Γ.weight u) *
    ∏ x ∈ edges, unitarySMatrix N k (α x.1) (α x.2) /
      unitarySMatrix N k (weylVector N) (weylVector N)) * hsign

/-- The sign that a coloured plumbing link gains when the colour at `v` moves. -/
def flowSign (k : ℕ) {s : ℕ} (Γ : Plumbing.Graph s) (c : Fin s → ℤ) (v : Fin s) : ℂ :=
  (-1) ^ (((k : ℤ) + 1) * (Γ.linkingMatrix.mulVec c v + Γ.weight v))

theorem flowSign_ne_zero {s : ℕ} (Γ : Plumbing.Graph s) (c : Fin s → ℤ) (v : Fin s) :
    flowSign k Γ c v ≠ 0 :=
  zpow_ne_zero _ (neg_ne_zero.2 one_ne_zero)

/-- A coloured plumbing link under a move of one colour. -/
theorem colouredValue_flow {s : ℕ} (Γ : Plumbing.Graph s) (c : Fin s → ℤ)
    {α : Fin s → Fin (n + 1) → ℝ} (hα : ∀ v, α v ∈ weights (n + 1) k (c v)) (v : Fin s) :
    colouredValue (n + 1) k Γ (Function.update α v (flow n ((k + (n + 1) : ℕ) : ℝ) (α v))) =
      flowSign k Γ c v * colouredValue (n + 1) k Γ α := by
  have h := linkValue_add_period (by omega) Γ c α (fun v i => (hα v).2.2 i) v 0
  have h' := colouredValue_comp_perm Γ (k := k) (Function.update α v
    (Function.update (α v) 0 (α v 0 + ((k + (n + 1) : ℕ) : ℝ)))) v (finRotate (n + 1))
  simp only [Function.update_self, Function.update_idem, ← flow_apply] at h'
  exact h'.trans h

/-- A coloured plumbing link under a power of the move of one colour. -/
theorem colouredValue_zpow_flow {s : ℕ} (Γ : Plumbing.Graph s) (c : Fin s → ℤ)
    {α : Fin s → Fin (n + 1) → ℝ} (hα : ∀ v, α v ∈ weights (n + 1) k (c v)) (v : Fin s) (z : ℤ) :
    colouredValue (n + 1) k Γ
        (Function.update α v ((flow n ((k + (n + 1) : ℕ) : ℝ) ^ z) (α v))) =
      flowSign k Γ c v ^ z * colouredValue (n + 1) k Γ α := by
  have hne := flowSign_ne_zero (k := k) Γ c v
  have step : ∀ z : ℤ, colouredValue (n + 1) k Γ
      (Function.update α v ((flow n ((k + (n + 1) : ℕ) : ℝ) ^ (1 + z)) (α v))) =
        flowSign k Γ c v * colouredValue (n + 1) k Γ
          (Function.update α v ((flow n ((k + (n + 1) : ℕ) : ℝ) ^ z) (α v))) := fun z => by
    have hw : ∀ u, Function.update α v ((flow n ((k + (n + 1) : ℕ) : ℝ) ^ z) (α v)) u ∈
        weights (n + 1) k (c u) := fun u => by
      rcases eq_or_ne u v with rfl | hu
      · rw [Function.update_self]
        exact zpow_flow_mem (hα u) z
      · rw [Function.update_of_ne hu]
        exact hα u
    have h := colouredValue_flow Γ c hw v
    rwa [Function.update_self, Function.update_idem, ← Equiv.Perm.mul_apply, ← zpow_one_add] at h
  induction z with
  | zero => simp
  | succ z ih => rw [add_comm (z : ℤ), step, ih, zpow_one_add₀ hne, mul_assoc]
  | pred z ih =>
    have h := step (-(z : ℤ) - 1)
    rw [add_sub_cancel, ih] at h
    refine mul_left_cancel₀ hne (h.symm.trans ?_)
    rw [← mul_assoc, ← zpow_one_add₀ hne, add_sub_cancel]

/-- A coloured plumbing link under powers of the moves of all colours. -/
theorem colouredValue_zpow_flow_all {s : ℕ} (Γ : Plumbing.Graph s) (c : Fin s → ℤ)
    {α : Fin s → Fin (n + 1) → ℝ} (hα : ∀ v, α v ∈ weights (n + 1) k (c v)) (z : Fin s → ℤ) :
    colouredValue (n + 1) k Γ (fun v => (flow n ((k + (n + 1) : ℕ) : ℝ) ^ z v) (α v)) =
      (∏ v, flowSign k Γ c v ^ z v) * colouredValue (n + 1) k Γ α := by
  classical
  have key : ∀ T : Finset (Fin s), colouredValue (n + 1) k Γ
      (fun v => if v ∈ T then (flow n ((k + (n + 1) : ℕ) : ℝ) ^ z v) (α v) else α v) =
        (∏ v ∈ T, flowSign k Γ c v ^ z v) * colouredValue (n + 1) k Γ α := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | insert v T hv ih =>
      have hw : ∀ u, (if u ∈ T then (flow n ((k + (n + 1) : ℕ) : ℝ) ^ z u) (α u) else α u) ∈
          weights (n + 1) k (c u) := fun u => by
        split_ifs
        exacts [zpow_flow_mem (hα u) _, hα u]
      have h := colouredValue_zpow_flow Γ c hw v (z v)
      rw [prod_insert hv, mul_assoc, ← ih, ← h, if_neg hv]
      congr 1
      funext u
      rcases eq_or_ne u v with rfl | hu <;> simp [*]
  simpa using key univ

/-- A plumbing link with the parts of the Kirby colour, over the orbits of the move. -/
theorem unitaryKirbySum_unitaryColours {s : ℕ} (Γ : Plumbing.Graph s) (c : Fin s → ℤ) :
    unitaryKirbySum (n + 1) k Γ (fun v => unitaryColours (n + 1) k (c v)) =
      (∏ v, ∑ j : Fin (orbitCard k), flowSign k Γ c v ^ (j : ℕ)) *
        ∑ᶠ α ∈ Set.univ.pi fun v => unitaryChamber (n + 1) k (((k : ℤ) + 1) * c v),
          (∏ v, flowSign k Γ c v ^ (-⌊(∑ i, α v i) / ((k + (n + 1) : ℕ) : ℝ)⌋)) *
            colouredValue (n + 1) k Γ α := by
  classical
  have hfin := finite_pi_unitaryChamber (n + 1) k fun v => ((k : ℤ) + 1) * c v
  have hbij : Set.BijOn (fun (x : (Fin s → Fin (n + 1) → ℝ) × (Fin s → Fin (orbitCard k))) v =>
      orbitColour n k (x.1 v) (x.2 v : ℕ))
      (hfin.toFinset ×ˢ (univ : Finset (Fin s → Fin (orbitCard k))) : Finset _)
      (Set.univ.pi fun v => unitaryColours (n + 1) k (c v)) := by
    rw [coe_product, hfin.coe_toFinset]
    refine ⟨fun x hx v _ => (bijOn_orbitColour (c v)).mapsTo (x := (x.1 v, x.2 v))
      ⟨hx.1 v (Set.mem_univ v), Set.mem_univ _⟩, fun x hx y hy hxy => ?_, fun β hβ => ?_⟩
    · have h : ∀ v, (x.1 v, x.2 v) = (y.1 v, y.2 v) := fun v =>
        (bijOn_orbitColour (c v)).injOn ⟨hx.1 v (Set.mem_univ v), Set.mem_univ _⟩
          ⟨hy.1 v (Set.mem_univ v), Set.mem_univ _⟩ (congrFun hxy v)
      exact Prod.ext (funext fun v => (Prod.ext_iff.1 (h v)).1)
        (funext fun v => (Prod.ext_iff.1 (h v)).2)
    · choose x hx hxβ using fun v => (bijOn_orbitColour (c v)).surjOn (hβ v (Set.mem_univ v))
      exact ⟨(fun v => (x v).1, fun v => (x v).2), ⟨fun v _ => (hx v).1, mem_coe.2 (mem_univ _)⟩,
        funext hxβ⟩
  rw [unitaryKirbySum, ← finsum_mem_eq_of_bijOn _ hbij fun _ _ => rfl, finsum_mem_coe_finset,
    finsum_mem_eq_finite_toFinset_sum _ hfin, sum_product, mul_sum]
  refine sum_congr rfl fun α hα => ?_
  have hw : ∀ v, α v ∈ weights (n + 1) k (c v) := fun v =>
    (mem_chamber_iff.1 (hfin.mem_toFinset.1 hα v (Set.mem_univ v))).1
  rw [prod_univ_sum, Fintype.piFinset_univ, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  refine (colouredValue_zpow_flow_all Γ c hw _).trans ?_
  rw [← mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun v _ => ?_
  rw [← zpow_natCast, ← zpow_add₀ (flowSign_ne_zero Γ c v), sub_eq_add_neg]

theorem orbitCard_ne_zero (k : ℕ) : (orbitCard k : ℂ) ≠ 0 := by
  rw [orbitCard]; split_ifs <;> norm_num

/-- With a characteristic sublink, a plumbing link has the same value on all colours of an orbit. -/
theorem unitaryKirbySum_eq_chamber {s : ℕ} (Γ : Plumbing.Graph s) (c : Fin s → ℤ)
    (hc : ∀ v, Γ.linkingMatrix.mulVec c v ≡ Γ.weight v [ZMOD 2]) :
    unitaryKirbySum (n + 1) k Γ (fun v => unitaryColours (n + 1) k (c v)) =
      (orbitCard k : ℂ) ^ s * chamberKirbySum (n + 1) k Γ c := by
  have h1 : ∀ v, flowSign k Γ c v = 1 := fun v => by
    obtain ⟨t, ht⟩ := (hc v).symm.dvd
    exact Even.neg_one_zpow (Even.mul_left ⟨Γ.weight v + t, by linarith⟩ _)
  rw [unitaryKirbySum_unitaryColours]
  simp only [h1, one_pow, one_zpow, prod_const_one, one_mul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, prod_const]
  rfl

/-- For even level a sublink that is not characteristic gives `0`. -/
theorem unitaryKirbySum_eq_zero (hk : Even k) {s : ℕ} (Γ : Plumbing.Graph s) (c : Fin s → ℤ)
    {v : Fin s} (hv : ¬ Γ.linkingMatrix.mulVec c v ≡ Γ.weight v [ZMOD 2]) :
    unitaryKirbySum (n + 1) k Γ (fun v => unitaryColours (n + 1) k (c v)) = 0 := by
  have h1 : flowSign k Γ c v = -1 := by
    refine Odd.neg_one_zpow (Odd.mul ((Int.even_coe_nat k).2 hk).add_one ?_)
    rw [← Int.not_even_iff_odd]
    rintro ⟨t, ht⟩
    exact hv (Int.modEq_iff_dvd.2 ⟨Γ.weight v - t, by linarith⟩)
  rw [unitaryKirbySum_unitaryColours, prod_eq_zero (mem_univ v), zero_mul]
  rw [h1, orbitCard, if_pos hk]
  simp [Fin.sum_univ_two]

/-- The unknots of framing `±1` do not see the part of degree `0` of the Kirby colour. -/
theorem unitaryKirbySum_unknot {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    unitaryKirbySum (n + 1) k (Plumbing.singleVertex ε) (fun _ => ⋃ t, unitaryColours (n + 1) k t) =
      orbitCard k * chamberKirbySum (n + 1) k (Plumbing.singleVertex ε) 1 := by
  have hM : ∀ c : Fin 1 → ℤ, ∀ v,
      (Plumbing.singleVertex ε).linkingMatrix.mulVec c v = ε * c 0 := fun c v => by
    simp [Matrix.mulVec, dotProduct, Plumbing.Graph.linkingMatrix, Plumbing.singleVertex,
      Subsingleton.elim v 0]
  have h1 : unitaryKirbySum (n + 1) k (Plumbing.singleVertex ε)
      (fun _ => unitaryColours (n + 1) k 1) =
        orbitCard k * chamberKirbySum (n + 1) k (Plumbing.singleVertex ε) 1 := by
    have h := unitaryKirbySum_eq_chamber (n := n) (k := k) (Plumbing.singleVertex ε) 1 fun v => by
      rw [hM, Pi.one_apply, mul_one]; rfl
    rwa [pow_one] at h
  rcases em (Even k) with hk | hk
  · have h0 := unitaryKirbySum_eq_zero (n := n) hk (Plumbing.singleVertex ε) 0 (v := 0) (by
      rw [hM, Pi.zero_apply, mul_zero]
      rcases hε with rfl | rfl <;> simp [Plumbing.singleVertex] <;> decide)
    have hU : ⋃ t, unitaryColours (n + 1) k t =
        unitaryColours (n + 1) k 0 ∪ unitaryColours (n + 1) k 1 := by
      refine (Set.iUnion_subset fun t => ?_).antisymm
        (Set.union_subset (Set.subset_iUnion _ 0) (Set.subset_iUnion _ 1))
      rcases Int.emod_two_eq t with h | h
      · exact (unitaryColours_congr (Int.ModEq.mul_left _
          (show t ≡ 0 [ZMOD 2] from h))).subset.trans Set.subset_union_left
      · exact (unitaryColours_congr (Int.ModEq.mul_left _
          (show t ≡ 1 [ZMOD 2] from h))).subset.trans Set.subset_union_right
    rw [unitaryKirbySum_singleVertex] at h0 h1 ⊢
    rw [hU, finsum_mem_union (disjoint_unitaryColours hk) (finite_unitaryColours 0)
      (finite_unitaryColours 1), ← h1]
    exact add_eq_right.2 h0
  · have hU : ⋃ t, unitaryColours (n + 1) k t = unitaryColours (n + 1) k 1 := by
      refine (Set.iUnion_subset fun t => (unitaryColours_congr ?_).subset).antisymm
        (Set.subset_iUnion _ 1)
      obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.1 hk
      rw [hr]
      exact (Int.modEq_zero_iff_dvd.2 ⟨(r + 1) * t, by push_cast; ring⟩).trans
        (Int.modEq_zero_iff_dvd.2 ⟨(r + 1) * 1, by push_cast; ring⟩).symm
    rw [hU, h1]

/-- For `N = 0` there is one colour, and every plumbing link has the value `1`. -/
theorem unitaryKirbySum_zero (k : ℕ) {s : ℕ} (Γ : Plumbing.Graph s) (T : Fin s → Set (Fin 0 → ℝ))
    (hT : ∀ v, T v = Set.univ) : unitaryKirbySum 0 k Γ T = 1 := by
  have hS : ∀ a b : Fin 0 → ℝ, unitarySMatrix 0 k a b = 1 := fun a b => by simp [unitarySMatrix]
  have hpi : Set.univ.pi T = {fun _ => ![]} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨fun v _ => hT v ▸ Set.mem_univ _, fun α _ => ?_⟩
    exact funext fun v => Subsingleton.elim _ _
  rw [unitaryKirbySum, hpi, finsum_mem_singleton]
  simp [unitaryDimension, unitaryLinkValue, unitaryTwist, hS]

end FurtherTheory.UnitaryPlumbing

end
