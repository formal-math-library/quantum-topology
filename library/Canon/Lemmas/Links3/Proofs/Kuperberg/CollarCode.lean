/-
The crossing code of two families of curves on a collared Heegaard surface.
-/
import Canon.Bridge.Proofs.Kuperberg.MiddleSurfaceCode
import Canon.Lemmas.Links3.Kuperberg.CodeCrossings
import Canon.Lemmas.Links3.Proofs.Kuperberg.CollarSign
import Canon.Lemmas.Links3.Proofs.Kuperberg.CrossingCode
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.CrossingData
import Canon.Bridge.Proofs.Kuperberg.MiddleSurfaceCode.ListPairwiseLt

/-!
# The code of two families of curves on a collared Heegaard surface

Two families of disjoint smooth curves on an oriented surface, transverse to one another, have a
crossing code.  A collar of the surface in a three-manifold, which keeps orientation, carries the
curves to a Heegaard surface.  When each family contains a maximal cut system that bounds discs on
its side, the curves are there a Heegaard diagram, perhaps with redundant circles, and it has the
same code: the base points are moved back a little, so that none of them is a crossing.

## Main results

* `Published3.Links.CollarCode.presents_of_collar`: the code presents the manifold.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff Real

namespace Published3.Links.CollarCode

/-- Every point of the circle has an angle in one period. -/
theorem exists_exp_eq (z : Circle) : ∃ u ∈ Ico (0 : ℝ) 1, Circle.exp (2 * π * u) = z := by
  obtain ⟨r, rfl⟩ := Circle.exp_surjective z
  refine ⟨Int.fract (r / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  rw [Circle.exp_eq_exp]
  refine ⟨-⌊r / (2 * π)⌋, ?_⟩
  rw [Int.fract]
  push_cast
  field_simp
  ring

/-- Finitely many times before `1` stay before `1` when they are a little later. -/
theorem exists_delay {n : ℕ} {s t : Fin n → ℝ} (h : ∀ p, s p < 1 ∧ t p < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p, s p + δ < 1 ∧ t p + δ < 1 := by
  have h1 : ∀ r : ℝ, r < 1 → ∀ᶠ δ in 𝓝[>] (0 : ℝ), r + δ < 1 := fun r hr =>
    nhdsWithin_le_nhds (((continuous_const.add continuous_id).tendsto' (0 : ℝ) r
      (add_zero r)).eventually_lt_const hr)
  obtain ⟨δ, h2, h3⟩ := ((eventually_all.2 fun p =>
    (h1 (s p) (h p).1).and (h1 (t p) (h p).2)).and self_mem_nhdsWithin).exists
  exact ⟨δ, h3, h2⟩

variable {T : Canon.ClosedOrientedManifold 3} {F : Canon.ClosedOrientedManifold 2}

/-- A simple closed curve on an embedded surface, run once round from the time `-δ`. -/
theorem exists_circle {C₀ : F.carrier → T.carrier} (hC₀ : IsEmbedding C₀)
    (γ : Canon.SimpleClosedCurve (𝓡 2) F.carrier) (δ : ℝ) :
    ∃ α : Circle → T.carrier, IsEmbedding α ∧ range α = C₀ '' γ.range ∧
      ∀ u : ℝ, α (Circle.exp (2 * π * u)) = C₀ (γ (u - δ)) := by
  obtain ⟨f, hf, hfγ⟩ := γ.exists_isSmoothEmbedding_circle F.orientation
  have hα : ∀ u : ℝ, C₀ (f (Circle.exp (2 * π * -δ) * Circle.exp (2 * π * u))) =
      C₀ (γ (u - δ)) := fun u => by
    rw [← Circle.exp_add, ← mul_add, hfγ, neg_add_eq_sub]
  refine ⟨fun z => C₀ (f (Circle.exp (2 * π * -δ) * z)),
    (hC₀.comp hf.isEmbedding).comp (Homeomorph.mulLeft _).isEmbedding, ?_, hα⟩
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨u, -, rfl⟩ := exists_exp_eq z
    exact ⟨_, mem_range_self (u - δ), (hα u).symm⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨Circle.exp (2 * π * (t + δ)), (hα _).trans (by rw [add_sub_cancel_right])⟩

/-- Finitely many disjoint embedded circles are an embedded family. -/
theorem isEmbedding_uncurry {m : ℕ} {α : Fin m → Circle → T.carrier} (hα : ∀ i, IsEmbedding (α i))
    (hd : Pairwise fun i j => Disjoint (range (α i)) (range (α j))) : IsEmbedding (uncurry α) := by
  refine (Continuous.isClosedEmbedding
    (continuous_prod_of_discrete_left.2 fun i => (hα i).continuous) ?_).isEmbedding
  · rintro ⟨i, u⟩ ⟨j, v⟩ (h : α i u = α j v)
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd hij) (mem_range_self u) (h ▸ mem_range_self v)
    rw [(hα i).injective h]

variable {C : F.carrier × ℝ → T.carrier}

/-- **The code of curves on a collared Heegaard surface.**  Let `C` be a collar of an oriented
surface in a three-manifold which keeps orientation, with a Heegaard splitting at its zero level.
If two transverse families of disjoint curves contain maximal cut systems bounding discs on the two
sides, then their crossing code presents the manifold. -/
theorem presents_of_collar (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C)
    (hinj : Injective C) (hCo : ∀ p, Canon.PreservesOrientation
      (Canon.differential ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) C (p, 0)).toLinearMap
      (Canon.prodOrientation (F.orientation.orient p) Canon.realOrientation)
      (T.orientation.orient (C (p, 0))))
    {g : ℕ} {H₁ H₂ : Set T.carrier} (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (h₁ : ∀ p t, C (p, t) ∈ H₁ ↔ t ≤ 0) (h₂ : ∀ p t, C (p, t) ∈ H₂ ↔ 0 ≤ t)
    (hr : range (fun p => C (p, 0)) = H₁ ∩ H₂) {m m' n : ℕ} {c : Canon.CrossingCode m' m n}
    {a : Fin m → Canon.SimpleClosedCurve (𝓡 2) F.carrier}
    {b : Fin m' → Canon.SimpleClosedCurve (𝓡 2) F.carrier}
    (ha : Pairwise fun i j => Disjoint (a i).range (a j).range)
    (hb : Pairwise fun i j => Disjoint (b i).range (b j).range)
    (hab : ∀ i j, (a i).IsTransverse (b j)) {tA tB : Fin n → ℝ}
    (hc : Canon.Kuperberg.IsCrossingCode F.orientation a b c.upper c.lower c.isPositive tA tB)
    {X Y : Canon.CutVertex g F.carrier} {s : Fin g → Fin m} {t : Fin g → Fin m'}
    (hX : ∀ i, a (s i) = X.curve i) (hY : ∀ j, b (t j) = Y.curve j)
    (hlow : Canon.Floer.Heegaard.BoundsDiscSystem H₁ (H₁ ∩ H₂) fun i =>
      (fun p => C (p, 0)) '' (X.curve i).range)
    (hhigh : Canon.Floer.Heegaard.BoundsDiscSystem H₂ (H₁ ∩ H₂) fun i =>
      (fun p => C (p, 0)) '' (Y.curve i).range) :
    (CrossingCodes.ofSimple c hc.isSimple).Presents
      (Manifold.Orientation.ofOther T.orientation) g := by
  set C₀ : F.carrier → T.carrier := fun p => C (p, 0) with hC₀d
  have hC₀ : IsEmbedding C₀ := (Continuous.isClosedEmbedding
    (hC.contMDiff.continuous.comp (by fun_prop))
    fun p q e => congrArg Prod.fst (hinj e)).isEmbedding
  obtain ⟨δ, hδ, hδt⟩ := exists_delay fun p => ⟨(hc.mem_Ico p).1.2, (hc.mem_Ico p).2.2⟩
  choose α hαe hαr hα using fun i => exists_circle hC₀ (a i) δ
  choose β hβe hβr hβ using fun j => exists_circle hC₀ (b j) δ
  have hdα : Pairwise fun i j => Disjoint (range (α i)) (range (α j)) := fun i j hij => by
    show Disjoint _ _
    rw [hαr, hαr]
    exact (disjoint_image_iff hC₀.injective).2 (ha hij)
  have hdβ : Pairwise fun i j => Disjoint (range (β i)) (range (β j)) := fun i j hij => by
    show Disjoint _ _
    rw [hβr, hβr]
    exact (disjoint_image_iff hC₀.injective).2 (hb hij)
  have hαs : ∀ i, range (α i) ⊆ H₁ ∩ H₂ := fun i => by
    rw [← hr, hαr]
    exact image_subset_range _ _
  have hβs : ∀ j, range (β j) ⊆ H₁ ∩ H₂ := fun j => by
    rw [← hr, hβr]
    exact image_subset_range _ _
  have hrα : ∀ i, range (α (s i)) = C₀ '' (X.curve i).range := fun i => by rw [hαr, hX]
  have hrβ : ∀ j, range (β (t j)) = C₀ '' (Y.curve j).range := fun j => by rw [hβr, hY]
  have hp := Real.two_pi_pos
  refine ⟨H₁, H₂, α, β, CrossingCode.isCodeOf_of_crossings
    ⟨isEmbedding_uncurry hαe hdα, isEmbedding_uncurry hβe hdβ, ?_, ?_, s, t,
    { isHeegaardSplitting := hs
      lower_isEmbedding := fun i => hαe _
      upper_isEmbedding := fun j => hβe _
      lower_subset := fun i => hαs _
      upper_subset := fun j => hβs _
      lower_disjoint := fun i i' h => ?_
      upper_disjoint := fun i i' h => ?_
      lower_bounds := fun i => ?_
      upper_bounds := fun j => ?_
      lower_connected := ?_
      upper_connected := ?_ }⟩ ⟨fun p => 2 * π * (tA p + δ), fun p => 2 * π * (tB p + δ),
    fun p => ?_, fun i => (hc.pairwise_lower i).imp fun h => ?_,
    fun j => (hc.pairwise_upper j).imp fun h => ?_, fun i j p hi hj => ?_, fun i j u v e => ?_⟩⟩
  · rintro _ ⟨⟨i, u⟩, rfl⟩
    exact hαs i ⟨u, rfl⟩
  · rintro _ ⟨⟨j, u⟩, rfl⟩
    exact hβs j ⟨u, rfl⟩
  · show Disjoint (range (α (s i))) (range (α (s i')))
    rw [hrα, hrα]
    exact (disjoint_image_iff hC₀.injective).2 (X.isCutSystem.1 h)
  · show Disjoint (range (β (t i))) (range (β (t i')))
    rw [hrβ, hrβ]
    exact (disjoint_image_iff hC₀.injective).2 (Y.isCutSystem.1 h)
  · obtain ⟨D, hD, hDU, hDF, hDb⟩ :=
      Manifold3.exists_disc_of_boundsDiscSystem hlow i (hαe _) (hrα i)
    exact ⟨D, hD, hDU, fun z => Iff.trans
      ⟨fun h => ⟨hDU (mem_range_self z), h⟩, fun h => h.2⟩ (hDF z), hDb⟩
  · obtain ⟨D, hD, hDU, hDF, hDb⟩ :=
      Manifold3.exists_disc_of_boundsDiscSystem hhigh j (hβe _) (hrβ j)
    exact ⟨D, hD, hDU, fun z => Iff.trans
      ⟨fun h => ⟨h, hDU (mem_range_self z)⟩, fun h => h.1⟩ (hDF z), hDb⟩
  · show IsConnected ((H₁ ∩ H₂) \ ⋃ i, range (α (s i)))
    simp only [hrα, ← image_iUnion, ← hr]
    rw [← image_univ, ← image_sdiff hC₀.injective, ← compl_eq_univ_sdiff]
    exact X.isCutSystem.2.image C₀ hC₀.continuous.continuousOn
  · show IsConnected ((H₁ ∩ H₂) \ ⋃ i, range (β (t i)))
    simp only [hrβ, ← image_iUnion, ← hr]
    rw [← image_univ, ← image_sdiff hC₀.injective, ← compl_eq_univ_sdiff]
    exact Y.isCutSystem.2.image C₀ hC₀.continuous.continuousOn
  · exact ⟨⟨mul_pos hp (add_pos_of_nonneg_of_pos (hc.mem_Ico p).1.1 hδ),
      mul_lt_of_lt_one_right hp (hδt p).1⟩, mul_pos hp (add_pos_of_nonneg_of_pos
      (hc.mem_Ico p).2.1 hδ), mul_lt_of_lt_one_right hp (hδt p).2⟩
  · exact mul_lt_mul_of_pos_left (by gcongr) hp
  · exact mul_lt_mul_of_pos_left (by gcongr) hp
  · have h₀ := (hc.eq_point j i p hj hi).symm
    have hα' : ∀ u : ℝ, α i (Circle.exp (2 * π * (tA p + δ)) * Circle.exp (2 * π * u)) =
        C (a i (tA p + u), 0) := fun u => by
      rw [← Circle.exp_add, ← mul_add, hα, add_right_comm, add_sub_cancel_right]
    have hβ' : ∀ u : ℝ, β j (Circle.exp (2 * π * (tB p + δ)) * Circle.exp (2 * π * u)) =
        C (b j (tB p + u), 0) := fun u => by
      rw [← Circle.exp_add, ← mul_add, hβ, add_right_comm, add_sub_cancel_right]
    obtain ⟨ε, hε⟩ := Manifold3.exists_isHeegaardCrossing_of_collar T hC hinj hs h₁ h₂ (hab i j) h₀
      (hαe i) (hβe j) (hαs i) (hβs j) hα' hβ'
    have hsign := (sign_eq_one_iff hC hCo (fun p t => (h₂ p t).2) (hab i j) h₀ hα' hβ' hε).trans
      (hc.isPositive_iff j i p hj hi).symm
    have hε' : ε = bif c.isPositive p then 1 else -1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · rw [hsign.1 rfl, cond_true]
      · have h : c.isPositive p = false := by
          by_contra h
          have h1 := hsign.2 (by simpa using h)
          revert h1
          decide
        rw [h, cond_false]
    rw [hε'] at hε
    exact hε
  · obtain ⟨r, -, rfl⟩ := exists_exp_eq u
    obtain ⟨r', -, rfl⟩ := exists_exp_eq v
    rw [hα, hβ] at e
    have hfr : ∀ (γ : Canon.SimpleClosedCurve (𝓡 2) F.carrier) (x : ℝ), γ (Int.fract x) = γ x :=
      fun γ x => by
        have e : Int.fract x = x - (⌊x⌋ : ℤ) * 1 := by rw [Int.fract]; ring
        rw [e]
        exact γ.periodic.sub_int_mul_eq _
    obtain ⟨p, ⟨hj, hi, -, ht⟩, -⟩ := hc.existsUnique_crossing j i (Int.fract (r' - δ))
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ (Int.fract (r - δ))
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
      (by rw [hfr, hfr]; exact (hC₀.injective e).symm)
    refine ⟨p, hi, hj, Circle.exp_eq_exp.2 ⟨-⌊r - δ⌋, ?_⟩⟩
    show 2 * π * (tA p + δ) = _
    rw [ht, Int.fract]
    push_cast
    ring

end Published3.Links.CollarCode
