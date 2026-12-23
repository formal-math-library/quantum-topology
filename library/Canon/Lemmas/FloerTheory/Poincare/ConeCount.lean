/-
The hat rank of a cone bounds the classes killed by `U` that its map kills.
-/
import Canon.Lemmas.FloerTheory.Poincare.TorsionCount
import Canon.Lemmas.FloerAnalysis.Flavours.WeightedCone
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.NegativeDefiniteFilling.TowerIndex

/-!
# The hat rank of a cone and the kernel of its map on `HF⁺`

Coefficients of a chain map of plus complexes give a mapping cone, and a class that the map kills
is the first part of a class of the cone.  The classes of `HF⁺` of the cone killed by `U` come
from its hat homology.  So when that has dimension at most `n`, the map is non-zero on one of any
`N > n` independent classes killed by `U`.  No third complex and no exact triangle enter, so this
holds over every field.

## Main results

* `FloerTheory.Poincare.finrank_ker_plusVariable_le`: the kernel of `U` against the hat complex.
* `FloerTheory.Poincare.exists_map_ne_zero`: the class that the map keeps.
-/

open Module Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
  FloerAnalysis.FlavourLevels
open scoped Polynomial

noncomputable section

namespace FloerTheory.Poincare

open Classical in
/-- A coordinate of `U` times a chain. -/
private theorem lowerLevel_coord {K : Type*} [Field K] {G : Type*} {L : Set ℤ}
    (v : G × L →₀ K) (x : G) (k : L) :
    lowerLevel K G L v (x, k) =
      if h : (k : ℤ) + 1 ∈ L then v (x, ⟨(k : ℤ) + 1, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [lowerLevel, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) - 1 = k
    · have hk : (k : ℤ) + 1 ∈ L := by rw [← he, sub_add_cancel]; exact i.2
      have hi : (i : ℤ) - 1 ∈ L := by rw [he]; exact k.2
      have e₁ : (⟨(i : ℤ) - 1, hi⟩ : L) = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) + 1, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) + 1 = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) + 1 ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) + 1, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) + 1 = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hL]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        exact fun h' => he (congrArg (fun p : G × L => (p.2 : ℤ)) h').symm
      · simp

/-- On hat and on `+` the variable commutes with the differential. -/
private theorem commute_hat_plus {K : Type*} [Field K] {G : Type*} [Finite G]
    {c : G → G → ℤ → K} (hc : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel K G Flavour.hat.levels) (levelDifferential c Flavour.hat.levels) ∧
      Commute (lowerLevel K G Flavour.plus.levels) (levelDifferential c Flavour.plus.levels) := by
  have key : ∀ L : Set ℤ, L.OrdConnected →
      (∀ (x : G) (i : L) (r : K) (y : G) (k : L),
        levelMap c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k)) →
      Commute (lowerLevel K G L) (levelDifferential c L) := by
    intro L hL h
    show lowerLevel K G L * levelDifferential c L = levelDifferential c L * lowerLevel K G L
    refine Finsupp.lhom_ext fun p r => Finsupp.ext fun q => ?_
    obtain ⟨x, i⟩ := p
    obtain ⟨y, k⟩ := q
    change lowerLevel K G L (levelMap c L (Finsupp.single (x, i) r)) (y, k) =
      levelMap c L (lowerLevel K G L (Finsupp.single (x, i) r)) (y, k)
    rw [lowerLevel_coord]
    by_cases hi : (i : ℤ) - 1 ∈ L
    · have hU : lowerLevel K G L (Finsupp.single (x, i) r) =
          Finsupp.single (x, ⟨(i : ℤ) - 1, hi⟩) r := by
        simp only [lowerLevel, Finsupp.linearCombination_single]
        rw [dif_pos hi, Finsupp.smul_single, smul_eq_mul, mul_one]
      by_cases hk : (k : ℤ) + 1 ∈ L
      · rw [dif_pos hk, hU, h, h]
        have e : (i : ℤ) - ((k : ℤ) + 1) = (i : ℤ) - 1 - k := by ring
        change r * c x y ((i : ℤ) - ((k : ℤ) + 1)) = r * c x y ((i : ℤ) - 1 - k)
        rw [e]
      · have hn : (i : ℤ) - 1 - k < 0 := by
          by_contra hn
          exact hk (hL.out k.2 i.2 (Set.mem_Icc.2 ⟨by omega, by omega⟩))
        rw [dif_neg hk, hU, h]
        exact (mul_eq_zero_of_right r (hc x y _ hn)).symm
    · have hU : lowerLevel K G L (Finsupp.single (x, i) r) = 0 := by
        simp only [lowerLevel, Finsupp.linearCombination_single]
        rw [dif_neg hi, smul_zero]
      rw [hU, map_zero, Finsupp.zero_apply]
      by_cases hk : (k : ℤ) + 1 ∈ L
      · have hn : (i : ℤ) - ((k : ℤ) + 1) < 0 := by
          by_contra hn
          exact hi (hL.out k.2 i.2 (Set.mem_Icc.2 ⟨by omega, by omega⟩))
        rw [dif_pos hk, h]
        exact mul_eq_zero_of_right r (hc x y _ hn)
      · exact dif_neg hk
  refine ⟨key Flavour.hat.levels Set.ordConnected_singleton fun x i r y k => ?_,
    key Flavour.plus.levels Set.ordConnected_Ici fun x i r y k => ?_⟩
  · rw [levelMap_single_apply (isSummable_hat_plus hc).1]
  · rw [levelMap_single_apply (isSummable_hat_plus hc).2]

variable {K : Type*} [Field K] {G G' : Type*} [Finite G] [Finite G']

/-- The hat complex has homology of dimension at most `n`. -/
def HasHatRankLE (c : G → G → ℤ → K) (n : ℕ) : Prop :=
  finrank K (LinearMap.ker (levelMap c Flavour.hat.levels)) ≤
    n + finrank K (LinearMap.range (levelMap c Flavour.hat.levels))

/-- **The kernel of `U` on `HF⁺` is at most the hat homology.** -/
theorem finrank_ker_plusVariable_le {c : G → G → ℤ → K} (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : ∀ v, levelMap c Flavour.plus.levels (levelMap c Flavour.plus.levels v) = 0) {n : ℕ}
    (hn : HasHatRankLE c n) [Module K (levelHomology c Flavour.plus.levels)]
    [IsScalarTower K K[X] (levelHomology c Flavour.plus.levels)] :
    FiniteDimensional K (LinearMap.ker (GradedTower.plusVariable c)) ∧
      finrank K (LinearMap.ker (GradedTower.plusVariable c)) ≤ n := by
  obtain ⟨hH, -⟩ := commute_hat_plus (c := c) hc
  obtain ⟨i, -, hiX, -, -⟩ := exists_exact_hat_plus hc (LinearMap.ext hsq)
  set D : Module.End K (G × Flavour.hat.levels →₀ K) := levelDifferential c Flavour.hat.levels
  have : FiniteDimensional K (G × Flavour.hat.levels →₀ K) := by
    have : Finite Flavour.hat.levels := (Set.finite_singleton (0 : ℤ)).to_subtype
    infer_instance
  let Ψ : LinearMap.ker D →ₗ[K] levelHomology c Flavour.plus.levels :=
    { toFun := fun z => i (cycleClass hH z.1 z.2)
      map_add' := fun z z' =>
        (congrArg i (PolynomialHomology.cycleClass_add hH z.1 z'.1 z.2 z'.2)).trans (map_add i _ _)
      map_smul' := fun r z =>
        (congrArg i (PolynomialHomology.C_smul_cycleClass hH r z.1 z.2).symm).trans
          ((map_smul i (C r) _).trans (algebraMap_smul K[X] r (i (cycleClass hH z.1 z.2)))) }
  have hker : LinearMap.ker (GradedTower.plusVariable c) ≤ LinearMap.range Ψ := fun g hg => by
    obtain ⟨h, rfl⟩ := (hiX g).1 hg
    obtain ⟨z, hz, rfl⟩ := exists_cycleClass_eq hH h
    exact ⟨⟨z, hz⟩, rfl⟩
  refine ⟨Submodule.finiteDimensional_of_le hker, (Submodule.finrank_mono hker).trans ?_⟩
  have hsqH : ∀ v, D (D v) = 0 := levelMap_hat_sq hc hsq
  let r : LinearMap.range D →ₗ[K] LinearMap.ker Ψ :=
    { toFun := fun b => ⟨⟨b.1, LinearMap.mem_ker.2
          (Exists.elim (LinearMap.mem_range.1 b.2) fun e he => he ▸ hsqH e)⟩,
        LinearMap.mem_ker.2 <|
          (congrArg i ((cycleClass_eq_zero hH).2 b.2)).trans (map_zero i)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h1 := LinearMap.finrank_range_add_finrank_ker (K := K) (V := ↥(LinearMap.ker D)) Ψ
  have h2 := LinearMap.finrank_le_finrank_of_injective (f := r) fun a b h =>
    Subtype.ext (congrArg (fun z : LinearMap.ker Ψ => (z.1 : G × Flavour.hat.levels →₀ K)) h)
  have h3 : finrank K (LinearMap.ker D) ≤ n + finrank K (LinearMap.range D) := hn
  omega

variable {c : G → G → ℤ → K} {c' : G' → G' → ℤ → K} {φ : G → G' → ℤ → K}

/-- **A map with a cone of small hat rank keeps a class killed by `U`.** -/
theorem exists_map_ne_zero (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hφ : ∀ x y n, n < 0 → φ x y n = 0)
    (hsq : ∀ v, levelMap c Flavour.plus.levels (levelMap c Flavour.plus.levels v) = 0)
    (hsq' : ∀ v, levelMap c' Flavour.plus.levels (levelMap c' Flavour.plus.levels v) = 0)
    (hchain : ∀ v, levelMap c' Flavour.plus.levels (levelMap φ Flavour.plus.levels v) =
      levelMap φ Flavour.plus.levels (levelMap c Flavour.plus.levels v))
    {n : ℕ} (hn : HasHatRankLE (coneCoeff c c' φ) n)
    [Module K (levelHomology c Flavour.plus.levels)]
    [IsScalarTower K K[X] (levelHomology c Flavour.plus.levels)]
    {ι : Type*} [Fintype ι] (hι : n < Fintype.card ι)
    {v : ι → levelHomology c Flavour.plus.levels} (hv : LinearIndependent K v)
    (hX : ∀ i, (Polynomial.X : K[X]) • v i = 0)
    {u : levelHomology c Flavour.plus.levels →ₗ[K[X]] levelHomology c' Flavour.plus.levels}
    (hu : ∀ x hx hx', u (cycleClass (commute_hat_plus hc).2 x hx) =
      cycleClass (commute_hat_plus hc').2
        (levelMap φ Flavour.plus.levels x) hx') :
    ∃ i, u (v i) ≠ 0 := by
  have hcs := (isSummable_hat_plus hc).2
  have hcs' := (isSummable_hat_plus hc').2
  have hφs := (isSummable_hat_plus hφ).2
  have hC := coneCoeff_neg hc hc' hφ
  have hD := cone_sq hcs hcs' hφs hsq hsq' hchain
  obtain ⟨-, hU⟩ := commute_hat_plus (c := coneCoeff c c' φ) hC
  obtain ⟨-, hU₁⟩ := commute_hat_plus (c := c) hc
  let mC : Module K (levelHomology (coneCoeff c c' φ) Flavour.plus.levels) :=
    Module.compHom _ (Polynomial.C : K →+* K[X])
  have : IsScalarTower K K[X] (levelHomology (coneCoeff c c' φ) Flavour.plus.levels) :=
    ⟨fun k p x => by rw [Polynomial.smul_eq_C_mul, mul_smul]; rfl⟩
  -- the first part of a class of the cone
  obtain ⟨g₀, hg⟩ := PolynomialHomology.exists_map hU hU₁ (coneFst K G G' Flavour.plus.levels)
    (fun w hw => by
      refine neg_eq_zero.1 ((cone_differential hcs hcs' hφs w).1.symm.trans ?_)
      rw [show levelMap (coneCoeff c c' φ) Flavour.plus.levels w = 0 from hw, map_zero])
    (fun w => ⟨-coneFst K G G' _ w, by
      rw [map_neg]; exact (cone_differential hcs hcs' hφs w).1.symm⟩)
    (fun w _ => by
      rw [sub_eq_zero.2]
      · exact zero_mem _
      refine Finsupp.ext fun ⟨x, k⟩ => ?_
      simp only [coneFst_apply, lowerLevel_coord])
  let g : levelHomology (coneCoeff c c' φ) Flavour.plus.levels →ₗ[K[X]]
      levelHomology c Flavour.plus.levels := g₀
  obtain ⟨hfin, hle⟩ := finrank_ker_plusVariable_le hC hD hn
  by_contra h
  push Not at h
  have := hfin
  let g' : levelHomology (coneCoeff c c' φ) Flavour.plus.levels →ₗ[K]
      levelHomology c Flavour.plus.levels :=
    { toFun := fun x => g x
      map_add' := map_add g
      map_smul' := fun r x => (congrArg g (algebraMap_smul K[X] r x).symm).trans
        ((map_smul g (C r) x).trans (algebraMap_smul K[X] r (g x))) }
  suffices hker : ∀ m, u m = 0 → m ∈ LinearMap.range g by
    have := card_le_of_mem_range (GradedTower.plusVariable (coneCoeff c c' φ))
      (GradedTower.plusVariable c) g'
      (fun x => map_smul g (Polynomial.X : K[X]) x)
      GradedTower.exists_pow_plusVariable_eq_zero hv (fun i => hker _ (h i)) hX
    omega
  intro m hm
  obtain ⟨z, hz, rfl⟩ := exists_cycleClass_eq hU₁ m
  have hz' : levelMap c' Flavour.plus.levels (levelMap φ Flavour.plus.levels z) = 0 := by
    rw [hchain, show levelMap c Flavour.plus.levels z = 0 from hz, map_zero]
  rw [hu z hz hz'] at hm
  obtain ⟨b, hb⟩ := (cycleClass_eq_zero _).1 hm
  refine ⟨cycleClass hU (coneInl K G G' _ z - coneInr K G G' _ b) (cone_ext ?_ ?_), ?_⟩
  · refine (cone_differential hcs hcs' hφs _).1.trans ?_
    simp [show levelMap c Flavour.plus.levels z = 0 from hz]
  · refine (cone_differential hcs hcs' hφs _).2.trans ?_
    simp [show levelMap c' Flavour.plus.levels b = levelMap φ Flavour.plus.levels z from hb]
  · refine (hg _ _).trans ?_
    exact cycleClass_eq _ (by simp)

end FloerTheory.Poincare

end
