/-
The homology of the levels of a complex without arrows, and with one arrow that keeps the level.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact

/-!
# Levels without an arrow between them

When no disc is counted the homology of a set of levels is free on the generators and the levels,
and the variable lowers the level by one.  When there are two generators and one arrow, of
multiplicity zero, the homology is killed by the number of this arrow.  When this number is a unit,
further arrows between these generators may lower the level, and the homology of `+` is still zero.

## Main results

* `FurtherNotions.PlusHomology.exists_addEquiv_of_eq_zero`: no arrow.
* `FurtherNotions.PlusHomology.smul_eq_zero_of_arrow`: one arrow.
* `FurtherNotions.PlusHomology.subsingleton_plus_of_arrow`: an arrow with a unit.
-/

open scoped Polynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis.FlavourLevels

namespace FurtherNotions.PlusHomology

variable {G : Type*} {L : Set ℤ}

section Coordinates

variable {R : Type*} [CommRing R] {c : G → G → ℤ → R}

open Classical in
/-- A coordinate of a lowered chain. -/
private theorem lowerLevel_apply (v : G × L →₀ R) (x : G) (k : L) :
    lowerLevel R G L v (x, k) =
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

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

/-- Finitely many multiplicities make the sums of the differential finite on any levels. -/
private theorem finite_of_finite (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (L : Set ℤ) (x y : G)
    (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

/-- On levels bounded below the sums of the differential are finite. -/
private theorem finite_of_bddBelow (hneg : ∀ x y n, n < 0 → c x y n = 0) (hL : BddBelow L)
    (x y : G) (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite := by
  obtain ⟨m, hm⟩ := hL
  refine (Set.finite_Icc m i).subset fun k hk => ⟨hm hk.1, ?_⟩
  by_contra h
  exact hk.2 (hneg x y _ (by omega))

end Coordinates

open Classical in
/-- Without an arrow the homology is free on the generators and the levels, the variable reading
off the next level. -/
theorem exists_addEquiv_of_eq_zero {R : Type*} [CommRing R] {c : G → G → ℤ → R}
    (hc : ∀ x y n, c x y n = 0) :
    ∃ Φ : levelHomology c L ≃+ (G × L →₀ R), ∀ v x (k : L), Φ ((X : R[X]) • v) (x, k) =
      if h : (k : ℤ) + 1 ∈ L then Φ v (x, ⟨(k : ℤ) + 1, h⟩) else 0 := by
  have hδ : levelDifferential c L = 0 :=
    Finsupp.lhom_ext fun p r => by simp [levelDifferential, hc]
  have h : Commute (lowerLevel R G L) (levelDifferential c L) := by
    rw [hδ]; exact Commute.zero_right _
  have hv : ∀ v, levelDifferential c L v = 0 := fun v => by rw [hδ, LinearMap.zero_apply]
  let f : (G × L →₀ R) →+ levelHomology c L := AddMonoidHom.mk' (fun v => cycleClass h v (hv v))
    fun v w => congrArg Submodule.Quotient.mk (Subtype.ext (map_add (Module.AEval'.of _) v w))
  have hf : Function.Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun v h0 => ?_, fun g => ?_⟩
    · obtain ⟨u, hu⟩ := (cycleClass_eq_zero h (hv := hv v)).1 h0
      exact hu.symm.trans (hv u)
    · obtain ⟨v, _, e⟩ := exists_cycleClass_eq h g
      exact ⟨v, e⟩
  refine ⟨(AddEquiv.ofBijective f hf).symm, fun v x k => ?_⟩
  obtain ⟨w, rfl⟩ := hf.2 v
  have e : (X : R[X]) • f w = f (lowerLevel R G L w) :=
    FloerAnalysis.PolynomialHomology.X_smul_cycleClass h w (hv w)
  have hs : ∀ u, (AddEquiv.ofBijective f hf).symm (f u) = u :=
    (AddEquiv.ofBijective f hf).symm_apply_apply
  rw [e, hs, hs, lowerLevel_apply]

/-- With one arrow, of multiplicity zero and number `a`, the homology is killed by `a`. -/
theorem smul_eq_zero_of_arrow {c : G → G → ℤ → ℤ} {x y : G} (hxy : x ≠ y)
    (hG : ∀ u, u = x ∨ u = y) (hc : ∀ u v n, c u v n ≠ 0 → u = x ∧ v = y ∧ n = 0)
    (h0 : c x y 0 ≠ 0) (v : levelHomology c L) : c x y 0 • v = 0 := by
  classical
  have : Finite G := Finite.of_surjective (fun b : Bool => if b then x else y) fun u =>
    (hG u).elim (fun h => ⟨true, h.symm⟩) fun h => ⟨false, h.symm⟩
  have hf : ∀ u v, {n | c u v n ≠ 0}.Finite := fun u v =>
    (Set.finite_singleton 0).subset fun n hn => (hc u v n hn).2.2
  have hap : ∀ (u : G × L →₀ ℤ) (g : G) (k : L),
      levelDifferential c L u (g, k) = if g = y then u (x, k) * c x y 0 else 0 := fun u g k => by
    induction u using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp [add_mul]
    | single p s =>
      obtain ⟨u, i⟩ := p
      rw [levelDifferential_single_apply fun x y i _ => finite_of_finite hf L x y i]
      by_cases h : u = x ∧ g = y ∧ (i : ℤ) - k = 0
      · obtain ⟨rfl, rfl, h⟩ := h
        rw [if_pos rfl, h, show i = k from Subtype.ext (by omega), Finsupp.single_eq_same]
      · have h0 : c u g ((i : ℤ) - k) = 0 := by
          by_contra h'
          exact h (hc _ _ _ h')
        rw [h0, mul_zero]
        split_ifs with hg
        · rw [Finsupp.single_eq_of_ne, zero_mul]
          intro h'
          rw [Prod.mk.injEq] at h'
          exact h ⟨h'.1.symm, hg, by rw [h'.2, sub_self]⟩
        · rfl
  have h : Commute (lowerLevel ℤ G L) (levelDifferential c L) := by
    refine LinearMap.ext fun v => Finsupp.ext fun ⟨g, k⟩ => ?_
    rw [Module.End.mul_apply, Module.End.mul_apply, hap, lowerLevel_apply, lowerLevel_apply]
    split_ifs with h1 h2 h2
    · rw [hap, if_pos h2]
    · rw [hap, if_neg h2]
    · rw [zero_mul]
    · rfl
  obtain ⟨u, hu, rfl⟩ := exists_cycleClass_eq h v
  have hx : ∀ k, u (x, k) = 0 := fun k => by
    have := DFunLike.congr_fun hu (y, k)
    rw [hap, if_pos rfl] at this
    exact (mul_eq_zero.1 this).resolve_right h0
  let w : G × L →₀ ℤ := u.equivMapDomain ((Equiv.swap x y).prodCongr (Equiv.refl L))
  have hb : levelDifferential c L w = c x y 0 • u := Finsupp.ext fun ⟨g, k⟩ => by
    rw [hap, Finsupp.smul_apply, smul_eq_mul]
    rcases hG g with rfl | rfl
    · rw [if_neg hxy, hx, mul_zero]
    · rw [if_pos rfl, mul_comm]
      simp [w, Finsupp.equivMapDomain_apply]
  have hs : levelDifferential c L (c x y 0 • u) = 0 := by rw [map_smul, hu, smul_zero]
  have e : c x y 0 • cycleClass h u hu = cycleClass h (c x y 0 • u) hs :=
    (map_zsmul (Submodule.mkQ _) _ _).symm.trans (congrArg Submodule.Quotient.mk
      (Subtype.ext (map_zsmul (Module.AEval'.of _) _ _).symm))
  exact e.trans ((cycleClass_eq_zero h).2 ⟨w, hb⟩)

/-- With an arrow of multiplicity zero whose number is a unit, and no arrow between other
generators, the homology of the flavour `+` is zero. -/
theorem subsingleton_plus_of_arrow {c : G → G → ℤ → ℤ} {x y : G} (hxy : x ≠ y)
    (hG : ∀ u, u = x ∨ u = y) (hc : ∀ u v n, c u v n ≠ 0 → u = x ∧ v = y ∧ 0 ≤ n)
    (h0 : IsUnit (c x y 0)) : Subsingleton (levelHomology c Flavour.plus.levels) := by
  have : Finite G := Finite.of_surjective (fun b : Bool => bif b then x else y) fun u =>
    (hG u).elim (fun h => ⟨true, h.symm⟩) fun h => ⟨false, h.symm⟩
  have hbdd : BddBelow Flavour.plus.levels := ⟨0, fun _ hk => hk⟩
  have hneg : ∀ u v n, n < 0 → c u v n = 0 := fun u v n hn => by
    by_contra h
    exact hn.not_ge (hc u v n h).2.2
  have hx : ∀ (v : G × Flavour.plus.levels →₀ ℤ) k,
      levelDifferential c Flavour.plus.levels v (x, k) = 0 := fun v k => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, Finsupp.add_apply, ha, hb, add_zero]
    | single p r =>
      rw [levelDifferential_single_apply fun u v i _ =>
        finite_of_bddBelow (c := c) hneg hbdd u v i, mul_eq_zero]
      by_contra! h
      exact hxy (hc _ _ _ h.2).2.1
  have hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels =
      0 := by
    refine LinearMap.ext fun v => Finset.sum_eq_zero fun p hp => ?_
    have hp1 : p.1 ≠ x := fun h => Finsupp.mem_support_iff.1 hp (by
      rw [show p = (x, p.2) from Prod.ext h rfl]
      exact hx v p.2)
    refine smul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun q => ?_)
    rw [Finsupp.single_eq_zero]
    by_contra h
    exact hp1 (hc _ _ _ h).1
  -- the level zero
  let c' : G → G → ℤ → ℤ := fun u v n => if n = 0 then c u v 0 else 0
  have hat : Subsingleton (levelHomology c Flavour.hat.levels) := by
    have e : levelDifferential c Flavour.hat.levels = levelDifferential c' Flavour.hat.levels := by
      refine congrArg (Finsupp.linearCombination ℤ) (funext fun p => finsum_congr fun p' => ?_)
      rw [show (p.2 : ℤ) = 0 from p.2.2, show (p'.2 : ℤ) = 0 from p'.2.2]
      rfl
    have h : Subsingleton (levelHomology c' Flavour.hat.levels) := by
      refine subsingleton_of_forall_eq 0 fun v => ?_
      have := smul_eq_zero_of_arrow (c := c') hxy hG (fun u v n h => ?_) h0.ne_zero v
      · rcases Int.isUnit_iff.1 h0 with h | h
        · simpa [c', h] using this
        · simpa [c', h] using this
      · have hn : n = 0 := by
          by_contra hn
          exact h (if_neg hn)
        subst hn
        obtain ⟨h1, h2, -⟩ := hc u v 0 h
        exact ⟨h1, h2, rfl⟩
    unfold levelHomology at h ⊢
    rwa [e]
  obtain ⟨i, k, h₁, -, -⟩ := exists_exact_hat_plus hneg hsq
  refine subsingleton_of_forall_eq 0 fun v => ?_
  obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero hbdd v
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    obtain ⟨a, ha⟩ := (h₁ ((X : ℤ[X]) ^ n • v)).1 (by
      show (X : ℤ[X]) • (X : ℤ[X]) ^ n • v = 0
      rw [← mul_smul, ← pow_succ', hn])
    exact ih (by rw [← ha, Subsingleton.elim a 0, map_zero])

end FurtherNotions.PlusHomology
