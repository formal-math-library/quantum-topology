/-
Invariance of the homology of every flavour of graded complexes from that of hat.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.WeightedCone
import Canon.Lemmas.HeegaardFloer.GradedTower

/-!
# Graded complexes: invariance of all flavours from that of hat

Let finitely many generators carry counts that lower a degree `M x + 2 i` of `[x, i]` by one, as
they do for a torsion `Spin^c` structure.  A chain of a given lowest degree then has levels
bounded below in terms of that degree, so the reduction by top levels that kills a cycle when the
hat complex is acyclic stops also on `-` and `∞`.  Hence a chain map of degree zero that induces
a bijection on hat homology induces one in every flavour, with no homotopy inverse (Ozsváth and
Szabó prove invariance of all flavours with homotopy inverses; here the grading replaces them).

## Main results

* `FloerAnalysis.GradedTower.mem_range_of_hat`: acyclicity of hat gives that of every flavour.
* `FloerAnalysis.GradedTower.exists_linearEquiv_of_hat`: invariance of every flavour from hat.
-/

open scoped Polynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis.FlavourLevels

noncomputable section

namespace FloerAnalysis.GradedTower

variable {R : Type*} [CommRing R] {G G' : Type*}

variable (R G) in
open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private def levelShift (e : ℤ) (L L' : Set ℤ) : (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply {L L' : Set ℤ} (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
    levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [levelShift, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (i : ℤ) + e ∈ L' := by rw [he]; exact k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) - e ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) - e, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) - e = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hL]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        exact fun h' => he (congrArg (fun p : G × L' => (p.2 : ℤ)) h').symm
      · simp

/-- **An acyclic hat complex gives an acyclic complex of every flavour** when the counts are
graded. -/
theorem mem_range_of_hat [Finite G] {c : G → G → ℤ → R} {M : G → ℤ} (H : IsGradedBy c M)
    (f : Flavour) (hsq : ∀ v, levelMap c f.levels (levelMap c f.levels v) = 0)
    (hhat : ∀ v, levelMap c Flavour.hat.levels v = 0 →
      v ∈ LinearMap.range (levelMap c Flavour.hat.levels))
    (v : G × f.levels →₀ R) (hv : levelMap c f.levels v = 0) :
    v ∈ LinearMap.range (levelMap c f.levels) := by
  classical
  have hs : ∀ L : Set ℤ, IsSummable c L := isSummable_of_finite H.finite
  obtain ⟨B, hB⟩ := (Set.finite_range M).bddAbove
  suffices key : ∀ (k : ℕ) (N m : ℤ) (v : G × f.levels →₀ R), N * 2 + B < m + k →
      (∀ p, v p ≠ 0 → (p.2 : ℤ) ≤ N ∧ m ≤ M p.1 + 2 * (p.2 : ℤ)) →
      levelMap c f.levels v = 0 → v ∈ LinearMap.range (levelMap c f.levels) by
    obtain ⟨N, hN⟩ := (v.support.image fun p => (p.2 : ℤ)).bddAbove
    obtain ⟨m, hm⟩ := (v.support.image fun p => M p.1 + 2 * (p.2 : ℤ)).bddBelow
    refine key (N * 2 + B - m + 1).toNat N m v (by omega) (fun p hp => ⟨hN ?_, hm ?_⟩) hv <;>
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hp))
  intro k
  induction k with
  | zero =>
    intro N m v hk hsup _
    rw [show v = 0 from Finsupp.ext fun p => by
      by_contra hp
      have := hsup p hp
      have := hB ⟨p.1, rfl⟩
      omega]
    exact zero_mem _
  | succ k ih =>
    intro N m v hk hsup hv
    by_cases hNL : N ∈ f.levels
    swap
    · refine ih (N - 1) m v (by omega) (fun p hp => ?_) hv
      have := hsup p hp
      have : (p.2 : ℤ) ≠ N := fun h => hNL (h ▸ p.2.2)
      omega
    -- the part of the top level, as a chain of hat
    set w := levelShift R G (-N) f.levels Flavour.hat.levels v
    have hw : ∀ x : G, w (x, ⟨0, rfl⟩) = v (x, ⟨N, hNL⟩) := fun x => by
      rw [levelShift_apply, dif_pos (show (0 : ℤ) - -N ∈ f.levels by simpa using hNL)]
      congr 2
      exact Subtype.ext (show (0 : ℤ) - -N = N by omega)
    have := Fintype.ofFinite G
    have hwz : levelMap c Flavour.hat.levels w = 0 := by
      refine Finsupp.ext fun ⟨y, ⟨j, (hj : j = 0)⟩⟩ => ?_
      subst hj
      have h0 := DFunLike.congr_fun hv (y, ⟨N, hNL⟩)
      rw [levelMap_apply (hs _), Finsupp.coe_zero, Pi.zero_apply] at h0
      rw [levelMap_apply (hs _), Finsupp.coe_zero, Pi.zero_apply, ← h0,
        Finsupp.sum, Finsupp.sum]
      refine Finset.sum_bij_ne_zero (fun p _ _ => (p.1, ⟨N, hNL⟩))
        (fun p hp _ => ?_) (fun p _ _ q _ _ e => ?_) (fun q hq hne => ?_) fun p _ _ => ?_
      · obtain ⟨x, ⟨i, rfl⟩⟩ := p
        rw [Finsupp.mem_support_iff, hw] at hp
        exact Finsupp.mem_support_iff.2 hp
      · obtain ⟨x, ⟨i, rfl⟩⟩ := p
        obtain ⟨x', ⟨i', rfl⟩⟩ := q
        simp only [Prod.mk.injEq] at e
        rw [e.1]
      · obtain ⟨x, i⟩ := q
        have hiN : (i : ℤ) = N := by
          have h1 := (hsup (x, i) (Finsupp.mem_support_iff.1 hq)).1
          by_contra hne'
          exact hne (by simp [H.eq_zero_of_neg x y ((i : ℤ) - N) (by simp only at h1; omega)])
        obtain rfl : i = ⟨N, hNL⟩ := Subtype.ext hiN
        refine ⟨(x, ⟨0, rfl⟩), Finsupp.mem_support_iff.2 ?_, ?_, rfl⟩
        · rw [hw]
          exact Finsupp.mem_support_iff.1 hq
        · simpa [hw] using hne
      · obtain ⟨x, ⟨i, rfl⟩⟩ := p
        simp [hw]
    obtain ⟨e₀, he₀⟩ := hhat w hwz
    -- the boundary can be taken in the degrees above those of `v`
    set e := e₀.filter fun p => m < M p.1 + 2 * N with he'
    have he : levelMap c Flavour.hat.levels e = w := by
      refine Finsupp.ext fun ⟨y, ⟨j, (hj : j = 0)⟩⟩ => ?_
      subst hj
      by_cases hy : m ≤ M y + 2 * N
      · rw [← he₀, levelMap_apply (hs _), levelMap_apply (hs _), he',
          Finsupp.sum_of_support_subset _ (s := e₀.support)
            (by rw [Finsupp.support_filter]; exact Finset.filter_subset _ _) _ (by simp),
          Finsupp.sum]
        refine Finset.sum_congr rfl fun ⟨x, ⟨i, (hi : i = 0)⟩⟩ _ => ?_
        subst hi
        by_cases hx : c x y (0 - 0) = 0
        · rw [sub_zero] at hx; simp [hx]
        · have := H.degree_eq x y _ hx
          rw [Finsupp.filter_apply_pos]
          simp only
          omega
      · rw [hw, levelMap_apply (hs _), show v (y, ⟨N, hNL⟩) = 0 by
          by_contra h
          exact hy (hsup _ h).2]
        refine Finset.sum_eq_zero fun ⟨x, ⟨i, (hi : i = 0)⟩⟩ hx => ?_
        subst hi
        rw [he', Finsupp.support_filter, Finset.mem_filter] at hx
        by_cases hc : c x y (0 - 0) = 0
        · rw [sub_zero] at hc; simp [hc]
        · have := H.degree_eq x y _ hc
          have := hx.2
          simp only at this
          omega
    set e' := levelShift R G N Flavour.hat.levels f.levels e
    have he'a : ∀ p, e' p ≠ 0 → (p.2 : ℤ) = N ∧ m < M p.1 + 2 * N := fun p hp => by
      obtain ⟨x, i⟩ := p
      rw [levelShift_apply] at hp
      split_ifs at hp with h
      · refine ⟨sub_eq_zero.1 h, ?_⟩
        by_contra hc
        exact hp (by rw [he', Finsupp.filter_apply_neg]; exact hc)
      · exact absurd rfl hp
    have hb : v - levelMap c f.levels e' ∈ LinearMap.range (levelMap c f.levels) := by
      refine ih (N - 1) m _ (by omega) (fun p hp => ?_) (by rw [map_sub, hv, hsq, sub_zero])
      obtain ⟨y, j⟩ := p
      simp only
      rw [Finsupp.sub_apply, levelMap_apply (hs _)] at hp
      have hmem : (j : ℤ) ≤ N ∧ m ≤ M y + 2 * (j : ℤ) := by
        by_cases hvj : v (y, j) = 0
        · rw [hvj, zero_sub, neg_ne_zero] at hp
          obtain ⟨q, hq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
          obtain ⟨h1, h2⟩ := he'a q (Finsupp.mem_support_iff.1 hq)
          have hc := right_ne_zero_of_mul hne
          have := H.degree_eq _ _ _ hc
          have : 0 ≤ (q.2 : ℤ) - j := by
            by_contra h
            exact hc (H.eq_zero_of_neg _ _ _ (by omega))
          omega
        · exact hsup (y, j) hvj
      refine ⟨?_, hmem.2⟩
      by_contra hlt
      obtain rfl : j = ⟨N, hNL⟩ := Subtype.ext (show (j : ℤ) = N by omega)
      refine hp (sub_eq_zero.2 ?_)
      rw [← hw, ← he, levelMap_apply (hs _)]
      simp only [e', levelShift, Finsupp.linearCombination_apply]
      rw [Finsupp.sum_sum_index (by simp) fun _ _ _ => add_mul _ _ _]
      refine Finsupp.sum_congr fun p _ => ?_
      obtain ⟨x, ⟨i, rfl⟩⟩ := p
      rw [dif_pos (show (0 : ℤ) + N ∈ f.levels by rwa [zero_add]), Finsupp.smul_single,
        smul_eq_mul, mul_one, Finsupp.sum_single_index (by simp)]
      simp
    simpa using add_mem hb (LinearMap.mem_range_self (levelMap c f.levels) e')

/-- The degree on the generators of a mapping cone. -/
def coneDegree (M : G → ℤ) (M' : G' → ℤ) : G ⊕ G' → ℤ :=
  Sum.elim (fun x => M x + 1) M'

/-- **Invariance of every flavour from that of hat** for graded complexes: a chain map of degree
zero that is injective and surjective on hat homology gives an isomorphism over the polynomials in
each flavour. -/
theorem exists_linearEquiv_of_hat [Finite G] [Finite G'] {c : G → G → ℤ → R}
    {c' : G' → G' → ℤ → R} {a : G → G' → ℤ → R} {M : G → ℤ} {M' : G' → ℤ}
    (H : IsGradedBy c M) (H' : IsGradedBy c' M') (ha : ∀ x y n, n < 0 → a x y n = 0)
    (hdeg : ∀ x y n, a x y n ≠ 0 → M x - M' y + 2 * n = 0) (f : Flavour)
    (hsq : ∀ v, levelMap c f.levels (levelMap c f.levels v) = 0)
    (hsq' : ∀ v, levelMap c' f.levels (levelMap c' f.levels v) = 0)
    (hchain : ∀ v, levelMap c' f.levels (levelMap a f.levels v) =
      levelMap a f.levels (levelMap c f.levels v))
    (hchain₀ : ∀ v, levelMap c' Flavour.hat.levels (levelMap a Flavour.hat.levels v) =
      levelMap a Flavour.hat.levels (levelMap c Flavour.hat.levels v))
    (hinj : ∀ v, levelMap c Flavour.hat.levels v = 0 →
      levelMap a Flavour.hat.levels v ∈ LinearMap.range (levelMap c' Flavour.hat.levels) →
        v ∈ LinearMap.range (levelMap c Flavour.hat.levels))
    (hsurj : ∀ w, levelMap c' Flavour.hat.levels w = 0 → ∃ v,
      levelMap c Flavour.hat.levels v = 0 ∧
        levelMap a Flavour.hat.levels v - w ∈ LinearMap.range (levelMap c' Flavour.hat.levels)) :
    Nonempty (levelHomology c f.levels ≃ₗ[R[X]] levelHomology c' f.levels) := by
  have hafin : ∀ x y, {n | a x y n ≠ 0}.Finite := fun x y =>
    Set.Subsingleton.finite fun n hn k hk => by
      have := hdeg x y n hn
      have := hdeg x y k hk
      omega
  have Hc : IsGradedBy (coneCoeff c c' a) (coneDegree M M') := by
    refine ⟨coneCoeff_neg H.eq_zero_of_neg H'.eq_zero_of_neg ha, ?_⟩
    rintro (x | x) (y | y) n hn <;> simp only [coneCoeff, neg_ne_zero, ne_eq] at hn <;>
      simp only [coneDegree, Sum.elim_inl, Sum.elim_inr]
    · have := H.degree_eq x y n hn
      omega
    · have := hdeg x y n hn
      omega
    · exact absurd trivial hn
    · exact H'.degree_eq x y n hn
  have hs := fun L : Set ℤ => isSummable_of_finite H.finite L
  have hs' := fun L : Set ℤ => isSummable_of_finite H'.finite L
  have hsa := fun L : Set ℤ => isSummable_of_finite hafin L
  have hacyc : ∀ u, levelMap (coneCoeff c c' a) Flavour.hat.levels u = 0 →
      u ∈ LinearMap.range (levelMap (coneCoeff c c' a) Flavour.hat.levels) := fun u hu => by
    obtain ⟨d₁, d₂⟩ := cone_differential (hs _) (hs' _) (hsa _) u
    rw [hu, map_zero, eq_comm, neg_eq_zero] at d₁
    rw [hu, map_zero, eq_comm] at d₂
    set v := coneFst R G G' _ u
    set b := coneSnd R G G' _ u
    obtain ⟨e, he⟩ := hinj v d₁ ⟨-b, by rw [map_neg, ← eq_neg_of_add_eq_zero_left d₂]⟩
    have hb : levelMap c' Flavour.hat.levels (b + levelMap a Flavour.hat.levels e) = 0 := by
      rw [map_add, hchain₀, he, add_comm]
      exact d₂
    obtain ⟨z, hz, t, ht⟩ := hsurj _ hb
    refine ⟨coneInl R G G' _ (z - e) + coneInr R G G' _ (-t), cone_ext ?_ ?_⟩
    · simp [(cone_differential (hs _) (hs' _) (hsa _) _).1, hz, he, v]
    · simp only [(cone_differential (hs _) (hs' _) (hsa _) _).2, map_add, cone_proj_incl.1,
        cone_proj_incl.2.1, cone_proj_incl.2.2.1, cone_proj_incl.2.2.2, map_sub,
        map_neg, map_zero, ht, b]
      abel
  have hac := mem_range_of_hat Hc f (cone_sq (hs _) (hs' _) (hsa _) hsq hsq' hchain) hacyc
  have hU := H.commute f
  have hU' := H'.commute f
  obtain ⟨Φ, hΦ⟩ := PolynomialHomology.exists_map hU hU' (levelMap a f.levels)
    (fun v hv => by
      change levelMap c' _ (levelMap a _ v) = 0
      rw [hchain, show levelMap c f.levels v = 0 from hv, map_zero])
    (fun v => ⟨levelMap a _ v, hchain v⟩)
    (fun v _ => by rw [lowerLevel_levelMap _ (hsa _) ha, sub_self]; exact zero_mem _)
  refine ⟨LinearEquiv.ofBijective Φ ⟨(injective_iff_map_eq_zero Φ).2 fun q hq => ?_, fun q => ?_⟩⟩
  · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq hU q
    replace hv : levelMap c f.levels v = 0 := hv
    rw [hΦ] at hq
    obtain ⟨e, he⟩ := (cycleClass_eq_zero hU').1 hq
    replace he : levelMap c' f.levels e = levelMap a f.levels v := he
    obtain ⟨u, hu⟩ := hac (coneInl R G G' _ v - coneInr R G G' _ e) (cone_ext
      (by simp [(cone_differential (hs _) (hs' _) (hsa _) _).1, hv])
      (by simp [(cone_differential (hs _) (hs' _) (hsa _) _).2, he]))
    refine (cycleClass_eq_zero hU).2 ⟨-coneFst R G G' _ u, ?_⟩
    have := (cone_differential (hs f.levels) (hs' _) (hsa _) u).1
    rw [hu] at this
    simp only [map_sub, cone_proj_incl.1, cone_proj_incl.2.2.1, sub_zero] at this
    rw [map_neg]
    exact this.symm
  · obtain ⟨w, hw, rfl⟩ := exists_cycleClass_eq hU' q
    replace hw : levelMap c' f.levels w = 0 := hw
    obtain ⟨u, hu⟩ := hac (coneInr R G G' _ w) (cone_ext
      (by simp [(cone_differential (hs _) (hs' _) (hsa _) _).1])
      (by simp [(cone_differential (hs _) (hs' _) (hsa _) _).2, hw]))
    obtain ⟨e₁, e₂⟩ := cone_differential (hs _) (hs' _) (hsa _) u
    rw [hu, cone_proj_incl.2.2.1, eq_comm, neg_eq_zero] at e₁
    rw [hu, cone_proj_incl.2.2.2] at e₂
    refine ⟨cycleClass hU (coneFst R G G' _ u) e₁, (hΦ _ _).trans (cycleClass_eq hU' ?_)⟩
    exact ⟨-coneSnd R G G' _ u, by
      change levelMap c' _ _ = _
      rw [map_neg, e₂]
      abel⟩

end FloerAnalysis.GradedTower
