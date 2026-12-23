/-
Alternating sums of skein invariants over the cube of crossing changes of a link diagram.
-/
import Canon.LinkPoly.Homfly
import Canon.LinkPoly.Kauffman
import Canon.Lemmas.Diagram.CrossingChanges
import Canon.Lemmas.Diagram.PlanarResolve
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.RingTheory.Ideal.Operations

/-!
# Skein invariants on the cube of crossing changes

Let `P` be a function on oriented link diagrams that satisfies the skein relation
`a P(L₊) - a⁻¹ P(L₋) = z P(L₀)`, and let `I` be an ideal that contains `a - 1` and `z`.  Then
`P(L₊) - P(L₋)` is a combination, with coefficients in `I`, of the values of `P` on `L₊`, `L₋` and
`L₀`; by induction, the alternating sum of `P` over the diagrams obtained from a planar diagram by
changing the crossings of the subsets of a set of `k` crossings lies in `I ^ k`.  The same holds
for the Dubrovnik form of the Kauffman polynomial.  With `I` the ideal of power series without
constant term, this is the algebraic half of the theorem of Birman and Lin.

## Main results

* `LinkPoly.HomflySkein.sum_crossingChanges_mem_pow`
* `LinkPoly.IsDubrovnik.sum_prod_crossingChanges_mem_pow`,
  `LinkPoly.IsDubrovnikF.sum_crossingChanges_mem_pow`
-/

namespace LinkPoly

open Diagram PD

variable {R : Type*} [CommRing R]

/-- If the alternating sums of a function `P` of oriented diagrams over the cubes of `m` crossing
changes of planar diagrams lie in a submodule, then so do the sums over the corresponding cubes of
a smoothing of a planar diagram at a crossing `c`, indexed by the sets of crossings other than
`c`. -/
theorem sum_resolve_crossingChanges_mem {P : (Σ D : PD, D.Orientation) → R} {J : Ideal R} {m : ℕ}
    (ih : ∀ (D : PD), D.IsPlanar → ∀ (o : D.Orientation) (S : Finset D.Crossing), S.card = m →
      ∑ T ∈ S.powerset, (-1 : R) ^ T.card * P ⟨D.crossingChanges T, o.crossingChanges T⟩ ∈ J)
    (D : PD) (hD : D.IsPlanar) (c : D.Crossing) (b : Bool) (o' : (D.resolve c b).Orientation)
    (S : Finset D.Crossing) (hc : c ∉ S) (hm : S.card = m) :
    ∑ T ∈ S.powerset, (-1 : R) ^ T.card *
      P ⟨(D.resolve c b).crossingChanges (skipPreimage c T),
        o'.crossingChanges (skipPreimage c T)⟩ ∈ J := by
  have h3 := ih (D.resolve c b) (hD.resolve c b) o' (skipPreimage c S)
    ((card_skipPreimage hc).trans hm)
  have h4 := sum_powerset_skipPreimage hc fun T' : Finset (Fin (D.numCrossings - 1)) =>
    (-1 : R) ^ T'.card * P ⟨(D.resolve c b).crossingChanges T', o'.crossingChanges T'⟩
  have h5 := Eq.mpr (congrArg (fun x => x ∈ J) h4) h3
  refine (Finset.sum_congr rfl fun T hT => ?_).subst h5
  show (-1 : R) ^ (skipPreimage c T).card * _ = _
  rw [card_skipPreimage fun h => hc (Finset.mem_powerset.1 hT h)]

/-- **The skein relation on the cube of crossing changes.** Let the function `P` on oriented
diagrams satisfy the skein relation `a P(L₊) - a⁻¹ P(L₋) = z P(L₀)`, and let `I` be an ideal
containing `a - 1` and `z`.  For a planar oriented diagram `D` and a set `S` of crossings of `D`,
the alternating sum of the values of `P` on the diagrams obtained from `D` by changing the
crossings of the subsets `T` of `S`, with the sign `(-1) ^ |T|`, lies in `I ^ |S|`. -/
theorem HomflySkein.sum_crossingChanges_mem_pow {a : Rˣ} {z : R}
    {P : (Σ D : PD, D.Orientation) → R} (h : HomflySkein a z P) (I : Ideal R)
    (ha : (a : R) - 1 ∈ I) (hz : z ∈ I) (D : PD) (hD : D.IsPlanar) (o : D.Orientation)
    (S : Finset D.Crossing) :
    ∑ T ∈ S.powerset, (-1 : R) ^ T.card * P ⟨D.crossingChanges T, o.crossingChanges T⟩ ∈
      I ^ S.card := by
  have ha' : ((a⁻¹ : Rˣ) : R) - 1 ∈ I := by
    have h1 : ((a⁻¹ : Rˣ) : R) - 1 = -((a⁻¹ : Rˣ) : R) * ((a : R) - 1) := by
      have h2 : ((a⁻¹ : Rˣ) : R) * (a : R) = 1 := by simp
      linear_combination h2
    rw [h1]
    exact I.mul_mem_left _ ha
  have ha1 : 1 - (a : R) ∈ I := by
    rw [← neg_sub]
    exact I.neg_mem ha
  have ha1' : 1 - ((a⁻¹ : Rˣ) : R) ∈ I := by
    rw [← neg_sub]
    exact I.neg_mem ha'
  suffices key : ∀ (m : ℕ) (D : PD), D.IsPlanar → ∀ (o : D.Orientation) (S : Finset D.Crossing),
      S.card = m →
      ∑ T ∈ S.powerset, (-1 : R) ^ T.card * P ⟨D.crossingChanges T, o.crossingChanges T⟩ ∈
        I ^ m from key S.card D hD o S rfl
  intro m
  induction m with
  | zero =>
    intro D _ o S _
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ m ih =>
    intro D hD o S hm
    obtain ⟨c, hcS⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    have hcS' : c ∉ S.erase c := Finset.notMem_erase c S
    have hm' : (S.erase c).card = m := by
      rw [Finset.card_erase_of_mem hcS, hm]
      rfl
    have hcT : ∀ T ∈ (S.erase c).powerset, c ∉ T := fun T hT hc =>
      hcS' (Finset.mem_powerset.1 hT hc)
    -- the cubes of dimension `m`
    have A1 := ih D hD o (S.erase c) hm'
    have A2 : ∑ T ∈ (S.erase c).powerset, (-1 : R) ^ T.card *
        P ⟨D.crossingChanges (insert c T), o.crossingChanges (insert c T)⟩ ∈ I ^ m := by
      have h2 := ih (D.crossingChange c) ((D.crossingChange_isPlanar_iff c).2 hD)
        (o.crossingChange c) (S.erase c) hm'
      refine (Finset.sum_congr rfl fun T hT => ?_).subst h2
      rw [D.crossingChange_crossingChanges o T (hcT T hT)]
      rfl
    rw [← Finset.insert_erase hcS, Finset.sum_powerset_insert hcS', ← Finset.sum_add_distrib,
      pow_succ']
    rcases D.sign_eq_one_or o c with hs | hs
    · obtain ⟨o', ho'⟩ := D.exists_isInduced o c
      have A3 := sum_resolve_crossingChanges_mem ih D hD c _ o' (S.erase c) hcS' hm'
      have hterm : ∀ T ∈ (S.erase c).powerset,
          (-1 : R) ^ T.card * P ⟨D.crossingChanges T, o.crossingChanges T⟩ +
            (-1 : R) ^ (insert c T).card *
              P ⟨D.crossingChanges (insert c T), o.crossingChanges (insert c T)⟩ =
          (1 - (a : R)) * ((-1 : R) ^ T.card * P ⟨D.crossingChanges T, o.crossingChanges T⟩) +
            (((a⁻¹ : Rˣ) : R) - 1) * ((-1 : R) ^ T.card *
              P ⟨D.crossingChanges (insert c T), o.crossingChanges (insert c T)⟩) +
            z * ((-1 : R) ^ T.card *
              P ⟨(D.resolve c (D.orientedState o c)).crossingChanges (skipPreimage c T),
                o'.crossingChanges (skipPreimage c T)⟩) := by
        intro T hT
        have hrel := h _ _ _ Fact.out (D.isSkeinTriple_crossingChanges o T (hcT T hT) hs o' ho')
        rw [Finset.card_insert_of_notMem (hcT T hT), pow_succ]
        linear_combination (-1 : R) ^ T.card * hrel
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_mem (add_mem (Ideal.mul_mem_mul ha1 A1) (Ideal.mul_mem_mul ha' A2))
        (Ideal.mul_mem_mul hz A3)
    · obtain ⟨o', ho'⟩ := (D.crossingChange c).exists_isInduced (o.crossingChange c) c
      have A3 := sum_resolve_crossingChanges_mem ih (D.crossingChange c)
        ((D.crossingChange_isPlanar_iff c).2 hD) c _ o' (S.erase c) hcS' hm'
      have hterm : ∀ T ∈ (S.erase c).powerset,
          (-1 : R) ^ T.card * P ⟨D.crossingChanges T, o.crossingChanges T⟩ +
            (-1 : R) ^ (insert c T).card *
              P ⟨D.crossingChanges (insert c T), o.crossingChanges (insert c T)⟩ =
          (1 - ((a⁻¹ : Rˣ) : R)) *
              ((-1 : R) ^ T.card * P ⟨D.crossingChanges T, o.crossingChanges T⟩) +
            ((a : R) - 1) * ((-1 : R) ^ T.card *
              P ⟨D.crossingChanges (insert c T), o.crossingChanges (insert c T)⟩) +
            -z * ((-1 : R) ^ T.card *
              P ⟨((D.crossingChange c).resolve c
                  ((D.crossingChange c).orientedState (o.crossingChange c) c)).crossingChanges
                  (skipPreimage c T),
                o'.crossingChanges (skipPreimage c T)⟩) := by
        intro T hT
        have hrel := h _ _ _ Fact.out (D.isSkeinTriple_crossingChanges_neg o T (hcT T hT) hs o' ho')
        rw [Finset.card_insert_of_notMem (hcT T hT), pow_succ]
        linear_combination (-(-1 : R) ^ T.card) * hrel
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      exact add_mem (add_mem (Ideal.mul_mem_mul ha1' A1) (Ideal.mul_mem_mul ha A2))
        (Ideal.mul_mem_mul (I.neg_mem hz) A3)

/-- If the weighted sums of a function `Λ` of diagrams over the cubes of `m` crossing changes of
planar diagrams lie in a submodule, then so do the sums over the corresponding cubes of a
smoothing of a planar diagram at a crossing `c`, indexed by the sets of crossings other than
`c`. -/
theorem sum_prod_resolve_crossingChanges_mem {Λ : PD → R} {I J : Ideal R} {m : ℕ}
    (ih : ∀ (D : PD), D.IsPlanar → ∀ (S : Finset D.Crossing) (w : D.Crossing → R),
      (∀ x ∈ S, w x - 1 ∈ I) → S.card = m →
      ∑ T ∈ S.powerset, (∏ x ∈ T, -w x) * Λ (D.crossingChanges T) ∈ J)
    (D : PD) (hD : D.IsPlanar) (c : D.Crossing) (b : Bool) (S : Finset D.Crossing) (hc : c ∉ S)
    (w : D.Crossing → R) (hw : ∀ x ∈ S, w x - 1 ∈ I) (hm : S.card = m) :
    ∑ T ∈ S.powerset, (∏ x ∈ T, -w x) *
      Λ ((D.resolve c b).crossingChanges (skipPreimage c T)) ∈ J := by
  have h3 := ih (D.resolve c b) (hD.resolve c b) (skipPreimage c S) (fun x => w (skip c x))
    (fun x hx => hw _ (mem_skipPreimage.1 hx)) ((card_skipPreimage hc).trans hm)
  have h4 := sum_powerset_skipPreimage hc fun T' : Finset (Fin (D.numCrossings - 1)) =>
    (∏ x ∈ T', -w (skip c x)) * Λ ((D.resolve c b).crossingChanges T')
  have h5 := Eq.mpr (congrArg (fun x => x ∈ J) h4) h3
  refine (Finset.sum_congr rfl fun T hT => ?_).subst h5
  show (∏ x ∈ skipPreimage c T, -w (skip c x)) * _ = _
  rw [prod_skipPreimage (fun h => hc (Finset.mem_powerset.1 hT h)) fun x => -w x]

/-- **The Dubrovnik relation on the cube of crossing changes.** Let `Λ` be the Dubrovnik form of
Kauffman's invariant of regular isotopy with parameters `a` and `z`, let `I` be an ideal
containing `z`, and let `w` assign to the crossings of a set `S` of crossings of a planar diagram
`D` weights congruent to `1` modulo `I`.  The sum of the values of `Λ` on the diagrams obtained
from `D` by changing the crossings of the subsets `T` of `S`, each multiplied by the product of
the `-w c` over `c` in `T`, lies in `I ^ |S|`. -/
theorem IsDubrovnik.sum_prod_crossingChanges_mem_pow {a : Rˣ} {z : R} {Λ : PD → R}
    (h : IsDubrovnik a z Λ) (I : Ideal R) (hz : z ∈ I) (D : PD) (hD : D.IsPlanar)
    (S : Finset D.Crossing) (w : D.Crossing → R) (hw : ∀ x ∈ S, w x - 1 ∈ I) :
    ∑ T ∈ S.powerset, (∏ x ∈ T, -w x) * Λ (D.crossingChanges T) ∈ I ^ S.card := by
  suffices key : ∀ (m : ℕ) (D : PD), D.IsPlanar → ∀ (S : Finset D.Crossing) (w : D.Crossing → R),
      (∀ x ∈ S, w x - 1 ∈ I) → S.card = m →
      ∑ T ∈ S.powerset, (∏ x ∈ T, -w x) * Λ (D.crossingChanges T) ∈ I ^ m from
    key S.card D hD S w hw rfl
  intro m
  induction m with
  | zero =>
    intro D _ S _ _ _
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ m ih =>
    intro D hD S w hw hm
    obtain ⟨c, hcS⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    have hcS' : c ∉ S.erase c := Finset.notMem_erase c S
    have hm' : (S.erase c).card = m := by
      rw [Finset.card_erase_of_mem hcS, hm]
      rfl
    have hw' : ∀ x ∈ S.erase c, w x - 1 ∈ I := fun x hx => hw x (Finset.mem_of_mem_erase hx)
    have hcT : ∀ T ∈ (S.erase c).powerset, c ∉ T := fun T hT hc =>
      hcS' (Finset.mem_powerset.1 hT hc)
    have hwc : 1 - w c ∈ I := by
      rw [← neg_sub]
      exact I.neg_mem (hw c hcS)
    have A2 : ∑ T ∈ (S.erase c).powerset, (∏ x ∈ T, -w x) *
        Λ (D.crossingChanges (insert c T)) ∈ I ^ m := by
      have h2 := ih (D.crossingChange c) ((D.crossingChange_isPlanar_iff c).2 hD)
        (S.erase c) w hw' hm'
      refine (Finset.sum_congr rfl fun T hT => ?_).subst h2
      rw [D.crossingChange_crossingChanges_eq T (hcT T hT)]
      rfl
    have A3 := fun b => sum_prod_resolve_crossingChanges_mem ih D hD c b (S.erase c) hcS' w hw' hm'
    have hterm : ∀ T ∈ (S.erase c).powerset,
        (∏ x ∈ T, -w x) * Λ (D.crossingChanges T) +
          (∏ x ∈ insert c T, -w x) * Λ (D.crossingChanges (insert c T)) =
        (1 - w c) * ((∏ x ∈ T, -w x) * Λ (D.crossingChanges (insert c T))) +
          z * ((∏ x ∈ T, -w x) *
            Λ ((D.resolve c false).crossingChanges (skipPreimage c T))) +
          -z * ((∏ x ∈ T, -w x) *
            Λ ((D.resolve c true).crossingChanges (skipPreimage c T))) := by
      intro T hT
      have hrel := h.2.2.2.2.2 _ _ _ _ (PD.planar _).out (PD.planar _).out (PD.planar _).out
        (PD.planar _).out (D.isKauffmanQuadruple_crossingChanges T (hcT T hT))
      rw [Finset.prod_insert (hcT T hT)]
      linear_combination (∏ x ∈ T, -w x) * hrel
    rw [← Finset.insert_erase hcS, Finset.sum_powerset_insert hcS', ← Finset.sum_add_distrib,
      pow_succ', Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    exact add_mem (add_mem (Ideal.mul_mem_mul hwc A2) (Ideal.mul_mem_mul hz (A3 false)))
      (Ideal.mul_mem_mul (I.neg_mem hz) (A3 true))

/-- **The Dubrovnik polynomial on the cube of crossing changes.** Let `F` be the Dubrovnik form of
the Kauffman polynomial of oriented diagrams with parameters `a` and `z`, and let `I` be an ideal
containing `a - 1` and `z`.  For a planar oriented diagram `D` and a set `S` of crossings of `D`,
the alternating sum of the values of `F` on the diagrams obtained from `D` by changing the
crossings of the subsets `T` of `S`, with the sign `(-1) ^ |T|`, lies in `I ^ |S|`. -/
theorem IsDubrovnikF.sum_crossingChanges_mem_pow {a : Rˣ} {z : R}
    {F : (Σ D : PD, D.Orientation) → R} (h : IsDubrovnikF a z F) (I : Ideal R)
    (ha : (a : R) - 1 ∈ I) (hz : z ∈ I) (D : PD) (hD : D.IsPlanar) (o : D.Orientation)
    (S : Finset D.Crossing) :
    ∑ T ∈ S.powerset, (-1 : R) ^ T.card * F ⟨D.crossingChanges T, o.crossingChanges T⟩ ∈
      I ^ S.card := by
  obtain ⟨Λ, hΛ, hF⟩ := h
  have ha' : ((a⁻¹ : Rˣ) : R) - 1 ∈ I := by
    have h1 : ((a⁻¹ : Rˣ) : R) - 1 = -((a⁻¹ : Rˣ) : R) * ((a : R) - 1) := by
      have h2 : ((a⁻¹ : Rˣ) : R) * (a : R) = 1 := by simp
      linear_combination h2
    rw [h1]
    exact I.mul_mem_left _ ha
  have hw : ∀ x ∈ S, (((a ^ (2 * D.sign o x) : Rˣ) : R)) - 1 ∈ I := by
    intro x _
    rcases D.sign_eq_one_or o x with hs | hs
    · have h1 : (((a ^ (2 * D.sign o x) : Rˣ) : R)) - 1 = ((a : R) + 1) * ((a : R) - 1) := by
        rw [hs]
        have h2 : (a ^ (2 * (1 : ℤ)) : Rˣ) = a * a := by
          rw [mul_one, zpow_two]
        rw [h2, Units.val_mul]
        ring
      rw [h1]
      exact I.mul_mem_left _ ha
    · have h1 : (((a ^ (2 * D.sign o x) : Rˣ) : R)) - 1 =
          (((a⁻¹ : Rˣ) : R) + 1) * (((a⁻¹ : Rˣ) : R) - 1) := by
        rw [hs]
        have h2 : (a ^ (2 * (-1 : ℤ)) : Rˣ) = a⁻¹ * a⁻¹ := by
          rw [mul_neg, mul_one, zpow_neg, zpow_two, mul_inv]
        rw [h2, Units.val_mul]
        ring
      rw [h1]
      exact I.mul_mem_left _ ha'
  have key := hΛ.sum_prod_crossingChanges_mem_pow I hz D hD S
    (fun x => ((a ^ (2 * D.sign o x) : Rˣ) : R)) hw
  have hsum : ∑ T ∈ S.powerset, (-1 : R) ^ T.card *
      F ⟨D.crossingChanges T, o.crossingChanges T⟩ =
      ((a ^ (-D.writhe o) : Rˣ) : R) * ∑ T ∈ S.powerset,
        (∏ x ∈ T, -((a ^ (2 * D.sign o x) : Rˣ) : R)) * Λ (D.crossingChanges T) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [hF _ _ (PD.planar _).out, writhe_crossingChanges, Finset.prod_neg]
    have h4 : ∀ U : Finset D.Crossing,
        ∏ x ∈ U, a ^ (2 * D.sign o x) = a ^ (2 * ∑ x ∈ U, D.sign o x) := by
      intro U
      induction U using Finset.induction_on with
      | empty => simp
      | insert x U hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, mul_add, zpow_add]
    have h3 : (a ^ (-(D.writhe o - 2 * ∑ c ∈ T, D.sign o c)) : Rˣ) =
        a ^ (-D.writhe o) * ∏ x ∈ T, a ^ (2 * D.sign o x) := by
      rw [h4, ← zpow_add]
      congr 1
      ring
    rw [h3, Units.val_mul, Units.coe_prod]
    ring
  rw [hsum]
  exact Ideal.mul_mem_left _ _ key

end LinkPoly
