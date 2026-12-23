/-
The rank of sutured annular homology is even beyond the number of turns of the components.
-/
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.FloerLinks.GrigsbyNi.Parity.ClosedComponent
import Canon.Lemmas.FurtherTheorems.BraidDetection.RayPassages

/-!
# The turns of the components bound the annular degrees of odd rank

Modulo two the generators of one annular degree are counted by the directions of the components of
the diagram whose turns about the origin add up to this degree.  So the rank of the sutured annular
homology is even in every annular degree above the sum of the absolute numbers of turns.

## Main results

* `FurtherTheorems.BraidDetection.exists_marking`: the meetings with the ray, component by component.
* `FurtherTheorems.BraidDetection.even_finrank_of_sum_abs_lt`: the parity.
-/

open Set Diagram KhovanovB FloerLinks.GrigsbyNi FloerLinks.GrigsbyNi.Braiding
open scoped Real

noncomputable section

namespace FurtherTheorems.BraidDetection

variable {k : ℕ} {A : AnnularPD} {o : A.toPD.Orientation} {P : PlaneDiagram k}

/-- Every side of an arc of an annular code that presents a plane diagram belongs to a component;
a choice of sides that goes straight through the crossings agrees with the marked directions
everywhere or nowhere on a component; and the meetings with the path are the passages of the
components through a ray, the marked ones being the clockwise ones. -/
theorem exists_marking (hA : A.Presents o P) :
    ∃ (side : A.toPD.Side → Fin k) (α : ℝ) (par : Fin A.gamma.length → ℝ),
      (∀ S, IsSideChoice A S → GoesStraight A S → ∀ a b, side a = side b →
        (S a == markedSide A o a) = (S b == markedSide A o b)) ∧
      (∀ m, markedSide A o (A.gamma.get m) = true ↔
        0 < planeDet (deriv (P (side (A.gamma.get m))) (par m))
          (P (side (A.gamma.get m)) (par m))) ∧
      (∀ m, ∃ r > 0, P (side (A.gamma.get m)) (par m) = AnnularPD.rayPoint α r) ∧
      (∀ m m', P (side (A.gamma.get m)) (par m) = P (side (A.gamma.get m')) (par m') → m = m') ∧
      (∀ i t, (∃ r > 0, P i t = AnnularPD.rayPoint α r) →
        ∃ m, side (A.gamma.get m) = i ∧ ∃ n : ℤ, t - par m = n * (2 * π)) ∧
      ∀ m, planeDet (deriv (P (side (A.gamma.get m))) (par m))
        (P (side (A.gamma.get m)) (par m)) ≠ 0 := by
  obtain ⟨-, comp, par, loop, hM, ⟨hloop, hloopfree⟩, α, hitComp, hitPar, hmono, hray, hall,
    htrans, hmeet⟩ := hA
  set R := markedSide A o with hR
  set side : A.toPD.Side → Fin k := Sum.elim comp fun p => loop p.1 with hside
  have hmeet' : ∀ m, side (A.gamma.get m) = hitComp m ∧ (R (A.gamma.get m) = true ↔
      0 < planeDet (deriv (P (hitComp m)) (hitPar m)) (P (hitComp m) (hitPar m))) := by
    intro m
    have h := hmeet m
    rcases hg : A.gamma.get m with d | ⟨l, b⟩ <;> rw [hg] at h
    · obtain ⟨hout, hcomp, -⟩ := h
      by_cases hdet : 0 < planeDet (deriv (P (hitComp m)) (hitPar m)) (P (hitComp m) (hitPar m))
      · rw [if_pos hdet] at hout hcomp
        exact ⟨hcomp, by simp [hR, markedSide, hout, hdet]⟩
      · rw [if_neg hdet] at hout hcomp
        rw [o.out_edge] at hout
        refine ⟨by rw [← hcomp, hM.comp_edge]; rfl, ?_⟩
        simpa [hR, markedSide, hdet] using hout
    · obtain ⟨hl, hb⟩ := h
      refine ⟨hl, ?_⟩
      cases b <;> simpa [hR, markedSide] using hb
  refine ⟨side, α, hitPar, fun S hS hSs a b hab => ?_, fun m => ?_, fun m => ?_,
    fun m m' h => hmono.injective ?_, fun i t ht => ?_, fun m => ?_⟩
  · have hmix : ∀ d l, comp d ≠ loop l := fun d l h =>
      hloopfree l (par d) (by rw [← h]; exact hM.mem_crossings d)
    rcases a with d | ⟨l, c⟩ <;> rcases b with d' | ⟨l', c'⟩
    · have h' := hM.rel_of_comp_eq (hab : comp d = comp d')
      clear hab
      induction h' with
      | rel x y hxy =>
        rcases hxy with rfl | rfl
        · rw [show (Sum.inl (A.toPD.edge x) : A.toPD.Side) = A.toPD.otherSide (Sum.inl x) from rfl,
            hS, show R (A.toPD.otherSide (Sum.inl x)) = !R (Sum.inl x) from o.out_edge x]
          cases S (Sum.inl x) <;> cases R (Sum.inl x) <;> rfl
        · rw [hSs, show R (Sum.inl (A.toPD.opp x)) = !R (Sum.inl x) from o.out_opp x]
          cases S (Sum.inl x) <;> cases R (Sum.inl x) <;> rfl
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih ih' => exact ih.trans ih'
    · exact absurd hab (hmix d l')
    · exact absurd hab.symm (hmix d' l)
    · obtain rfl : l = l' := hloop hab
      rcases Bool.eq_or_eq_not c' c with rfl | rfl
      · rfl
      · rw [show (Sum.inr (l, !c) : A.toPD.Side) = A.toPD.otherSide (Sum.inr (l, c)) from rfl, hS]
        change _ = ((!S (Sum.inr (l, c))) == !(!c))
        change (S (Sum.inr (l, c)) == !c) = _
        cases S (Sum.inr (l, c)) <;> cases c <;> rfl
  · rw [(hmeet' m).1]
    exact (hmeet' m).2
  · rw [(hmeet' m).1]
    exact hray m
  · show ‖P (hitComp m) (hitPar m)‖ = ‖P (hitComp m') (hitPar m')‖
    rw [← (hmeet' m).1, ← (hmeet' m').1, h]
  · obtain ⟨m, hm, n, hn⟩ := hall i t ht
    exact ⟨m, (hmeet' m).1.trans hm.symm, n, hn⟩
  · rw [(hmeet' m).1]
    exact htrans m

/-- **The rank is even above the number of turns**: if the components of a plane diagram on the
annulus turn `w i` times about the origin, the sutured annular homology has even rank in every
annular degree `d > ∑ |w i|`. -/
theorem even_finrank_of_sum_abs_lt (hA : A.Presents o P) {θ : Fin k → ℝ → ℝ}
    (hθ : ∀ i, IsAngle (fun t => P i t 0) (fun t => P i t 1) (θ i)) {w : Fin k → ℤ}
    (hw : ∀ i, θ i (2 * π) - θ i 0 = w i * (2 * π)) {d : ℤ} (hd : ∑ i, |w i| < d)
    (F : Type*) [Field F] : Even (Module.finrank F (skhWeightPiece F A d)) := by
  classical
  obtain ⟨side, α, par, hrigid, hmark, hray, hinj, hall, htrans⟩ := exists_marking hA
  rw [even_finrank_skhWeightPiece_iff, ← ZMod.natCast_eq_zero_iff_even, natCast_card_kDegree,
    Finset.filter_false_of_mem, Finset.card_empty, Nat.cast_zero]
  rintro S - ⟨h1, h2, h3⟩
  -- the passages of one component in the marked directions
  have hsum : ∀ i, ∑ m ∈ Finset.univ.filter fun m => side (A.gamma.get m) = i,
      (if markedSide A o (A.gamma.get m) = true then (1 : ℤ) else -1) = -w i := by
    intro i
    rw [← sum_ray_passages (fun t => ((P.contDiff i).differentiable (by simp)) t) (P.periodic i)
      (hθ i) (hw i) (α := α) (Finset.univ.filter fun m => side (A.gamma.get m) = i) par
      (fun m hm => (Finset.mem_filter.1 hm).2 ▸ hray m)
      (fun m hm m' hm' h => hinj m m' (by
        rw [(Finset.mem_filter.1 hm).2, (Finset.mem_filter.1 hm').2]; exact h))
      (fun t ht => by
        obtain ⟨m, hm, n, hn⟩ := hall i t ht
        exact ⟨m, Finset.mem_filter.2 ⟨Finset.mem_univ m, hm⟩, n, hn⟩)
      (fun m hm => (Finset.mem_filter.1 hm).2 ▸ htrans m)]
    refine Finset.sum_congr rfl fun m hm => ?_
    have := hmark m
    rw [(Finset.mem_filter.1 hm).2] at this
    simp only [this]
  -- on each component the choice is the marked direction or its opposite
  have hsign : ∀ i, ∃ τ : Bool, ∀ a, side a = i → S a = (markedSide A o a == τ) := by
    intro i
    by_cases h : ∃ a, side a = i
    · obtain ⟨a₀, ha₀⟩ := h
      refine ⟨S a₀ == markedSide A o a₀, fun a ha => ?_⟩
      have := hrigid S h1 h2 a a₀ (ha.trans ha₀.symm)
      have key : ∀ x y t : Bool, (x == y) = t → x = (y == t) := by decide
      exact key _ _ _ this
    · exact ⟨true, fun a ha => absurd ⟨a, ha⟩ h⟩
  choose τ hτ using hsign
  have hflux : flux A S = ∑ i, (if τ i = true then -w i else w i) := by
    unfold flux
    rw [← Finset.sum_fiberwise Finset.univ fun m => side (A.gamma.get m)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ∀ m ∈ Finset.univ.filter fun m => side (A.gamma.get m) = i,
        (if S (A.gamma.get m) = true then (1 : ℤ) else -1) =
          (if τ i = true then 1 else -1) *
            if markedSide A o (A.gamma.get m) = true then 1 else -1 := fun m hm => by
      rw [hτ i _ (Finset.mem_filter.1 hm).2]
      cases markedSide A o (A.gamma.get m) <;> cases τ i <;> rfl
    rw [Finset.sum_congr rfl hi, ← Finset.mul_sum, hsum i]
    split_ifs <;> ring
  have hle : flux A S ≤ ∑ i, |w i| := by
    rw [hflux]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    exacts [neg_le_abs (w i), le_abs_self (w i)]
  linarith

end FurtherTheorems.BraidDetection

end
