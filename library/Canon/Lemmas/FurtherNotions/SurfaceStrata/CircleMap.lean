/-
Homeomorphisms of the circle that keep the orientation and carry given points to given points.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Pieces
import Canon.Lemmas.JacobiGroup.CircleOrder
import Canon.Lemmas.SkeinStructure.Guts.DiscSlabs

/-!
# Points on a circle in cyclic order

A homeomorphism of the circle that keeps the orientation keeps the order in which points are met
when the circle is passed in the positive direction, and points that are met in the same order are
carried to each other by such a homeomorphism.

## Main results

* `FurtherNotions.SurfaceStrata.angleDiff_lt_iff`: the order of the images.
* `FurtherNotions.SurfaceStrata.exists_isIncreasing`: a homeomorphism with given values.
-/

open ComplementaryLemmas.GluingStage Real Set

noncomputable section

namespace FurtherNotions.SurfaceStrata

/-- Over one turn a lift of a homeomorphism that keeps the orientation moves by one turn. -/
theorem lift_add_two_pi {ψ : Circle ≃ₜ Circle} {f : ℝ → ℝ} (hf : StrictMono f) (hc : Continuous f)
    (hψ : ∀ t, ψ (Circle.exp t) = Circle.exp (f t)) (s : ℝ) : f (s + 2 * π) = f s + 2 * π := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hψ (s + 2 * π)).symm.trans
    ((congrArg ψ (Circle.exp_add_two_pi s)).trans (hψ s)))
  have h0 : f s < f (s + 2 * π) := hf (by linarith [pi_pos])
  have hm0 : (0 : ℝ) < m := by nlinarith [pi_pos]
  have hm1 : 1 ≤ m := Int.add_one_le_iff.2 (by exact_mod_cast hm0)
  rcases hm1.eq_or_lt with rfl | hm2
  · simpa using hm
  · have hm2' : (1 : ℝ) < m := by exact_mod_cast hm2
    have h2 : f s + 2 * π < f (s + 2 * π) := by rw [hm]; nlinarith [pi_pos]
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc (by linarith [pi_pos]) hc.continuousOn
      (show f s + 2 * π ∈ Icc (f s) (f (s + 2 * π)) from ⟨by linarith [pi_pos], h2.le⟩)
    have h3 : t = s := Circle.exp_injOn_Ico (a := s) (b := s + 2 * π) (by simp)
      ⟨ht.1, hf.lt_iff_lt.1 (e ▸ h2)⟩ ⟨le_rfl, by linarith [pi_pos]⟩
      (ψ.injective (by rw [hψ, hψ, e, Circle.exp_add_two_pi]))
    rw [h3] at e
    linarith [pi_pos]

/-- A homeomorphism of the circle that keeps the orientation keeps the order of points. -/
theorem angleDiff_lt_iff {ψ : Circle ≃ₜ Circle} (h : IsIncreasing ψ) (ζ p q : Circle) :
    Circle.angleDiff (ψ ζ) (ψ p) < Circle.angleDiff (ψ ζ) (ψ q) ↔
      Circle.angleDiff ζ p < Circle.angleDiff ζ q := by
  obtain ⟨f, hf, hc, hψ⟩ := h
  obtain ⟨s, rfl⟩ := Circle.exp_surjective ζ
  have key : ∀ p, Circle.angleDiff (ψ (Circle.exp s)) (ψ p) =
      f (Circle.angleDiff (Circle.exp s) p + s) - f s := fun p => by
    have h1 : ψ p = Circle.exp (f (Circle.angleDiff (Circle.exp s) p + s) - f s) *
        ψ (Circle.exp s) := by
      rw [hψ, ← Circle.exp_add, sub_add_cancel, ← hψ, Circle.exp_add, Circle.exp_angleDiff_mul]
    have h2 := Circle.angleDiff_nonneg (Circle.exp s) p
    have h3 := hf (show Circle.angleDiff (Circle.exp s) p + s < s + 2 * π by
      linarith [Circle.angleDiff_lt_two_pi (Circle.exp s) p])
    rw [lift_add_two_pi hf hc hψ] at h3
    exact Circle.angleDiff_eq_of_exp_mul (sub_nonneg.2 (hf.monotone (by linarith))) (by linarith)
      h1.symm
  rw [key, key, sub_lt_sub_iff_right, hf.lt_iff_lt, add_lt_add_iff_right]

/-- Increasing turns from one angle are carried to increasing turns from another. -/
theorem exists_turns {s s' : ℝ} {u u' : List ℝ} (hl : u.length = u'.length)
    (hu : (s :: u ++ [s + 2 * π]).Pairwise (· < ·))
    (hu' : (s' :: u' ++ [s' + 2 * π]).Pairwise (· < ·)) :
    ∃ φ : ℝ ≃o ℝ, (∀ x, φ (x + 2 * π) = φ x + 2 * π) ∧ φ s = s' ∧ u.map φ = u' := by
  have hlen : ∀ {t : ℝ} {v : List ℝ}, v.length = u.length →
      (t :: v ++ [t + 2 * π]).length = u.length + 1 + 1 := fun h => by simp [h]
  obtain ⟨φ, hφ, hP⟩ := SkeinStructure.Guts.exists_periodic_orderIso
    (P := fun j => (s :: u ++ [s + 2 * π]).get (j.cast (hlen rfl).symm))
    (Q := fun j => (s' :: u' ++ [s' + 2 * π]).get (j.cast (hlen hl.symm).symm))
    (fun i j h => hu.sortedLT.strictMono_get h) (fun i j h => hu'.sortedLT.strictMono_get h)
    (T := 2 * π) two_pi_pos (by simp) (by simp)
  refine ⟨φ, hφ, hP 0, List.ext_getElem (by simpa using hl) fun i h h' => ?_⟩
  have hi : i < u.length := by simpa using h
  have := hP ⟨i + 1, by omega⟩
  simpa [List.getElem_append_left, hi, h'] using this

/-- Points that are met after a point are carried to points that are met after another. -/
theorem exists_isIncreasing_cons {ζ ζ' : Circle} {p p' : List Circle} (hl : p.length = p'.length)
    (hp : (ζ :: p).Pairwise fun x y => Circle.angleDiff ζ x < Circle.angleDiff ζ y)
    (hp' : (ζ' :: p').Pairwise fun x y => Circle.angleDiff ζ' x < Circle.angleDiff ζ' y) :
    ∃ ψ : Circle ≃ₜ Circle, IsIncreasing ψ ∧ ψ ζ = ζ' ∧ p.map ψ = p' := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective ζ
  obtain ⟨s', rfl⟩ := Circle.exp_surjective ζ'
  have turns : ∀ {s : ℝ} {p : List Circle}, ((Circle.exp s :: p).Pairwise fun x y =>
      Circle.angleDiff (Circle.exp s) x < Circle.angleDiff (Circle.exp s) y) →
      (s :: p.map (fun x => Circle.angleDiff (Circle.exp s) x + s) ++
        [s + 2 * π]).Pairwise (· < ·) := fun {s p} h => by
    have e : s :: p.map (fun x => Circle.angleDiff (Circle.exp s) x + s) =
        (Circle.exp s :: p).map fun x => Circle.angleDiff (Circle.exp s) x + s := by
      simp [Circle.angleDiff]
    rw [e, List.pairwise_append]
    refine ⟨List.pairwise_map.2 (h.imp fun hxy => by linarith), by simp, ?_⟩
    simp only [List.mem_map, List.mem_singleton]
    rintro _ ⟨x, -, rfl⟩ _ rfl
    linarith [Circle.angleDiff_lt_two_pi (Circle.exp s) x]
  obtain ⟨φ, hφ, h1, h2⟩ := exists_turns (by simpa using hl) (turns hp) (turns hp')
  have hexp : ∀ (s : ℝ) x, Circle.exp (Circle.angleDiff (Circle.exp s) x + s) = x := fun s x => by
    rw [Circle.exp_add, Circle.exp_angleDiff_mul]
  refine ⟨Circle.homeomorphOfOrderIso φ hφ, ⟨φ, φ.strictMono, φ.continuous,
    Circle.homeomorphOfOrderIso_exp φ hφ⟩, by rw [Circle.homeomorphOfOrderIso_exp, h1], ?_⟩
  have h3 := congrArg (List.map Circle.exp) h2
  simp only [List.map_map, Function.comp_def, hexp, List.map_id'] at h3
  rw [← h3]
  refine List.map_congr_left fun x _ => ?_
  rw [← Circle.homeomorphOfOrderIso_exp φ hφ, hexp]

/-- **Points in cyclic order**: two lists of points of the same length, each in the positive
direction from a point, are carried to each other by a homeomorphism that keeps the orientation. -/
theorem exists_isIncreasing {ζ ζ' : Circle} {p p' : List Circle} (hl : p.length = p'.length)
    (hp : p.Pairwise fun x y => Circle.angleDiff ζ x < Circle.angleDiff ζ y)
    (hp' : p'.Pairwise fun x y => Circle.angleDiff ζ' x < Circle.angleDiff ζ' y)
    (h0 : p.head? = some ζ ↔ p'.head? = some ζ') :
    ∃ ψ : Circle ≃ₜ Circle, IsIncreasing ψ ∧ ψ ζ = ζ' ∧ p.map ψ = p' := by
  have hz : ∀ ζ : Circle, Circle.angleDiff ζ ζ = 0 := fun ζ => by simp [Circle.angleDiff]
  have cons : ∀ {ζ x : Circle} {p : List Circle}, x ≠ ζ →
      ((x :: p).Pairwise fun x y => Circle.angleDiff ζ x < Circle.angleDiff ζ y) →
      ((ζ :: x :: p).Pairwise fun x y => Circle.angleDiff ζ x < Circle.angleDiff ζ y) :=
    fun {ζ x p} hx h => List.pairwise_cons.2 ⟨fun y hy => by
      rw [hz]
      rcases List.mem_cons.1 hy with rfl | hy
      · exact Circle.angleDiff_pos hx.symm
      · exact (Circle.angleDiff_pos hx.symm).trans (List.rel_of_pairwise_cons h hy), h⟩
  match p, p' with
  | [], [] => exact exists_isIncreasing_cons rfl (by simp) (by simp)
  | x :: p, y :: p' =>
    simp only [List.head?_cons, Option.some.injEq] at h0
    by_cases hx : x = ζ
    · obtain rfl := hx
      obtain rfl := h0.1 rfl
      obtain ⟨ψ, h1, h2, h3⟩ := exists_isIncreasing_cons (by simpa using hl) hp hp'
      exact ⟨ψ, h1, h2, by rw [List.map_cons, h2, h3]⟩
    · exact exists_isIncreasing_cons hl (cons hx hp) (cons (fun h => hx (h0.2 h)) hp')

end FurtherNotions.SurfaceStrata
