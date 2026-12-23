/-
Closed curves that show a picture of two arcs, and closed curves that agree outside the cube.
-/
import Canon.Lemmas.Links2.FramedPoints
import Canon.Lemmas.Links2.Proofs.Knot.FramedWrithe
import Canon.Lemmas.Links2.Proofs.SkeinPicture.TwoArcs
import Canon.Published2.SkeinPicture

/-!
# Framed links that show a picture or agree outside the cube

The proofs about the writhe compare the side vectors of closed curves with each other and with those
of a picture.  The official notions compare framings up to positive multiples and multiples of the
velocity.

## Main results

* `Published2.Links.SkeinPicture.shows_iff`: a framed link shows a string tangle if and only if it
  shows the picture of the tangle with side vectors that define the same framing.
* `Published2.Links.SkeinPicture.agreeOutside_iff`: two framed links are identical outside the cube
  if and only if they agree with each other there after a change of the side vectors of the second
  one that keeps its framing.
-/

noncomputable section

namespace Published2.Links.SkeinPicture

open Homfly.Writhe Published2.Links.FramedWrithe Set Skein
open scoped Real

/-- Two pairs of a velocity and a side vector that define the same direction and framing: the first
velocity is a positive multiple of the second one, and the first side vector is a positive multiple
of the second one plus a multiple of the velocity. -/
def SameFrame (v f v' f' : EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∃ p > (0 : ℝ), v = p • v') ∧ ∃ e > (0 : ℝ), ∃ b : ℝ, f = e • f' + b • v'

namespace SameFrame

variable {v f v' f' v'' f'' : EuclideanSpace ℝ (Fin 3)}

/-- A pair defines the same framing as itself. -/
theorem refl (v f : EuclideanSpace ℝ (Fin 3)) : SameFrame v f v f :=
  ⟨⟨1, one_pos, (one_smul _ _).symm⟩, 1, one_pos, 0, by simp⟩

/-- To define the same framing is symmetric. -/
theorem symm (h : SameFrame v f v' f') : SameFrame v' f' v f := by
  obtain ⟨⟨p, hp, rfl⟩, e, he, b, rfl⟩ := h
  refine ⟨⟨p⁻¹, inv_pos.2 hp, (inv_smul_smul₀ hp.ne' _).symm⟩, e⁻¹, inv_pos.2 he,
    -(e⁻¹ * b * p⁻¹), ?_⟩
  rw [smul_add, inv_smul_smul₀ he.ne', smul_smul, smul_smul, add_assoc, ← add_smul, neg_mul,
    inv_mul_cancel_right₀ hp.ne', add_neg_cancel, zero_smul, add_zero]

/-- To define the same framing is transitive. -/
theorem trans (h : SameFrame v f v' f') (h' : SameFrame v' f' v'' f'') :
    SameFrame v f v'' f'' := by
  obtain ⟨⟨p, hp, rfl⟩, e, he, b, rfl⟩ := h
  obtain ⟨⟨p', hp', rfl⟩, e', he', b', rfl⟩ := h'
  refine ⟨⟨p * p', mul_pos hp hp', smul_smul _ _ _⟩, e * e', mul_pos he he', e * b' + b * p', ?_⟩
  rw [smul_add, smul_smul, smul_smul, smul_smul, add_assoc, ← add_smul]

end SameFrame

/-- The framed points of a curve are the triples of a point with vectors that define the direction
and the framing there. -/
theorem mem_framedPointsOn {γ g : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ}
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    q ∈ Homfly.framedPointsOn γ g s ↔
      ∃ t ∈ s, q.1 = γ t ∧ SameFrame q.2.1 q.2.2 (deriv γ t) (g t) := by
  constructor
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    exact ⟨t, ht, rfl, ⟨a, ha, rfl⟩, e, he, b, rfl⟩
  · rintro ⟨t, ht, h, ⟨a, ha, h1⟩, e, he, b, h2⟩
    exact ⟨t, ht, a, e, b, ha, he, Prod.ext h (Prod.ext h1 h2)⟩

variable {m n : ℕ} (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) m)
  (L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) (T : StringTangle standardBall 2)

/-- The framed points of a link, with the parameter divided by `2π`. -/
theorem mem_linkPoints
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    q ∈ Published2.SkeinPicture.linkPoints L ↔ ∃ i t, q.1 = quick L.toFun i t ∧
      SameFrame q.2.1 q.2.2 (deriv (quick L.toFun i) t) (quick L.framing i t) := by
  rw [Published2.SkeinPicture.linkPoints, mem_iUnion]
  refine exists_congr fun i => ?_
  have h := Published2.SkeinPicture.framedPointsOn_comp_mul_add (L.toFun i) (L.framing i)
    Real.two_pi_pos 0 univ
  have hs : (fun t : ℝ => 2 * π * t + 0) '' univ = univ :=
    image_univ_of_surjective fun t => ⟨(2 * π)⁻¹ * t, by field_simp; ring⟩
  rw [hs] at h
  simp only [add_zero] at h
  rw [← h, mem_framedPointsOn]
  simp only [mem_univ, true_and]
  rfl

/-- The framed points of a string tangle, run over `[-3, 3]`. -/
theorem mem_tanglePoints
    {q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)} :
    q ∈ Published2.SkeinPicture.tanglePoints T ↔ ∃ r, ∃ x ∈ Icc (-3 : ℝ) 3, q.1 = arc T r x ∧
      SameFrame q.2.1 q.2.2 (deriv (arc T r) x) (side T r x) := by
  rw [Published2.SkeinPicture.tanglePoints, mem_iUnion]
  refine exists_congr fun r => ?_
  have h := Published2.SkeinPicture.framedPointsOn_comp_mul_add (T.string r) (T.framing r)
    (c := 6⁻¹) (by norm_num) 2⁻¹ (Icc (-3) 3)
  have hs : (fun t : ℝ => 6⁻¹ * t + 2⁻¹) '' Icc (-3) 3 = Icc 0 1 := by
    refine Subset.antisymm (image_subset_iff.2 fun x hx => param_mem hx) fun t ht =>
      ⟨6 * t - 3, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
  rw [hs] at h
  rw [← h, mem_framedPointsOn]
  rfl

/-- **Framed links that show a string tangle.**  A framed link shows a string tangle of the cube
with two strings if and only if, in the sense of the proofs, it shows the two strings with some side
vectors `M` that define the framing of the tangle: they are positive multiples of its vectors plus
multiples of the velocity. -/
theorem shows_iff : Published2.SkeinPicture.Shows id T L ↔
    ∃ M, Shows (arc T) M (quick L.toFun) (quick L.framing) ∧ ∀ r, ∀ x ∈ Icc (-3 : ℝ) 3,
      ∃ e > (0 : ℝ), ∃ b : ℝ, M r x = e • side T r x + b • deriv (arc T r) x := by
  have hL := isFramed L
  have hid : Published2.SkeinPicture.Shows id T L ↔ ∀ q, q ∈ Published2.SkeinPicture.linkPoints L ∧
      q.1 ∈ standardBall ↔ q ∈ Published2.SkeinPicture.tanglePoints T := by
    simp [Published2.SkeinPicture.Shows, Set.ext_iff]
  rw [hid]
  constructor
  · intro h
    have h1 : ∀ r x, ∃ w, x ∈ Icc (-3 : ℝ) 3 → ∃ i t, quick L.toFun i t = arc T r x ∧
        SameFrame (deriv (quick L.toFun i) t) w (deriv (arc T r) x) (side T r x) ∧
          quick L.framing i t = w := fun r x => by
      by_cases hx : x ∈ Icc (-3 : ℝ) 3
      · obtain ⟨i, t, h1, h2⟩ := (mem_linkPoints L).1 ((h (_, _, _)).2 ((mem_tanglePoints T).2
          ⟨r, x, hx, rfl, .refl _ _⟩)).1
        exact ⟨_, fun _ => ⟨i, t, h1.symm, h2.symm, rfl⟩⟩
      · exact ⟨0, fun hx' => absurd hx' hx⟩
    choose M hM using h1
    refine ⟨M, ⟨fun i t hit => ?_, fun r x hx => ?_⟩, fun r x hx => ?_⟩
    · obtain ⟨r, x, hx, h1, -⟩ := (mem_tanglePoints T).1 ((h (_, _, _)).1 ⟨(mem_linkPoints L).2
        ⟨i, t, rfl, .refl _ _⟩, hit⟩)
      exact ⟨r, x, hx, h1⟩
    · obtain ⟨i, t, h1, h2, h3⟩ := hM r x hx
      exact ⟨i, t, h1, h2.1, h3⟩
    · obtain ⟨i, t, -, h2, -⟩ := hM r x hx
      exact h2.2
  · rintro ⟨M, hM, h⟩ q
    have key : ∀ r, ∀ x ∈ Icc (-3 : ℝ) 3, ∃ i t, quick L.toFun i t = arc T r x ∧
        SameFrame (deriv (quick L.toFun i) t) (quick L.framing i t) (deriv (arc T r) x)
          (side T r x) := fun r x hx => by
      obtain ⟨i, t, h1, h2, h3⟩ := hM.exists_eq r x hx
      exact ⟨i, t, h1, h2, h3 ▸ h r x hx⟩
    rw [mem_linkPoints, mem_tanglePoints]
    constructor
    · rintro ⟨⟨i, t, h1, h2⟩, h3⟩
      obtain ⟨r, x, hx, h4⟩ := hM.mem i t (h1 ▸ h3)
      obtain ⟨j, t', h5, h6⟩ := key r x hx
      obtain ⟨rfl, h7, h8, -⟩ := hL.eq_of_eq (h4.trans h5.symm)
      exact ⟨r, x, hx, h1.trans h4, h2.trans (h7 ▸ h8 ▸ h6)⟩
    · rintro ⟨r, x, hx, h1, h2⟩
      obtain ⟨i, t, h3, h4⟩ := key r x hx
      exact ⟨⟨i, t, h1.trans h3.symm, h2.trans h4.symm⟩,
        h1 ▸ string_mem_standardBall r (param_mem hx)⟩

/-- **Framed links that are identical outside the cube.**  Two framed links are identical outside
the cube if and only if there are side vectors `N` that define the framing of the second one and
with which, in the sense of the proofs, each of the two links agrees with the other there. -/
theorem agreeOutside_iff : Published2.SkeinPicture.AgreeOutside standardBall L L' ↔
    ∃ N, (∀ i t, ∃ e > (0 : ℝ), ∃ b : ℝ,
        N i t = e • quick L'.framing i t + b • deriv (quick L'.toFun i) t) ∧
      Agree (quick L.toFun) (quick L.framing) (quick L'.toFun) N ∧
      Agree (quick L'.toFun) N (quick L.toFun) (quick L.framing) := by
  have hL := isFramed L
  have hout : Published2.SkeinPicture.AgreeOutside standardBall L L' ↔
      ∀ q, q.1 ∉ standardBall → (q ∈ Published2.SkeinPicture.linkPoints L ↔
        q ∈ Published2.SkeinPicture.linkPoints L') := by
    simp only [Published2.SkeinPicture.AgreeOutside, Set.ext_iff, mem_sdiff, mem_preimage,
      and_congr_left_iff]
  rw [hout]
  constructor
  · intro h
    have h1 : ∀ i t, ∃ w, (∃ e > (0 : ℝ), ∃ b : ℝ,
        w = e • quick L'.framing i t + b • deriv (quick L'.toFun i) t) ∧
        (quick L'.toFun i t ∉ standardBall → ∃ j u, quick L'.toFun i t = quick L.toFun j u ∧
          (∃ p > (0 : ℝ), deriv (quick L'.toFun i) t = p • deriv (quick L.toFun j) u) ∧
          w = quick L.framing j u) := fun i t => by
      by_cases ht : quick L'.toFun i t ∈ standardBall
      · exact ⟨_, (SameFrame.refl _ _).2, absurd ht⟩
      · obtain ⟨j, u, h1, h2⟩ := (mem_linkPoints L).1 ((h (_, _, _) ht).2 ((mem_linkPoints L').2
          ⟨i, t, rfl, .refl _ _⟩))
        exact ⟨_, h2.symm.2, fun _ => ⟨j, u, h1, h2.1, rfl⟩⟩
    choose N hN hN' using h1
    refine ⟨N, hN, fun i t ht => ?_, hN'⟩
    obtain ⟨j, u, h1, h2⟩ := (mem_linkPoints L').1 ((h (_, _, _) ht).1 ((mem_linkPoints L).2
      ⟨i, t, rfl, .refl _ _⟩))
    have h1 : quick L.toFun i t = quick L'.toFun j u := h1
    obtain ⟨k, w, h3, -, h4⟩ := hN' j u (h1 ▸ ht)
    exact ⟨j, u, h1, h2.1, (hL.eq_of_eq (h1.trans h3)).2.2.1.trans h4.symm⟩
  · rintro ⟨N, hN, h1, h2⟩ q hq
    rw [mem_linkPoints, mem_linkPoints]
    constructor
    · rintro ⟨i, t, h3, h4⟩
      obtain ⟨j, u, h5, h6, h7⟩ := h1 i t (h3 ▸ hq)
      exact ⟨j, u, h3.trans h5, h4.trans ⟨h6, h7 ▸ hN j u⟩⟩
    · rintro ⟨i, t, h3, h4⟩
      obtain ⟨j, u, h5, h6, h7⟩ := h2 i t (h3 ▸ hq)
      have h8 : SameFrame (deriv (quick L'.toFun i) t) (N i t) (deriv (quick L'.toFun i) t)
          (quick L'.framing i t) := ⟨⟨1, one_pos, (one_smul _ _).symm⟩, hN i t⟩
      exact ⟨j, u, h3.trans h5,
        h4.trans (h8.symm.trans ⟨h6, 1, one_pos, 0, by rw [h7, one_smul, zero_smul, add_zero]⟩)⟩

end Published2.Links.SkeinPicture
