/-
The cell codes of the standard diagrams of genus one of lens spaces.
-/
import Canon.Lemmas.FloerAnalysis.SURG.CodePullback
import Canon.Lemmas.HeegaardFloer.LensTorusSquares
import Canon.Published3.HeegaardFloer.GenusOneDiagrams

/-!
# The code of the standard diagram of a lens space

`Published3.lensDiagram p q` is drawn on the torus with two straight circles; the code
`HeegaardFloer.lensEdge p α` lists the arcs between the crossings.  The code is read off the diagram
for `α ≡ -q` modulo `p`.

## Main results

* `Published3.Links.isCellCode_lensDiagram`: the code of the diagram for `p` and `q`.
* `Published3.Links.isCellCode_lensDiagram_one`: for `p = 1` it is the code
  `HeegaardFloer.torusEdge` with one crossing.
-/

open Set Function HeegaardFloer
open scoped Real

noncomputable section

namespace Published3.Links

/-- The code of a diagram does not change when the basepoint moves in its region. -/
theorem isCellCode_of_mem_region {Y : Type*} [TopologicalSpace Y] {m g : ℕ} {S : Set Y}
    {a b : Fin g × Circle → Y} {w w' : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    {circ : Fin m × Bool → Fin g} {P : Finset (Fin m × ZMod 4)}
    (h : IsCellCode S a b w edge circ P) (hw : w' ∈ region S (range a ∪ range b) w) :
    IsCellCode S a b w' edge circ P := by
  have he : region S (range a ∪ range b) w' = region S (range a ∪ range b) w :=
    (connectedComponentIn_eq hw).symm
  obtain ⟨pt, c, h1, h2, h3, h4, h5, ⟨-, h6⟩, h7, h8⟩ := h
  refine ⟨pt, c, h1, h2, h3, h4, h5, ⟨connectedComponentIn_subset _ _ hw, fun d => ?_⟩, h7,
    fun y hy hwy => h8 y hy fun hm => hwy ?_⟩
  · rw [he, h6]
  · have hy' : region S (range a ∪ range b) w = region S (range a ∪ range b) y :=
      (connectedComponentIn_eq hm).symm
    rw [← hy']
    exact hw

variable {p : ℕ} [NeZero p] {q r : ℤ}

/-- The point of the Heegaard torus of `L(p, r)` that belongs to the angles `z.re` and `z.im` on
the torus of the diagram for `p` and `q`. -/
def lensPoint (p : ℕ) (q r : ℤ) (z : ℂ) : Manifold3.LensSpace p r :=
  LensTorus.point p r ⟨(p * z.re + q * z.im) / (2 * π) - (q / 2 : ℤ), z.im / (2 * π)⟩

/-- Two pairs of angles have one image in `L(p, r)` when they are one point of the torus, for
`q r ≡ 1` modulo `p`. -/
theorem lensPoint_eq_iff (hr : (p : ℤ) ∣ q * r - 1) {z z' : ℂ} :
    lensPoint p q r z = lensPoint p q r z' ↔ AngleTorus.proj z = AngleTorus.proj z' := by
  have hpi := Real.pi_pos
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  obtain ⟨c, hc⟩ := hr
  have hproj : AngleTorus.proj z = AngleTorus.proj z' ↔
      (∃ m : ℤ, z.re = z'.re + m * (2 * π)) ∧ ∃ n : ℤ, z.im = z'.im + n * (2 * π) := by
    rw [← Circle.exp_eq_exp, ← Circle.exp_eq_exp]
    exact Prod.ext_iff
  rw [hproj, lensPoint, lensPoint, LensTorus.point_eq_iff]
  constructor
  · rintro ⟨k, l, ⟨d, hd⟩, h1, h2⟩
    have h3 : z.im = z'.im + l * (2 * π) := by
      field_simp at h2
      linarith
    have h4 : k - q * l = p * (-(q * d) - c * k) := by linear_combination -q * hd - k * hc
    have h5 : (k : ℝ) - q * l = p * ((-(q * d) - c * k : ℤ) : ℝ) := by exact_mod_cast h4
    refine ⟨⟨-(q * d) - c * k, ?_⟩, l, h3⟩
    have h6 : (p : ℝ) * z.re + q * z.im = p * z'.re + q * z'.im + k * (2 * π) := by
      field_simp at h1
      linarith
    refine mul_left_cancel₀ hp ?_
    rw [h3] at h6
    linear_combination h6 + 2 * π * h5
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    refine ⟨p * m + q * n, n, ⟨-(c * n) - r * m, by linear_combination -n * hc⟩, ?_, ?_⟩
    · simp only [hm, hn]
      push_cast
      field_simp
      ring
    · simp only [hn]
      field_simp

omit [NeZero p] in
/-- The image in `L(p, r)` depends continuously on the angles. -/
theorem continuous_lensPoint : Continuous (lensPoint p q r) := by
  refine LensTorus.continuous_point.comp ?_
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

/-- The torus of the diagram embeds onto the Heegaard torus of `L(p, r)`. -/
theorem exists_lensEmbedding (hr : (p : ℤ) ∣ q * r - 1) [T2Space (Manifold3.LensSpace p r)] :
    ∃ ι : AngleTorus → Manifold3.LensSpace p r, Topology.IsEmbedding ι ∧
      range ι = LensTorus.lowerPiece p r ∩ LensTorus.upperPiece p r ∧
      ∀ z, ι (AngleTorus.proj z) = lensPoint p q r z := by
  have hpi := Real.pi_pos
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
  have hsurj : Surjective AngleTorus.proj := fun x => by
    obtain ⟨a, ha⟩ := Circle.exp_surjective x.1
    obtain ⟨b, hb⟩ := Circle.exp_surjective x.2
    exact ⟨⟨a, b⟩, Prod.ext ha hb⟩
  have hopen : IsOpenMap AngleTorus.proj :=
    (isLocalHomeomorph_circleExp.isOpenMap.prodMap isLocalHomeomorph_circleExp.isOpenMap).comp
      Complex.equivRealProdCLM.toHomeomorph.isOpenMap
  have hq : Topology.IsQuotientMap AngleTorus.proj :=
    hopen.isQuotientMap AngleTorus.continuous_proj hsurj
  let ι : AngleTorus → Manifold3.LensSpace p r := fun x => lensPoint p q r (surjInv hsurj x)
  have hι : ∀ z, ι (AngleTorus.proj z) = lensPoint p q r z := fun z =>
    (lensPoint_eq_iff hr).2 (surjInv_eq hsurj _)
  have hinj : Injective ι := fun x y h => by
    obtain ⟨z, rfl⟩ := hsurj x
    obtain ⟨z', rfl⟩ := hsurj y
    rw [hι, hι] at h
    exact (lensPoint_eq_iff hr).1 h
  have hc : Continuous ι := hq.continuous_iff.2 ((continuous_lensPoint (q := q)).congr
    fun z => (hι z).symm)
  refine ⟨ι, (hc.isClosedEmbedding hinj).isEmbedding, ?_, hι⟩
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, rfl⟩
    exact LensTorus.point_mem _
  · obtain ⟨z, -, rfl⟩ := LensTorus.exists_point_eq hy
    refine ⟨AngleTorus.proj ⟨(2 * π * (z.re + (q / 2 : ℤ)) - q * (2 * π * z.im)) / p,
      2 * π * z.im⟩, ?_⟩
    rw [hι, lensPoint]
    congr 1
    apply Complex.ext
    · simp only
      field_simp
      ring
    · simp only
      field_simp

/-- **The code of the standard diagram of a lens space.**  The code `lensEdge p α` with
`α ≡ -q` modulo `p` is read off the diagram `lensDiagram p q`: with the crossings numbered along the
lower circle from a corner of the square of the basepoint, the upper circle runs from the crossing
`k` to the crossing `k - q`. -/
theorem isCellCode_lensDiagram (hp : p ≠ 0) (hq : IsCoprime (p : ℤ) q) {α : Fin p}
    (hα : crossingIndex α = -(q : ZMod p)) :
    IsCellCode (univ : Set (lensDiagram p q hp hq).Surface)
      (uncurry (lensDiagram p q hp hq).lower) (uncurry (lensDiagram p q hp hq).upper)
      ((lensDiagram p q hp hq).w (0 : Fin 1)) (lensEdge p α) (fun _ => (0 : Fin 1))
      (squareBase α) := by
  have hpi := Real.pi_pos
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  obtain ⟨a, r, har⟩ := id hq
  have hr : (p : ℤ) ∣ q * r - 1 := ⟨-a, by linear_combination har⟩
  have hrp : IsCoprime (p : ℤ) r := ⟨a, q, by linear_combination har⟩
  have : T2Space (Manifold3.LensSpace p r) := LensTorus.t2Space_lensSpace
  obtain ⟨ι, hι, hrange, hproj⟩ := exists_lensEmbedding (p := p) (q := q) hr
  have hαr : crossingIndex α * (r : ZMod p) = -1 := by
    have h1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hr
    push_cast at h1
    rw [hα]
    linear_combination -h1
  set m : ℤ := q / 2 with hm
  have hl : ∀ (i : Fin 1) (u : Circle), ι (AngleTorus.mk u 1) =
      LensTorus.lower p r i (u * Circle.exp (-m * (2 * π / p))) := fun i u => by
    obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    rw [← Circle.exp_zero, ← AngleTorus.proj_ofReal_add, hproj, ← Complex.mk_eq_add_mul_I,
      lensPoint, LensTorus.point, LensTorus.lower, ← Circle.exp_add, ← Circle.exp_zero]
    congr 3
    · simp only [← hm]
      field_simp
      ring
    · simp
  have hu : ∀ (i : Fin 1) (u : Circle), ι (AngleTorus.mk (u ^ (-q)) (u ^ (p : ℤ))) =
      LensTorus.upper p r i (u * Circle.exp (r * m * (2 * π / p))) := fun i u => by
    obtain ⟨x, rfl⟩ := Circle.exp_surjective u
    have h1 : LensTorus.upper p r i (Circle.exp x * Circle.exp (r * m * (2 * π / p))) =
        LensTorus.point p r ⟨0, p * x / (2 * π) + r * m⟩ := by
      rw [LensTorus.upper, LensTorus.point, ← Circle.exp_add, zero_mul, Circle.exp_zero]
      congr 3
      field_simp
    rw [TorusCurve.straight_exp, hproj, ← Complex.mk_eq_add_mul_I, lensPoint, h1]
    refine LensTorus.point_eq_iff.2 ⟨-m, -(r * m), by simp, ?_, ?_⟩ <;> simp only [← hm]
    · push_cast
      ring
    · push_cast
      ring
  have hrot : ∀ (f : Circle → Manifold3.LensSpace p r) (c : Circle),
      range (fun u => f (u * c)) = range f := fun f c =>
    (Equiv.mulRight c).surjective.range_comp f
  have hw : ι (AngleTorus.mk (Circle.exp (π / (2 * p))) (Circle.exp π)) =
      LensTorus.point p r ⟨1 / 4 + (q % 2 : ℤ) / 2, 1 / 2⟩ := by
    have h2 : (q : ℝ) = 2 * (q / 2 : ℤ) + (q % 2 : ℤ) := by
      exact_mod_cast (Int.mul_ediv_add_emod q 2).symm
    rw [← AngleTorus.proj_ofReal_add, hproj, ← Complex.mk_eq_add_mul_I, lensPoint]
    congr 1
    apply Complex.ext
    · simp only
      field_simp
      linear_combination 8 * h2
    · simp only
      field_simp
  have hmem : ∀ x ∈ Ioo (0 : ℝ) 1, LensTorus.point p r ⟨x, 1 / 2⟩ ∈
      LensTorus.squareImage r (0 : ZMod p) := fun x hx =>
    LensTorus.point_mem_squareImage (r := 0) (by simp)
      ⟨by simpa using hx, by norm_num, by norm_num⟩
  refine FloerAnalysis.Surgery.isCellCode_pullback hι hrange (a := LensTorus.lower p r)
    (b := LensTorus.upper p r) (fun i => ?_) (fun i => ?_) hw
    (isCellCode_of_mem_region (LensTorus.isCellCode hrp hαr) ?_)
  · exact (congrArg range (funext (hl i))).trans (hrot _ _)
  · exact (congrArg range (funext (hu i))).trans (hrot _ _)
  · rw [LensTorus.region_eq hrp (hmem (1 / 2) ⟨by norm_num, by norm_num⟩)]
    refine hmem _ ?_
    rcases Int.emod_two_eq_zero_or_one q with h | h <;> rw [h] <;> norm_num

/-- For `p = 1` the code of the diagram of the three-sphere is `torusEdge`: one crossing, and every
corner lies in the one square. -/
theorem isCellCode_lensDiagram_one (q : ℤ) :
    IsCellCode (univ : Set (lensDiagram 1 q one_ne_zero isCoprime_one_left).Surface)
      (uncurry (lensDiagram 1 q one_ne_zero isCoprime_one_left).lower)
      (uncurry (lensDiagram 1 q one_ne_zero isCoprime_one_left).upper)
      ((lensDiagram 1 q one_ne_zero isCoprime_one_left).w (0 : Fin 1)) torusEdge
      (fun _ => (0 : Fin 1)) Finset.univ := by
  have h := isCellCode_lensDiagram (p := 1) (q := q) one_ne_zero isCoprime_one_left (α := 0)
    (Subsingleton.elim _ _)
  rwa [show lensEdge 1 0 = torusEdge by decide,
    show squareBase (0 : Fin 1) = Finset.univ by decide] at h

end Published3.Links

end
