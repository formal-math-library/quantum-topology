/-
The holonomy of the regular shapes of the figure-eight triangulation.
-/
import Canon.Hyperbolic.PleatingLocus
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.Lemmas.Hyperbolic.SiteCells.ParabolicCentres
import Canon.Lemmas.KnotResurgence.EdgeLoops
import Canon.Lemmas.KnotResurgence.FigureEightCusp
import Canon.Lemmas.KnotResurgence.PotentialHolonomy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# The developing holonomy of the figure-eight triangulation

With both shapes equal to the sixth root of unity the vertices of the first tetrahedron lie at
`∞, 0, 1, ω`, those of the second at their images under `secondFrame`, and each face carries a
matrix over the Eisenstein integers that takes the vertices on its first side to those on its
second.  These matrices close up around both edges, so they form a potential.

## Main result

* `TuraevViro.GluedTetrahedra.FigureEightHolonomy.exists_hasDevelopingHolonomy`: the regular
  shapes develop with a holonomy.
* `TuraevViro.GluedTetrahedra.FigureEightHolonomy.prod_edgeParameters_eq_one`: shapes that develop
  with some holonomy solve both edge equations.
-/

noncomputable section

open scoped MatrixGroups OnePoint
open Hyperbolic Hyperbolic.SiteCells

namespace TuraevViro.GluedTetrahedra.FigureEightHolonomy

open IdealExamples FigureEightCusp PotentialHolonomy

/-- The group of the holonomies. -/
abbrev PSL : Type :=
  Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ

/-- The matrix that places the second tetrahedron: `∞, 0, 1, ω` go to `1 / (2 - ω), 0, ω, 1`. -/
def secondFrame : SL(2, ℂ) :=
  ⟨!![Complex.I, 0; Complex.I * (2 - ω), -Complex.I], by simp [Matrix.det_fin_two_of]⟩

/-- The matrices of the faces. -/
def faceMatrix : Fin 4 → SL(2, ℂ) :=
  ![1, ⟨!![0, -1; 1, -2], by simp [Matrix.det_fin_two_of]⟩,
    ⟨!![1, 1 - ω; 1 - ω, 1 - ω], by
      rw [Matrix.det_fin_two_of]; linear_combination -ω_sq⟩,
    ⟨!![-1, 0; ω - 1, -1], by simp [Matrix.det_fin_two_of]⟩]

/-- The cycle around the first edge. -/
theorem relation_first :
    faceMatrix 1 * faceMatrix 2 = faceMatrix 2 * faceMatrix 3 := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [faceMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> grind [ω_sq]

/-- The cycle around the second edge. -/
theorem relation_second :
    (faceMatrix 3)⁻¹ * faceMatrix 1 = faceMatrix 1 * (faceMatrix 3)⁻¹ * faceMatrix 2 := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
  fin_cases i <;> fin_cases j <;>
    simp [faceMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two] <;>
    grind [ω_sq]

/-- The factors of the faces. -/
def factor (f : Fin 4) : PSL :=
  (↑(faceMatrix f) : PSL)⁻¹

/-- The words of the strata: the faces crossed from the reference cell, with their directions. -/
def word (t : Bool) (Z : Finset (Fin 4)) : List (Fin 4 × Bool) :=
  if Z.card = 1 then
    if t then
      if Z = {0} then [(0, true)] else if Z = {1} then [(2, true)] else
      if Z = {2} then [(1, true)] else [(3, true)]
    else []
  else if t then
    if Z = {0, 1} then [(0, true)] else if Z = {0, 2} then [(0, true)] else
    if Z = {0, 3} then [(0, true), (2, false), (3, true)] else if Z = {1, 2} then [(1, true)] else
    if Z = {1, 3} then [(0, true), (1, false), (3, true)] else
    if Z = {2, 3} then [(3, true)] else []
  else
    if Z = {0, 2} then [(1, true), (2, false)] else if Z = {1, 2} then [(3, true), (1, false)] else
    if Z = {1, 3} then [(0, true), (1, false)] else
    if Z = {2, 3} then [(0, true), (2, false)] else []

/-- The value of a stratum. -/
def stratumValue (t : Bool) (Z : Finset (Fin 4)) : PSL :=
  ((word t Z).map fun x => if x.2 then factor x.1 else (factor x.1)⁻¹).prod

open Classical in
/-- The potential: the value of the stratum of a point. -/
def potential (p : PotentialHolonomy.Point figureEight) : PSL :=
  stratumValue p.1 (Finset.univ.filter fun a => p.2.1 a = 0)

/-- The first edge relation in the factors. -/
theorem factor_first : factor 1 * (factor 2)⁻¹ = (factor 2)⁻¹ * factor 3 := by
  simp only [factor, inv_inv]
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul, relation_first]

/-- The second edge relation in the factors. -/
theorem factor_second :
    factor 3 * (factor 1)⁻¹ * factor 2 = (factor 1)⁻¹ * factor 3 := by
  simp only [factor, inv_inv]
  rw [mul_inv_eq_iff_eq_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, relation_second]

/-- The zeros of a point on a face lie in a set of one or two elements with that face. -/
theorem zeros_cases {f : Fin 4} {x : truncatedTetrahedron fun _ : Fin 4 => True}
    (h0 : x.1 f = 0) :
    ∃ Z : Finset (Fin 4), (∀ a, x.1 a = 0 ↔ a ∈ Z) ∧ f ∈ Z ∧ Z.card ≤ 2 := by
  classical
  refine ⟨Finset.univ.filter fun a => x.1 a = 0, fun a => by simp, by simp [h0], ?_⟩
  by_contra! h
  obtain ⟨a, ha⟩ : ∃ a, ∀ b, b ≠ a → x.1 b = 0 := by
    obtain ⟨a, ha⟩ : ∃ a, (Finset.univ.filter fun a => ¬x.1 a = 0) ⊆ {a} :=
      Finset.card_le_one_iff_subset_singleton.1 (by
        have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun a => x.1 a = 0)
        simp at this
        omega)
    refine ⟨a, fun b hb => ?_⟩
    by_contra hb'
    exact hb (Finset.mem_singleton.1 (ha (by simp [hb'])))
  have hs := x.2.1.2
  rw [Finset.sum_eq_single a (fun b _ hb => ha b hb) (by simp)] at hs
  linarith [x.2.2 a trivial]

/-- The strata fit across each face. -/
theorem stratumValue_step : ∀ (f : Fin 4) (Z : Finset (Fin 4)), f ∈ Z → Z.card ≤ 2 →
    stratumValue true (Z.map (figureEightPerm f).toEmbedding) = stratumValue false Z *
      factor f := by
  intro f Z hf hc
  have h0 : factor 0 = 1 := by simp [factor, faceMatrix]
  have key : ∀ g, Z = insert f (if g = f then ∅ else {g}) →
      stratumValue true (Z.map (figureEightPerm f).toEmbedding) =
        stratumValue false Z * factor f := by
    rintro g rfl
    fin_cases f <;> fin_cases g <;> simp +decide [stratumValue, word, h0]
    all_goals first
      | rw [factor_first]
      | rw [factor_second]
  by_cases h : Z = {f}
  · exact key f (by simp [h])
  obtain ⟨g, hg, hgf⟩ : ∃ g ∈ Z, g ≠ f := by
    by_contra! h'
    exact h (Finset.eq_singleton_iff_unique_mem.2 ⟨hf, h'⟩)
  refine key g (Eq.symm (Finset.eq_of_subset_of_card_le ?_ ?_))
  · simp [hgf, Finset.insert_subset_iff, hf, hg]
  · simpa [hgf, Ne.symm hgf] using hc

/-- The matrices form a potential. -/
theorem isPotential_potential : IsPotential factor potential := by
  classical
  rintro f ⟨t, x⟩ ⟨t', y⟩ ⟨ht, h0, ht', hy⟩
  obtain rfl : t = false := ht
  obtain rfl : t' = true := ht'
  obtain ⟨Z, hZ, hf, hc⟩ := zeros_cases (f := f) (x := x) h0
  have e : (Finset.univ.filter fun a => x.1 a = 0) = Z := by ext a; simp [hZ]
  have e' : (Finset.univ.filter fun a => y.1 a = 0) = Z.map (figureEightPerm f).toEmbedding := by
    ext a
    rw [Finset.mem_filter, Finset.mem_map_equiv, ← hZ]
    simp only [Finset.mem_univ, true_and]
    rw [show y.1 a = x.1 ((figureEightPerm f).symm a) from congrFun hy a]
  show stratumValue true _ = stratumValue false _ * factor f
  rw [e, e', stratumValue_step f Z hf hc]

/-- The potential is one at the centres. -/
theorem potential_centrePoint (t : Bool) :
    potential (centrePoint (T := figureEight) t) = 1 := by
  classical
  have e : (Finset.univ.filter fun a => (centrePoint (T := figureEight) t).2.1 a = 0) =
      (∅ : Finset (Fin 4)) := by
    ext a
    simp [centrePoint, towardsSide]
  show stratumValue t _ = 1
  rw [e]
  cases t <;> simp +decide [stratumValue, word]

/-- A Möbius image that is finite. -/
theorem act_coe {A : SL(2, ℂ)} {k w : ℂ} (hd : A 1 0 * k + A 1 1 ≠ 0)
    (h : A 0 0 * k + A 0 1 = w * (A 1 0 * k + A 1 1)) :
    moebiusAtInfinity A (k : OnePoint ℂ) = (w : OnePoint ℂ) := by
  rw [moebiusAtInfinity, OnePoint.smul_some_eq_ite]
  show (if A 1 0 * k + A 1 1 = 0 then (∞ : OnePoint ℂ)
    else ((A 0 0 * k + A 0 1) / (A 1 0 * k + A 1 1) : ℂ)) = _
  rw [if_neg hd, h, mul_div_assoc, div_self hd, mul_one]

/-- The image of infinity. -/
theorem act_infty {A : SL(2, ℂ)} {w : ℂ} (hd : A 1 0 ≠ 0) (h : A 0 0 = w * A 1 0) :
    moebiusAtInfinity A ∞ = (w : OnePoint ℂ) := by
  rw [moebiusAtInfinity, OnePoint.smul_infty_eq_ite]
  show (if A 1 0 = 0 then (∞ : OnePoint ℂ) else (A 0 0 / A 1 0 : ℂ)) = _
  rw [if_neg hd, h, mul_div_assoc, div_self hd, mul_one]

/-- The common positions of the vertices of the second tetrahedron. -/
def position : Fin 4 → ℂ :=
  ![1 / (2 - ω), 0, ω, 1]

/-- Numbers off the real line are none of these. -/
theorem ω_ne : 2 - ω ≠ 0 ∧ 1 - ω ≠ 0 ∧ ω - 2 ≠ 0 ∧ ω - 1 ≠ 0 ∧ ω + 1 ≠ 0 ∧ ω ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact fun h => by simpa [ω] using congrArg Complex.im h

/-- The second frame puts the vertices at their positions. -/
theorem secondFrame_apply (b : Fin 4) :
    moebiusAtInfinity secondFrame (idealVertices ω b) = (position b : OnePoint ℂ) := by
  obtain ⟨h2, h1, -, -, -, h0⟩ := ω_ne
  fin_cases b
  · exact act_infty (by simp [secondFrame, h2]) (by simp [secondFrame, position]; field_simp)
  · exact act_coe (by simp [secondFrame]) (by simp [secondFrame, position])
  · refine act_coe ?_ ?_ <;> simp [secondFrame, position]
    · intro h
      exact h1 (mul_left_cancel₀ Complex.I_ne_zero (by linear_combination h))
    · linear_combination Complex.I * ω_sq
  · refine act_coe ?_ ?_ <;> simp [secondFrame, position]
    · intro h
      exact h0 (mul_left_cancel₀ Complex.I_ne_zero (by linear_combination h + Complex.I * ω_sq))
    · linear_combination Complex.I * ω_sq

/-- Each face matrix takes the vertices of the first side to those of the second. -/
theorem faceMatrix_apply (f b : Fin 4) (hb : b ≠ f) :
    moebiusAtInfinity (faceMatrix f) (idealVertices ω b) =
      moebiusAtInfinity secondFrame (idealVertices ω (figureEightPerm f b)) := by
  rw [secondFrame_apply]
  obtain ⟨h2, h1, h2', h1', h3, h0⟩ := ω_ne
  fin_cases b
  · fin_cases f
    · exact absurd rfl hb
    all_goals
      refine act_infty ?_ ?_ <;> simp [faceMatrix, position, figureEightPerm, h1, h1']
      try field_simp
      try grind [ω_sq]
  all_goals
    fin_cases f <;> first
      | exact absurd rfl hb
      | refine act_coe ?_ ?_
    all_goals simp [faceMatrix, position, figureEightPerm]
    all_goals try field_simp
    all_goals grind [ω_sq]

/-- The regular shapes of the figure-eight triangulation develop with a holonomy. -/
theorem exists_hasDevelopingHolonomy :
    ∃ ρ : FundamentalGroup _ (figureEight.centre false) →* PSL,
      figureEight.HasDevelopingHolonomy (fun _ => ω) ρ := by
  refine ⟨(isLocalCocycle isPotential_potential).holonomy _, fun _ => ⟨ω_ne.2.2.2.2.2,
    fun h => ω_ne.2.1 (sub_eq_zero.2 h.symm)⟩, ?_⟩
  let γ : ∀ t : Bool, Path.Homotopic.Quotient (figureEight.centre false) (figureEight.centre t) :=
    fun t => match t with
      | false => Path.Homotopic.Quotient.refl _
      | true => Path.Homotopic.Quotient.mk (figureEight.crossingPath (0 : Fin 4))
  refine ⟨γ, fun t => if t then secondFrame else 1, fun f => ⟨faceMatrix f, ?_, fun b hb => ?_⟩⟩
  · rw [holonomy_crossingLoop isPotential_potential potential_centrePoint γ (fun t => ?_)]
    · exact (inv_inv _).symm
    · cases t
      · exact transport_refl _ _
      · exact (transport_crossingPath isPotential_potential potential_centrePoint _).trans
          (by simp [factor, faceMatrix])
  · show moebiusAtInfinity (faceMatrix f * 1) (idealVertices ω b) = _
    rw [mul_one, faceMatrix_apply f b hb]
    rfl

/-! ### The edge equations -/

/-- The homogeneous coordinates of the vertices. -/
def vertexVec (z : ℂ) : Fin 4 → Fin 2 → ℂ :=
  ![![1, 0], ![0, 1], ![1, 1], ![z, 1]]

/-- The determinant of two vectors. -/
def cross (u v : Fin 2 → ℂ) : ℂ :=
  u 0 * v 1 - u 1 * v 0

/-- The first coordinate of the image of a vertex over the second. -/
def ratio (K : SL(2, ℂ)) (z : ℂ) (b : Fin 4) : ℂ :=
  (K 0 0 * vertexVec z b 0 + K 0 1 * vertexVec z b 1) /
    (K 1 0 * vertexVec z b 0 + K 1 1 * vertexVec z b 1)

open Classical in
/-- The image of a vertex by its homogeneous coordinates. -/
theorem moebius_vertex (K : SL(2, ℂ)) (z : ℂ) (b : Fin 4) :
    moebiusAtInfinity K (idealVertices z b) =
      if K 1 0 * vertexVec z b 0 + K 1 1 * vertexVec z b 1 = 0 then ∞
      else (ratio K z b : OnePoint ℂ) := by
  fin_cases b
  · rw [moebiusAtInfinity]
    show Matrix.SpecialLinearGroup.toGL K • (∞ : OnePoint ℂ) = _
    rw [OnePoint.smul_infty_eq_ite]
    simp [vertexVec, ratio]
    rfl
  all_goals
    rw [moebiusAtInfinity]
    simp only [idealVertices, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
    rw [OnePoint.smul_some_eq_ite]
    simp [vertexVec, ratio]
    try rfl

/-- Equal images have equal ratios and vanish together. -/
theorem ratio_congr {K K' : SL(2, ℂ)} {z w : ℂ} {a b : Fin 4}
    (h : moebiusAtInfinity K (idealVertices z a) = moebiusAtInfinity K' (idealVertices w b)) :
    ratio K z a = ratio K' w b ∧ (K 1 0 * vertexVec z a 0 + K 1 1 * vertexVec z a 1 = 0 ↔
      K' 1 0 * vertexVec w b 0 + K' 1 1 * vertexVec w b 1 = 0) := by
  classical
  rw [moebius_vertex, moebius_vertex] at h
  split_ifs at h with h1 h2 h2
  · exact ⟨by rw [ratio, ratio, h1, h2, div_zero, div_zero], iff_of_true h1 h2⟩
  · exact absurd h.symm (OnePoint.coe_ne_infty _)
  · exact absurd h (OnePoint.coe_ne_infty _)
  · exact ⟨OnePoint.coe_injective h, iff_of_false h1 h2⟩

/-- A frame at an edge: the vertices `a`, `c` go to `∞` and `0`. -/
def IsFrame (K : SL(2, ℂ)) (z : ℂ) (a c : Fin 4) : Prop :=
  K 1 0 * vertexVec z a 0 + K 1 1 * vertexVec z a 1 = 0 ∧
    K 0 0 * vertexVec z c 0 + K 0 1 * vertexVec z c 1 = 0

/-- In a frame at an edge the other two vertices differ by their cross-ratio. -/
theorem IsFrame.ratio_eq {K : SL(2, ℂ)} {z : ℂ} {a c : Fin 4} (h : IsFrame K z a c) {b d : Fin 4}
    (hb : cross (vertexVec z b) (vertexVec z a) ≠ 0)
    (hd : cross (vertexVec z d) (vertexVec z a) ≠ 0) :
    ratio K z d * (cross (vertexVec z b) (vertexVec z c) * cross (vertexVec z d) (vertexVec z a)) =
      ratio K z b *
        (cross (vertexVec z d) (vertexVec z c) * cross (vertexVec z b) (vertexVec z a)) := by
  have hdet : K 0 0 * K 1 1 - K 0 1 * K 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact K.2
  obtain ⟨ha, hc⟩ := h
  set p := fun v : Fin 2 → ℂ => K 0 0 * v 0 + K 0 1 * v 1 with hp
  set q := fun v : Fin 2 → ℂ => K 1 0 * v 0 + K 1 1 * v 1 with hq
  have hcr : ∀ u v, cross u v = p u * q v - q u * p v := fun u v => by
    rw [hp, hq, cross]
    linear_combination -(u 0 * v 1 - u 1 * v 0) * hdet
  have hq0 : ∀ v, cross v (vertexVec z a) ≠ 0 → q v ≠ 0 := fun v hv e => hv (by
    rw [hcr, show q (vertexVec z a) = 0 from ha, e]; ring)
  show p (vertexVec z d) / q (vertexVec z d) * _ = p (vertexVec z b) / q (vertexVec z b) * _
  rw [hcr _ (vertexVec z c), hcr _ (vertexVec z c), hcr _ (vertexVec z a),
    hcr _ (vertexVec z a), show q (vertexVec z a) = 0 from ha,
    show p (vertexVec z c) = 0 from hc]
  field_simp [hq0 _ hb, hq0 _ hd]
  ring

variable {x₀ : GluedSpace figureEightSide figureEightPerm fun _ _ => True}

/-- The middle of the edge `{a, c}` of the tetrahedron `t`. -/
def edgeMiddle (t : Bool) (a c : Fin 4) (h : a ≠ c) : PotentialHolonomy.Point figureEight :=
  ⟨t, fun b => if b = a ∨ b = c then 1 / 2 else 0, by
    refine ⟨⟨fun b => by show (0 : ℝ) ≤ if _ then _ else _; split_ifs <;> norm_num, ?_⟩,
      fun b _ => by show (if _ then _ else _ : ℝ) ≤ _; split_ifs <;> norm_num⟩
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      show (Finset.univ.filter fun b => b = a ∨ b = c) = {a, c} by ext b; simp,
      Finset.card_pair h]
    norm_num⟩

/-- The middles of the six corners at the first edge. -/
def corner : Fin 6 → PotentialHolonomy.Point figureEight :=
  ![edgeMiddle false 0 1 (by decide), edgeMiddle true 2 3 (by decide),
    edgeMiddle false 3 2 (by decide), edgeMiddle true 0 3 (by decide),
    edgeMiddle false 3 1 (by decide), edgeMiddle true 2 1 (by decide)]

/-- The glued corners around the edge. -/
theorem step_corner :
    Step (T := figureEight) (2 : Fin 4) (corner 0) (corner 1) ∧
    Step (T := figureEight) (0 : Fin 4) (corner 2) (corner 1) ∧
    Step (T := figureEight) (1 : Fin 4) (corner 2) (corner 3) ∧
    Step (T := figureEight) (2 : Fin 4) (corner 4) (corner 3) ∧
    Step (T := figureEight) (0 : Fin 4) (corner 4) (corner 5) ∧
    Step (T := figureEight) (3 : Fin 4) (corner 0) (corner 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · refine ⟨rfl, by simp +decide [corner, edgeMiddle, figureEight, figureEightSide], rfl,
      funext fun b => ?_⟩
    fin_cases b <;> simp +decide [corner, edgeMiddle, figureEight, figureEightPerm]

/-- Across a glued pair, with the values `d`, `d'` of the homomorphism, the vertices agree. -/
theorem moebius_across {g : Bool → SL(2, ℂ)} {z : Bool → ℂ} {f b : Fin 4}
    {A d d' N : SL(2, ℂ)} (hv : moebiusAtInfinity (A * g false) (idealVertices (z false) b) =
      moebiusAtInfinity (g true) (idealVertices (z true) (figureEightPerm f b)))
    (hA : (A : PSL) = (↑d' : PSL)⁻¹ * ↑d) :
    moebiusAtInfinity (N * d * g false) (idealVertices (z false) b) =
      moebiusAtInfinity (N * d' * g true) (idealVertices (z true) (figureEightPerm f b)) := by
  have e : moebius (N * d) = moebius (N * d' * A) := by
    have : ((N * d : SL(2, ℂ)) : PSL) = ((N * d' * A : SL(2, ℂ)) : PSL) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, hA]
      group
    exact congrArg pslIsometry this
  rw [moebiusAtInfinity_mul, moebiusAtInfinity_eq_of_moebius_eq e, moebiusAtInfinity_mul (N * d'),
    ← moebiusAtInfinity_mul A, hv, ← moebiusAtInfinity_mul]

/-- Developed shapes solve the equation of the first edge. -/
theorem first_edge {z : Bool → ℂ} {ρ : FundamentalGroup _ x₀ →* PSL}
    (h : figureEight.HasDevelopingHolonomy z ρ) :
    z false ^ 2 * (z true - 1) ^ 2 = z true * (1 - z false) := by
  obtain ⟨hz, γ, g, hg⟩ := h
  obtain ⟨D, hD⟩ := EdgeLoops.exists_values ρ γ (corner 0)
  obtain ⟨s01, s21, s23, s43, s45, s05⟩ := step_corner
  have c2 : cls (corner 2) = cls (corner 0) := s21.cls_eq.trans s01.cls_eq.symm
  have c4 : cls (corner 4) = cls (corner 0) :=
    s43.cls_eq.trans (s23.cls_eq.symm.trans c2)
  choose d hd using fun i => QuotientGroup.mk_surjective (D (corner i))
  let K : Fin 6 → SL(2, ℂ) := fun i => (g false)⁻¹ * (d 0)⁻¹ * d i * g (corner i).1
  have link : ∀ {f : Fin 4} {i j : Fin 6}, Step (T := figureEight) f (corner i) (corner j) →
      cls (corner i) = cls (corner 0) → (corner i).1 = false → (corner j).1 = true →
      ∀ b, b ≠ f → moebiusAtInfinity (K i) (idealVertices (z false) b) =
        moebiusAtInfinity (K j) (idealVertices (z true) (figureEightPerm f b)) :=
    fun {f i j} hs hc hi hj b hb => by
      obtain ⟨A, hA, hv⟩ := hg f
      have := moebius_across (N := (g false)⁻¹ * (d 0)⁻¹) (d := d i) (d' := d j) (hv b hb)
        (by rw [hd, hd, hA]; exact hD f _ _ hs hc)
      simpa only [K, hi, hj] using this
  have l0 := fun b hb => ratio_congr (link s01 rfl rfl rfl b hb)
  have l1 := fun b hb => ratio_congr (link s21 c2 rfl rfl b hb)
  have l2 := fun b hb => ratio_congr (link s23 c2 rfl rfl b hb)
  have l3 := fun b hb => ratio_congr (link s43 c4 rfl rfl b hb)
  have l4 := fun b hb => ratio_congr (link s45 c4 rfl rfl b hb)
  have l5 := fun b hb => ratio_congr (link s05 rfl rfl rfl b hb)
  have hK : K 0 = 1 := by
    show (g false)⁻¹ * (d 0)⁻¹ * d 0 * g false = 1
    group
  have F0 : IsFrame (K 0) (z false) 0 1 := by
    rw [hK]; simp [IsFrame, vertexVec]
  have num : ∀ {L : SL(2, ℂ)} {w : ℂ} {e : Fin 4}, ratio L w e = 0 →
      L 1 0 * vertexVec w e 0 + L 1 1 * vertexVec w e 1 ≠ 0 →
        L 0 0 * vertexVec w e 0 + L 0 1 * vertexVec w e 1 = 0 := fun h0 hne =>
    (div_eq_zero_iff.1 h0).resolve_right hne
  have r01 : ratio (K 0) (z false) 1 = 0 := by rw [hK]; simp [ratio, vertexVec]
  have n01 : K 0 1 0 * vertexVec (z false) 1 0 + K 0 1 1 * vertexVec (z false) 1 1 ≠ 0 := by
    rw [hK]; simp [vertexVec]
  obtain ⟨e13, i13⟩ := l0 1 (by decide)
  obtain ⟨e22, i22⟩ := l1 2 (by decide)
  obtain ⟨e33, i33⟩ := l2 2 (by decide)
  obtain ⟨e41, i41⟩ := l3 1 (by decide)
  obtain ⟨e51, i51⟩ := l4 1 (by decide)
  obtain ⟨-, i12⟩ := l0 0 (by decide)
  obtain ⟨-, i23⟩ := l1 3 (by decide)
  obtain ⟨-, i30⟩ := l2 3 (by decide)
  obtain ⟨-, i43⟩ := l3 3 (by decide)
  obtain ⟨-, i52⟩ := l4 3 (by decide)
  obtain ⟨t0, -⟩ := l0 3 (by decide)
  obtain ⟨t1, -⟩ := l1 1 (by decide)
  obtain ⟨t2, -⟩ := l2 0 (by decide)
  obtain ⟨t3, -⟩ := l3 0 (by decide)
  obtain ⟨t4, -⟩ := l4 2 (by decide)
  obtain ⟨t5, -⟩ := l5 2 (by decide)
  simp only [figureEightPerm, Equiv.coe_fn_mk, Matrix.cons_val]
    at e13 e22 e33 e41 e51 i13 i22 i33 i41 i51 i12 i23 i30 i43 i52 t0 t1 t2 t3 t4 t5
  have F1 : IsFrame (K 1) (z true) 2 3 :=
    ⟨i12.1 F0.1, num (e13.symm.trans r01) (fun e => n01 (i13.2 e))⟩
  have n2 : K 2 1 0 * vertexVec (z false) 2 0 + K 2 1 1 * vertexVec (z false) 2 1 ≠ 0 :=
    fun e => n01 (i13.2 (i22.1 e))
  have r2 : ratio (K 2) (z false) 2 = 0 := e22.trans (e13.symm.trans r01)
  have F2 : IsFrame (K 2) (z false) 3 2 := ⟨i23.2 F1.1, num r2 n2⟩
  have r3 : ratio (K 3) (z true) 3 = 0 := e33.symm.trans r2
  have F3 : IsFrame (K 3) (z true) 0 3 :=
    ⟨i30.1 F2.1, num r3 (fun e => n2 (i33.2 e))⟩
  have n4 : K 4 1 0 * vertexVec (z false) 1 0 + K 4 1 1 * vertexVec (z false) 1 1 ≠ 0 :=
    fun e => n2 (i33.2 (i41.1 e))
  have r4 : ratio (K 4) (z false) 1 = 0 := e41.trans r3
  have F4 : IsFrame (K 4) (z false) 3 1 := ⟨i43.2 F3.1, num r4 n4⟩
  have F5 : IsFrame (K 5) (z true) 2 1 :=
    ⟨i52.1 F4.1, num (e51.symm.trans r4) (fun e => n4 (i51.2 e))⟩
  have hx := hz false
  have hy := hz true
  have hx1 : 1 - z false ≠ 0 := sub_ne_zero.2 hx.2.symm
  have hy1 : z true - 1 ≠ 0 := sub_ne_zero.2 hy.2
  have q0 := F0.ratio_eq (b := 2) (d := 3) (by simp [cross, vertexVec])
    (by simp [cross, vertexVec])
  have q1 := F1.ratio_eq (b := 0) (d := 1) (by simp [cross, vertexVec])
    (by simp [cross, vertexVec])
  have q2 := F2.ratio_eq (b := 1) (d := 0) (by simp [cross, vertexVec, hx.1])
    (by simp [cross, vertexVec])
  have q3 := F3.ratio_eq (b := 1) (d := 2) (by simp [cross, vertexVec])
    (by simp [cross, vertexVec])
  have q4 := F4.ratio_eq (b := 0) (d := 2) (by simp [cross, vertexVec])
    (by simp [cross, vertexVec, hx1])
  have q5 := F5.ratio_eq (b := 3) (d := 0) (by simp [cross, vertexVec, hy1])
    (by simp [cross, vertexVec])
  simp [cross, vertexVec] at q0 q1 q2 q3 q4 q5
  have hX : ratio (K 0) (z false) 2 = 1 := by rw [hK]; simp [ratio, vertexVec]
  grind

/-- **Developed shapes solve the edge equations**: at every edge of the figure-eight triangulation
the parameters multiply to one. -/
theorem prod_edgeParameters_eq_one {z : Bool → ℂ} {ρ : FundamentalGroup _ x₀ →* PSL}
    (h : figureEight.HasDevelopingHolonomy z ρ) (e : figureEight.Edge) :
    ∏ t, ∏ j, UpperHalfSpace.edgeParameters (z t) j ^ figureEight.edgeCount e t j = 1 := by
  have hx := h.1 false
  have hy := h.1 true
  have hx1 : 1 - z false ≠ 0 := sub_ne_zero.2 hx.2.symm
  have hy1 : 1 - z true ≠ 0 := sub_ne_zero.2 hy.2.symm
  have hy2 : z true - 1 ≠ 0 := sub_ne_zero.2 hy.2
  have key := first_edge h
  rcases edge_cases e with rfl | rfl <;>
    simp [edgeCount_figureEight, Fin.prod_univ_three, UpperHalfSpace.edgeParameters] <;>
    field_simp <;> grind

end TuraevViro.GluedTetrahedra.FigureEightHolonomy

end
