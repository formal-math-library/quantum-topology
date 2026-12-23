/-
Four points on an affine piece of a piecewise linear homeomorphism.
-/
import Canon.Lemmas.DouglasReutter.PLEquivPieces
import Canon.Lemmas.FurtherNotions.OrientedPL.Basic

/-!
# Affine pieces of piecewise linear homeomorphisms

The hull of four independent points of a face contains a curve any four points of which are
independent.  A piecewise linear homeomorphism has finitely many affine pieces and its target
finitely many faces, so that four points of the curve lie in one piece, with images in one face.

## Main results

* `FurtherNotions.OrientedPL.exists_affine_piece`: four independent points in one piece, with
  independent images in one face.
-/

open Geometry.SimplicialComplex Matrix

noncomputable section

namespace FurtherNotions.OrientedPL

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {K : PreAbstractSimplicialComplex V}
  {L : PreAbstractSimplicialComplex W}

/-- The sum of the coordinates. -/
def total (V : Type*) : (V →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun _ => 1

omit [DecidableEq V] in
theorem total_eq_sum {y : V →₀ ℝ} {s : Finset V} (hy : ∀ x ∉ s, y x = 0) :
    total V y = ∑ x ∈ s, y x := by
  rw [total, Finsupp.linearCombination_apply,
    Finsupp.sum_of_support_subset y (fun x hx => by_contra fun h =>
      Finsupp.mem_support_iff.1 hx (hy x h)) _ (by simp)]
  simp

/-- The coordinates of a point of a realisation sum to `1`. -/
theorem total_eq_one {y : V →₀ ℝ} (hy : y ∈ K.realization.space) : total V y = 1 := by
  obtain ⟨s, -, -, h1, h0⟩ := (mem_space_onFinsupp K y).1 hy
  rw [total_eq_sum h0, h1]

/-- A convex combination of points of a closed face lies in the polyhedron. -/
theorem sum_smul_mem_space {s : Finset V} (hs : s ∈ K.faces) {p : Fin 4 → K.realization.space}
    (hp : ∀ i, ∀ x ∉ s, (p i : V →₀ ℝ) x = 0) {c : Fin 4 → ℝ}
    (hc : c ∈ _root_.stdSimplex ℝ (Fin 4)) :
    ∑ i, c i • (p i : V →₀ ℝ) ∈ K.realization.space := by
  refine mem_space_iff.2 ⟨_, (image_single_mem_faces_onFinsupp K s).2 hs,
    (convex_convexHull ℝ _).sum_mem (fun i _ => hc.1 i) hc.2 fun i _ => ?_⟩
  obtain ⟨-, -, h0, -, -⟩ := (mem_space_onFinsupp K _).1 (p i).2
  exact (mem_convexHull_image_single s _).2
    ⟨h0, (total_eq_sum (hp i)).symm.trans (total_eq_one (p i).2), hp i⟩

omit [DecidableEq V] in
/-- Points with a nonzero determinant of coordinates are independent. -/
theorem linearIndependent_of_det_ne_zero {p : Fin 4 → V →₀ ℝ} {v : Fin 4 → V}
    (h : (Matrix.of fun i j => p i (v j)).det ≠ 0) : LinearIndependent ℝ p :=
  Fintype.linearIndependent_iff.2 fun c hc i => by
    refine congrFun (Matrix.eq_zero_of_vecMul_eq_zero h (funext fun j => ?_)) i
    simpa [Matrix.vecMul, dotProduct] using congrArg (fun z : V →₀ ℝ => z (v j)) hc

/-- Independent points that vanish outside four coordinates have a nonzero determinant. -/
theorem det_ne_zero_of_linearIndependent {p : Fin 4 → V →₀ ℝ} {v : Fin 4 → V}
    (hp : ∀ i, ∀ x ∉ Set.range v, p i x = 0) (h : LinearIndependent ℝ p) :
    (Matrix.of fun i j => p i (v j)).det ≠ 0 := fun h0 => by
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hc0 (funext (Fintype.linearIndependent_iff.1 h c (Finsupp.ext fun x => ?_)))
  by_cases hx : x ∈ Set.range v
  · obtain ⟨j, rfl⟩ := hx
    simpa [Matrix.vecMul, dotProduct] using congrFun hc j
  · simp [hp _ x hx]

/-- Independent points that vanish outside a set need as many coordinates there. -/
theorem four_le_card {p : Fin 4 → V →₀ ℝ} {s : Finset V} (hp : ∀ i, ∀ x ∉ s, p i x = 0)
    (h : LinearIndependent ℝ p) : 4 ≤ s.card := by
  have hli : LinearIndependent ℝ fun i (u : s) => p i u := Fintype.linearIndependent_iff.2
    fun c hc => Fintype.linearIndependent_iff.1 h c (Finsupp.ext fun x => by
      by_cases hx : x ∈ s
      · simpa using congrFun hc ⟨x, hx⟩
      · simp [hp _ x hx])
  simpa using hli.fintype_card_le_finrank

variable (e : PLEquiv K.realization L.realization)

/-- The map `e` is affine on the hull of the points `p i`. -/
def IsAffineOn (p : Fin 4 → K.realization.space) : Prop :=
  ∀ c ∈ _root_.stdSimplex ℝ (Fin 4), ∀ x : K.realization.space,
    (x : V →₀ ℝ) = ∑ i, c i • (p i : V →₀ ℝ) →
      (e.toEquiv x : W →₀ ℝ) = ∑ i, c i • (e.toEquiv (p i) : W →₀ ℝ)

variable {e}

/-- Independent points of a face on whose hull the map is affine have independent images. -/
theorem linearIndependent_image {p : Fin 4 → K.realization.space} {s : Finset V}
    (hs : s ∈ K.faces) (hps : ∀ i, ∀ x ∉ s, (p i : V →₀ ℝ) x = 0) (haff : IsAffineOn e p)
    (hp : LinearIndependent ℝ fun i => (p i : V →₀ ℝ)) :
    LinearIndependent ℝ fun i => (e.toEquiv (p i) : W →₀ ℝ) :=
  Fintype.linearIndependent_iff.2 fun c hc => by
    have hc1 : ∑ i, c i = 0 := by
      have h := congrArg (total W) hc
      simpa only [map_sum, map_smul, total_eq_one (e.toEquiv _).2, map_zero, smul_eq_mul,
        mul_one] using h
    let ε : ℝ := (4 * (1 + ∑ i, |c i|))⁻¹
    have hε : 0 < ε := inv_pos.2 (by positivity)
    let w₀ : Fin 4 → ℝ := fun _ => 4⁻¹
    let w₁ : Fin 4 → ℝ := fun i => 4⁻¹ + ε * c i
    have hw₀ : w₀ ∈ _root_.stdSimplex ℝ (Fin 4) := ⟨fun _ => by positivity, by simp [w₀]⟩
    have hw₁ : w₁ ∈ _root_.stdSimplex ℝ (Fin 4) := by
      refine ⟨fun i => ?_, by simp [w₁, Finset.sum_add_distrib, ← Finset.mul_sum, hc1]⟩
      have h1 : |c i| ≤ 1 + ∑ j, |c j| := by
        linarith [Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i)]
      have h2 : ε * |c i| ≤ 4⁻¹ := by
        rw [show (4 : ℝ)⁻¹ = ε * (1 + ∑ j, |c j|) by
          have : (1 + ∑ j, |c j|) ≠ 0 := by positivity
          simp only [ε]; field_simp]
        exact mul_le_mul_of_nonneg_left h1 hε.le
      show 0 ≤ (4 : ℝ)⁻¹ + ε * c i
      nlinarith [neg_abs_le (c i), abs_nonneg (c i)]
    have hz : (⟨_, sum_smul_mem_space hs hps hw₁⟩ : K.realization.space) =
        ⟨_, sum_smul_mem_space hs hps hw₀⟩ :=
      e.toEquiv.injective (Subtype.ext (by
        rw [haff w₁ hw₁ _ rfl, haff w₀ hw₀ _ rfl]
        simp only [w₁, w₀, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hc,
          smul_zero, add_zero]))
    have hz' := congrArg Subtype.val hz
    simp only [w₁, w₀, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum,
      add_eq_left, smul_eq_zero, hε.ne', false_or] at hz'
    exact Fintype.linearIndependent_iff.1 hp c hz'

variable (e)

/-- Four independent points in the hull of four independent points of a face, on whose hull the
map is affine, with independent images in one face. -/
theorem exists_affine_piece {p : Fin 4 → K.realization.space} {s : Finset V} (hs : s ∈ K.faces)
    (hps : ∀ i, ∀ x ∉ s, (p i : V →₀ ℝ) x = 0)
    (hp : LinearIndependent ℝ fun i => (p i : V →₀ ℝ)) :
    ∃ (M : Matrix (Fin 4) (Fin 4) ℝ) (t : Finset W) (p' : Fin 4 → K.realization.space),
      M.det ≠ 0 ∧ (∀ k, M k ∈ _root_.stdSimplex ℝ (Fin 4)) ∧ t ∈ L.faces ∧
      (∀ k, (p' k : V →₀ ℝ) = ∑ i, M k i • (p i : V →₀ ℝ)) ∧
      (∀ k, ∀ y ∉ t, (e.toEquiv (p' k) : W →₀ ℝ) y = 0) ∧ IsAffineOn e p' ∧
      LinearIndependent ℝ fun k => (e.toEquiv (p' k) : W →₀ ℝ) := by
  obtain ⟨-, T, hTfin, hTK, hT⟩ := e.isPLMap_toFun
  obtain ⟨hLfin, -⟩ := e.isPLMap_invFun
  obtain ⟨c, hc, hcdet⟩ := exists_seq_mem_stdSimplex_det_ne_zero 3
  let x : ℕ → K.realization.space := fun k => ⟨_, sum_smul_mem_space hs hps (hc k)⟩
  have hpiece : ∀ k, ∃ σ : T.faces, (x k : V →₀ ℝ) ∈ convexHull ℝ (σ.1 : Set (V →₀ ℝ)) :=
    fun k => by
      obtain ⟨σ, hσ, hxσ⟩ := mem_space_iff.1 (hTK.symm ▸ (x k).2 : (x k : V →₀ ℝ) ∈ T.space)
      exact ⟨⟨σ, hσ⟩, hxσ⟩
  choose σ hσ using hpiece
  have hface : ∀ k, ∃ F : L.realization.faces,
      (e.toEquiv (x k) : W →₀ ℝ) ∈ convexHull ℝ (F.1 : Set (W →₀ ℝ)) := fun k => by
    obtain ⟨F, hF, hxF⟩ := mem_space_iff.1 (e.toEquiv (x k)).2
    exact ⟨⟨F, hF⟩, hxF⟩
  choose F hF using hface
  have := hTfin.to_subtype
  have := hLfin.to_subtype
  obtain ⟨⟨σ₀, F₀⟩, hinf⟩ := Finite.exists_infinite_fiber fun k => (σ k, F k)
  let ι := Infinite.natEmbedding ((fun k => (σ k, F k)) ⁻¹' {(σ₀, F₀)})
  let a : Fin 4 → ℕ := fun k => (ι k.1).1
  have ha : ∀ k, σ (a k) = σ₀ ∧ F (a k) = F₀ := fun k => Prod.ext_iff.1 (ι k.1).2
  obtain ⟨t, ht, hF₀⟩ := exists_image_single_eq_of_mem_faces_onFinsupp F₀.2
  have haff : IsAffineOn e fun k => x (a k) := fun w hw z hz => by
    obtain ⟨g, hg⟩ := hT σ₀.1 σ₀.2
    have hxσ : ∀ k, (x (a k) : V →₀ ℝ) ∈ convexHull ℝ (σ₀.1 : Set (V →₀ ℝ)) := fun k =>
      (ha k).1 ▸ hσ (a k)
    have hgx : ∀ k, (e.toEquiv (x (a k)) : W →₀ ℝ) = g (x (a k)) := fun k => hg _ (hxσ k)
    have hgz : (e.toEquiv z : W →₀ ℝ) = g z :=
      hg z (hz ▸ (convex_convexHull ℝ _).sum_mem (fun i _ => hw.1 i) hw.2 fun i _ => hxσ i)
    have hlin : ∀ y, g y = g.linear y + g 0 := fun y => congrFun g.decomp y
    have hsum : ∑ i, w i • (e.toEquiv (x (a i)) : W →₀ ℝ) =
        ∑ i, w i • (g.linear (x (a i)) + g 0) :=
      Finset.sum_congr rfl fun i _ => by rw [hgx i, hlin (x (a i))]
    rw [hgz, hlin, hz, hsum]
    simp only [map_sum, map_smul, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hw.2,
      one_smul]
  have hM : (Matrix.of fun k i => c (a k) i).det ≠ 0 :=
    hcdet a fun k k' h => Fin.ext (ι.injective (Subtype.ext h))
  have hps' : ∀ k, ∀ y ∉ s, (x (a k) : V →₀ ℝ) y = 0 := fun k y hy => by simp [x, hps _ y hy]
  have hp' : LinearIndependent ℝ fun k => (x (a k) : V →₀ ℝ) :=
    Fintype.linearIndependent_iff.2 fun b hb => by
      have h0 : ∑ i, (b ᵥ* Matrix.of fun k i => c (a k) i) i • (p i : V →₀ ℝ) = 0 := by
        rw [← hb]
        simp only [x, Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.sum_smul,
          Finset.smul_sum, smul_smul]
        exact Finset.sum_comm
      exact congrFun (Matrix.eq_zero_of_vecMul_eq_zero hM
        (funext (Fintype.linearIndependent_iff.1 hp _ h0)))
  refine ⟨Matrix.of fun k i => c (a k) i, t, fun k => x (a k), hM, fun k => hc _, ht,
    fun k => rfl, fun k y hy => ?_, haff, linearIndependent_image hs hps' haff hp'⟩
  have h := hF (a k)
  rw [(ha k).2, ← hF₀] at h
  exact ((mem_convexHull_image_single t _).1 h).2.2 y hy

end FurtherNotions.OrientedPL

end
