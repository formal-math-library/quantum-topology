/-
Embedded cubes of an oriented complex are positive up to a reflection.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.Dimension
import Canon.Lemmas.SimplicialComplex.PLComposition
import Canon.Lemmas.Topology.PiecewiseLinear.SignedVolumeLaws
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Positive cubes

A cube embedded in an oriented `n`-manifold is cut into simplices on which the embedding is affine,
with values in one face.  On each of them it keeps or reverses the orientation.  Two simplices with
a common face behave alike, and any two are joined by a segment that misses the faces of dimension
less than `n - 1`.  So the whole cube is positive, or becomes so after a reflection.

## Main results

* `FurtherTheory.RegionGleam.exists_sign_isPositiveCube`: cubes are positive up to a reflection.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Geometry.SimplicialComplex.Orientation

namespace FurtherTheory.RegionGleam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- A cube embedded in a finite complex has a triangulation on whose faces the embedding is
affine, with values in one face. -/
theorem exists_affine_faces_into {W : SimplicialComplex ℝ E} (hW : W.faces.Finite)
    {g : (Fin n → ℝ) → E} (hg : IsPLEmbeddingOn (Icc (-1) 1) g)
    (hgW : g '' Icc (-1) 1 ⊆ W.space) :
    ∃ P : SimplicialComplex ℝ (Fin n → ℝ), P.faces.Finite ∧ P.space = Icc (-1) 1 ∧
      ∀ σ ∈ P.faces,
        (∃ a : (Fin n → ℝ) →ᵃ[ℝ] E, EqOn g a (convexHull ℝ (σ : Set (Fin n → ℝ)))) ∧
        ∃ u ∈ W.faces, g '' convexHull ℝ (σ : Set (Fin n → ℝ)) ⊆ convexHull ℝ (u : Set E) := by
  obtain ⟨-, T, hT, -, S, hS, hST, ha⟩ := hg
  choose! a ha using ha
  have hSa : ∀ s ∈ S.faces, EqOn g (a s) (convexHull ℝ (s : Set (Fin n → ℝ))) := fun s hs x hx =>
    ha s hs ⟨x, hST ▸ S.convexHull_subset_space hs hx⟩ hx
  obtain ⟨P, hP, hPS, href, himage⟩ := exists_subdivision_image_subset S hS W hW a (by
    rintro s hs _ ⟨x, hx, rfl⟩
    rw [← hSa s hs hx]
    exact hgW (mem_image_of_mem g (hT ▸ hST ▸ S.convexHull_subset_space hs hx)))
  refine ⟨P, hP, (hPS.trans hST).trans hT, fun σ hσ => ?_⟩
  obtain ⟨s, hs, hσs⟩ := href σ hσ
  obtain ⟨u, hu, hsu⟩ := himage σ hσ s hs hσs
  exact ⟨⟨a s, (hSa s hs).mono hσs⟩, u, hu, ((hSa s hs).mono hσs).image_eq ▸ hsu⟩

/-- An affine map commutes with combinations of total weight one. -/
theorem map_combination {X Y ι : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    [Fintype ι] (a : X →ᵃ[ℝ] Y) (w : ι → ℝ) (hw : ∑ i, w i = 1) (p : ι → X) :
    a (∑ i, w i • p i) = ∑ i, w i • a (p i) := by
  have h : ∀ x, a x = a.linear x + a 0 := fun x => by simpa using congrFun a.decomp x
  rw [h, map_sum]
  simp only [map_smul]
  rw [← one_smul ℝ (a 0), ← hw, Finset.sum_smul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [h (p i), smul_add]

/-- Points lie in their convex hull. -/
theorem mem_hull {X ι : Type*} [AddCommGroup X] [Module ℝ X] (q : ι → X) (i : ι) :
    q i ∈ convexHull ℝ (range q) :=
  subset_convexHull ℝ _ (mem_range_self i)

/-- Weights on two simplices `b, w` and `a, w` on one side of their common face `w` that give the
same point: `α` and `β` are the coordinates of `b` in `a, w`. -/
theorem exists_common_weights (hn : 0 < n) {α : ℝ} {β : Fin n → ℝ} (h : α + ∑ i, β i = 1)
    (hα : 0 < α) :
    ∃ γ ∈ _root_.stdSimplex ℝ (Fin (n + 1)), ∃ γ' ∈ _root_.stdSimplex ℝ (Fin (n + 1)),
      0 < γ' 0 ∧ γ 0 = γ' 0 * α ∧ ∀ i : Fin n, γ i.succ = γ' 0 * β i + γ' i.succ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set B : ℝ := ∑ i, |β i| with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hBi : ∀ i, |β i| ≤ B := fun i =>
    Finset.single_le_sum (f := fun i => |β i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  set t : ℝ := 1 / (1 + n * B) with ht
  have hd : 0 < 1 + n * B := by positivity
  have ht0 : 0 < t := by positivity
  have hsum : t + n * (t * B) = 1 := by
    rw [ht]
    field_simp
  refine ⟨Fin.cons (t * α) fun i => t * β i + t * B, ⟨fun i => ?_, ?_⟩,
    Fin.cons t fun _ => t * B, ⟨fun i => ?_, ?_⟩, ht0, rfl, fun i => rfl⟩
  · refine Fin.cases (mul_pos ht0 hα).le (fun i => ?_) i
    have := neg_abs_le (β i)
    simp only [Fin.cons_succ]
    rw [← mul_add]
    exact mul_nonneg ht0.le (by linarith [hBi i])
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linear_combination hsum + t * h
  · exact Fin.cases ht0.le (fun i => mul_nonneg ht0.le hB0) i
  · rw [Fin.sum_univ_succ]
    simpa using hsum

/-- The points given by weights of `exists_common_weights` agree. -/
theorem common_combination {X : Type*} [AddCommGroup X] [Module ℝ X] {γ γ' : Fin (n + 1) → ℝ}
    {α : ℝ} {β : Fin n → ℝ} (h0 : γ 0 = γ' 0 * α)
    (h1 : ∀ i : Fin n, γ i.succ = γ' 0 * β i + γ' i.succ) (a b : X) (w : Fin n → X) :
    ∑ i, γ' i • (Fin.cons b w : Fin (n + 1) → X) i - ∑ i, γ i • (Fin.cons a w : Fin (n + 1) → X) i =
      γ' 0 • (b - (α • a + ∑ i, β i • w i)) := by
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, h0, h1, add_smul, mul_smul,
    Finset.sum_add_distrib, smul_sub, smul_add, Finset.smul_sum]
  abel

/-- The span of at most `n` points of `ℝⁿ` is not everything. -/
theorem affineSpan_ne_top {s : Finset (Fin n → ℝ)} (hs : s.card ≤ n) :
    affineSpan ℝ (s : Set (Fin n → ℝ)) ≠ ⊤ := by
  classical
  intro h
  obtain ⟨t, hts, hspan, hind⟩ := exists_affineIndependent ℝ (Fin n → ℝ) (s : Set (Fin n → ℝ))
  have hfin : t.Finite := s.finite_toSet.subset hts
  have : Fintype t := hfin.fintype
  have hcard := hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.1
    (by rw [Subtype.range_coe, hspan, h])
  have : Fintype.card t ≤ s.card := by
    rw [← Fintype.card_coe s]
    exact Fintype.card_le_of_injective (fun x : t => (⟨x, hts x.2⟩ : s))
      fun x y e => Subtype.ext (congrArg (fun z : s => (z : Fin n → ℝ)) e)
  have := hcard.symm.trans_le this
  rw [Module.finrank_fin_fun] at this
  omega

/-- A finite set has a listing without repetition. -/
theorem exists_listing {X : Type*} [DecidableEq X] {ρ : Finset X} (h : ρ.card = n) :
    ∃ w : Fin n → X, Function.Injective w ∧ Finset.univ.image w = ρ := by
  let e := ρ.equivFinOfCardEq h
  have hi : Function.Injective fun i => (e.symm i : X) :=
    Subtype.val_injective.comp e.symm.injective
  refine ⟨fun i => e.symm i, hi, Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.2 fun i _ => (e.symm i).2) ?_⟩
  rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin, h]

/-- A simplex with `n + 1` vertices over a face with `n` listed vertices. -/
theorem exists_isOrderedFace_cons {X : Type*} [AddCommGroup X] [Module ℝ X] [DecidableEq X]
    {K : SimplicialComplex ℝ X} {s : Finset X} (hs : s ∈ K.faces) (hc : s.card = n + 1)
    {w : Fin n → X} (hw : Function.Injective w) (hws : Finset.univ.image w ⊆ s) :
    ∃ a, K.IsOrderedFace (Fin.cons a w : Fin (n + 1) → X) ∧
      Finset.univ.image (Fin.cons a w : Fin (n + 1) → X) = s := by
  obtain ⟨a, has, ha⟩ : ∃ a ∈ s, a ∉ Finset.univ.image w := by
    by_contra h
    push Not at h
    have := Finset.card_le_card (show s ⊆ Finset.univ.image w from h)
    rw [Finset.card_image_of_injective _ hw, Finset.card_univ, Fintype.card_fin] at this
    omega
  have hinj : Function.Injective (Fin.cons a w : Fin (n + 1) → X) :=
    Fin.cons_injective_iff.2
      ⟨fun ⟨i, hi⟩ => ha (hi ▸ Finset.mem_image_of_mem w (Finset.mem_univ i)), hw⟩
  have himg : Finset.univ.image (Fin.cons a w : Fin (n + 1) → X) = s := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun i _ => ?_) ?_
    · exact Fin.cases has (fun i => hws (Finset.mem_image_of_mem w (Finset.mem_univ i))) i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hc]
  exact ⟨a, ⟨hinj, himg.symm ▸ hs⟩, himg⟩

/-- The `n`-simplices of a triangulated cube fill it. -/
theorem space_subset_simplexUnion {P : SimplicialComplex ℝ (Fin n → ℝ)} (hfin : P.faces.Finite)
    (hPs : P.space = Icc (-1) 1) : P.space ⊆ simplexUnion P n := by
  have h := image_cube_subset_simplexUnion hfin (g := id)
    (isPLEmbeddingOn_affine ⟨P, hfin, hPs⟩ (AffineMap.id ℝ (Fin n → ℝ)) fun _ _ _ _ h => h)
    (by rw [image_id, hPs])
  rwa [image_id, ← hPs] at h

/-- A row in the coordinates of an invertible matrix, whose first one is the quotient of the
determinants. -/
theorem exists_row_weights {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hM : M.det ≠ 0)
    (m : Fin (n + 1) → ℝ) : ∃ x : Fin (n + 1) → ℝ, (∀ k, m k = ∑ i, x i * M i k) ∧
      (M.updateRow 0 m).det = x 0 * M.det := by
  have h : Matrix.vecMul (Matrix.vecMul m M⁻¹) M = m := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM), Matrix.vecMul_one]
  refine ⟨Matrix.vecMul m M⁻¹, fun k => (congrFun h k).symm, ?_⟩
  rw [← smul_eq_mul, ← Matrix.det_updateRow_sum]
  congr 2
  refine h.symm.trans (funext fun k => ?_)
  simp [Matrix.vecMul, dotProduct]

/-- Two simplices of a complex in `ℝⁿ` with a common face lie on opposite sides of it. -/
theorem standardVolume_mul_neg {P : SimplicialComplex ℝ (Fin n → ℝ)} {a b : Fin n → ℝ}
    {w : Fin n → Fin n → ℝ} (ha : P.IsOrderedFace (Fin.cons a w : Fin (n + 1) → Fin n → ℝ))
    (hb : P.IsOrderedFace (Fin.cons b w : Fin (n + 1) → Fin n → ℝ)) (hab : a ≠ b)
    (hVa : standardVolume (Fin.cons a w) ≠ 0) (hVb : standardVolume (Fin.cons b w) ≠ 0) :
    standardVolume (Fin.cons a w) * standardVolume (Fin.cons b w) < 0 := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (Subsingleton.elim a b) hab
    · exact h
  obtain ⟨x, hx, hdet⟩ := exists_row_weights hVa (Fin.cons 1 b)
  have hx1 : x 0 + ∑ i : Fin n, x i.succ = 1 := by
    have := hx 0
    simp [Fin.sum_univ_succ] at this
    exact this.symm
  have hxb : b = x 0 • a + ∑ i : Fin n, x i.succ • w i := funext fun k => by
    have := hx k.succ
    simp [Fin.sum_univ_succ] at this
    simpa [Finset.sum_apply] using this
  have hV : standardVolume (Fin.cons b w) = x 0 * standardVolume (Fin.cons a w) := by
    refine Eq.trans ?_ hdet
    rw [standardVolume]
    congr 1
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp
  have hle : x 0 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    obtain ⟨γ, hγ, γ', hγ', hγ'0, h0, h1⟩ := exists_common_weights hn hx1 hpos
    have hsub := common_combination h0 h1 a b w
    rw [← hxb, sub_self, smul_zero, sub_eq_zero] at hsub
    have hmem : ∀ (q : Fin (n + 1) → Fin n → ℝ), ∀ δ ∈ _root_.stdSimplex ℝ (Fin (n + 1)),
        ∑ i, δ i • q i ∈ convexHull ℝ ((Finset.univ.image q : Finset (Fin n → ℝ)) :
          Set (Fin n → ℝ)) := fun q δ hδ =>
      combination_mem (convex_convexHull ℝ _) (fun i => subset_convexHull ℝ _ (by simp)) hδ
    have hy := P.inter_subset_convexHull ha.2 hb.2
      ⟨hmem _ γ hγ, hsub ▸ hmem _ γ' hγ'⟩
    have hy' : ∑ i, γ i • (Fin.cons a w : Fin (n + 1) → Fin n → ℝ) i ∈ convexHull ℝ (range w) := by
      refine convexHull_mono ?_ hy
      rintro z ⟨hz, hz'⟩
      simp only [Finset.coe_image, Finset.coe_univ, image_univ, Fin.range_cons] at hz hz'
      rcases hz with rfl | hz
      · rcases hz' with h | h
        · exact absurd h hab
        · exact h
      · exact hz
    obtain ⟨δ, hδ, hδy⟩ := exists_weights hy'
    have hw := weights_eq (affineIndependent_of_isOrderedFace' ha) (w := γ) (v := Fin.cons 0 δ)
      (by rw [hγ.2, Fin.sum_univ_succ]; simpa using hδ.2.symm)
      (by rw [← hδy, Fin.sum_univ_succ]; simp)
    have := congrFun hw 0
    rw [h0, Fin.cons_zero] at this
    exact (mul_pos hγ'0 hpos).ne' this
  have hx0 : x 0 ≠ 0 := fun h => hVb (by rw [hV, h, zero_mul])
  have := lt_of_le_of_ne hle hx0
  rw [hV]
  nlinarith [mul_self_pos.2 hVa]

/-- An open set has points off the spans of finitely many sets of at most `n` points. -/
theorem exists_notMem_affineSpan {O : Set (Fin n → ℝ)} (hO : IsOpen O) (hne : O.Nonempty)
    {R : Set (Finset (Fin n → ℝ))} (hR : R.Finite) (h : ∀ s ∈ R, s.card ≤ n) :
    ∃ x ∈ O, ∀ s ∈ R, x ∉ affineSpan ℝ (s : Set (Fin n → ℝ)) := by
  by_contra hcon
  push Not at hcon
  refine hO.measure_ne_zero MeasureTheory.volume hne
    (MeasureTheory.measure_mono_null (t := ⋃ s ∈ R, (affineSpan ℝ (s : Set (Fin n → ℝ)) : Set _))
      (fun x hx => ?_) ?_)
  · obtain ⟨s, hs, hxs⟩ := hcon x hx
    exact mem_iUnion₂.2 ⟨s, hs, hxs⟩
  · exact (MeasureTheory.measure_biUnion_null_iff hR.countable).2 fun s hs =>
      MeasureTheory.Measure.addHaar_affineSubspace _ _ (affineSpan_ne_top (h s hs))

/-- The determinant of a matrix whose first column vanishes below the first row. -/
theorem det_of_column_zero {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {δ : Matrix (Fin n) (Fin n) ℝ} (h : ∀ i : Fin n, M i.succ = Fin.cons 0 (δ i)) :
    M.det = M 0 0 * δ.det := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun i _ => by simp [h i]]
  simp only [Fin.val_zero, pow_zero, one_mul, add_zero, Fin.succAbove_zero]
  congr 2
  ext i j
  simp [h i]

/-- A linear map multiplies volumes by its determinant. -/
theorem standardVolume_linearMap (A : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)
    (p : Fin (n + 1) → Fin n → ℝ) :
    standardVolume (fun i => A (p i)) = LinearMap.det A * standardVolume p := by
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of (Fin.cons (Pi.single 0 1) fun k => Fin.cons 0 ((LinearMap.toMatrix' A).transpose k))
  have hN : N.det = LinearMap.det A := by
    rw [det_of_column_zero (δ := (LinearMap.toMatrix' A).transpose) fun i => rfl,
      Matrix.det_transpose, LinearMap.det_toMatrix']
    simp [N]
  rw [standardVolume, standardVolume, ← hN, mul_comm, ← Matrix.det_mul]
  congr 1
  ext i j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Matrix.mul_apply, N, Fin.sum_univ_succ]
  · have h := congrFun (LinearMap.toMatrix'_mulVec A (p i)) k
    simp only [Matrix.mulVec, dotProduct] at h
    simp [Matrix.mul_apply, N, Fin.sum_univ_succ, ← h, mul_comm]

section Sign

variable [DecidableEq E] {W : SimplicialComplex ℝ E} {ω : W.Orientation n}
  {P : SimplicialComplex ℝ (Fin n → ℝ)} {g : (Fin n → ℝ) → E}

/-- The points of a simplex of the cube have volumes in proportion to those of the simplex and of
its image. -/
theorem exists_volume_factor {v : Fin (n + 1) → Fin n → ℝ}
    (ha : ∃ a : (Fin n → ℝ) →ᵃ[ℝ] E, EqOn g a (convexHull ℝ (range v))) {c : ℝ}
    (hc : ω.HasSignedVolume (fun i => g (v i)) c) {q : Fin (n + 1) → Fin n → ℝ}
    (hq : ∀ i, q i ∈ convexHull ℝ (range v)) {d : ℝ}
    (hd : ω.HasSignedVolume (fun i => g (q i)) d) :
    ∃ r : ℝ, standardVolume q = r * standardVolume v ∧ d = r * c := by
  obtain ⟨a, ha⟩ := ha
  choose N hN hNq using fun i => exists_weights (hq i)
  refine ⟨(Matrix.of N).det, rowsDet_combination v q (Matrix.of N) (fun i => (hN i).2)
    fun i => (hNq i).symm, hd.unique ?_⟩
  have h := hc.combination (Q := Matrix.of N) hN
  convert h using 2 with i
  rw [ha (hq i), ← hNq i, map_combination a _ (hN i).2]
  exact Finset.sum_congr rfl fun j _ => by
    rw [ha (subset_convexHull ℝ _ (mem_range_self j))]
    rfl

/-- A simplex over the cube and its image have volumes other than zero. -/
theorem exists_volume_ne_zero (hcard : ∀ s ∈ W.faces, s.card ≤ n + 1)
    (hinj : InjOn g P.space)
    (hP : ∀ σ ∈ P.faces,
      (∃ a : (Fin n → ℝ) →ᵃ[ℝ] E, EqOn g a (convexHull ℝ (σ : Set (Fin n → ℝ)))) ∧
      ∃ u ∈ W.faces, g '' convexHull ℝ (σ : Set (Fin n → ℝ)) ⊆ convexHull ℝ (u : Set E))
    (ω : W.Orientation n) {v : Fin (n + 1) → Fin n → ℝ} (hv : P.IsOrderedFace v) :
    (∃ u, W.IsOrderedFace (n := n) u ∧ g '' convexHull ℝ (range v) ⊆ convexHull ℝ (range u)) ∧
      standardVolume v ≠ 0 ∧ ∃ c, ω.HasSignedVolume (fun i => g (v i)) c ∧ c ≠ 0 := by
  have hvr : ((Finset.univ.image v : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) = range v := by simp
  obtain ⟨⟨a, ha⟩, s, hs, hvs⟩ := hP _ hv.2
  rw [hvr] at ha hvs
  have hvi := affineIndependent_of_isOrderedFace' hv
  have hvP : convexHull ℝ (range v) ⊆ P.space := convexHull_subset_space' hv
  have hmem : ∀ i, v i ∈ convexHull ℝ (range v) := fun i => subset_convexHull ℝ _ (mem_range_self i)
  have hcomb : ∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)),
      g (∑ i, w i • v i) = ∑ i, w i • g (v i) := fun w hw => by
    rw [ha (combination_mem (convex_convexHull ℝ _) hmem hw), map_combination a w hw.2]
    exact Finset.sum_congr rfl fun i _ => by rw [ha (hmem i)]
  have hgi : AffineIndependent ℝ fun i => g (v i) :=
    affineIndependent_of_combinations hvi fun w hw w' hw' h => hinj
      (hvP (combination_mem (convex_convexHull ℝ _) hmem hw))
      (hvP (combination_mem (convex_convexHull ℝ _) hmem hw'))
      (by rw [hcomb w hw, hcomb w' hw', h])
  have hsc : s.card = n + 1 := by
    refine le_antisymm (hcard s hs) ?_
    have h := AffineIndependent.card_le_card_of_subset_affineSpan
      (s := Finset.univ.image fun i => g (v i)) (t := s)
      (hgi.range.mono (s := ((Finset.univ.image fun i => g (v i) : Finset E) : Set E)) (by simp))
      (by
        rw [Finset.coe_image, Finset.coe_univ, image_univ]
        rintro _ ⟨i, rfl⟩
        exact convexHull_subset_affineSpan _ (hvs (mem_image_of_mem g (hmem i))))
    rwa [Finset.card_image_of_injective _ hgi.injective, Finset.card_univ, Fintype.card_fin] at h
  obtain ⟨u, hu, rfl⟩ := exists_listing hsc
  have hur : ((Finset.univ.image u : Finset E) : Set E) = range u := by simp
  rw [hur] at hvs
  obtain ⟨c, hc⟩ := exists_hasSignedVolume ω ⟨hu, hs⟩ (p := fun i => g (v i)) fun i =>
    hvs (mem_image_of_mem g (hmem i))
  refine ⟨⟨u, ⟨hu, hs⟩, hvs⟩, fun h0 => ?_, c, hc, hc.ne_zero_iff.2 hgi⟩
  obtain ⟨b, hb0, hb⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hb0 (funext fun i => affineIndependent_iff.1 hvi Finset.univ b ?_ ?_ i (Finset.mem_univ i))
  · simpa [Matrix.vecMul, dotProduct] using congrFun hb 0
  · ext k
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using congrFun hb k.succ

/-- The images of two simplices with a common face have opposite signed volumes when the simplices
lie on opposite sides of the face. -/
theorem signedVolume_mul_neg (hinj : InjOn g P.space) {a b : Fin n → ℝ} {w : Fin n → Fin n → ℝ}
    (ha : P.IsOrderedFace (Fin.cons a w : Fin (n + 1) → Fin n → ℝ))
    (hb : P.IsOrderedFace (Fin.cons b w : Fin (n + 1) → Fin n → ℝ)) (hab : a ≠ b)
    (hVa : standardVolume (Fin.cons a w) ≠ 0) (hVb : standardVolume (Fin.cons b w) ≠ 0)
    (haa : ∃ A : (Fin n → ℝ) →ᵃ[ℝ] E,
      EqOn g A (convexHull ℝ (range (Fin.cons a w : Fin (n + 1) → Fin n → ℝ))))
    (hba : ∃ A : (Fin n → ℝ) →ᵃ[ℝ] E,
      EqOn g A (convexHull ℝ (range (Fin.cons b w : Fin (n + 1) → Fin n → ℝ)))) {c c' : ℝ}
    (hc : ω.HasSignedVolume (fun i => g ((Fin.cons a w : Fin (n + 1) → Fin n → ℝ) i)) c)
    (hc' : ω.HasSignedVolume (fun i => g ((Fin.cons b w : Fin (n + 1) → Fin n → ℝ) i)) c')
    (hc0 : c ≠ 0) (hc'0 : c' ≠ 0) : c * c' < 0 := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact absurd (Subsingleton.elim a b) hab
    · exact h
  by_contra hcon
  have hpos : 0 < c * c' := lt_of_le_of_ne (not_lt.1 hcon) (mul_ne_zero hc0 hc'0).symm
  obtain ⟨u, M, hu, h0, h1, hp, hcM⟩ := id hc
  obtain ⟨u', M', hu', h0', h1', hp', hcM'⟩ := id hc'
  replace hp : ∀ i, g ((Fin.cons a w : Fin (n + 1) → Fin n → ℝ) i) = ∑ j, M i j • u j := hp
  replace hp' : ∀ i, g ((Fin.cons b w : Fin (n + 1) → Fin n → ℝ) i) = ∑ j, M' i j • u' j := hp'
  have hur : ((Finset.univ.image u : Finset E) : Set E) = range u := by simp
  have hur' : ((Finset.univ.image u' : Finset E) : Set E) = range u' := by simp
  have hpu : ∀ i, g ((Fin.cons a w : Fin (n + 1) → Fin n → ℝ) i) ∈ convexHull ℝ (range u) :=
    fun i => by rw [hp i]; exact combination_mem (convex_convexHull ℝ _) (mem_hull u) ⟨h0 i, h1 i⟩
  have hpu' : ∀ i, g ((Fin.cons b w : Fin (n + 1) → Fin n → ℝ) i) ∈ convexHull ℝ (range u') :=
    fun i => by
      rw [hp' i]
      exact combination_mem (convex_convexHull ℝ _) (mem_hull u') ⟨h0' i, h1' i⟩
  by_cases hF : Finset.univ.image u' = Finset.univ.image u
  · -- both images lie in one simplex
    have hrange : range u' = range u := by rw [← hur, ← hur', hF]
    choose N hN hNp using fun i => exists_weights (hrange ▸ hpu' i)
    have hcN : c' = (ω.toFun u : ℝ) * (Matrix.of N).det :=
      hc'.unique ⟨u, Matrix.of N, hu, fun i j => (hN i).1 j, fun i => (hN i).2,
        fun i => (hNp i).symm, rfl⟩
    have hMdet : M.det ≠ 0 := fun e => hc0 (by rw [hcM, e, mul_zero])
    obtain ⟨x, hx, hdet⟩ := exists_row_weights hMdet (N 0)
    have hNM : Matrix.of N = M.updateRow 0 (N 0) := by
      ext i j
      refine Fin.cases (by simp) (fun i => ?_) i
      rw [Matrix.updateRow_ne (Fin.succ_ne_zero i)]
      refine congrFun (weights_eq (affineIndependent_of_isOrderedFace' hu)
        ((hN i.succ).2.trans (h1 i.succ).symm) ?_) j
      rw [hNp i.succ, ← hp i.succ, Fin.cons_succ, Fin.cons_succ]
    have hc'x : c' = x 0 * c := by rw [hcN, hNM, hdet, hcM]; ring
    have hx0 : 0 < x 0 := by
      have : c * c' = x 0 * (c * c) := by rw [hc'x]; ring
      exact pos_of_mul_pos_left (this ▸ hpos) (mul_self_nonneg c)
    have hx1 : x 0 + ∑ i : Fin n, x i.succ = 1 := by
      rw [← Fin.sum_univ_succ x, ← (hN 0).2]
      simp only [hx]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, h1 i, mul_one]
    have hgb : g b = x 0 • g a + ∑ i : Fin n, x i.succ • g (w i) := by
      have e := hNp 0
      rw [Fin.cons_zero] at e
      rw [← e]
      simp only [hx, Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, ← hp]
      rw [Fin.sum_univ_succ]
      simp
    obtain ⟨γ, hγ, γ', hγ', hγ'0, e0, e1⟩ := exists_common_weights hn hx1 hx0
    have hcomb : ∀ (d : Fin n → ℝ), (∃ A : (Fin n → ℝ) →ᵃ[ℝ] E,
        EqOn g A (convexHull ℝ (range (Fin.cons d w : Fin (n + 1) → Fin n → ℝ)))) →
        ∀ δ ∈ _root_.stdSimplex ℝ (Fin (n + 1)),
          g (∑ i, δ i • (Fin.cons d w : Fin (n + 1) → Fin n → ℝ) i) =
            ∑ i, δ i • (Fin.cons (g d) (fun i => g (w i)) : Fin (n + 1) → E) i := by
      rintro d ⟨A, hA⟩ δ hδ
      rw [hA (combination_mem (convex_convexHull ℝ _) (mem_hull _) hδ), map_combination A δ hδ.2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hA (mem_hull _ i)]
      exact Fin.cases (by simp) (fun i => by simp) i
    have hE := common_combination e0 e1 (g a) (g b) fun i => g (w i)
    rw [← hgb, sub_self, smul_zero, sub_eq_zero, ← hcomb b hba γ' hγ', ← hcomb a haa γ hγ] at hE
    have hdom := hinj
      (convexHull_subset_space' hb (combination_mem (convex_convexHull ℝ _) (mem_hull _) hγ'))
      (convexHull_subset_space' ha (combination_mem (convex_convexHull ℝ _) (mem_hull _) hγ)) hE
    have h2 := common_combination e0 e1 a b w
    rw [hdom, sub_self, eq_comm, smul_eq_zero_iff_right hγ'0.ne', sub_eq_zero] at h2
    obtain ⟨y, hy, hydet⟩ := exists_row_weights (M := (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
      (by simp) x
    have hxy : y = x := funext fun k => by simpa [Matrix.one_apply] using (hy k).symm
    have hV := rowsDet_combination (Fin.cons a w) (Fin.cons b w)
      ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).updateRow 0 x) (fun i => ?_) fun i => ?_
    · rw [hydet, hxy, Matrix.det_one, mul_one] at hV
      have hneg := standardVolume_mul_neg ha hb hab hVa hVb
      have hV' : standardVolume (Fin.cons b w) = x 0 * standardVolume (Fin.cons a w) := hV
      rw [hV'] at hneg
      nlinarith [mul_self_nonneg (standardVolume (Fin.cons a w : Fin (n + 1) → Fin n → ℝ))]
    · refine Fin.cases ?_ (fun i => ?_) i
      · rw [Matrix.updateRow_self, Fin.sum_univ_succ, hx1]
      · simp [Matrix.one_apply]
    · refine Fin.cases ?_ (fun i => ?_) i
      · rw [Matrix.updateRow_self, Fin.sum_univ_succ]
        simpa using h2
      · simp [Matrix.one_apply]
  · -- the images lie in two simplices with a common face
    have hgw : AffineIndependent ℝ fun i => g (w i) :=
      (hc.ne_zero_iff.1 hc0).comp_embedding ⟨Fin.succ, Fin.succ_injective n⟩
    have hcu : ∀ {u : Fin (n + 1) → E}, W.IsOrderedFace u → (Finset.univ.image u).card = n + 1 :=
      fun hu => by rw [Finset.card_image_of_injective _ hu.1, Finset.card_univ, Fintype.card_fin]
    let F : Finset E := Finset.univ.image u ∩ Finset.univ.image u'
    have hwF : ∀ i, g (w i) ∈ convexHull ℝ (F : Set E) := fun i => by
      have h := W.inter_subset_convexHull hu.2 hu'.2
        ⟨hur ▸ hpu i.succ, hur' ▸ hpu' i.succ⟩
      rwa [← Finset.coe_inter] at h
    have hFn : F.card = n := by
      refine le_antisymm ?_ ?_
      · by_contra hlt
        have h1 : F = Finset.univ.image u :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcu hu]; omega)
        have h2 : F = Finset.univ.image u' :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcu hu']; omega)
        exact hF (h2.symm.trans h1)
      · have h := AffineIndependent.card_le_card_of_subset_affineSpan
          (s := Finset.univ.image fun i => g (w i)) (t := F)
          (hgw.range.mono (s := ((Finset.univ.image fun i => g (w i) : Finset E) : Set E))
            (by simp))
          (by
            rw [Finset.coe_image, Finset.coe_univ, image_univ]
            rintro _ ⟨i, rfl⟩
            exact convexHull_subset_affineSpan _ (hwF i))
        rwa [Finset.card_image_of_injective _ hgw.injective, Finset.card_univ,
          Fintype.card_fin] at h
    obtain ⟨f, hf, hfF⟩ := exists_listing hFn
    have hfr : range f = (F : Set E) := by rw [← hfF]; simp
    obtain ⟨a₁, ha₁, ha₁u⟩ := exists_isOrderedFace_cons hu.2 (hcu hu) hf
      (hfF.trans_subset Finset.inter_subset_left)
    obtain ⟨a₂, ha₂, ha₂u⟩ := exists_isOrderedFace_cons hu'.2 (hcu hu') hf
      (hfF.trans_subset Finset.inter_subset_right)
    have hne : a₁ ≠ a₂ := by
      rintro rfl
      exact hF (ha₂u.symm.trans ha₁u)
    have hopp := ω.opposite a₁ a₂ f hne
      (W.down_closed hu.2 (hfF.trans_subset Finset.inter_subset_left)
        (hfF ▸ Finset.card_pos.1 (hFn ▸ hn))) ha₁ ha₂
    choose δ hδ hδf using fun i => exists_weights (hfr ▸ hwF i)
    have key : ∀ (d : Fin n → ℝ) (e : E) (z : ℝ),
        W.IsOrderedFace (Fin.cons e f : Fin (n + 1) → E) →
        (∀ i, g ((Fin.cons d w : Fin (n + 1) → Fin n → ℝ) i) ∈
          convexHull ℝ (range (Fin.cons e f : Fin (n + 1) → E))) →
        ω.HasSignedVolume (fun i => g ((Fin.cons d w : Fin (n + 1) → Fin n → ℝ) i)) z →
        ∃ m : ℝ, 0 ≤ m ∧ z = (ω.toFun (Fin.cons e f) : ℝ) * (m * (Matrix.of δ).det) := by
      intro d e z he hd hz
      choose N hN hNp using fun i => exists_weights (hd i)
      refine ⟨N 0 0, (hN 0).1 0, ?_⟩
      rw [hz.unique ⟨_, Matrix.of N, he, fun i j => (hN i).1 j, fun i => (hN i).2,
        fun i => (hNp i).symm, rfl⟩]
      congr 1
      refine det_of_column_zero (M := Matrix.of N) fun i => ?_
      refine weights_eq (affineIndependent_of_isOrderedFace' he) ?_ ?_
      · rw [Fin.sum_univ_succ (Fin.cons 0 (Matrix.of δ i) : Fin (n + 1) → ℝ)]
        simpa using (hN i.succ).2.trans (hδ i).2.symm
      · rw [Fin.sum_univ_succ (fun j => (Fin.cons 0 (Matrix.of δ i) : Fin (n + 1) → ℝ) j • _)]
        simpa using (hNp i.succ).trans (hδf i).symm
    have hr₁ : range (Fin.cons a₁ f : Fin (n + 1) → E) = range u := by
      rw [← hur, ← ha₁u]; simp
    have hr₂ : range (Fin.cons a₂ f : Fin (n + 1) → E) = range u' := by
      rw [← hur', ← ha₂u]; simp
    obtain ⟨m, hm, hcm⟩ := key a a₁ c ha₁ (fun i => hr₁ ▸ hpu i) hc
    obtain ⟨m', hm', hcm'⟩ := key b a₂ c' ha₂ (fun i => hr₂ ▸ hpu' i) hc'
    refine hpos.not_ge ?_
    have : c * c' = -((ω.toFun (Fin.cons a₂ f) : ℝ) ^ 2 * (m * m') * (Matrix.of δ).det ^ 2) := by
      rw [hcm, hcm', hopp]
      push_cast
      ring
    rw [this]
    have := mul_nonneg hm hm'
    exact neg_nonpos.2 (by positivity)

/-- Two simplices of a triangulated cube have the same sign under an embedding. -/
theorem mul_pos_of_simplices (hfin : P.faces.Finite) (hPs : P.space = Icc (-1) 1)
    (hcard : ∀ s ∈ W.faces, s.card ≤ n + 1) (hinj : InjOn g P.space)
    (hP : ∀ σ ∈ P.faces,
      (∃ a : (Fin n → ℝ) →ᵃ[ℝ] E, EqOn g a (convexHull ℝ (σ : Set (Fin n → ℝ)))) ∧
      ∃ u ∈ W.faces, g '' convexHull ℝ (σ : Set (Fin n → ℝ)) ⊆ convexHull ℝ (u : Set E))
    {v v' : Fin (n + 1) → Fin n → ℝ} (hv : P.IsOrderedFace v) (hv' : P.IsOrderedFace v') {c c' : ℝ}
    (hc : ω.HasSignedVolume (fun i => g (v i)) c) (hc' : ω.HasSignedVolume (fun i => g (v' i)) c')
    (h : 0 < standardVolume v * c) : 0 ≤ standardVolume v' * c' := by
  classical
  by_contra h'
  push Not at h'
  have hvr : ∀ v : Fin (n + 1) → Fin n → ℝ,
      ((Finset.univ.image v : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) = range v := by simp
  have haff : ∀ {v : Fin (n + 1) → Fin n → ℝ}, P.IsOrderedFace v →
      ∃ a : (Fin n → ℝ) →ᵃ[ℝ] E, EqOn g a (convexHull ℝ (range v)) := fun {v} hv => by
    obtain ⟨⟨a, ha⟩, -⟩ := hP _ hv.2
    exact ⟨a, hvr v ▸ ha⟩
  -- the sign passes to the simplices inside a simplex
  have hpass : ∀ {v q : Fin (n + 1) → Fin n → ℝ}, P.IsOrderedFace v → P.IsOrderedFace q →
      (∀ i, q i ∈ convexHull ℝ (range v)) → ∀ {c d : ℝ},
      ω.HasSignedVolume (fun i => g (v i)) c → ω.HasSignedVolume (fun i => g (q i)) d →
      ∃ r : ℝ, 0 < r ∧ standardVolume q * d = r * (standardVolume v * c) := by
    intro v q hv hq hqv c d hc hd
    obtain ⟨r, h1, h2⟩ := exists_volume_factor (haff hv) hc hqv hd
    have hq0 := (exists_volume_ne_zero hcard hinj hP ω hq).2.1
    have hr : r ≠ 0 := fun e => hq0 (by rw [h1, e, zero_mul])
    exact ⟨r * r, mul_self_pos.2 hr, by rw [h1, h2]; ring⟩
  let low : Set (Finset (Fin n → ℝ)) := {ρ | ρ ∈ P.faces ∧ ρ.card < n}
  have hlow : low.Finite := hfin.subset fun ρ hρ => hρ.1
  have hne : ∀ {v : Fin (n + 1) → Fin n → ℝ}, P.IsOrderedFace v →
      (interior (convexHull ℝ (range v))).Nonempty := fun hv =>
    interior_convexHull_nonempty_iff_affineSpan_eq_top.2
      ((affineIndependent_of_isOrderedFace' hv).affineSpan_eq_top_iff_card_eq_finrank_add_one.2
        (by simp))
  obtain ⟨x, hx, hxlow⟩ := exists_notMem_affineSpan isOpen_interior (hne hv) hlow
    fun s hs => hs.2.le
  obtain ⟨y, hy, hylow⟩ := exists_notMem_affineSpan isOpen_interior (hne hv')
    (hlow.image (insert x)) (by
      rintro _ ⟨ρ, hρ, rfl⟩
      exact (Finset.card_insert_le _ _).trans hρ.2)
  -- the simplices of either sign
  let U : (ℝ → Prop) → Set (Fin n → ℝ) := fun p =>
    ⋃ v ∈ {v : Fin (n + 1) → Fin n → ℝ | P.IsOrderedFace v ∧
      ∃ c, ω.HasSignedVolume (fun i => g (v i)) c ∧ p (standardVolume v * c)},
      convexHull ℝ (range v)
  have hU : ∀ p, IsClosed (U p) := fun p =>
    ((finite_orderedFaces hfin).subset fun v hv => hv.1).isClosed_biUnion fun v _ =>
      (finite_range v).isClosed_convexHull ℝ
  have hsimp := space_subset_simplexUnion hfin hPs
  have hseg : segment ℝ x y ⊆ P.space := by
    have hconv : Convex ℝ P.space := hPs ▸ convex_Icc _ _
    exact hconv.segment_subset (convexHull_subset_space' hv (interior_subset hx))
      (convexHull_subset_space' hv' (interior_subset hy))
  obtain ⟨z, hz, hz1, hz2⟩ := isPreconnected_closed_iff.1 (convex_segment x y).isPreconnected
    (U (0 < ·)) (U (· < 0)) (hU (0 < ·)) (hU (· < 0)) (fun z hz => by
      obtain ⟨v, hv, hzv⟩ := hsimp (hseg hz)
      obtain ⟨-, hV, c, hc, hc0⟩ := exists_volume_ne_zero hcard hinj hP ω hv
      rcases (mul_ne_zero hV hc0).lt_or_gt with h | h
      · exact Or.inr (mem_iUnion₂.2 ⟨v, ⟨hv, c, hc, h⟩, hzv⟩)
      · exact Or.inl (mem_iUnion₂.2 ⟨v, ⟨hv, c, hc, h⟩, hzv⟩))
    ⟨x, left_mem_segment ℝ x y, mem_iUnion₂.2 ⟨v, ⟨hv, c, hc, h⟩, interior_subset hx⟩⟩
    ⟨y, right_mem_segment ℝ x y, mem_iUnion₂.2 ⟨v', ⟨hv', c', hc', h'⟩, interior_subset hy⟩⟩
  obtain ⟨v₁, ⟨hv₁, c₁, hc₁, h₁⟩, hz1⟩ := mem_iUnion₂.1 hz1
  obtain ⟨v₂, ⟨hv₂, c₂, hc₂, h₂⟩, hz2⟩ := mem_iUnion₂.1 hz2
  let ρ : Finset (Fin n → ℝ) := Finset.univ.image v₁ ∩ Finset.univ.image v₂
  have hzρ : z ∈ convexHull ℝ (ρ : Set (Fin n → ℝ)) := by
    have h := P.inter_subset_convexHull hv₁.2 hv₂.2 ⟨(hvr v₁).symm ▸ hz1, (hvr v₂).symm ▸ hz2⟩
    rwa [← Finset.coe_inter] at h
  have hρ : ρ ∈ P.faces := P.down_closed hv₁.2 Finset.inter_subset_left
    (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨z, hzρ⟩))
  have hρn : n ≤ ρ.card := by
    by_contra hlt
    push Not at hlt
    have hzs := convexHull_subset_affineSpan _ hzρ
    obtain ⟨t, -, rfl⟩ := (segment_eq_image_lineMap ℝ x y).subset hz
    rcases eq_or_ne t 0 with rfl | ht
    · exact hxlow ρ ⟨hρ, hlt⟩ (by simpa using hzs)
    · refine hylow _ (mem_image_of_mem _ ⟨hρ, hlt⟩) ?_
      have hy' : y = AffineMap.lineMap x (AffineMap.lineMap x y t) t⁻¹ := by
        simp [AffineMap.lineMap_apply, smul_smul, inv_mul_cancel₀ ht]
      rw [hy']
      refine AffineMap.lineMap_mem _ (subset_affineSpan ℝ _ (by simp)) ?_
      exact affineSpan_mono ℝ (by simp) hzs
  have hcv : ∀ {v : Fin (n + 1) → Fin n → ℝ}, P.IsOrderedFace v →
      (Finset.univ.image v).card = n + 1 := fun hv => by
    rw [Finset.card_image_of_injective _ hv.1, Finset.card_univ, Fintype.card_fin]
  by_cases heq : Finset.univ.image v₂ = Finset.univ.image v₁
  · obtain ⟨r, hr, he⟩ := hpass hv₁ hv₂ (fun i => by
      rw [← hvr v₁, ← heq, hvr v₂]
      exact mem_hull v₂ i) hc₁ hc₂
    exact (mul_pos hr h₁).not_gt (he ▸ h₂)
  · have hρn' : ρ.card = n := by
      refine le_antisymm ?_ hρn
      by_contra hlt
      have h1 : ρ = Finset.univ.image v₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
        (by rw [hcv hv₁]; omega)
      have h2 : ρ = Finset.univ.image v₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [hcv hv₂]; omega)
      exact heq (h2.symm.trans h1)
    obtain ⟨w, hw, hwρ⟩ := exists_listing hρn'
    obtain ⟨a, ha, hav⟩ := exists_isOrderedFace_cons hv₁.2 (hcv hv₁) hw
      (hwρ.trans_subset Finset.inter_subset_left)
    obtain ⟨b, hb, hbv⟩ := exists_isOrderedFace_cons hv₂.2 (hcv hv₂) hw
      (hwρ.trans_subset Finset.inter_subset_right)
    have hab : a ≠ b := by
      rintro rfl
      exact heq (hbv.symm.trans hav)
    obtain ⟨-, hVa, d, hd, hd0⟩ := exists_volume_ne_zero hcard hinj hP ω ha
    obtain ⟨-, hVb, d', hd', hd'0⟩ := exists_volume_ne_zero hcard hinj hP ω hb
    obtain ⟨r, hr, he⟩ := hpass hv₁ ha (fun i => by
      rw [← hvr v₁, ← hav, hvr]
      exact mem_hull _ i) hc₁ hd
    obtain ⟨r', hr', he'⟩ := hpass hv₂ hb (fun i => by
      rw [← hvr v₂, ← hbv, hvr]
      exact mem_hull _ i) hc₂ hd'
    have h3 := standardVolume_mul_neg ha hb hab hVa hVb
    have h4 := signedVolume_mul_neg hinj ha hb hab hVa hVb (haff ha) (haff hb) hd hd' hd0 hd'0
    have h5 := mul_pos_of_neg_of_neg h3 h4
    have h6 := mul_neg_of_pos_of_neg (he ▸ mul_pos hr h₁) (he' ▸ mul_neg_of_pos_of_neg hr' h₂)
    nlinarith

/-- **The sign of an embedded cube.**  A cube embedded in a finite oriented complex of dimension at
most `n` is positive after every linear map whose determinant has the sign of the cube. -/
theorem exists_sign_isPositiveCube_of_card_le (hW : W.faces.Finite)
    (hcard : ∀ s ∈ W.faces, s.card ≤ n + 1) (ω : W.Orientation n)
    (hg : IsPLEmbeddingOn (Icc (-1) 1) g) (hgW : g '' Icc (-1) 1 ⊆ W.space) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ A : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ,
      MapsTo A (Icc (-1) 1) (Icc (-1) 1) → 0 < ε * LinearMap.det A → ω.IsPositiveCube (g ∘ A) := by
  obtain ⟨P, hfin, hPs, hP⟩ := exists_affine_faces_into hW hg hgW
  have hinj : InjOn g P.space := hPs ▸ hg.1
  have hsimp := space_subset_simplexUnion hfin hPs
  obtain ⟨ε, hε, hsign⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ (v : Fin (n + 1) → Fin n → ℝ) (c : ℝ), P.IsOrderedFace v →
        ω.HasSignedVolume (fun i => g (v i)) c → 0 ≤ ε * (standardVolume v * c) := by
    by_cases h : ∃ (v : Fin (n + 1) → Fin n → ℝ) (c : ℝ), P.IsOrderedFace v ∧
        ω.HasSignedVolume (fun i => g (v i)) c ∧ 0 < standardVolume v * c
    · obtain ⟨v, c, hv, hc, hvc⟩ := h
      exact ⟨1, Or.inl rfl, fun v' c' hv' hc' => by
        rw [one_mul]
        exact mul_pos_of_simplices hfin hPs hcard hinj hP hv hv' hc hc' hvc⟩
    · push Not at h
      exact ⟨-1, Or.inr rfl, fun v c hv hc => by linarith [h v c hv hc]⟩
  refine ⟨ε, hε, fun A hA hdet => ?_⟩
  have hA0 : LinearMap.det A ≠ 0 := fun e => by simp [e] at hdet
  have hAinj : Function.Injective A := (LinearMap.equivOfDetNeZero A hA0).injective
  refine ⟨?_, (exists_cover_iff hW _).2 ?_, fun p c hp haff hc => ?_⟩
  · obtain ⟨hgi, S, hS, -, hgS⟩ := hg
    refine ⟨hgi.comp hAinj.injOn hA, P, hPs, hfin,
      exists_subdivision_comp (K := P) (L := S)
        (fun x => ⟨A x, hS.symm ▸ hA (hPs ▸ x.2)⟩) (fun y => g y)
        ⟨P, hfin, rfl, fun s _ => ⟨A.toAffineMap, fun _ _ => rfl⟩⟩ hgS⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv, hxv⟩ := hsimp (hPs.symm ▸ hA hx)
    obtain ⟨⟨u, hu, hvu⟩, -⟩ := exists_volume_ne_zero hcard hinj hP ω hv
    exact ⟨u, hu, hvu (mem_image_of_mem g hxv)⟩
  · have hq : ∀ w ∈ _root_.stdSimplex ℝ (Fin (n + 1)), ∑ i, w i • A (p i) ∈ P.space :=
      fun w hw => by
        rw [hPs]
        exact combination_mem (convex_Icc _ _) (fun i => hA (hp i)) hw
    have := (finite_orderedFaces (n := n) hfin).to_subtype
    obtain ⟨⟨v, hv⟩, Q, hQ, hQs, hQv⟩ := exists_cell_det_ne_zero
      (ι := {v : Fin (n + 1) → Fin n → ℝ | P.IsOrderedFace v})
      (fun v w => ∑ i, w i • A (p i) ∈ convexHull ℝ (range v.1)) fun w hw => by
        obtain ⟨v, hv, hwv⟩ := hsimp (hq w hw)
        exact ⟨⟨v, hv⟩, hwv⟩
    obtain ⟨-, -, d, hd, -⟩ := exists_volume_ne_zero hcard hinj hP ω hv
    have hr : ω.HasSignedVolume (fun j => g (∑ i, Q j i • A (p i))) (Q.det * c) := by
      convert hc.combination hQs using 2 with j
      rw [← haff (Q j) (hQs j)]
      simp [map_sum]
    have hva : ∃ a : (Fin n → ℝ) →ᵃ[ℝ] E, EqOn g a (convexHull ℝ (range v)) := by
      obtain ⟨⟨a, ha⟩, -⟩ := hP _ hv.2
      exact ⟨a, by simpa using ha⟩
    obtain ⟨t, h1, h2⟩ := exists_volume_factor hva hd hQv hr
    have h3 : standardVolume (fun j => ∑ i, Q j i • A (p i)) =
        Q.det * (LinearMap.det A * standardVolume p) := by
      rw [← standardVolume_linearMap]
      exact rowsDet_combination _ _ Q (fun i => (hQs i).2) fun _ => rfl
    have h4 : 0 ≤ (Q.det ^ 2 * (ε * LinearMap.det A)) * (standardVolume p * c) := by
      have e : (Q.det ^ 2 * (ε * LinearMap.det A)) * (standardVolume p * c) =
          ε * ((Q.det * (LinearMap.det A * standardVolume p)) * (Q.det * c)) := by ring
      rw [e, ← h3, h1, h2]
      have e' : ε * (t * standardVolume v * (t * d)) = t ^ 2 * (ε * (standardVolume v * d)) := by
        ring
      rw [e']
      exact mul_nonneg (sq_nonneg t) (hsign v d hv hd)
    exact nonneg_of_mul_nonneg_right h4 (mul_pos (by positivity) hdet)

/-- **Embedded cubes are positive up to a reflection.**  A cube embedded in an oriented
combinatorial manifold is positive after every linear map into a small cube whose determinant has
the sign of the cube. -/
theorem exists_sign_isPositiveCube (hW : W.IsCombinatorialManifoldWithBoundary n)
    (hg : IsPLEmbeddingOn (Icc (-1) 1) g) (hgW : g '' Icc (-1) 1 ⊆ W.space) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∃ δ > 0, ∀ A : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ,
      MapsTo A (Icc (-1) 1) (Metric.closedBall 0 δ) → 0 < ε * LinearMap.det A →
        ω.IsPositiveCube (g ∘ A) := by
  obtain ⟨ε, hε, h⟩ := exists_sign_isPositiveCube_of_card_le hW.1
    (fun s hs => card_le_of_isCombinatorialManifoldWithBoundary hW hs) ω hg hgW
  refine ⟨ε, hε, 1, one_pos, fun A hA => h A (hA.mono_right fun x hx => ?_)⟩
  have h1 : ∀ i, |x i| ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).1 (mem_closedBall_zero_iff.1 hx)
  exact ⟨fun i => (abs_le.1 (h1 i)).1, fun i => (abs_le.1 (h1 i)).2⟩

end Sign

end FurtherTheory.RegionGleam

end
