import Canon.Bridge.Proofs.DouglasReutter.Pachner.GenericDegree
import Canon.Published.PiecewiseLinear.LocalDegree.Witnesses.Facets
import Canon.Published.PiecewiseLinear.LocalDegree
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The local degree of a simplicial chain in two versions

The local degree `Published.PiecewiseLinear.localDegree` of a simplicial `n`-chain with vertices in
an oriented `n`-dimensional space counts the simplices that contain a given point. The degree
`Canon.Stellar.degreeSum` belongs to vertices at vectors of `ℝ ^ (m + 1)`. It counts the tuples of
`m + 1` vertices for which a given vector is a positive combination of their vectors, so that the
cones over the simplices take the place of the simplices.

The local degree of a chain is the degree for the vectors of homogeneous coordinates of the vertices
and of the point. Conversely, every degree is the local degree of the cone over the chain which has
its apex at the origin and its base sufficiently far away.

## Main definitions

* `Published.Links.LocalDegree.homogeneous`: the homogeneous coordinates of a point.
* `Published.Links.LocalDegree.simplexChain`: the simplicial chain of a chain of tuples.
* `Published.Links.LocalDegree.cone`: the cone over a chain of tuples.

## Main results

* `Published.Links.LocalDegree.localDegree_eq`: every local degree is a degree.
* `Published.Links.LocalDegree.eventually_localDegree_eq`: every degree is a local degree.
-/

open Canon.Stellar Published.PiecewiseLinear Matrix

noncomputable section

namespace Published.Links.LocalDegree

section Affine

variable {V E : Type*} [LinearOrder V] {K : AbstractSimplicialComplex V} {n : ℕ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] (b : Module.Basis (Fin n) ℝ E)

/-- The homogeneous coordinates of a point: its coordinates, preceded by `1`. -/
def homogeneous (p : E) : Fin (n + 1) → ℝ :=
  Fin.cons 1 (b.repr p)

/-- The relations between the homogeneous coordinates of points are the affine ones. -/
theorem vecMul_homogeneous_eq_iff (y : Fin (n + 1) → E) (p : E) (a : Fin (n + 1) → ℝ) :
    vecMul a (Matrix.of fun i => homogeneous b (y i)) = homogeneous b p ↔
      ∑ i, a i = 1 ∧ ∑ i, a i • y i = p := by
  rw [funext_iff, Fin.forall_fin_succ]
  refine and_congr (by simp [vecMul, dotProduct, homogeneous]) ?_
  rw [b.ext_elem_iff]
  simp [vecMul, dotProduct, homogeneous]

/-- A simplex contributes the same to the two degrees: if it is not degenerate, a point lies in its
interior exactly when the homogeneous coordinates of the point are a positive combination of those
of the vertices. -/
theorem indicator_eq (y : Fin (n + 1) → E) (p : E) (m : ℤ) :
    (interior (convexHull ℝ (Set.range y))).indicator
        (fun _ => m * SignType.sign (b.det fun i => y i.succ - y 0)) p =
      m * degreeAt (homogeneous b p) (Matrix.of fun i => homogeneous b (y i)) := by
  classical
  have hdet : (Matrix.of fun i => homogeneous b (y i)).det = b.det fun i => y i.succ - y 0 :=
    det_of_cons_one b y
  by_cases h : b.det (fun i => y i.succ - y 0) = 0
  · rw [degreeAt_eq_zero_of_det (hdet.trans h)]
    simp [h]
  have hiff : p ∈ interior (convexHull ℝ (Set.range y)) ↔ ∃ a : Fin (n + 1) → ℝ,
      (∀ i, 0 < a i) ∧ vecMul a (Matrix.of fun i => homogeneous b (y i)) = homogeneous b p := by
    constructor
    · intro hp
      let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i => homogeneous b (y i)
      have hM : vecMul (vecMul (homogeneous b p) M⁻¹) M = homogeneous b p := by
        rw [vecMul_vecMul, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hdet.trans_ne h)), vecMul_one]
      obtain ⟨h1, h2⟩ := (vecMul_homogeneous_eq_iff b y p _).1 hM
      exact ⟨_, (mem_interior_convexHull_iff b y h _ h1).1 (by rwa [h2]), hM⟩
    · rintro ⟨a, ha, h1⟩
      obtain ⟨h2, h3⟩ := (vecMul_homogeneous_eq_iff b y p a).1 h1
      exact h3 ▸ (mem_interior_convexHull_iff b y h a h2).2 ha
  rw [Set.indicator_apply, degreeAt, hdet, mul_ite, mul_zero]
  exact if_congr hiff rfl rfl

/-- **The local degree of a chain.** The local degree `Published.PiecewiseLinear.localDegree` of a
simplicial chain at a point is its degree `Canon.Stellar.degreeSum`, for the simplices as increasing
tuples of vertices and for the homogeneous coordinates of the vertices and of the point. -/
theorem localDegree_eq (x : V → E) (c : K.Simplex n →₀ ℤ) (p : E) :
    localDegree b x c p = degreeSum (c.mapDomain fun s => (s.vertex : Fin (n + 1) → V))
      (fun v => homogeneous b (x v)) (homogeneous b p) := by
  rw [degreeSum, Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  exact Finset.sum_congr rfl fun s _ => indicator_eq b (x ∘ s.vertex) p _

/-- The simplicial chain of a chain of tuples of vertices. A tuple of different vertices gives the
simplex with these vertices, with the sign of the permutation that sorts them, and a tuple with a
repeated vertex gives zero. -/
def simplexChain (c : (Fin (n + 1) → V) →₀ ℤ) :
    (⊤ : AbstractSimplicialComplex V).Simplex n →₀ ℤ :=
  c.sum fun s a => if h : Function.Injective s then
    Finsupp.single ⟨Finset.univ.image s, Finset.univ_nonempty.image s,
      (Finset.card_image_of_injective _ h).trans (Finset.card_fin _)⟩
      (a * Equiv.Perm.sign (Tuple.sort s)) else 0

/-- The local degree of the simplicial chain of a chain of tuples is the degree of the latter. -/
theorem localDegree_simplexChain (x : V → E) (c : (Fin (n + 1) → V) →₀ ℤ) (p : E) :
    localDegree b x (simplexChain c) p =
      degreeSum c (fun v => homogeneous b (x v)) (homogeneous b p) := by
  have h (c : (⊤ : AbstractSimplicialComplex V).Simplex n →₀ ℤ) : localDegree b x c p =
      c.sum fun s a => a * degreeAt (homogeneous b p)
        (Matrix.of fun i => homogeneous b (x (s.vertex i))) :=
    Finset.sum_congr rfl fun s _ => indicator_eq b (x ∘ s.vertex) p _
  rw [h, simplexChain, Finsupp.sum_sum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  refine Finset.sum_congr rfl fun s _ => ?_
  dsimp only
  by_cases hs : Function.Injective s
  · have hv : s ∘ Tuple.sort s = Finset.orderEmbOfFin (Finset.univ.image s)
        ((Finset.card_image_of_injective _ hs).trans (Finset.card_fin _)) :=
      Finset.orderEmbOfFin_unique _ (fun i => by simp)
        ((Tuple.monotone_sort s).strictMono_of_injective (hs.comp (Tuple.sort s).injective))
    have hm := degreeAt_comp_perm (homogeneous b p) (rowsAt (fun v => homogeneous b (x v)) s)
      (Tuple.sort s)
    rw [dif_pos hs, Finsupp.sum_single_index (zero_mul _), mul_assoc]
    refine congrArg (c s * ·) (.trans (congrArg (_ * degreeAt _ ·) ?_) ((congrArg _ hm).trans ?_))
    · exact funext fun i => congrArg (fun v => homogeneous b (x v)) (congrFun hv i).symm
    · rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hs
    rw [dif_neg hs, Finsupp.sum_zero_index, degreeAt_eq_zero_of_det, mul_zero]
    exact det_zero_of_row_eq hne (funext fun k => by simp [rowsAt, hij])

end Affine

section Cone

variable {m : ℕ}

/-- The sign of vectors `v i` at a vector is that of the simplex with the vertices `0` and
`r • v i`, for every sufficiently large `r`. -/
theorem eventually_degreeAt_cone (v : Fin (m + 1) → Fin (m + 1) → ℝ) (y : Fin (m + 1) → ℝ) :
    ∀ᶠ r : ℝ in Filter.atTop, degreeAt (homogeneous (Pi.basisFun ℝ (Fin (m + 1))) y)
      (Matrix.of fun i => homogeneous (Pi.basisFun ℝ (Fin (m + 1)))
        ((Fin.cons 0 (r • v) : Fin (m + 2) → Fin (m + 1) → ℝ) i)) = degreeAt y (Matrix.of v) := by
  classical
  set b := Pi.basisFun ℝ (Fin (m + 1))
  have hdet (r : ℝ) : (Matrix.of fun i => homogeneous b
      ((Fin.cons 0 (r • v) : Fin (m + 2) → Fin (m + 1) → ℝ) i)).det =
      r ^ (m + 1) * (Matrix.of v).det := by
    rw [show (Matrix.of fun i => homogeneous b
      ((Fin.cons 0 (r • v) : Fin (m + 2) → Fin (m + 1) → ℝ) i)).det = _ from det_of_cons_one b _]
    simp only [b, Pi.basisFun_det, Fin.cons_succ, Fin.cons_zero, sub_zero]
    exact (det_smul (Matrix.of v) r).trans (by rw [Fintype.card_fin])
  by_cases h : (Matrix.of v).det = 0
  · exact .of_forall fun r => by
      rw [degreeAt_eq_zero_of_det h, degreeAt_eq_zero_of_det (by rw [hdet, h, mul_zero])]
  filter_upwards [Filter.eventually_gt_atTop 0,
    Filter.eventually_gt_atTop (∑ i, vecMul y (Matrix.of v)⁻¹ i)] with r h0 hr
  have hsign : SignType.sign (r ^ (m + 1) * (Matrix.of v).det) =
      SignType.sign (Matrix.of v).det := by
    rw [sign_mul, sign_pos (pow_pos h0 _), one_mul]
  have hiff : (∃ a : Fin (m + 2) → ℝ, (∀ i, 0 < a i) ∧ vecMul a (Matrix.of fun i => homogeneous b
      ((Fin.cons 0 (r • v) : Fin (m + 2) → Fin (m + 1) → ℝ) i)) = homogeneous b y) ↔
      ∃ a : Fin (m + 1) → ℝ, (∀ i, 0 < a i) ∧ vecMul a (Matrix.of v) = y := by
    have hy (a : Fin (m + 1) → ℝ) : vecMul a (Matrix.of v) = ∑ i, a i • v i := by
      ext j
      simp [vecMul, dotProduct]
    simp only [vecMul_homogeneous_eq_iff]
    constructor
    · rintro ⟨a, ha, -, h2⟩
      refine ⟨fun i => r * a i.succ, fun i => mul_pos h0 (ha _), ?_⟩
      rw [Fin.sum_univ_succ] at h2
      simpa [hy, smul_smul, mul_comm] using h2
    · rintro ⟨a, ha, h1⟩
      have ha' : vecMul y (Matrix.of v)⁻¹ = a := by
        rw [← h1, vecMul_vecMul, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), vecMul_one]
      rw [ha'] at hr
      refine ⟨Fin.cons (1 - ∑ i, a i / r) fun i => a i / r, fun i => ?_, ?_, ?_⟩
      · refine Fin.cases ?_ (fun i => div_pos (ha i) h0) i
        rw [Fin.cons_zero, ← Finset.sum_div, sub_pos, div_lt_one h0]
        exact hr
      · simp [Fin.sum_univ_succ (n := m + 1)]
      · rw [← h1, hy, Fin.sum_univ_succ]
        simp [smul_smul, div_mul_cancel₀ _ h0.ne']
  rw [degreeAt, degreeAt, hdet, hsign]
  exact if_congr hiff rfl rfl

variable {U : Type*} [LinearOrder U]

/-- The cone over a chain of tuples of vertices: each tuple is preceded by a new vertex `⊥`. -/
def cone (c : (Fin (m + 1) → U) →₀ ℤ) : (Fin (m + 2) → WithBot U) →₀ ℤ :=
  c.mapDomain fun s => Fin.cons ⊥ fun i => (s i : WithBot U)

/-- **The degree of a chain at a vector.** Let the vertices of a chain of tuples be at the vectors
`P u`. Its degree `Canon.Stellar.degreeSum` at a vector `y` is the local degree
`Published.PiecewiseLinear.localDegree` at `y` of the cone over the chain, with the apex at the
origin and the other vertices at `r • P u`, for every sufficiently large `r`. -/
theorem eventually_localDegree_eq (c : (Fin (m + 1) → U) →₀ ℤ) (P : U → Fin (m + 1) → ℝ)
    (y : Fin (m + 1) → ℝ) : ∀ᶠ r : ℝ in Filter.atTop,
      localDegree (Pi.basisFun ℝ (Fin (m + 1))) (WithBot.recBotCoe 0 fun u => r • P u)
        (simplexChain (cone c)) y = degreeSum c P y := by
  have h := (Filter.eventually_all_finset c.support).2 fun s _ =>
    eventually_degreeAt_cone (fun i => P (s i)) y
  filter_upwards [h] with r h
  rw [localDegree_simplexChain, degreeSum, cone, Finsupp.sum_mapDomain_index (fun _ => zero_mul _)
    fun _ _ _ => add_mul _ _ _]
  refine Finset.sum_congr rfl fun s hs => congrArg (c s * ·) (.trans (congrArg _ ?_) (h s hs))
  exact funext fun i => Fin.cases rfl (fun i => rfl) i

end Cone

end Published.Links.LocalDegree
