import Canon.Geometry.Manifold.Instances.Stiefel.Frames
import Canon.Lemmas.Checks.TangentialTypes.Frames
import Canon.Lemmas.Grassmannian.RealTopology
import Canon.Lemmas.TopManifold.RegularValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Orthonormal frames form a closed manifold

The orthonormal families of `c` vectors of a space of finite dimension are a level set of the inner
products of the vectors of a family. The derivative of the inner products is surjective at the
orthonormal families, so these form a manifold. Its dimension is positive if `c` is positive and
less than the dimension of the space, since then the first vector can be turned.

## Main definitions

* `FurtherTheorems.NormalTangles.gramMap`, `FurtherTheorems.NormalTangles.gramDeriv`: the inner products
  of the vectors of a family, and their derivative.

## Main results

* `FurtherTheorems.NormalTangles.exists_forall_chart_orthonormal`: the orthonormal families are locally
  Euclidean of positive dimension.
-/

open InnerProductSpace Module Set

noncomputable section

namespace FurtherTheorems.NormalTangles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {c : ℕ}

/-- The inner products of the vectors of a family, each pair taken once. -/
def gramMap (v : Fin c → E) (p : {p : Fin c × Fin c // p.1 ≤ p.2}) : ℝ :=
  inner ℝ (v p.1.1) (v p.1.2)

/-- The derivative of the inner products. -/
def gramDeriv (v : Fin c → E) : (Fin c → E) →L[ℝ] {p : Fin c × Fin c // p.1 ≤ p.2} → ℝ :=
  .pi fun p => (innerSL ℝ (v p.1.1)).comp (.proj p.1.2) + (innerSL ℝ (v p.1.2)).comp (.proj p.1.1)

/-- The derivative of an inner product. -/
theorem gramDeriv_apply (v w : Fin c → E) (p : {p : Fin c × Fin c // p.1 ≤ p.2}) :
    gramDeriv v w p = inner ℝ (v p.1.1) (w p.1.2) + inner ℝ (v p.1.2) (w p.1.1) :=
  rfl

/-- The inner products are differentiable. -/
theorem hasStrictFDerivAt_gramMap (v : Fin c → E) :
    HasStrictFDerivAt gramMap (gramDeriv v) v := by
  refine hasStrictFDerivAt_pi'.2 fun p => ?_
  convert! (hasStrictFDerivAt_apply (𝕜 := ℝ) p.1.1 v).inner ℝ
    (hasStrictFDerivAt_apply p.1.2 v) using 1
  ext w
  simp [gramDeriv, real_inner_comm]

/-- The orthonormal families are a level set of the inner products. -/
theorem gramMap_eq_iff (v : Fin c → E) :
    gramMap v = (fun p => if p.1.1 = p.1.2 then 1 else 0) ↔ Orthonormal ℝ v := by
  rw [orthonormal_iff_ite]
  refine ⟨fun h i j => ?_, fun h => funext fun p => h _ _⟩
  rcases le_total i j with hij | hij
  · exact congrFun h ⟨(i, j), hij⟩
  · rw [real_inner_comm]
    exact (congrFun h ⟨(j, i), hij⟩).trans (if_congr eq_comm rfl rfl)

/-- **Orthonormal families are regular**: there the inner products of neighbouring vectors can be
varied at will. -/
theorem gramDeriv_surjective {v : Fin c → E} (hv : Orthonormal ℝ v) :
    Function.Surjective (gramDeriv v) := by
  intro S
  let C (i j : Fin c) : ℝ := if h : i ≤ j then (if i = j then S ⟨(i, j), h⟩ / 2 else S ⟨(i, j), h⟩)
    else 0
  refine ⟨fun j => ∑ i, C i j • v i, funext fun p => ?_⟩
  obtain ⟨⟨i, j⟩, hij⟩ := p
  rw [gramDeriv_apply]
  simp only [hv.inner_right_fintype]
  rcases eq_or_lt_of_le hij with h | h
  · obtain rfl : i = j := h
    simp [C]
  · simp [C, show i ≤ j from hij, h.ne, not_le.2 h]

/-- The first vector of an orthonormal family can be moved without a change of the inner products,
if the family does not span the space. -/
theorem exists_ne_zero_gramDeriv_eq_zero [FiniteDimensional ℝ E] (hc : 0 < c)
    (hE : c < finrank ℝ E) {v : Fin c → E} (hv : Orthonormal ℝ v) :
    ∃ w ≠ 0, gramDeriv v w = 0 := by
  have h : (Submodule.span ℝ (range v))ᗮ ≠ ⊥ := fun h => by
    rw [Submodule.orthogonal_eq_bot_iff] at h
    have := finrank_span_eq_card hv.linearIndependent
    rw [h, finrank_top, Fintype.card_fin] at this
    omega
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hu' : ∀ i, inner ℝ (v i) u = 0 := fun i =>
    hu (v i) (Submodule.subset_span (mem_range_self i))
  refine ⟨Pi.single ⟨0, hc⟩ u, fun h => hu0 ?_, funext fun p => ?_⟩
  · simpa using congrFun h ⟨0, hc⟩
  · rw [gramDeriv_apply]
    have h1 : ∀ i j, inner ℝ (v i) ((Pi.single ⟨0, hc⟩ u : Fin c → E) j) = 0 := fun i j => by
      rcases eq_or_ne j ⟨0, hc⟩ with rfl | hj
      · simpa using hu' i
      · simp [hj]
    simp [h1]

/-- **The orthonormal frames form a closed manifold of positive dimension**, if their number is
positive and less than the dimension of the space. -/
theorem exists_forall_chart_orthonormal [FiniteDimensional ℝ E] (hc : 0 < c)
    (hE : c < finrank ℝ E) : ∃ d : ℕ, ∀ v : {v : Fin c → E // Orthonormal ℝ v},
      ∃ e : OpenPartialHomeomorph {v : Fin c → E // Orthonormal ℝ v}
        (EuclideanSpace ℝ (Fin (d + 1))), v ∈ e.source := by
  obtain ⟨v₀, hv₀⟩ : ∃ v : Fin c → E, Orthonormal ℝ v :=
    ⟨_, (stdOrthonormalBasis ℝ E).orthonormal.comp _ (Fin.castLE_injective hE.le)⟩
  obtain ⟨w, hw, hw0⟩ := exists_ne_zero_gramDeriv_eq_zero hc hE hv₀
  have h1 := (gramDeriv v₀).toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (gramDeriv_surjective hv₀), finrank_top] at h1
  have h2 : 0 < finrank ℝ (LinearMap.ker (gramDeriv v₀).toLinearMap) := by
    have : Nontrivial (LinearMap.ker (gramDeriv v₀).toLinearMap) :=
      ⟨⟨w, hw0⟩, 0, fun h => hw (congrArg Subtype.val h)⟩
    exact finrank_pos
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h2
  refine ⟨d, fun v => ?_⟩
  let φ : {v : Fin c → E // Orthonormal ℝ v} ≃ₜ
      {v : Fin c → E // gramMap v = fun p => if p.1.1 = p.1.2 then 1 else 0} :=
    (Homeomorph.refl _).subtype fun v => (gramMap_eq_iff v).symm
  obtain ⟨e, he⟩ := TopManifold.exists_chart_levelSet (d := d + 1) (by omega) (φ v)
    (hasStrictFDerivAt_gramMap v.1) (gramDeriv_surjective v.2)
  exact ⟨φ.toOpenPartialHomeomorph.trans e, ⟨mem_univ v, he⟩⟩

variable (E c) in
/-- Frames retract onto orthonormal frames, by the process of Gram and Schmidt. -/
theorem exists_retraction_orthonormal [FiniteDimensional ℝ E] :
    ∃ (i : C({v : Fin c → E // Orthonormal ℝ v}, StiefelManifold.opens E c))
      (r : C(StiefelManifold.opens E c, {v : Fin c → E // Orthonormal ℝ v})),
      r.comp i = ContinuousMap.id _ := by
  refine ⟨⟨fun v => ⟨v.1, v.2.linearIndependent⟩, continuous_subtype_val.subtype_mk _⟩,
    ⟨fun v => ⟨_, gramSchmidtNormed_orthonormal v.2⟩, (continuous_pi fun i => ?_).subtype_mk _⟩,
    ContinuousMap.ext fun v => Subtype.ext (funext fun i => ?_)⟩
  · have h := Checks.TangentialTypes.continuous_gramSchmidt
      (F := fun v : StiefelManifold.opens E c => v.1) (fun i => (continuous_apply i).comp
        continuous_subtype_val) (fun v => v.2) i
    exact (h.norm.inv₀ fun v => norm_ne_zero_iff.2 (gramSchmidt_ne_zero i v.2)).smul h
  · change gramSchmidtNormed ℝ v.1 i = v.1 i
    rw [gramSchmidtNormed, gramSchmidt_of_orthogonal ℝ fun _ _ h => v.2.2 h, v.2.1 i]
    simp

end FurtherTheorems.NormalTangles
