/-
Values of relative cocycles of degree two on maps of the triangle.
-/
import Canon.Lemmas.AlgebraicTopology.Prism
import Canon.Lemmas.SingularCohomology.Reindex
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Relative

/-!
# Values of relative cocycles on triangles

The value of a cocycle of degree two which vanishes off a set `S`, on a map of the triangle sending
the sides off `S`, is invariant under homotopies of this kind and changes its sign with the
orientation.  For a map invariant under the rotation of the triangle it is three times the value
on the cone of a side with apex the centre.

## Main definitions

* `GromovWitten.simplexMap`: the affine map between standard simplices with given vertices.

## Main results

* `GromovWitten.value_eq_of_homotopy`, `GromovWitten.value_swap`, `GromovWitten.value_eq_three_mul`.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set StableMappingClass.Moduli

universe u

noncomputable section

namespace GromovWitten

variable {Y : Type u} [TopologicalSpace Y] {S : Set Y} {T : singularCochain Y ℂ 2}

/-- **Homotopies keeping the sides off the set** do not change the value. -/
theorem value_eq_of_homotopy (hT : IsRelCocycleOn S univ T)
    (H : C(stdSimplex ℝ (Fin 3) × unitInterval, Y))
    (hS : ∀ t : stdSimplex ℝ (Fin 3), (∃ i, t i = 0) → ∀ s, H (t, s) ∉ S)
    {σ₀ σ₁ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋2⦌}
    (h₀ : ∀ t, SingularSimplex.toMap σ₀ t = H (t, 0))
    (h₁ : ∀ t, SingularSimplex.toMap σ₁ t = H (t, 1)) : T σ₀ = T σ₁ := by
  obtain ⟨w, u, hu, hw⟩ := exists_boundary_eq_sub_of_homotopy Sᶜ H hS
  have h := congrArg (Finsupp.linearCombination ℤ T) hw
  rw [← linearCombination_singularCoboundary_eq (R := ℂ), isVanishingOn_univ_iff.1 hT.2, map_sub,
    map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
    (hT.1.mono fun y hy => ⟨mem_univ _, hy⟩).linearCombination_eq_zero hu, sub_zero] at h
  have e : ∀ s : unitInterval, ∀ σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋2⦌,
      (∀ t, SingularSimplex.toMap σ t = H (t, s)) →
        SingularSimplex.ofMap (H.comp ⟨fun t => (t, s), by fun_prop⟩) = σ := fun s σ hσ =>
    SingularSimplex.ext_toMap fun t => by rw [SingularSimplex.toMap_ofMap, hσ]; rfl
  rw [e 1 σ₁ h₁, e 0 σ₀ h₀, show Finsupp.linearCombination ℤ (0 : singularCochain Y ℂ 3) w = 0 by
    simp] at h
  exact (sub_eq_zero.1 h.symm).symm

/-- The four faces of a tetrahedron. -/
theorem value_faces (hT : IsRelCocycleOn S univ T)
    (ρ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋3⦌) :
    T (SingularSimplex.reindex ![1, 2, 3] ρ) - T (SingularSimplex.reindex ![0, 2, 3] ρ) +
      T (SingularSimplex.reindex ![0, 1, 3] ρ) - T (SingularSimplex.reindex ![0, 1, 2] ρ) = 0 := by
  have h := congrFun (isVanishingOn_univ_iff.1 hT.2) ρ
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_four] at h
  simp only [SingularSimplex.δ_eq_reindex] at h
  rw [show (0 : Fin 4).succAbove = ![1, 2, 3] by decide,
    show (1 : Fin 4).succAbove = ![0, 2, 3] by decide,
    show (2 : Fin 4).succAbove = ![0, 1, 3] by decide,
    show (3 : Fin 4).succAbove = ![0, 1, 2] by decide] at h
  simp at h
  linear_combination h

/-- **The orientation of the triangle.** -/
theorem value_swap (hT : IsRelCocycleOn S univ T) (σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋2⦌)
    (hσ : ∀ t : stdSimplex ℝ (Fin 3), (∃ i, t i = 0) → SingularSimplex.toMap σ t ∉ S) :
    T (SingularSimplex.reindex ![1, 0, 2] σ) = -T σ := by
  have h := value_faces hT (SingularSimplex.reindex ![0, 1, 0, 2] σ)
  simp only [SingularSimplex.reindex_reindex] at h
  have h0 : ∀ (f : Fin 3 → Fin 3) (k : Fin 3), (∀ j, f j ≠ k) →
      T (SingularSimplex.reindex f σ) = 0 := fun f k hk => hT.1 _ fun t => ⟨mem_univ _, by
    rw [SingularSimplex.reindex, SingularSimplex.toMap_ofMap]
    exact hσ _ ⟨k, stdSimplex_map_apply_eq_zero f t k hk⟩⟩
  rw [h0 (![0, 1, 0, 2] ∘ ![0, 2, 3]) 1 (by decide), h0 (![0, 1, 0, 2] ∘ ![0, 1, 2]) 2 (by decide),
    show (![0, 1, 0, 2] ∘ ![0, 1, 3] : Fin 3 → Fin 3) = id by decide, SingularSimplex.reindex_id,
    show (![0, 1, 0, 2] ∘ ![1, 2, 3] : Fin 3 → Fin 3) = ![1, 0, 2] by decide] at h
  linear_combination h

/-- The affine map from a standard simplex to the triangle with given vertices. -/
def simplexMap {n : ℕ} (v : Fin (n + 1) → stdSimplex ℝ (Fin 3)) :
    C(stdSimplex ℝ (Fin (n + 1)), stdSimplex ℝ (Fin 3)) where
  toFun w := ⟨SingularSimplex.affine (fun i => (v i).1) w,
    (convex_stdSimplex ℝ (Fin 3)).sum_mem (fun i _ => w.2.1 i) w.2.2 fun i _ => (v i).2⟩
  continuous_toFun := (SingularSimplex.affine _).continuous.subtype_mk _

theorem simplexMap_apply {n : ℕ} (v : Fin (n + 1) → stdSimplex ℝ (Fin 3))
    (w : stdSimplex ℝ (Fin (n + 1))) (k : Fin 3) : simplexMap v w k = ∑ i, w i * v i k := by
  change (SingularSimplex.affine (fun i => (v i).1) w) k = _
  rw [SingularSimplex.affine_apply, Finset.sum_apply]
  rfl

theorem simplexMap_map {m n : ℕ} (v : Fin (n + 1) → stdSimplex ℝ (Fin 3))
    (f : Fin (m + 1) → Fin (n + 1)) (w : stdSimplex ℝ (Fin (m + 1))) :
    simplexMap v (stdSimplex.map f w) = simplexMap (v ∘ f) w :=
  Subtype.ext (SingularSimplex.affine_map _ f w)

theorem map_simplexMap {n : ℕ} (g : Fin 3 → Fin 3) (v : Fin (n + 1) → stdSimplex ℝ (Fin 3))
    (w : stdSimplex ℝ (Fin (n + 1))) :
    stdSimplex.map g (simplexMap v w) = simplexMap (fun i => stdSimplex.map g (v i)) w := by
  refine stdSimplex.ext (funext fun k => ?_)
  rw [simplexMap_apply, stdSimplex_map_apply]
  simp only [stdSimplex_map_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => simplexMap_apply v w j

theorem simplexMap_vertex (w : stdSimplex ℝ (Fin 3)) : simplexMap stdSimplex.vertex w = w := by
  refine stdSimplex.ext (funext fun k => ?_)
  rw [simplexMap_apply, Finset.sum_eq_single k (fun i _ hi => by simp [hi.symm]) (by simp)]
  simp

theorem map_barycenter (g : Equiv.Perm (Fin 3)) :
    stdSimplex.map g stdSimplex.barycenter = (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) := by
  refine stdSimplex.ext (funext fun k => ?_)
  rw [stdSimplex_map_apply, Finset.sum_eq_single (g.symm k)]
  · rfl
  · intro j hj hne
    exact absurd (by simpa [Equiv.eq_symm_apply] using hj) hne
  · simp

/-- **The cone decomposition**: the value on a map invariant under rotation. -/
theorem value_eq_three_mul (hT : IsRelCocycleOn S univ T) (f : C(stdSimplex ℝ (Fin 3), Y))
    (hf : ∀ t, f (stdSimplex.map (finRotate 3) t) = f t)
    {σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋2⦌}
    (hσ : ∀ w, SingularSimplex.toMap σ w =
      f (simplexMap ![stdSimplex.vertex 1, stdSimplex.vertex 2, stdSimplex.barycenter] w))
    (hS : ∀ w : stdSimplex ℝ (Fin 3), (∃ i, w i = 0) → SingularSimplex.toMap σ w ∉ S) :
    T (SingularSimplex.ofMap f) = 3 * T σ := by
  let v : Fin 4 → stdSimplex ℝ (Fin 3) :=
    ![stdSimplex.vertex 0, stdSimplex.vertex 1, stdSimplex.vertex 2, stdSimplex.barycenter]
  have h := value_faces hT (SingularSimplex.ofMap (f.comp (simplexMap v)))
  have hre : ∀ g : Fin 3 → Fin 4, ∀ w, SingularSimplex.toMap (SingularSimplex.reindex g
      (SingularSimplex.ofMap (f.comp (simplexMap v)))) w = f (simplexMap (v ∘ g) w) := fun g w => by
    rw [SingularSimplex.reindex, SingularSimplex.toMap_ofMap, SingularSimplex.toMap_ofMap]
    exact congrArg f (simplexMap_map v g w)
  have h123 : SingularSimplex.reindex ![1, 2, 3]
      (SingularSimplex.ofMap (f.comp (simplexMap v))) = σ := by
    refine SingularSimplex.ext_toMap fun w => ?_
    rw [hre, hσ]
    congr 3
  have hrot : ∀ (u u' : Fin 3 → stdSimplex ℝ (Fin 3)) (w : stdSimplex ℝ (Fin 3)),
      (∀ i, stdSimplex.map (finRotate 3) (u i) = u' i) →
        f (simplexMap u w) = f (simplexMap u' w) := fun u u' w h => by
    rw [← hf, map_simplexMap, funext h]
  have h013 : SingularSimplex.reindex ![0, 1, 3]
      (SingularSimplex.ofMap (f.comp (simplexMap v))) = σ := by
    refine SingularSimplex.ext_toMap fun w => ?_
    rw [hre, hσ]
    refine hrot _ _ w fun i => ?_
    fin_cases i
    · simp [v]
    · simp [v]
    · exact map_barycenter _
  have h023 : SingularSimplex.reindex ![0, 2, 3]
      (SingularSimplex.ofMap (f.comp (simplexMap v))) = SingularSimplex.reindex ![1, 0, 2] σ := by
    refine SingularSimplex.ext_toMap fun w => ?_
    rw [hre, SingularSimplex.reindex, SingularSimplex.toMap_ofMap]
    refine Eq.trans ?_ (hσ (stdSimplex.map ![1, 0, 2] w)).symm
    rw [simplexMap_map]
    refine (hrot _ _ w fun i => ?_).symm
    fin_cases i
    · simp [v]
    · simp [v]
    · exact map_barycenter _
  have h012 : SingularSimplex.reindex ![0, 1, 2]
      (SingularSimplex.ofMap (f.comp (simplexMap v))) = SingularSimplex.ofMap f := by
    refine SingularSimplex.ext_toMap fun w => ?_
    rw [hre, SingularSimplex.toMap_ofMap, show v ∘ ![0, 1, 2] = stdSimplex.vertex from
      funext fun i => by fin_cases i <;> rfl, simplexMap_vertex]
  rw [h123, h013, h023, h012, value_swap hT σ hS] at h
  linear_combination -h

/-- The contraction of the triangle to a point. -/
def contract (p : stdSimplex ℝ (Fin 3)) :
    C(stdSimplex ℝ (Fin 3) × unitInterval, stdSimplex ℝ (Fin 3)) where
  toFun q := ⟨(1 - (q.2 : ℝ)) • q.1.1 + (q.2 : ℝ) • p.1, convex_stdSimplex ℝ (Fin 3) q.1.2 p.2
    (sub_nonneg.2 q.2.2.2) q.2.2.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by fun_prop

theorem contract_apply (p t : stdSimplex ℝ (Fin 3)) (s : unitInterval) (i : Fin 3) :
    contract p (t, s) i = (1 - s) * t i + s * p i :=
  rfl

/-- **A map meeting the set in one interior point** may be contracted to it. -/
theorem value_contract (hT : IsRelCocycleOn S univ T) (f : C(stdSimplex ℝ (Fin 3), Y))
    {p : stdSimplex ℝ (Fin 3)} (hp : ∀ i, 0 < p i) (hf : ∀ t, f t ∈ S → t = p) {r : unitInterval}
    (hr : r < 1) {σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋2⦌}
    (hσ : ∀ t, SingularSimplex.toMap σ t = f (contract p (t, r))) :
    T (SingularSimplex.ofMap f) = T σ := by
  refine value_eq_of_homotopy hT ⟨fun q => f (contract p (q.1, q.2 * r)), by fun_prop⟩
    (fun t ⟨i, hi⟩ s hs => ?_) (fun t => ?_) fun t => ?_
  · have h : (1 - (s * r : ℝ)) * t i + (s * r : ℝ) * p i = p i :=
      congrArg (fun t : stdSimplex ℝ (Fin 3) => t i) (hf _ hs)
    have hsr : (s * r : ℝ) < 1 := (mul_le_of_le_one_left r.2.1 s.2.2).trans_lt hr
    rw [hi] at h
    nlinarith [hp i]
  · rw [SingularSimplex.toMap_ofMap]
    refine congrArg f (stdSimplex.ext (funext fun i => ?_))
    simp [contract_apply]
  · rw [hσ]
    simp

end GromovWitten
