/-
The cycle of four triangles of tori with two marks.
-/
import Canon.Lemmas.GromovWitten.EllipticPsi.TriangleExtension
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Divisor.Hyperplane

/-!
# The cycle of four triangles

The triangles of tori with equal signs and with one unequal sign, three times, have as boundary a
path and its inverse, twice each.  Closed by folded triangles they form a cycle, for every multiple
of the points, and its class does not depend on the multiple.

## Main definitions

* `GromovWitten.triangleCycle`: the cycle.

## Main results

* `GromovWitten.singularChainBoundary_triangleCycle`.
* `GromovWitten.value_extensionCycle_eq`: a cocycle has equal values at the two ends.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set StableMappingClass.Moduli

universe u

noncomputable section

namespace GromovWitten

section Chains

variable {M Y : Type u} [TopologicalSpace M] [TopologicalSpace Y]

/-- Two triangles, the second taken three times, with the folded triangles of a path. -/
def triangleCycle (τ₀ τ₁ : (TopCat.toSSet.obj (TopCat.of M)) _⦋2⦌)
    (e : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌) : singularChain M 2 :=
  Finsupp.single τ₀ 1 + (3 : ℤ) • Finsupp.single τ₁ 1 -
    (2 : ℤ) • Finsupp.single (SingularSimplex.reindex ![0, 1, 0] e) 1 -
    (2 : ℤ) • Finsupp.single (SingularSimplex.reindex ![0, 0, 0] e) 1

/-- The boundary of a triangle. -/
theorem singularChainBoundary_triangle (σ : (TopCat.toSSet.obj (TopCat.of M)) _⦋2⦌) :
    singularChainBoundary M 2 (Finsupp.single σ 1) =
      Finsupp.single (SingularSimplex.reindex ![1, 2] σ) 1 -
        Finsupp.single (SingularSimplex.reindex ![0, 2] σ) 1 +
        Finsupp.single (SingularSimplex.reindex ![0, 1] σ) 1 := by
  rw [singularChainBoundary_single_succ, Fin.sum_univ_three]
  simp only [SingularSimplex.δ_eq_reindex]
  rw [show (0 : Fin 3).succAbove = ![1, 2] by decide,
    show (1 : Fin 3).succAbove = ![0, 2] by decide, show (2 : Fin 3).succAbove = ![0, 1] by decide]
  simp [sub_eq_add_neg]

/-- **The chain is a cycle** when the sides of the triangles are the path and its inverse. -/
theorem singularChainBoundary_triangleCycle {τ₀ τ₁ : (TopCat.toSSet.obj (TopCat.of M)) _⦋2⦌}
    {e : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌}
    (h₀ : SingularSimplex.reindex ![1, 2] τ₀ = e)
    (h₁ : SingularSimplex.reindex ![0, 2] τ₀ = SingularSimplex.reindex ![1, 0] e)
    (h₂ : SingularSimplex.reindex ![0, 1] τ₀ = e)
    (k₀ : SingularSimplex.reindex ![1, 2] τ₁ = SingularSimplex.reindex ![1, 0] e)
    (k₁ : SingularSimplex.reindex ![0, 2] τ₁ = e) (k₂ : SingularSimplex.reindex ![0, 1] τ₁ = e) :
    singularChainBoundary M 2 (triangleCycle τ₀ τ₁ e) = 0 := by
  simp only [triangleCycle, map_add, map_sub, map_smul, singularChainBoundary_triangle, h₀, h₁, h₂,
    k₀, k₁, k₂, SingularSimplex.reindex_reindex]
  rw [show (![0, 1, 0] ∘ ![1, 2] : Fin 2 → Fin 2) = ![1, 0] by decide,
    show (![0, 1, 0] ∘ ![0, 2] : Fin 2 → Fin 2) = ![0, 0] by decide,
    show (![0, 1, 0] ∘ ![0, 1] : Fin 2 → Fin 2) = id by decide,
    show (![0, 0, 0] ∘ ![1, 2] : Fin 2 → Fin 2) = ![0, 0] by decide,
    show (![0, 0, 0] ∘ ![0, 2] : Fin 2 → Fin 2) = ![0, 0] by decide,
    show (![0, 0, 0] ∘ ![0, 1] : Fin 2 → Fin 2) = ![0, 0] by decide, SingularSimplex.reindex_id]
  module

/-- The image of the chain. -/
theorem singularChainPush_triangleCycle (φ : C(M, Y))
    (τ₀ τ₁ : (TopCat.toSSet.obj (TopCat.of M)) _⦋2⦌)
    (e : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌) :
    singularChainPush 2 φ (triangleCycle τ₀ τ₁ e) =
      triangleCycle (SingularSimplex.ofMap (φ.comp (SingularSimplex.toMap τ₀)))
        (SingularSimplex.ofMap (φ.comp (SingularSimplex.toMap τ₁)))
        (SingularSimplex.ofMap (φ.comp (SingularSimplex.toMap e))) := by
  simp only [triangleCycle, map_add, map_sub, map_smul, singularChainPush_single]
  rfl

/-- The value of a cochain on the chain. -/
theorem value_triangleCycle (T : singularCochain M ℂ 2)
    (τ₀ τ₁ : (TopCat.toSSet.obj (TopCat.of M)) _⦋2⦌)
    (e : (TopCat.toSSet.obj (TopCat.of M)) _⦋1⦌) :
    Finsupp.linearCombination ℤ T (triangleCycle τ₀ τ₁ e) =
      T τ₀ + 3 * T τ₁ - 2 * T (SingularSimplex.reindex ![0, 1, 0] e) -
        2 * T (SingularSimplex.reindex ![0, 0, 0] e) := by
  simp [triangleCycle]

end Chains

/-! ### The sides of the triangles -/

variable {B : StableNodalCurve 0 3} {η : Fin 3 → ℝ} {s a b : ℝ}

/-- The last side. -/
theorem formFamily_face_two (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hη : ∀ i, |η i| ≤ 1)
    (hs : |s| ≤ 1) :
    formFamily B η s ![a, b, 0] = formFamily B ![η 0, 1, -η 1] s ![a, 0, b] := by
  have ht : ![a, b, 0] ∈ stdSimplex ℝ (Fin 3) := by
    refine ⟨fun i => by fin_cases i <;> simp [ha.le, hb.le], ?_⟩
    simp [Fin.sum_univ_three, hab]
  have hd : 0 < formDet ![a, b, 0] := by
    simpa [formDet] using mul_pos ha hb
  have hη' : ∀ i, |rotate η i| ≤ 1 := fun i => by fin_cases i <;> simp [rotate, hη]
  have hη'' : ∀ i, |rotate (rotate η) i| ≤ 1 := fun i => by fin_cases i <;> simp [rotate, hη]
  rw [← formFamily_rotate ht hd hη hs, ← formFamily_rotate (rotate_mem ht)
    (by rwa [formDet_rotate]) hη' hs, formFamily_side (rotate_mem (rotate_mem ht)) rfl
      (by rwa [formDet_rotate, formDet_rotate]) hη'' hs]
  congr 1

/-- The first side. -/
theorem formFamily_face_zero (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hη : ∀ i, |η i| ≤ 1)
    (hs : |s| ≤ 1) :
    formFamily B η s ![0, a, b] = formFamily B ![η 1, 1, -η 2] s ![a, 0, b] := by
  have ht : ![0, a, b] ∈ stdSimplex ℝ (Fin 3) := by
    refine ⟨fun i => by fin_cases i <;> simp [ha.le, hb.le], ?_⟩
    simp [Fin.sum_univ_three, hab]
  have hd : 0 < formDet ![0, a, b] := by
    simpa [formDet] using mul_pos ha hb
  have hη' : ∀ i, |rotate η i| ≤ 1 := fun i => by fin_cases i <;> simp [rotate, hη]
  rw [← formFamily_rotate ht hd hη hs, formFamily_side (rotate_mem ht) rfl
    (by rwa [formDet_rotate]) hη' hs]
  congr 1

variable {Θ₀ Θ₁ : C(stdSimplex ℝ (Fin 3) × unitInterval, StableNodalCurve.Moduli 1 2)}

/-- Extensions agreeing inside the sides agree on the sides. -/
theorem extension_side_eq {η' : Fin 3 → ℝ}
    (h₀ : ∀ p ∈ offCusps, Θ₀ p = formFamily B η p.2 p.1)
    (h₁ : ∀ p ∈ offCusps, Θ₁ p = formFamily B η' p.2 p.1)
    {f f' : Fin 2 → Fin 3} {v v' : ℝ → ℝ → Fin 3 → ℝ}
    (hf : ∀ u : stdSimplex ℝ (Fin 2), ⇑(stdSimplex.map f u) = v (u 0) (u 1))
    (hf' : ∀ u : stdSimplex ℝ (Fin 2), ⇑(stdSimplex.map f' u) = v' (u 0) (u 1))
    (hd : ∀ a b, 0 < a → 0 < b → 0 < formDet (v a b) ∧ 0 < formDet (v' a b))
    (h : ∀ a b s : ℝ, 0 < a → 0 < b → a + b = 1 → |s| ≤ 1 →
      formFamily B η s (v a b) = formFamily B η' s (v' a b)) (u : stdSimplex ℝ (Fin 2))
    (s : unitInterval) : Θ₀ (stdSimplex.map f u, s) = Θ₁ (stdSimplex.map f' u, s) := by
  have := t2Space 1 2
  have hc : ∀ f : Fin 2 → Fin 3, Continuous fun u : stdSimplex ℝ (Fin 2) => stdSimplex.map f u :=
    fun f => stdSimplex.continuous_map f
  refine congrFun (Continuous.ext_on dense_forall_pos
    (f := fun u => Θ₀ (stdSimplex.map f u, s)) (g := fun u => Θ₁ (stdSimplex.map f' u, s))
    (Θ₀.continuous.comp ((hc f).prodMk continuous_const))
    (Θ₁.continuous.comp ((hc f').prodMk continuous_const)) fun u hu => ?_) u
  have hsum := stdSimplex.add_eq_one u
  have hd' := hd _ _ (hu 0) (hu 1)
  refine (h₀ (stdSimplex.map f u, s) ?_).trans (Eq.trans ?_ (h₁ (stdSimplex.map f' u, s) ?_).symm)
  · change 0 < formDet (stdSimplex.map f u)
    rw [hf]
    exact hd'.1
  · rw [hf, hf']
    exact h _ _ _ (hu 0) (hu 1) hsum ((abs_of_nonneg s.2.1).trans_le s.2.2)
  · change 0 < formDet (stdSimplex.map f' u)
    rw [hf']
    exact hd'.2

theorem coe_map_face_zero (u : stdSimplex ℝ (Fin 2)) :
    ⇑(stdSimplex.map (![1, 2] : Fin 2 → Fin 3) u) = ![0, u 0, u 1] := by
  funext i
  rw [stdSimplex_map_apply, Finset.sum_filter, Fin.sum_univ_two]
  fin_cases i <;> simp

theorem coe_map_face_one (u : stdSimplex ℝ (Fin 2)) :
    ⇑(stdSimplex.map (![0, 2] : Fin 2 → Fin 3) u) = ![u 0, 0, u 1] := by
  funext i
  rw [stdSimplex_map_apply, Finset.sum_filter, Fin.sum_univ_two]
  fin_cases i <;> simp

theorem coe_map_face_two (u : stdSimplex ℝ (Fin 2)) :
    ⇑(stdSimplex.map (![0, 1] : Fin 2 → Fin 3) u) = ![u 0, u 1, 0] := by
  funext i
  rw [stdSimplex_map_apply, Finset.sum_filter, Fin.sum_univ_two]
  fin_cases i <;> simp

theorem coe_map_face_one_swap (u : stdSimplex ℝ (Fin 2)) :
    ⇑(stdSimplex.map (![2, 0] : Fin 2 → Fin 3) u) = ![u 1, 0, u 0] := by
  funext i
  rw [stdSimplex_map_apply, Finset.sum_filter, Fin.sum_univ_two]
  fin_cases i <;> simp

/-- The cycle of the tori with a given multiple of the points. -/
def extensionCycle (Θ₀ Θ₁ : C(stdSimplex ℝ (Fin 3) × unitInterval, StableNodalCurve.Moduli 1 2))
    (s : unitInterval) : singularChain (StableNodalCurve.Moduli 1 2) 2 :=
  triangleCycle (SingularSimplex.ofMap (slice Θ₀ s)) (SingularSimplex.ofMap (slice Θ₁ s))
    (SingularSimplex.reindex ![0, 2] (SingularSimplex.ofMap (slice Θ₁ s)))

/-- The cycles are the images of a cycle of paths. -/
theorem exists_cycle_paths (h₀ : ∀ p ∈ offCusps, Θ₀ p = formFamily B 1 p.2 p.1)
    (h₁ : ∀ p ∈ offCusps, Θ₁ p = formFamily B ![1, 1, -1] p.2 p.1) :
    ∃ c : singularChain C(unitInterval, StableNodalCurve.Moduli 1 2) 2,
      singularChainBoundary _ 2 c = 0 ∧
        ∀ s : unitInterval, singularChainPush 2 ⟨fun γ => γ s, by fun_prop⟩ c =
          extensionCycle Θ₀ Θ₁ s := by
  have hd : ∀ a b : ℝ, 0 < a → 0 < b → 0 < formDet ![0, a, b] ∧ 0 < formDet ![a, 0, b] ∧
      0 < formDet ![a, b, 0] ∧ 0 < formDet ![b, 0, a] := fun a b ha hb => by
    have := mul_pos ha hb
    simp [formDet, ha, hb]
  have hone : ∀ i, |(1 : Fin 3 → ℝ) i| ≤ 1 := by simp
  have hneg : ∀ i, |(![1, 1, -1] : Fin 3 → ℝ) i| ≤ 1 := fun i => by fin_cases i <;> simp
  have e00 := extension_side_eq h₀ h₁ coe_map_face_zero coe_map_face_one
    (fun a b ha hb => ⟨(hd a b ha hb).1, (hd a b ha hb).2.1⟩)
    fun a b s ha hb hab hs => formFamily_face_zero ha hb hab hone hs
  have e01 := extension_side_eq h₀ h₁ coe_map_face_one coe_map_face_one_swap
    (fun a b ha hb => ⟨(hd a b ha hb).2.1, (hd a b ha hb).2.2.2⟩)
    fun a b s ha hb hab hs => formFamily_side (t := ![a, 0, b])
      ⟨fun i => by fin_cases i <;> simp [ha.le, hb.le], by simp [Fin.sum_univ_three, hab]⟩ rfl
      (hd a b ha hb).2.1 hone hs
  have e02 := extension_side_eq h₀ h₁ coe_map_face_two coe_map_face_one
    (fun a b ha hb => ⟨(hd a b ha hb).2.2.1, (hd a b ha hb).2.1⟩)
    fun a b s ha hb hab hs => formFamily_face_two ha hb hab hone hs
  have e10 := extension_side_eq h₁ h₀ coe_map_face_zero coe_map_face_one
    (fun a b ha hb => ⟨(hd a b ha hb).1, (hd a b ha hb).2.1⟩)
    fun a b s ha hb hab hs => (formFamily_face_zero ha hb hab hneg hs).trans
      (congrArg (fun η => formFamily B η s ![a, 0, b]) (funext fun i => by fin_cases i <;> simp))
  have e12 := extension_side_eq h₁ h₁ coe_map_face_two coe_map_face_one
    (fun a b ha hb => ⟨(hd a b ha hb).2.2.1, (hd a b ha hb).2.1⟩)
    fun a b s ha hb hab hs => formFamily_face_two ha hb hab hneg hs
  set τ₀ := SingularSimplex.ofMap Θ₀.curry
  set τ₁ := SingularSimplex.ofMap Θ₁.curry
  have hside : ∀ {Θ Θ' : C(stdSimplex ℝ (Fin 3) × unitInterval, StableNodalCurve.Moduli 1 2)}
      {f f' : Fin 2 → Fin 3},
      (∀ u s, Θ (stdSimplex.map f u, s) = Θ' (stdSimplex.map f' u, s)) →
        SingularSimplex.reindex f (SingularSimplex.ofMap Θ.curry) =
          SingularSimplex.reindex f' (SingularSimplex.ofMap Θ'.curry) := fun h =>
    SingularSimplex.ext_toMap fun u => ContinuousMap.ext fun s => h u s
  have hswap : (![0, 2] ∘ ![1, 0] : Fin 2 → Fin 3) = ![2, 0] := by decide
  refine ⟨triangleCycle τ₀ τ₁ (SingularSimplex.reindex ![0, 2] τ₁),
    singularChainBoundary_triangleCycle (hside e00) ?_ (hside e02) ?_ rfl (hside e12), fun s => ?_⟩
  · rw [SingularSimplex.reindex_reindex, hswap]
    exact hside e01
  · rw [SingularSimplex.reindex_reindex, hswap]
    exact hside fun u s => (e10 u s).trans (e01 u s)
  · rw [singularChainPush_triangleCycle]
    rfl

/-- The chain of the tori with a given multiple of the points is a cycle. -/
theorem singularChainBoundary_extensionCycle
    (h₀ : ∀ p ∈ offCusps, Θ₀ p = formFamily B 1 p.2 p.1)
    (h₁ : ∀ p ∈ offCusps, Θ₁ p = formFamily B ![1, 1, -1] p.2 p.1) (s : unitInterval) :
    singularChainBoundary _ 2 (extensionCycle Θ₀ Θ₁ s) = 0 := by
  obtain ⟨c, hc, hs⟩ := exists_cycle_paths h₀ h₁
  rw [← hs, singularChainBoundary_singularChainPush, hc, map_zero]

/-- **A cocycle has equal values on the cycles** of all multiples of the points. -/
theorem value_extensionCycle_eq (h₀ : ∀ p ∈ offCusps, Θ₀ p = formFamily B 1 p.2 p.1)
    (h₁ : ∀ p ∈ offCusps, Θ₁ p = formFamily B ![1, 1, -1] p.2 p.1)
    {T : singularCochain (StableNodalCurve.Moduli 1 2) ℂ 2} (hT : IsRelCocycleOn univ univ T) :
    Finsupp.linearCombination ℤ T (extensionCycle Θ₀ Θ₁ 1) =
      Finsupp.linearCombination ℤ T (extensionCycle Θ₀ Θ₁ 0) := by
  obtain ⟨c, hc, hs⟩ := exists_cycle_paths h₀ h₁
  let H : C(unitInterval × C(unitInterval, StableNodalCurve.Moduli 1 2),
      StableNodalCurve.Moduli 1 2) := ⟨fun p => p.2 p.1, by fun_prop⟩
  have h := hT.value_eq_of_homotopy (A := ∅) H (fun _ => mem_univ _)
    (fun _ h => absurd h (notMem_empty _)) (c := c) (hc ▸ Submodule.zero_mem _)
  rw [← hs, ← hs]
  exact h

end GromovWitten
