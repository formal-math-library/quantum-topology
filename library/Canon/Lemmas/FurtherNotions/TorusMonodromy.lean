/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ConjugationTwisting
import Canon.KTheory.LoopMonodromy
import Canon.Lemmas.KTheory.CircleFamily
import Canon.Lemmas.KTheory.LoopMonodromy
import Canon.Lemmas.KTheory.TensorHilbert
import Canon.Lemmas.Lie.Split.Weight
import Canon.Lemmas.LieAlgebra.Classification.ClassicalC
import Canon.Lemmas.RootSystem.SmallRank
import Mathlib.Algebra.Lie.Basis.Base
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Twistings of a torus with given monodromies

A torus acts trivially on itself by conjugation.  For every integer matrix `m` it has a twisting
whose monodromy along the loop of the `j`-th coordinate is the row `m j`.  The maximal torus of
`Sp(2)` is an example with roots of two lengths.

## Main definitions

* `FurtherNotions.TorusMonodromy.symplecticTorus`: the maximal torus of `Sp(2)`.

## Main results

* `FurtherNotions.TorusMonodromy.exists_family`: representations that depend on the points of a cube
  and change by given characters between opposite faces.
* `FurtherNotions.TorusMonodromy.exists_hasLoopMonodromy`: the twisting that they give over a space
  with maps to the circle.
* `FurtherNotions.TorusMonodromy.exists_hasLoopMonodromy_range`: **every integer matrix is the matrix
  of monodromies of a twisting of a torus.**
* `FurtherNotions.TorusMonodromy.exists_hasLoopMonodromy_symplecticTorus`: the twistings of the maximal
  torus of `Sp(2)`, with the loops of the simple coroots.
-/

noncomputable section

open Set Function Topology
open KTheory KTheory.Winding
open LieAlgebra LieAlgebra.IsKilling LieAlgebra.Symplectic QuantumGroup.CartanDatum

namespace FurtherNotions.TorusMonodromy

/-- The Hilbert space `ℓ²(ℤ)` has infinite dimension. -/
theorem not_finiteDimensional_space : ¬ FiniteDimensional ℂ Space := fun _ =>
  have := (HilbertBasis.ofRepr
    (LinearIsometryEquiv.refl ℂ Space)).orthonormal.linearIndependent.finite
  not_finite ℤ

/-- The tensor product of two families of representations, strongly continuous in all variables,
which keeps the scalars between the members of each. -/
theorem exists_tensor {A B G : Type} [TopologicalSpace A] [TopologicalSpace B] [Group G]
    [TopologicalSpace G] {R₁ : A → G →* unitary (Space →L[ℂ] Space)}
    {R₂ : B → G →* unitary (Space →L[ℂ] Space)}
    (h₁ : ∀ v, Continuous fun q : A × G => (R₁ q.1 q.2 : Space →L[ℂ] Space) v)
    (h₂ : ∀ v, Continuous fun q : B × G => (R₂ q.1 q.2 : Space →L[ℂ] Space) v) :
    ∃ R : A → B → G →* unitary (Space →L[ℂ] Space),
      (∀ v, Continuous fun q : (A × B) × G => (R q.1.1 q.1.2 q.2 : Space →L[ℂ] Space) v) ∧
      (∀ a a' b g (z : ℂ), (R₁ a g : Space →L[ℂ] Space) = z • (R₁ a' g : Space →L[ℂ] Space) →
        (R a b g : Space →L[ℂ] Space) = z • (R a' b g : Space →L[ℂ] Space)) ∧
      ∀ a b b' g (z : ℂ), (R₂ b g : Space →L[ℂ] Space) = z • (R₂ b' g : Space →L[ℂ] Space) →
        (R a b g : Space →L[ℂ] Space) = z • (R a b' g : Space →L[ℂ] Space) := by
  obtain ⟨T, hT, hd⟩ := exists_tensor_self not_finiteDimensional_space
  obtain ⟨θ, hθ, -, hθs⟩ := exists_tensorUnitary hT hd
  have hdense := Submodule.dense_iff_topologicalClosure_eq_top.2 hd
  refine ⟨fun a b => θ.comp ((R₁ a).prod (R₂ b)), fun v => ?_, fun a a' b g z h => ?_,
    fun a b b' g z h => ?_⟩
  · exact continuousOn_univ.1 (hθs (fun q : (A × B) × G => R₁ q.1.1 q.2)
      (fun q => R₂ q.1.2 q.2) univ
      (fun v => ((h₁ v).comp ((continuous_fst.comp continuous_fst).prodMk
        continuous_snd)).continuousOn)
      (fun v => ((h₂ v).comp ((continuous_snd.comp continuous_fst).prodMk
        continuous_snd)).continuousOn) v)
  · refine ContinuousLinearMap.ext_on hdense (forall_mem_range.2 fun q => ?_)
    show (θ (R₁ a g, R₂ b g) : Space →L[ℂ] Space) (T q.1 q.2) =
      z • (θ (R₁ a' g, R₂ b g) : Space →L[ℂ] Space) (T q.1 q.2)
    rw [hθ, hθ, h, smul_apply, map_smul, LinearMap.smul_apply]
  · refine ContinuousLinearMap.ext_on hdense (forall_mem_range.2 fun q => ?_)
    show (θ (R₁ a g, R₂ b g) : Space →L[ℂ] Space) (T q.1 q.2) =
      z • (θ (R₁ a g, R₂ b' g) : Space →L[ℂ] Space) (T q.1 q.2)
    rw [hθ, hθ, h, smul_apply, map_smul]

/-- **Representations over a cube.** For continuous characters `ψ j` of a group there are unitary
representations over the points `t` of the cube, strongly continuous in all variables, that change
by `ψ j` from `t j = 0` to `t j = 1`. -/
theorem exists_family {G : Type} [Group G] [TopologicalSpace G] {r : ℕ} (ψ : Fin r → G →* Circle)
    (hψ : ∀ j, Continuous (ψ j)) :
    ∃ R : (Fin r → ℝ) → G →* unitary (Space →L[ℂ] Space),
      (∀ v, Continuous fun q : (Fin r → ℝ) × G => (R q.1 q.2 : Space →L[ℂ] Space) v) ∧
      ∀ t j g, (R (update t j 1) g : Space →L[ℂ] Space) =
        (ψ j g : ℂ) • (R (update t j 0) g : Space →L[ℂ] Space) := by
  induction r with
  | zero => exact ⟨fun _ => 1, fun v => continuous_const, fun _ j => j.elim0⟩
  | succ r ih =>
    obtain ⟨R, hR, hRψ⟩ := ih (fun i => ψ i.succ) fun i => hψ i.succ
    have h₀ (v : Space) : Continuous fun q : ℝ × G =>
        (moved (-1) q.1 (ψ 0 q.2) : Space →L[ℂ] Space) v :=
      (continuous_moved (-1) v).comp (f := fun q : ℝ × G => (q.1, ψ 0 q.2))
        (continuous_fst.prodMk ((hψ 0).comp continuous_snd))
    obtain ⟨S, hS, h₁, h₂⟩ := exists_tensor (R₁ := fun t : ℝ => (moved (-1) t).comp (ψ 0)) h₀ hR
    refine ⟨fun t => S (t 0) (Fin.tail t), fun v => (hS v).comp
      (f := fun q : (Fin (r + 1) → ℝ) × G => ((q.1 0, Fin.tail q.1), q.2))
      ((((continuous_apply 0).comp continuous_fst).prodMk (continuous_pi fun i : Fin r =>
        (continuous_apply i.succ).comp continuous_fst)).prodMk continuous_snd), fun t j g => ?_⟩
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [update_self, Fin.tail_update_zero]
      refine h₁ 1 0 _ g _ ?_
      show (moved (-1) 1 (ψ 0 g) : Space →L[ℂ] Space) = _ • (moved (-1) 0 (ψ 0 g) : _)
      rw [moved_one, moved_zero, neg_neg, zpow_one]
    · simp only [update_of_ne (Fin.succ_ne_zero i).symm, Fin.tail_update_succ]
      exact h₂ _ _ _ g _ (hRψ (Fin.tail t) i g)

/-- A function of a cube that has equal values at opposite faces is a continuous function of the
fractional parts. -/
theorem continuous_comp_fract {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W] {r : ℕ}
    {F : Z → (Fin r → ℝ) → W} (hF : Continuous (uncurry F))
    (h : ∀ z t j, F z (update t j 0) = F z (update t j 1)) :
    Continuous fun q : Z × (Fin r → ℝ) => F q.1 fun j => Int.fract (q.2 j) := by
  suffices H : ∀ s : Finset (Fin r), Continuous fun q : Z × (Fin r → ℝ) =>
      F q.1 fun j => if j ∈ s then Int.fract (q.2 j) else q.2 j by simpa using H Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simpa [uncurry_def] using hF
  | insert j s hj ih =>
    have h₁ : ∀ (t : Fin r → ℝ) (x : ℝ), (fun i => if i ∈ s then Int.fract (update t j x i) else
        update t j x i) = update (fun i => if i ∈ s then Int.fract (t i) else t i) j x := by
      intro t x
      funext i
      rcases eq_or_ne i j with rfl | hi
      · simp [hj]
      · simp [update_of_ne hi]
    have h₂ := ContinuousOn.comp_fract (β := Z × (Fin r → ℝ)) (s := fun q => q.2 j)
      (f := fun q x => F q.1 (update (fun i => if i ∈ s then Int.fract (q.2 i) else q.2 i) j x))
      (Continuous.continuousOn ?_) ((continuous_apply j).comp continuous_snd) fun q => h _ _ _
    · refine h₂.congr fun q => congrArg (F q.1) (funext fun i => ?_)
      rcases eq_or_ne i j with rfl | hi
      · simp
      · simp [Finset.mem_insert, hi]
    · have h₃ := ih.comp (f := fun q : (Z × (Fin r → ℝ)) × ℝ => (q.1.1, update q.1.2 j q.2))
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).update j continuous_snd))
      exact h₃.congr fun q => congrArg (F q.1.1) (h₁ q.1.2 q.2)

/-- **A twisting with given monodromies.**  Over a space that the group fixes, with maps `p j` to
the circle, continuous characters `ψ j` of the group give a twisting: its monodromy along a loop on
which `p j` turns once and the others are constant is the character `ψ j` of the torus. -/
theorem exists_hasLoopMonodromy {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] (hfix : ∀ (g : G) (x : X), g • x = x) {r : ℕ}
    (ψ : Fin r → G →* Circle) (hψ : ∀ j, Continuous (ψ j)) (p : Fin r → X → Circle)
    (hp : ∀ j, Continuous (p j)) :
    ∃ f : FamilyRep G X Space, ∀ {ι : Type} [Fintype ι] (a : (ι → ℝ) → G), Continuous a →
      (∀ y y', a (y + y') = a y * a y') → (∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1) →
      ∀ γ : ℝ → X, Continuous γ → γ 1 = γ 0 → ∀ (j : Fin r) (m : ι → ℤ),
        (∀ y, ψ j (a y) = Circle.exp (2 * Real.pi * ∑ i, (m i : ℝ) * y i)) →
        (∀ t i, p i (γ t) = Circle.exp (2 * Real.pi * (Pi.single j t : Fin r → ℝ) i)) →
        f.twisting.HasLoopMonodromy a γ fun i => m i := by
  obtain ⟨R, hR, hRψ⟩ := exists_family ψ hψ
  let F : (G × Frame Space) → (Fin r → ℝ) → Frame Space := fun q t => q.2.conj (R t q.1)
  have hF : Continuous (uncurry F) :=
    (Frame.continuous_conj_of_strong (Y := (Fin r → ℝ) × G) (U := fun y => R y.1 y.2) fun v =>
      continuousOn_univ.1 (IsStrongOn.star (s := univ) (fun v => (hR v).continuousOn) v)).comp
      (f := fun q : (G × Frame Space) × (Fin r → ℝ) => ((q.2, q.1.1), q.1.2))
      ((continuous_snd.prodMk (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst))
  have hper := continuous_comp_fract hF fun q t j => Subtype.ext (funext fun T =>
    congrArg q.2.1 (star_mul_mul_eq_of_eq_smul (hRψ t j q.1) T).symm)
  have hdesc : Continuous fun q : (G × Frame Space) × (Fin r → Circle) =>
      F q.1 fun j => phase (q.2 j) := by
    refine ((IsOpenQuotientMap.id (X := G × Frame Space)).prodMap
      (IsOpenQuotientMap.piMap fun _ : Fin r => isOpenQuotientMap_exp)).continuous_comp_iff.1 ?_
    exact hper.congr fun q => congrArg (F q.1) (funext fun j => (phase_exp (q.2 j)).symm)
  refine ⟨{
    op := fun x => R fun j => phase (p j x)
    smul_eq := hfix
    continuous_conj := hdesc.comp (f := fun q : G × (X × Frame Space) =>
        ((q.1, q.2.2), fun j => p j q.2.1))
      ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).prodMk
        (continuous_pi fun j => (hp j).comp (continuous_fst.comp continuous_snd))) },
    fun {ι} _ a ha hadd hint γ hγ hloop j m hm hpγ => ?_⟩
  have hs : Continuous fun t : ℝ => (Pi.single j t : Fin r → ℝ) :=
    continuous_const.update j continuous_id
  have hturn (y : ι → ℝ) : (R (Pi.single j 1) (a y) : Space →L[ℂ] Space) =
      (ψ j (a y) : ℂ) • (R (Pi.single j 0) (a y) : Space →L[ℂ] Space) := hRψ 0 j (a y)
  refine FamilyRep.hasLoopMonodromy_twisting _ a γ hγ hloop
    (fun t y => R (Pi.single j t) (a y)) (fun v => ?_) (fun t _ y y' => by rw [hadd, map_mul])
    (fun t _ k => by rw [hint, map_one]) (fun t ht y => ?_) _ fun y => ?_
  · exact ((hR v).comp (f := fun q : ℝ × (ι → ℝ) => ((Pi.single j q.1 : Fin r → ℝ), a q.2))
      ((hs.comp continuous_fst).prodMk (ha.comp continuous_snd))).continuousOn
  · show ∃ z : ℂ, (R (fun i => phase (p i (γ t))) (a y) : Space →L[ℂ] Space) = _
    simp only [hpγ, phase_exp]
    rcases ht.2.lt_or_eq with hlt | rfl
    · refine ⟨1, ?_⟩
      rw [one_smul]
      congr 3
      funext i
      rcases eq_or_ne i j with rfl | hi
      · rw [Pi.single_eq_same, Int.fract_eq_self.2 ⟨ht.1, hlt⟩]
      · rw [Pi.single_eq_of_ne hi, Int.fract_zero]
    · refine ⟨((ψ j (a y))⁻¹ : Circle), ?_⟩
      rw [hturn, smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]
      congr 3
      funext i
      rcases eq_or_ne i j with rfl | hi
      · rw [Pi.single_eq_same, Pi.single_eq_same, Int.fract_one]
      · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, Int.fract_zero]
  · rw [hturn, hm]

section torus

variable {κ : Type} [Fintype κ] [DecidableEq κ] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G]

/-- **Every integer matrix is the matrix of monodromies of a twisting of a torus**, which acts on
itself by conjugation, so trivially. -/
theorem exists_hasLoopMonodromy_range {ρ : (κ → Circle) →* G} (hρ : Continuous ρ)
    (hinj : Injective ρ) (m : κ → κ → ℤ) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : MulAction ρ.range P)
      (τ : CompactOperatorBundle ρ.range (Conjugation ρ.range) Space P) (a : (κ → ℝ) → ρ.range),
      (∀ y, (a y : G) = ρ fun i => Circle.exp (2 * Real.pi * y i)) ∧
      (∀ y y', a (y + y') = a y * a y') ∧ (∀ k : κ → ℤ, a (fun i => (k i : ℝ)) = 1) ∧
      ∀ j, τ.HasLoopMonodromy a (fun s => Conjugation.mk (a (Pi.single j s))) fun i => m j i := by
  let c : (κ → Circle) ≃* ρ.range := MonoidHom.ofInjective hinj
  have hc : Continuous c := hρ.subtype_mk _
  have hc' : Continuous c.symm :=
    (Continuous.homeoOfEquivCompactToT2 (f := c.toEquiv) hc).symm.continuous
  have hfix (g : ρ.range) (x : Conjugation ρ.range) : g • x = x := by
    show g * x.out * g⁻¹ = x.out
    rw [c.symm.injective (by rw [map_mul, map_mul, mul_comm] : c.symm (g * x.out) =
      c.symm (x.out * g)), mul_inv_cancel_right]
  have hprod (s : Finset κ) (x : κ → ℝ) :
      ∏ i ∈ s, Circle.exp (x i) = Circle.exp (∑ i ∈ s, x i) := by
    induction s using Finset.induction with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, Circle.exp_zero]
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, Circle.exp_add]
  let e := Fintype.equivFin κ
  obtain ⟨f, hf⟩ := exists_hasLoopMonodromy hfix
    (fun j => MonoidHom.mk' (fun g => ∏ i, c.symm g i ^ m (e.symm j) i) fun g g' => by
      simp only [map_mul, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib])
    (fun j => continuous_finsetProd _ fun i _ => ((continuous_apply i).comp hc').zpow _)
    (fun j x => c.symm x.out (e.symm j)) fun j => (continuous_apply (e.symm j)).comp hc'
  let a : (κ → ℝ) → ρ.range := fun y => c fun i => Circle.exp (2 * Real.pi * y i)
  have hac (y : κ → ℝ) (i : κ) : c.symm (a y) i = Circle.exp (2 * Real.pi * y i) :=
    congrFun (c.symm_apply_apply _) i
  have hint (k : κ → ℤ) : a (fun i => (k i : ℝ)) = 1 := c.symm.injective <| by
    rw [map_one]
    exact funext fun i => (hac _ i).trans (Circle.exp_two_pi_mul_int (k i))
  have ha : Continuous a := hc.comp (by fun_prop)
  have hadd (y y' : κ → ℝ) : a (y + y') = a y * a y' := c.symm.injective <| by
    funext i
    rw [map_mul, Pi.mul_apply, hac, hac, hac, ← Circle.exp_add, Pi.add_apply, mul_add]
  refine ⟨f.Frames, _, _, f.twisting, a, fun y => rfl, hadd, hint, fun j => hf a ha hadd hint _
    (ha.comp (continuous_const.update j continuous_id)) ?_ (e j) (m j) (fun y => ?_)
    fun t i => ?_⟩
  · have h (k : ℤ) : a (Pi.single j (k : ℝ)) = 1 := by
      rw [← hint (Pi.single j k)]
      congr 1
      funext i
      rcases eq_or_ne i j with rfl | hi
      · simp
      · simp [Pi.single_eq_of_ne hi]
    have h₁ := h 1
    have h₀ := h 0
    rw [Int.cast_one] at h₁
    rw [Int.cast_zero] at h₀
    exact congrArg Conjugation.mk (h₁.trans h₀.symm)
  · show ∏ i, c.symm (a y) i ^ m (e.symm (e j)) i = _
    rw [e.symm_apply_apply, Finset.mul_sum, ← hprod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hac, ← Circle.exp_intCast_mul, mul_left_comm]
  · show c.symm (a (Pi.single j t)) (e.symm i) = _
    rw [hac]
    rcases eq_or_ne i (e j) with rfl | hi
    · rw [e.symm_apply_apply, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne fun h => hi (e.symm_apply_eq.1 h)]

end torus

section symplectic

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The maximal torus of `Sp(2)`, with the loops of the simple coroots as coordinates, that of the
short root first. -/
def symplecticTorus : ((Σ _ : Fin 1, Fin 2) → Circle) →* Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ where
  toFun z := ⟨Matrix.diagonal fun i => (Sum.elim ![z ⟨0, 0⟩, (z ⟨0, 0⟩)⁻¹ * z ⟨0, 1⟩]
      ![(z ⟨0, 0⟩)⁻¹, z ⟨0, 0⟩ * (z ⟨0, 1⟩)⁻¹] i : Circle), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    simp [Complex.mul_conj', Circle.norm_coe]⟩
  map_one' := Subtype.ext <| by
    show Matrix.diagonal _ = (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    rcases i with i | i <;> fin_cases i <;> simp
  map_mul' z z' := Subtype.ext <| by
    show Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rcases i with i | i <;> fin_cases i <;> simp <;> ring

/-- The torus is continuous. -/
theorem continuous_symplecticTorus : Continuous symplecticTorus := by
  refine Continuous.subtype_mk (Continuous.matrix_diagonal (continuous_pi fun i =>
    continuous_subtype_val.comp (Y := Circle) ?_)) _
  rcases i with i | i <;> fin_cases i <;> dsimp <;> fun_prop

/-- The torus is faithful. -/
theorem injective_symplecticTorus : Injective symplecticTorus := fun z z' h => by
  have h' := Matrix.diagonal_injective (congrArg Subtype.val h)
  have h₀ : z ⟨0, 0⟩ = z' ⟨0, 0⟩ := Circle.ext (congrFun h' (Sum.inl 0))
  have h₁ : (z ⟨0, 0⟩)⁻¹ * z ⟨0, 1⟩ = (z' ⟨0, 0⟩)⁻¹ * z' ⟨0, 1⟩ :=
    Circle.ext (congrFun h' (Sum.inl 1))
  funext ⟨j, i⟩
  rw [Fin.eq_zero j]
  fin_cases i
  · exact h₀
  · rw [h₀] at h₁
    exact mul_left_cancel h₁

/-- The torus is the exponential of the generators `h` of the symplectic Lie algebra. -/
theorem exp_sum_chevalleyH {h : (Σ _ : Fin 1, Fin 2) → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ}
    (h₀ : h ⟨0, 0⟩ = chevalleyH ℂ 1 0) (h₁ : h ⟨0, 1⟩ = chevalleyH ℂ 1 1)
    (y : (Σ _ : Fin 1, Fin 2) → ℝ) :
    NormedSpace.exp (∑ x, y x • ((2 * Real.pi * Complex.I : ℂ) • h x)) =
      (symplecticTorus fun x => Circle.exp (2 * Real.pi * y x) : Matrix _ _ ℂ) := by
  have h₀' : h ⟨0, 0⟩ = Matrix.diagonal (Sum.elim ![1, -1] ![-1, 1]) := by
    rw [h₀, show chevalleyH ℂ 1 0 = levi (Matrix.single 0 0 1 - Matrix.single 1 1 1) from
      Fin.snoc_castSucc _ _ 0, levi_apply]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.single]
  have h₁' : h ⟨0, 1⟩ = Matrix.diagonal (Sum.elim ![0, 1] ![0, -1]) := by
    rw [h₁, show chevalleyH ℂ 1 1 = levi (Matrix.single 1 1 1) from Fin.snoc_last _ _, levi_apply]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.single]
  rw [Fintype.sum_sigma, Fin.sum_univ_one, Fin.sum_univ_two, h₀', h₁', ← Matrix.diagonal_smul,
    ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_add,
    Matrix.exp_diagonal]
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  rcases i with i | i <;> fin_cases i <;>
    simp [Circle.coe_exp, ← Complex.exp_neg, ← Complex.exp_add] <;> ring_nf

/-- The Cartan integers of the base that generators give. -/
theorem pairing_baseSupportEquiv {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L]
    [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L] {H : LieSubalgebra ℂ L}
    [H.IsCartanSubalgebra] (B : LieAlgebra.Basis ι H) (i j : ι) :
    (rootSystem H).pairing (B.baseSupportEquiv i : H.root) (B.baseSupportEquiv j : H.root) =
      (B.A i j : ℂ) := by
  rw [← (rootSystem H).root_coroot_eq_pairing]
  exact (congrArg₂ (fun f x => f x) (B.coe_baseSupportEquiv_apply i) (B.coroot_eq_h' j)).trans
    (B.baseSupp_apply_h' i j)

/-- The generators of the symplectic Lie algebra have the Cartan matrix of type `C`. -/
theorem exists_basis_sp (k : ℕ) : ∃ (H : LieSubalgebra ℂ (sp (Fin (k + 1)) ℂ))
    (B : LieAlgebra.Basis (Fin (k + 1)) H), B.A = CartanMatrix.C (k + 1) ∧
      ∀ i, (B.h i : Matrix _ _ ℂ) = chevalleyH ℂ k i := by
  obtain ⟨H, B, hB, h⟩ := LieSubalgebra.exists_basis_of_generators_coe (sp (Fin (k + 1)) ℂ)
    (CartanMatrix.C (k + 1)) (chevalleyH ℂ k) (chevalleyE ℂ k) (chevalleyF ℂ k)
    (lieSpan_chevalleyE_chevalleyF ℂ k two_ne_zero)
    (LieSubalgebra.matrixTraceForm_nondegenerate_sp ℂ (Fin (k + 1)) two_ne_zero.isUnit)
    (linearIndependent_chevalleyH ℂ k) (CartanMatrix.C_diag _)
    (lie_chevalleyE_chevalleyF ℂ k) (lie_chevalleyH_chevalleyH ℂ k)
    (lie_chevalleyH_chevalleyE ℂ k) (lie_chevalleyH_chevalleyF ℂ k)
    (fun _ _ hij => lie_chevalleyE_chevalleyF_of_ne ℂ k hij)
  exact ⟨H, B, hB, fun i => (h i).1⟩

/-- **The twistings of the maximal torus of `Sp(2)`.**  The Lie algebra of `Sp(2)` has a base of
type `typeB2` whose simple coroots are the loops of the torus, and for every integer matrix `m`
there is a twisting of the torus with the monodromies `m` along these loops. -/
theorem exists_hasLoopMonodromy_symplecticTorus :
    ∃ (_ : IsKilling ℂ (sp (Fin 2) ℂ)) (H : LieSubalgebra ℂ (sp (Fin 2) ℂ))
      (_ : H.IsCartanSubalgebra) (b : (rootSystem H).Base) (e : (Σ _ : Fin 1, Fin 2) ≃ ↥b.support),
      (∀ i i', (rootSystem H).pairing (e ⟨0, i'⟩ : H.root) (e ⟨0, i⟩ : H.root) =
        (typeB2.cartan i i' : ℂ)) ∧
      ∀ m : Fin 2 → Fin 2 → ℤ, ∃ (P : Type) (_ : TopologicalSpace P)
        (_ : MulAction symplecticTorus.range P)
        (τ : CompactOperatorBundle symplecticTorus.range (Conjugation symplecticTorus.range)
          Space P)
        (a : ((Σ _ : Fin 1, Fin 2) → ℝ) → symplecticTorus.range),
        (∀ y, toMatrix symplecticTorus.range (a y) = NormedSpace.exp (∑ x, y x •
          ((2 * Real.pi * Complex.I : ℂ) • (sp (Fin 2) ℂ).toSubmodule.subtype
            ((rootSystem H).coroot (e x : H.root) : H)))) ∧
        (∀ y y', a (y + y') = a y * a y') ∧
        (∀ k : (Σ _ : Fin 1, Fin 2) → ℤ, a (fun x => (k x : ℝ)) = 1) ∧
        ∀ i, τ.HasLoopMonodromy a (fun s => Conjugation.mk (a (Pi.single ⟨0, i⟩ s)))
          fun x => m i x.2 := by
  have h := exists_basis_sp 1
  obtain ⟨H, B, hB, hBh⟩ := h
  have hA (i j : Fin 2) : B.A i j = typeB2.cartan j i := by
    rw [hB]
    fin_cases i <;> fin_cases j <;> rfl
  have hK : IsKilling ℂ (sp (Fin 2) ℂ) := B.isKilling typeB2 hA
    typeB2_isFiniteType_and_isIndecomposable.1
  have := B.isCartanSubalgebra
  refine ⟨hK, H, this, B.base, (Equiv.uniqueSigma fun _ : Fin 1 => Fin 2).trans B.baseSupportEquiv,
    fun i i' => (pairing_baseSupportEquiv B i' i).trans (by rw [hA]), fun m => ?_⟩
  obtain ⟨P, _, _, τ, a, ha, hadd, hint, hm⟩ := exists_hasLoopMonodromy_range
    continuous_symplecticTorus injective_symplecticTorus fun x x' => m x.2 x'.2
  refine ⟨P, _, _, τ, a, fun y => ?_, hadd, hint, fun i => hm ⟨0, i⟩⟩
  have hc (i : Fin 2) : (sp (Fin 2) ℂ).toSubmodule.subtype ((rootSystem H).coroot
      (B.baseSupportEquiv i : H.root) : H) = chevalleyH ℂ 1 i :=
    (congrArg (fun x : H => (x : sp (Fin 2) ℂ).1) (B.coroot_eq_h' i)).trans (hBh i)
  exact (congrArg Subtype.val (ha y)).trans (exp_sum_chevalleyH (hc 0) (hc 1) y).symm

end symplectic

end FurtherNotions.TorusMonodromy

end
