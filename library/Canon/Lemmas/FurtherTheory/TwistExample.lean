/-
Length and twist coordinates on two punctured surfaces, from Penner's formula.
-/
import Canon.Lemmas.Surface.TwicePuncturedTorusTriangulation
import Canon.Lemmas.FurtherTheory.TwistPants
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Twist coordinates that exist, with their coordinate families

For a pants system on a triangulated punctured surface, twist coordinates exist.  If Penner's
form is nondegenerate on a linear family of lambda lengths through a point, then some family of
points of the Teichmüller space has at its origin the lengths and these twists as coordinates to
first order.  The hypothesis is checked at equal lambda lengths for one curve on the
once-punctured torus and for two curves on the twice-punctured torus.

## Main statements

* `FurtherTheory.exists_twist_chart`: the coordinate family.
* `FurtherTheory.exists_twist_chart_puncturedTorus`,
  `FurtherTheory.exists_twist_chart_twicePuncturedTorus`: the two examples.
-/

open Topology Filter

noncomputable section

namespace FurtherTheory

open Teichmuller

/-- The alternating sum over the sides of a triangulation at equal lambda lengths, times `-2`. -/
def equalLambdaForm {F E : Type*} [Fintype F] (side : F → Fin 3 → E) (v w : E → ℝ) : ℝ :=
  -2 * ∑ f, ∑ k : Fin 3,
    (v (side f k) * w (side f (k + 1)) - w (side f k) * v (side f (k + 1)))

/-- Twist coordinates exist, and where Penner's form is nondegenerate on a linear family through
equal lambda lengths, the lengths and these twists are coordinates to first order of some family
of points. -/
theorem exists_twist_chart {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {F E κ : Type*} [Fintype F] [Fintype E] [Fintype κ] {ι : S → Sbar} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface ι g n) (T : Surface.IdealTriangulation S F E)
    (c : κ → C(Circle, S)) (hc : IsPantsSystem c) (M : (κ → ℝ × ℝ) →ₗ[ℝ] E → ℝ)
    (hM : ∀ q, (∀ q', equalLambdaForm T.side (M q) (M q') = 0) → q = 0) :
    ∃ (aR aL : κ → C(Circle, S)) (τ : κ → FiniteAreaSpace S → ℝ)
      (Y : (κ → ℝ × ℝ) → FiniteAreaSpace S), ∀ i,
      IsOrientedTwistFunction ι T c i (aR i) (aL i) (τ i) ∧
      HasFDerivAt (fun u => FiniteAreaSpace.lengthFunction (c i) (Y u))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj i)) 0 ∧
      HasFDerivAt (fun u => twistLength (c i) (τ i) (Y u))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj i)) 0 := by
  obtain ⟨-, hlam, ⟨aR, aL, τ, hτ⟩, hform⟩ :=
    Teichmuller.FurtherTheory.exists_twistFunction_and_formula_of_pants hS T c hc
  obtain ⟨X, -, hX⟩ := hform aR aL τ hτ
  obtain ⟨x, hx⟩ := hlam (fun _ => 1) fun _ => one_pos
  obtain ⟨hd, hval⟩ := hX x
  simp only at hx hd hval
  rw [hx] at hd hval
  set A : κ → (E → ℝ) →L[ℝ] ℝ := fun i =>
    fderiv ℝ (fun u => FiniteAreaSpace.lengthFunction (c i) (X u)) fun _ => 1
  set B : κ → (E → ℝ) →L[ℝ] ℝ := fun i =>
    fderiv ℝ (fun u => twistLength (c i) (τ i) (X u)) fun _ => 1
  have hwedge : ∀ v w, ∑ i, (A i v * B i w - A i w * B i v) = equalLambdaForm T.side v w := by
    intro v w
    have h := hval v w
    simp only [congrFun hx, div_one] at h
    exact h
  let L : (κ → ℝ × ℝ) →ₗ[ℝ] κ → ℝ × ℝ :=
    LinearMap.pi fun i => ((A i).toLinearMap.prod (B i).toLinearMap).comp M
  have hL : ∀ q i, L q i = (A i (M q), B i (M q)) := fun q i => rfl
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 fun q hq => hM q fun q' => ?_
    rw [← hwedge]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := congrFun hq i
    rw [hL, Pi.zero_apply, Prod.mk_eq_zero] at h
    rw [h.1, h.2]
    ring
  let Linv := (LinearEquiv.ofBijective L
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩).symm
  let R : (κ → ℝ × ℝ) →L[ℝ] E → ℝ :=
    LinearMap.toContinuousLinearMap (M.comp Linv.toLinearMap)
  have hR : ∀ u i, A i (R u) = (u i).1 ∧ B i (R u) = (u i).2 := by
    intro u i
    have h : L (Linv u) = u := (LinearEquiv.ofBijective L
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩).apply_symm_apply u
    have h' := congrFun h i
    rw [hL] at h'
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
  have hline : HasFDerivAt (fun u => (fun _ : E => (1 : ℝ)) + R u) R 0 := R.hasFDerivAt.const_add _
  refine ⟨aR, aL, τ, fun u => X ((fun _ => 1) + R u), fun i => ⟨hτ i, ?_, ?_⟩⟩
  · have h : HasFDerivAt (fun u => FiniteAreaSpace.lengthFunction (c i) (X u)) (A i)
        ((fun _ : E => (1 : ℝ)) + R 0) := by
      rw [map_zero, add_zero]; exact (hd i).1.hasFDerivAt
    exact (h.comp (0 : κ → ℝ × ℝ) hline).congr_fderiv
      (show _ = (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj i) from
        ContinuousLinearMap.ext fun u => (hR u i).1)
  · have h : HasFDerivAt (fun u => twistLength (c i) (τ i) (X u)) (B i) ((fun _ => 1) + R 0) := by
      rw [map_zero, add_zero]; exact (hd i).2.hasFDerivAt
    exact (h.comp (0 : κ → ℝ × ℝ) hline).congr_fderiv
      (show _ = (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj i) from
        ContinuousLinearMap.ext fun u => (hR u i).2)

/-- On the once-punctured torus, cut along a curve, a length and a twist are coordinates to first
order of some family of points. -/
theorem exists_twist_chart_puncturedTorus {ι : Surface.puncturedTorus → Circle × Circle} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface ι g n) (c : Unit → C(Circle, Surface.puncturedTorus))
    (hc : IsPantsSystem c) :
    ∃ (aR aL : C(Circle, Surface.puncturedTorus)) (τ : FiniteAreaSpace Surface.puncturedTorus → ℝ)
      (Y : ℝ × ℝ → FiniteAreaSpace Surface.puncturedTorus),
      IsOrientedTwistFunction ι Surface.IdealTriangulation.puncturedTorus c () aR aL τ ∧
      HasFDerivAt (fun u => FiniteAreaSpace.lengthFunction (c ()) (Y u))
        (ContinuousLinearMap.fst ℝ ℝ ℝ) 0 ∧
      HasFDerivAt (fun u => twistLength (c ()) τ (Y u)) (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := by
  let M : (Unit → ℝ × ℝ) →ₗ[ℝ] Fin 3 → ℝ :=
    { toFun := fun q => ![(q ()).1, (q ()).2, 0]
      map_add' := fun p q => by ext e; fin_cases e <;> simp
      map_smul' := fun a q => by ext e; fin_cases e <;> simp }
  obtain ⟨aR, aL, τ, Y, h⟩ := exists_twist_chart hS Surface.IdealTriangulation.puncturedTorus c hc M
    fun q hq => by
      have hside : ∀ f k, Surface.IdealTriangulation.puncturedTorus.side f k =
          Surface.IdealTriangulation.torusSide f k := fun _ _ => rfl
      have h0 := hq fun _ => (0, 1)
      have h1 := hq fun _ => (1, 0)
      simp [equalLambdaForm, M, hside, Surface.IdealTriangulation.torusSide,
        Fin.sum_univ_two, Fin.sum_univ_three] at h0 h1
      exact funext fun _ => Prod.ext (by simp; linarith) (by simp; linarith)
  obtain ⟨hτ, hl, ht⟩ := h ()
  let K : ℝ × ℝ →L[ℝ] Unit → ℝ × ℝ :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ (ℝ × ℝ)
  refine ⟨aR (), aL (), τ (), fun u => Y (K u), hτ, ?_, ?_⟩
  · rw [show (0 : Unit → ℝ × ℝ) = K 0 from (map_zero K).symm] at hl
    exact (hl.comp (0 : ℝ × ℝ) K.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun u => by simp [K])
  · rw [show (0 : Unit → ℝ × ℝ) = K 0 from (map_zero K).symm] at ht
    exact (ht.comp (0 : ℝ × ℝ) K.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun u => by simp [K])

/-- On the twice-punctured torus, cut along two curves, the two lengths and two twists are
independent coordinates to first order of some family of points. -/
theorem exists_twist_chart_twicePuncturedTorus
    {ι : Surface.twicePuncturedTorus → Circle × Circle} {g n : ℕ}
    (hS : Surface.IsPuncturedSurface ι g n)
    (c : Bool → C(Circle, Surface.twicePuncturedTorus)) (hc : IsPantsSystem c) :
    ∃ (aR aL : Bool → C(Circle, Surface.twicePuncturedTorus))
      (τ : Bool → FiniteAreaSpace Surface.twicePuncturedTorus → ℝ)
      (Y : (Bool → ℝ × ℝ) → FiniteAreaSpace Surface.twicePuncturedTorus), ∀ b,
      IsOrientedTwistFunction ι Surface.IdealTriangulation.twicePuncturedTorus c b (aR b) (aL b)
        (τ b) ∧
      HasFDerivAt (fun u => FiniteAreaSpace.lengthFunction (c b) (Y u))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj b)) 0 ∧
      HasFDerivAt (fun u => twistLength (c b) (τ b) (Y u))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.proj b)) 0 := by
  let M : (Bool → ℝ × ℝ) →ₗ[ℝ] Fin 3 × Fin 2 → ℝ :=
    { toFun := fun q e => ![(q (e.2 == 1)).1, 0, (q (e.2 == 1)).2] e.1
      map_add' := fun p q => by ext ⟨e, j⟩; fin_cases e <;> simp
      map_smul' := fun a q => by ext ⟨e, j⟩; fin_cases e <;> simp }
  refine exists_twist_chart hS Surface.IdealTriangulation.twicePuncturedTorus c hc M fun q hq => ?_
  have hside : ∀ f k, Surface.IdealTriangulation.twicePuncturedTorus.side f k =
      Surface.IdealTriangulation.doubleSide f k := fun _ _ => rfl
  refine funext fun b => ?_
  have h0 := hq (Pi.single b (0, 1))
  have h1 := hq (Pi.single b (1, 0))
  cases b <;>
    simp [equalLambdaForm, M, hside, Surface.IdealTriangulation.doubleSide,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, Pi.single_apply] at h0 h1 <;>
    exact Prod.ext (by simp; linarith) (by simp; linarith)

end FurtherTheory

end
