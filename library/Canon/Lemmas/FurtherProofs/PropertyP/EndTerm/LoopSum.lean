/-
Slice terms which are sums of the terms of layers of loops.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.FramedLoops
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.ReversedTerm

/-!
# Sums of terms of layers of loops

The terms of the connections on the slices of an end which are used are finite sums of the terms of
layers of loops, which may belong to other frames of the slices.  They are perturbations on every
four-manifold with such an end, they vanish where there are no loops, and their values on a
component only depend on the connection there.

## Main definitions

* `FurtherProofs.PropertyP.SliceTerm.IsLoopSum ht V S`: sums of terms of layers of loops off `V`.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.IsLoopSum.exists_isEndTerm`: the perturbations.
* `FurtherProofs.PropertyP.SliceTerm.IsLoopSum.deriv_smul`: the values on components.
* `FurtherProofs.PropertyP.SliceTerm.IsLoopSum.reverse`: the opposite frame.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [Finite G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ}

/-- The slice term is a sum of terms of layers of loops, whose weights vanish on `V`. -/
inductive SliceTerm.IsLoopSum (ht : IsTwist f q) (V : Set N) : SliceTerm hf q → Prop
  | loops {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : F → N} {D K : Set F}
      {b : Fin 3 → F} {k : Fin 3} {r : ℝ} {W : F → ℝ} {f' : Fin 3 → (y : N) → TangentSpace J y}
      (hf' : IsLocalFrameOn J E' ∞ f' univ)
      (hT : ∀ (g : G) y, frameMatrix hf f' (g • y) = frameMatrix hf f' y)
      (hc : IsLoopCoordinates q f' c D b k r) (hW : IsLoopWeight G c D (b k) K W)
      (h : ∀ y ∈ V, (hc.loopLayer hf' (ht.of_frameMatrix hT) hW).weight y = 0)
      {v : Fin 3 → N → ℝ} {S : SliceTerm hf q}
      (hS : S.IsLoopTerm (hc.loopLayer hf' (ht.of_frameMatrix hT) hW) v) : IsLoopSum ht V S
  | zero : IsLoopSum ht V 0
  | add {S S' : SliceTerm hf q} (h : IsLoopSum ht V S) (h' : IsLoopSum ht V S') :
      IsLoopSum ht V (S + S')
  | congr {S S' : SliceTerm hf q} (h : IsLoopSum ht V S) (h1 : S'.toFun = S.toFun)
      (h2 : S'.deriv = S.deriv) : IsLoopSum ht V S'

namespace SliceTerm.IsLoopSum

variable {ht : IsTwist f q} {V : Set N}

/-- The term of a layer of loops. -/
theorem layer [BoundarylessManifold J N] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : F → N} {D K : Set F} {b : Fin 3 → F} {k : Fin 3} {r : ℝ} {W : F → ℝ}
    (hc : IsLoopCoordinates q f c D b k r) (hW : IsLoopWeight G c D (b k) K W)
    (h : ∀ y ∈ V, (hc.loopLayer hf ht hW).weight y = 0) :
    ((hc.loopLayer hf ht hW).sliceTerm ht).IsLoopSum ht V := by
  have h1 : ∀ y, frameMatrix hf f y = 1 := fun y => frameMatrix_eq hf fun i => by
    simp [Matrix.one_apply]
  have h2 : ∀ A : Fin 3 → N → ℍ[ℝ], (fun i y => ∑ m, frameMatrix hf f y i m • A m y) = A :=
    fun A => funext₂ fun i y => by simp [h1, Matrix.one_apply]
  refine .loops (v := fun i _ => if i = k then 1 else 0) hf (fun g y => (h1 _).trans (h1 y).symm) hc
    hW h ⟨fun i => contMDiff_const, fun _ _ _ => rfl, fun A i y => ?_, fun A a i y => ?_⟩
  · rw [h2]
    show (hc.loopLayer hf ht hW).term A i y = (if i = k then (1 : ℝ) else 0) •
      (hc.loopLayer hf ht hW).term A k y
    rcases eq_or_ne i k with rfl | hi
    · rw [if_pos rfl, one_smul]
    · rw [if_neg hi, zero_smul]
      exact if_neg hi
  · rw [h2, h2]
    show (hc.loopLayer hf ht hW).termDeriv A a i y = (if i = k then (1 : ℝ) else 0) •
      (hc.loopLayer hf ht hW).termDeriv A a k y
    rcases eq_or_ne i k with rfl | hi
    · rw [if_pos rfl, one_smul]
    · rw [if_neg hi, zero_smul]
      exact if_neg hi

variable {S : SliceTerm hf q} (hS : S.IsLoopSum ht V)
include hS

/-- **The terms vanish where there are no loops.** -/
theorem toFun_eq_zero (A : Fin 3 → N → ℍ[ℝ]) (i : Fin 3) {y : N} (hy : y ∈ V) :
    S.toFun A i y = 0 := by
  induction hS with
  | loops hf' hT hc hW h hS =>
    rw [hS.toFun_eq, LoopLayer.term, h y hy, zero_smul, ite_self, smul_zero]
  | zero => rfl
  | add _ _ h h' =>
    exact (congrArg₂ (· + ·) h h').trans (add_zero 0)
  | congr _ h1 _ h => rw [h1, h]

/-- Their derivatives vanish there. -/
theorem deriv_eq_zero (A a : Fin 3 → N → ℍ[ℝ]) (i : Fin 3) {y : N} (hy : y ∈ V) :
    S.deriv A a i y = 0 := by
  induction hS with
  | loops hf' hT hc hW h hS =>
    rw [hS.deriv_eq, LoopLayer.termDeriv, h y hy, zero_smul, ite_self, smul_zero]
  | zero => rfl
  | add _ _ h h' =>
    exact (congrArg₂ (· + ·) h h').trans (add_zero 0)
  | congr _ _ h2 h => rw [h2, h]

/-- **The derivatives commute with functions which are constant on the components.** -/
theorem deriv_smul (A a : Fin 3 → N → ℍ[ℝ]) {φ : N → ℝ}
    (hφ : ∀ x, ∀ y ∈ connectedComponent x, φ y = φ x) :
    S.deriv A (fun i y => φ y • a i y) = fun i y => φ y • S.deriv A a i y := by
  induction hS with
  | @loops F _ _ c D K b k r W f' hf' hT hc hW h v S hS =>
    set L := hc.loopLayer hf' (ht.of_frameMatrix hT) hW
    have h1 : ∀ (A a : Fin 3 → N → ℍ[ℝ]) y, L.termDeriv A (fun i y => φ y • a i y) L.direction y =
        φ y • L.termDeriv A a L.direction y := fun A a y => by
      rw [LoopLayer.termDeriv, LoopLayer.termDeriv, if_pos rfl, if_pos rfl]
      by_cases hy : y ∈ L.region
      · have h1 : L.holonomyDeriv A (fun i y => φ y • a i y) y =
            L.holonomyDeriv A (φ y • a) y := by
          refine congrArg (transportDeriv (L.along A y)) (funext fun s => ?_)
          have h2 : L.flow s y ∈ connectedComponent y := by
            have h3 := (isPreconnected_univ.image _ (L.continuous_flow hy).continuousOn)
              |>.subset_connectedComponent (mem_image_of_mem _ (mem_univ 0))
            rw [L.flow_zero hy] at h3
            exact h3 (mem_image_of_mem _ (mem_univ s))
          show L.speed • φ (L.flow s y) • a L.direction (L.flow s y) = _
          rw [hφ y _ h2]
          rfl
        rw [h1, LoopLayer.holonomyDeriv_smul, smul_comm (φ y)]
        exact congrArg _ (map_smul imaginaryPart _ _)
      · rw [L.weight_eq_zero hy, zero_smul, zero_smul, smul_zero]
    have h2 : (fun i y => ∑ m, frameMatrix hf f' y i m • φ y • a m y) =
        fun i y => φ y • ∑ m, frameMatrix hf f' y i m • a m y := funext₂ fun i y => by
      simp only [Finset.smul_sum, smul_comm (φ y)]
    funext i y
    rw [hS.deriv_eq, hS.deriv_eq, h2, smul_comm (φ y)]
    exact congrArg (v i y • ·) (h1 _ _ y)
  | zero => exact funext₂ fun i y => (smul_zero (φ y)).symm
  | @add S S' _ _ h h' =>
    funext i y
    show S.deriv A _ i y + S'.deriv A _ i y = φ y • (S.deriv A a i y + S'.deriv A a i y)
    rw [h, h', smul_add]
  | congr _ _ h2 h => rw [h2, h]

/-- **The term for the opposite frame** is a sum of this kind. -/
theorem reverse (hf' : IsLocalFrameOn J E' ∞ (fun i y => -f i y) univ) :
    (S.reverse hf').IsLoopSum ht.neg V := by
  induction hS with
  | @loops F _ _ c D K b k r W f₁ hf₁ hT hc hW h v S hS =>
    have h1 : ∀ y, frameMatrix hf' f₁ y = -frameMatrix hf f₁ y := fun y =>
      frameMatrix_eq hf' fun i => by
        simp only [Matrix.neg_apply, smul_neg, neg_smul, neg_neg, sum_frameMatrix_smul]
    have h2 : ∀ A : Fin 3 → N → ℍ[ℝ], (fun i y => ∑ m, frameMatrix hf f₁ y i m • (-A) m y) =
        fun i y => ∑ m, frameMatrix hf' f₁ y i m • A m y := fun A => funext₂ fun i y => by
      simp only [h1, Matrix.neg_apply, Pi.neg_apply, smul_neg, neg_smul]
    refine .loops hf₁ (fun g y => by rw [h1, h1, hT]) hc hW h (v := v)
      ⟨hS.contMDiff, hS.apply_smul, fun A i y => ?_, fun A a i y => ?_⟩
    · exact (hS.toFun_eq (-A) i y).trans (by rw [h2])
    · exact (hS.deriv_eq (-A) (-a) i y).trans (by rw [h2, h2])
  | zero => exact .congr .zero rfl rfl
  | add _ _ h h' => exact .congr (.add h h') rfl rfl
  | congr _ h1 h2 h =>
    exact .congr h (funext fun A => congrFun h1 (-A)) (funext₂ fun A a => congrFun₂ h2 (-A) (-a))

variable [BoundarylessManifold J N]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M} {ρ : ℝ → ℝ}

/-- **The term on a product end** is a perturbation of the four-manifold. -/
theorem exists_isEndTerm (h : IsProductEnd G f e τ R j) (hτ : IsNeckTimeFunction G e τ)
    (he : IsLocalFrameOn I E ∞ e univ) (ht' : IsTwist e q) (hρ : ContDiff ℝ ∞ ρ)
    (hρ0 : tsupport ρ ⊆ Ioi 0) (hρ1 : ∀ t, 1 ≤ t → ρ t = 1) :
    ∃ P : Perturbation (I := I) e q, P.IsEndTerm S τ R j ρ ∧ P.support ⊆ {x | 0 < τ x} ∧
      ∀ f x, τ x ≤ 0 → P.majorant.toFun f x = 0 := by
  cases nonempty_fintype G
  induction hS with
  | loops hf' hT hc hW _ hS =>
    exact h.exists_isEndTerm_loops hτ he ht' ht (ht.of_frameMatrix hT) hc hW hS hρ hρ0 hρ1
  | zero =>
    exact ⟨0, ⟨fun f g x _ => rfl, fun i y _ _ => (Finset.sum_eq_zero fun k _ => smul_zero _).trans
      (smul_zero _).symm, fun i y _ _ _ => (Finset.sum_eq_zero fun k _ => smul_zero _).trans
        (smul_zero _).symm⟩, empty_subset _, fun f x _ => rfl⟩
  | add _ _ h h' =>
    obtain ⟨P, hP, hP0, hP1⟩ := h
    obtain ⟨Q, hQ, hQ0, hQ1⟩ := h'
    exact ⟨P + Q, hP.add hQ, union_subset hP0 hQ0, fun f x hx =>
      (congrArg₂ (· + ·) (hP1 f x hx) (hQ1 f x hx)).trans (add_zero 0)⟩
  | congr _ h1 h2 h =>
    obtain ⟨P, hP, hP0⟩ := h
    exact ⟨P, ⟨hP.isLocalOver, fun i y hA ht => by rw [hP.toFun_eq i y hA ht, h1],
      fun i y hA ha ht => by rw [hP.deriv_eq i y hA ha ht, h2]⟩, hP0⟩

end SliceTerm.IsLoopSum

end FurtherProofs.PropertyP
