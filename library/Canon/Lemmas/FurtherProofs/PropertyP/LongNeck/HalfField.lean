/-
Halves of twisted spaces with another complex structure.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Excision
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CarriedField

/-!
# Another complex structure on a half

The complex structure of a half without torus ends may be replaced by any other one which does not
depend on the time of the neck.

## Main definitions

* `FurtherProofs.PropertyP.TwistedHalf.refield`: the half with another complex structure.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {P : Type*} [TopologicalSpace P] [ChartedSpace K P]
  {ι : Type*} {G : Type*} [Group G] [MulAction G M]
  {r : P → P → Prop} {a : G → P → P} {w : ι → P → ℝ × F}
  {e : ι → (x : M) → TangentSpace I x} {σ : M → ℝ} {Φ : ℝ × P → M} {S : Set ℝ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {v : M → V} {c : P → V}

/-- The derivatives of a function which does not depend on the time of a cylinder do not, either. -/
theorem IsCylinder.frameDeriv_eq (h : IsCylinder J r a w e σ Φ S) (hS : IsOpen S)
    (hv : MDifferentiable I 𝓘(ℝ, V) v) (hc : ∀ t ∈ S, ∀ y, v (Φ (t, y)) = c y) {t t' : ℝ}
    (ht : t ∈ S) (ht' : t' ∈ S) (y : P) (i : ι) :
    frameDeriv e i v (Φ (t, y)) = frameDeriv e i v (Φ (t', y)) := by
  have hd : ∀ t ∈ S, MDifferentiableAt (𝓘(ℝ, ℝ).prod J) I Φ (t, y) := fun t ht =>
    (h.isLocalDiffeomorphAt t y ht).mdifferentiableAt (by simp)
  have h1 : ∀ t ∈ S, frameDeriv e i v (Φ (t, y)) =
      mfderiv (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, V) (fun q => v (Φ q)) (t, y) (w i y) := fun t ht => by
    rw [frameDeriv, ← h.mfderiv_eq i t y ht]
    exact (mfderiv_comp_apply (t, y) (hv _) (hd t ht) _).symm
  have h2 := ((hasDerivAt_id t).add_const (t' - t))
  have h3 : t + (t' - t) = t' := add_sub_cancel _ _
  have h4 := mfderiv_comp_time (I := 𝓘(ℝ, V)) (J := J) (Φ := fun q => v (Φ q)) h2 (y := y)
    (by
      show MDifferentiableAt _ _ _ (t + (t' - t), y)
      rw [h3]
      exact (hv _).comp _ (hd t' ht')) (w i y)
  have h5 : (fun q : ℝ × P => v (Φ (q.1 + (t' - t), q.2))) =ᶠ[𝓝 (t, y)] fun q => v (Φ q) := by
    have h6 : Continuous fun q : ℝ × P => q.1 + (t' - t) := by fun_prop
    filter_upwards [(hS.preimage continuous_fst).mem_nhds (show (t, y) ∈ Prod.fst ⁻¹' S from ht),
      (hS.preimage h6).mem_nhds (show t + (t' - t) ∈ S by rwa [h3])] with q hq hq'
    exact (hc _ hq' q.2).trans (hc q.1 hq q.2).symm
  rw [h1 t ht, h1 t' ht']
  refine (congrArg (fun A : ℝ × F →L[ℝ] V => A (w i y)) h5.mfderiv_eq).symm.trans (h4.trans ?_)
  show mfderiv _ _ _ (t + (t' - t), y) _ = _
  rw [h3, mul_one]

end Cylinder

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c c' : N → ℍ[ℝ]}

/-- The half `R` without torus ends, with the complex structure `s`. -/
def TwistedHalf.refield (R : TwistedHalf f A c) (hR : R.card = 0) {s : R.toPiece → ℍ[ℝ]}
    (hs : Piece.IsField s) (hc : ∀ t y, 0 < t → s (R.neck (t, y)) = c' y) : TwistedHalf f A c' :=
  { R with
    complexField := s
    contMDiff_complexField := hs.contMDiff
    complexField_mul_self := hs.mul_self
    complexField_smul := hs.smul
    complexField_neck := hc
    exists_bound := by
      choose C hC using fun i => (R.isCompact_neckTime_le hR 1).exists_bound_of_continuousOn
        (contMDiff_frameDeriv (contMDiffOn_univ.1 (R.toPiece.isLocalFrameOn.contMDiffOn i))
          hs.contMDiff).continuous.continuousOn
      refine ⟨∑ i, |C i|, fun i x => ?_⟩
      have h1 : C i ≤ ∑ i, |C i| := (le_abs_self _).trans
        (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
      rcases le_or_gt (R.neckTime x) 1 with hx | hx
      · exact (hC i x hx).trans h1
      · have h0 : (1 : ℝ) ∈ Ioi 0 := mem_Ioi.2 one_pos
        have hx0 : R.neckTime x ∈ Ioi 0 := one_pos.trans hx
        obtain ⟨y, hy⟩ := R.isCylinder.exists_eq x hx0
        rw [← hy, R.isCylinder.frameDeriv_eq isOpen_Ioi (hs.contMDiff.mdifferentiable (by simp))
          (fun t ht y => hc t y ht) hx0 h0 y i]
        exact (hC i _ (R.isCylinder.height 1 y h0).le).trans h1
    exists_leftCommutator_eq_zero := ⟨0, fun x hx => by
      obtain ⟨k, -⟩ := R.exists_toFun_eq x hx
      exact (Fin.cast hR k).elim0⟩ }

end FurtherProofs.PropertyP
