/-
The framed torus as the closed 1-morphism of a family of frames.
-/
import Canon.Lemmas.FurtherTheorems.TorusFrames.Direction
import Canon.Lemmas.FurtherTheorems.TorusFrames.Placement
import Canon.FurtherTheorems.ToriDetect

/-!
# The framed torus and families of frames

The torus that detects invertibility is the closed 1-morphism of a constant family of frames that
is turned once along the first circle.

## Main results

* `FurtherTheorems.TorusFrames.piZero_mk_structuredTorus`: tori with a structure over one point.
* `FurtherTheorems.TorusFrames.exists_isInvertible_turnedOn`: the framed torus.
-/

noncomputable section

open Bundle Set Function CategoryTheory HigherCat HigherCat.TwoFold HigherBord HigherBord.Torus
open FurtherTheorems.ToriDetect Simplicial Opposite
open scoped ContDiff

namespace FurtherTheorems.TorusFrames

variable {m k : ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]
  [VectorBundle ℝ F E] {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}

/-- Frames over one point. -/
def Framing.atPoint {P W : Type} [TopologicalSpace P] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (x : X) (g : P → W ≃ₗ[ℝ] E x) (hg : Continuous fun q : P × W => g q.1 q.2) :
    Framing F E P W where
  base _ := x
  continuous_base := continuous_const
  frame := g
  continuous_frame := (FiberBundle.totalSpaceMk_isInducing F E x).continuous.comp hg

/-- **Tori with a structure over one point** are the closed 1-morphisms of families of frames. -/
theorem piZero_mk_structuredTorus {x : X} {g : (Fin m → Circle) → Speeds (Fin m) ≃ₗ[ℝ] E x}
    (hg : Continuous fun q : (Fin m → Circle) × Speeds (Fin m) => g q.1 q.2)
    (hn : 1 + m = Fintype.card (Fin m) + 1)
    (hf : ((Framing.atPoint (F := F) x g hg).str hn).Fits (fun v => ![0, affineFun 1 0 v.2])
      lieCuts) :
    SSet.π₀.mk (structuredTorus F x g hg) = SSet.π₀.mk (((Framing.atPoint x g hg).str hn).cell _
      (contDiff_pair contDiff_const (contDiff_affineFun.comp contDiff_snd)) lieCuts hf) := by
  let f : CircleLine (Fin m) →L[ℝ] Fin (1 + 1) → ℝ :=
    ContinuousLinearMap.pi ![0, ContinuousLinearMap.snd ℝ _ ℝ]
  have hfv : ∀ v : CircleLine (Fin m), f v = ![0, v.2] := fun v =>
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have hff : (fun v : CircleLine (Fin m) => ![0, affineFun 1 0 v.2]) = f := funext fun v => by
    rw [hfv]
    simp [affineFun]
  refine (piZero_mk_eq_cell_of_graph (N := (Framing.atPoint (F := F) x g hg).str hn) (f := f)
    (A := planeCoords.comp (ContinuousLinearMap.fst ℝ _ ℝ)) (I := lieCuts)
    (fun v hv hfv' => ?_) (hff ▸ hf) ?_).trans (congrArg SSet.π₀.mk
      (StructuredSubset.cell_congr _ (hff ▸ hf) hf hff.symm rfl))
  · rw [hfv] at hfv'
    exact Prod.ext (planeCoords_injective (hv.trans (map_zero _).symm)) (congrFun hfv' 1)
  · refine Prod.ext rfl (funext fun _ => ?_)
    ext q
    constructor
    · rintro ⟨z, t, w, s, rfl⟩
      let v : CircleLine (Fin m) := (ofCircles z, t)
      have hv : v.1 ∈ sphereProd fun _ : Fin m => 1 := ofCircles_mem z
      refine ⟨⟨v, hv, mem_univ _⟩, (lieTriv v hv).symm (w, s), ?_, ?_⟩
      · rw [hfv]
        refine Fin.forall_fin_two.2 ⟨?_, t.2⟩
        change (-2 : ℝ) < 0 ∧ (0 : ℝ) < 2
        norm_num
      · refine Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext (hfv v).symm rfl)) (Prod.ext ?_
          (hfv ((lieTriv v hv).symm (w, s) : CircleLine (Fin m))).symm)) ?_
        · exact congrArg (fun u => extendZero (m + m) (planeCoords (m := m) u))
            (congrArg Prod.fst (lieVector_eq hv (w, s))).symm
        · exact congrArg (fun c => TotalSpace.mk' F x (g z c))
            ((lieTriv v hv).apply_symm_apply _).symm
    · rintro ⟨⟨v, hv⟩, u, hbox, rfl⟩
      rw [hfv] at hbox
      refine ⟨toCircles hv.1, ⟨v.2, hbox 1⟩, (lieSpeed v u).1, (lieSpeed v u).2,
        Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext (hfv v) rfl)) (Prod.ext ?_ (hfv _))) rfl⟩
      have hu : lieVector v (lieSpeed v u) = u :=
        congrArg Subtype.val ((lieTriv v hv.1).symm_apply_apply u)
      exact congrArg (fun u => extendZero (m + m) (planeCoords (m := m) u))
        (congrArg Prod.fst (hu.symm.trans (lieVector_eq hv.1 _)))

/-- **The framed torus** has an invertible value only if the frames over its point that turn once
along the first circle have one. -/
theorem exists_isInvertible_turnedOn (hC : IsSymmetricMonoidalComplete C) (hk : 1 ≤ k)
    (hn : 1 + (k + 1) = Fintype.card (Fin (k + 1)) + 1)
    {Z : (symmMonoidalFun (PBordStrGamma F E (1 + (k + 1)) (1 + 1)) C).Obj} {x : X}
    {b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x} (h : InvHor C Z (framedTorus F x b)) :
    ∃ ℓ : Framing F E (Fin (k + 1) → Circle) (Speeds (Fin (k + 1))),
      ℓ.base 1 = x ∧ (ℓ.turnedOn ∅ 0).IsInvertible Z hn := by
  let g : (Fin (k + 1) → Circle) → Speeds (Fin (k + 1)) ≃ₗ[ℝ] E x := fun z =>
    (torusFraming (z 0)).trans b.toLinearEquiv
  have hg : Continuous fun q : (Fin (k + 1) → Circle) × Speeds (Fin (k + 1)) => g q.1 q.2 :=
    b.continuous.comp continuous_torusFraming
  have hI : Between (fun _ : CircleLine (Fin (k + 1)) => (0 : ℝ)) lieCuts := fun v _ => by
    change ((-1 : ℝ) < 0) ∧ ((0 : ℝ) < 1)
    norm_num
  -- the frames of the torus do not depend on the last circle
  have h1 : (Framing.atPoint x g hg).IsInvertible Z hn := by
    have hj : (0 : Fin (k + 1)) ≠ Fin.last k := by simp [Fin.ext_iff]; omega
    have hf := fits_affine ((Framing.atPoint (F := F) x g hg).str hn) rfl contDiff_const
      (m := 1) (e := 0) one_ne_zero hI
    have e := piZero_mk_structuredTorus hg hn hf
    refine Framing.isInvertible_of_invHor hC (j := Fin.last k) (fun z w => ?_) contDiff_const
      one_ne_zero hI hf ((invHor_congr hC e).1 h)
    exact congrArg (fun c => TotalSpace.mk' F x (b (torusFraming c w))) (update_of_ne hj _ _)
  -- the frames at the point `1`, with the line reversed
  let r : Speeds (Fin (k + 1)) ≃ₗ[ℝ] ℂ × (Fin k → ℝ) :=
    ((LinearEquiv.refl ℝ (Fin (k + 1) → ℝ)).prodCongr (LinearEquiv.neg ℝ)).trans (torusFraming 1)
  have hr : Continuous r :=
    (r : Speeds (Fin (k + 1)) →ₗ[ℝ] ℂ × (Fin k → ℝ)).continuous_of_finiteDimensional
  refine ⟨Framing.atPoint x (fun _ => r.trans b.toLinearEquiv)
    (b.continuous.comp (hr.comp continuous_snd)), rfl,
    (Framing.isInvertible_iff_of_neg hC fun z w => ?_).2 h1⟩
  refine congrArg (fun c => TotalSpace.mk' F x (b c)) (?_ : torusFraming (z 0) (w.1, -w.2) =
    torusFraming 1 ((turn (Pi.single 0 1) (z 0) w).1, -(turn (Pi.single 0 1) (z 0) w).2))
  rw [turn_apply]
  refine Prod.ext ?_ (funext fun i => ?_)
  · show (z 0 : ℂ) * (w.1 0 * Complex.I - (-w.2 : ℝ)) = ((1 : Circle) : ℂ) * _
    exact Complex.ext (by simp) (by simp; ring)
  · show w.1 i.succ = _
    simp [torusFraming]

end FurtherTheorems.TorusFrames
