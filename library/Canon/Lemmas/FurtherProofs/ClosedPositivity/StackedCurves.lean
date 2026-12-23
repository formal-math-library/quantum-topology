/-
Products of systems of curves as links over a diagram.
-/
import Canon.Lemmas.Export.Skein.ComponentRemoval
import Canon.Lemmas.Goldman.Diagram.Heights
import Canon.Lemmas.FurtherProofs.ClosedPositivity.Darts
import Canon.Lemmas.Skein.CurveClassProduct
import Canon.Lemmas.Skein.MulticurveBasis
import Canon.Lemmas.SkeinStructure.Spanning.DiagramShadow

/-!
# Two systems of curves, one above the other

The product of the classes of two transverse systems of curves in the skein algebra of an oriented
surface is the class of the vertical bands over the two systems, the first one being above.  The
diagram map sends the class of vertical bands over any diagram to the class of their shadow.

## Main results

* `FurtherProofs.ClosedPositivity.IsTransversePair.exists_stack`: the product.
* `FurtherProofs.ClosedPositivity.exists_linearMap_liftBands`: the diagram map on bands over a
  diagram and on systems of curves.
-/

open scoped Manifold ContDiff
open Set Surface Goldman Function Skein Skein.Fibred

noncomputable section

namespace FurtherProofs.ClosedPositivity

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {m n : ℕ}
  {x : Fin m → ℝ → F} {y : Fin n → ℝ → F}

/-- Disjoint simple closed curves form a diagram. -/
theorem _root_.Surface.IsCurveSystem.isDiagram (h : IsCurveSystem x) : IsDiagram (𝓡∂ 2) x where
  contMDiff := h.contMDiff
  periodic := h.periodic
  velocity_ne_zero i t h0 := h.mfderiv_ne_zero i t (ContinuousLinearMap.ext_ring h0)
  isInteriorPoint := h.isInteriorPoint
  transverse i t j t' heq hne := absurd (h.eq_imp i j t t' heq) hne
  eq_or_eq i t j t' _ _ heq _ hne := absurd (h.eq_imp i j t t' heq) hne

/-- The heights of two systems of curves, the first one above the second one. -/
def stackHeight (m n : ℕ) (i : Fin (m + n)) (_ : ℝ) : ℝ :=
  Fin.append (fun _ : Fin m => 2) (fun _ : Fin n => -2) i

/-- Short bands over two transverse systems of curves do not touch. -/
theorem IsTransversePair.isGap (h : IsTransversePair x y) :
    IsGap (Fin.append x y) (stackHeight m n) 1 := by
  refine ⟨one_pos, fun i t j t' heq hne => ?_⟩
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left, Fin.append_left] at heq
      obtain ⟨rfl, h1⟩ := h.left.eq_imp _ _ _ _ heq
      exact absurd ⟨rfl, h1⟩ hne
    | right j => simp only [stackHeight, Fin.append_left, Fin.append_right]; norm_num
  | right i =>
    induction j using Fin.addCases with
    | left j => simp only [stackHeight, Fin.append_left, Fin.append_right]; norm_num
    | right j =>
      rw [Fin.append_right, Fin.append_right] at heq
      obtain ⟨rfl, h1⟩ := h.right.eq_imp _ _ _ _ heq
      exact absurd ⟨rfl, h1⟩ hne

variable [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*)
  [CommRing R] (A : Rˣ)

/-- The class of a system of curves is that of the vertical bands over it at any heights. -/
theorem _root_.Surface.IsCurveSystem.curveClass_eq_mk (h : IsCurveSystem x) {a b : ℝ} (hab : a < b)
    {L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = (⋃ i, range (x i)) ×ˢ Icc a b) :
    curveClass o R A (⋃ i, range (x i)) = SkeinModule.mk (thickenedOrientation o) R A L := by
  obtain ⟨L₀, hL₀⟩ := exists_framedLink_iUnion_range_prod_Icc (a := -1) (b := 1) h.contMDiff
    h.periodic h.mfderiv_ne_zero h.eq_imp h.isInteriorPoint (by norm_num)
  rw [curveClass_eq_mk_of_coe_eq o R A hL₀]
  exact SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.bandIsotopic_of_iUnion_prod_Icc
    (γ := x) (a := fun _ => -1) (b := fun _ => 1) (a' := fun _ => a) (b' := fun _ => b)
    (fun _ => by norm_num) (fun _ => hab) h.contMDiff h.periodic h.mfderiv_ne_zero
    (fun i t t' e => (h.eq_imp i i t t' e).2) (fun i j hij ⟨t, t', e⟩ =>
      absurd (h.eq_imp i j t t' e).1 hij) h.isInteriorPoint (by rw [hL₀, iUnion_prod_const])
    (by rw [hL, iUnion_prod_const])).isotopic

/-- **The product of the classes of two transverse systems of curves** is the class of the bands
over the two systems, the first one being above. -/
theorem IsTransversePair.exists_stack (h : IsTransversePair x y) :
    ∃ L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L : Set (F × ℝ)) = bandSet (liftBands (Fin.append x y) (stackHeight m n) 1) ∧
      curveClass o R A (⋃ i, range (x i)) * curveClass o R A (⋃ j, range (y j)) =
        SkeinModule.mk (thickenedOrientation o) R A L := by
  obtain ⟨L₁, hL₁⟩ := exists_framedLink_iUnion_range_prod_Icc (a := 1) (b := 3) h.left.contMDiff
    h.left.periodic h.left.mfderiv_ne_zero h.left.eq_imp h.left.isInteriorPoint (by norm_num)
  obtain ⟨L₂, hL₂⟩ := exists_framedLink_iUnion_range_prod_Icc (a := -3) (b := -1)
    h.right.contMDiff h.right.periodic h.right.mfderiv_ne_zero h.right.eq_imp
    h.right.isInteriorPoint (by norm_num)
  refine ⟨⟨_, m + n, _, isBandFamily_liftBands h.isDiagram (fun i => contDiff_const)
    (fun i t => rfl) h.isGap, rfl⟩, rfl, ?_⟩
  rw [h.left.curveClass_eq_mk o R A (by norm_num) hL₁,
    h.right.curveClass_eq_mk o R A (by norm_num) hL₂]
  refine SkeinAlgebra.mk_mul_mk_of_above o R A (fun p hp q hq _ => ?_) ?_
  · rw [hL₁] at hp
    rw [hL₂] at hq
    linarith [hp.2.1, hq.2.2]
  · rw [hL₁, hL₂]
    refine (bandSet_verticalBand_const _ (Fin.append (fun _ : Fin m => 2) (fun _ : Fin n => -2))
      fun _ => one_pos).trans ?_
    rw [← finSumFinEquiv.surjective.iUnion_comp, iUnion_sum, iUnion_prod_const, iUnion_prod_const]
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.append_left,
      Fin.append_right]
    norm_num

/-- **The diagram map** is injective, and it sends the class of the vertical bands over a diagram,
and of a system of curves, to the class of the shadow. -/
theorem exists_linearMap_liftBands : ∃ Φ : SkeinModule (thickenedOrientation o) R A →ₗ[R]
      LoopSkein SurfaceDiagram.IsTrivialLoop R A (∅ : Set F), Injective Φ ∧
      (∀ {n : ℕ} {γ : Fin n → ℝ → F} {g : Fin n → ℝ → ℝ} {r : ℝ}
        {L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} {D : SurfaceDiagram (∅ : Set F)},
        IsDiagram (𝓡∂ 2) γ → (∀ i, ContDiff ℝ ∞ (g i)) → (∀ i, Periodic (g i) 1) →
        IsGap γ g r → (L : Set (F × ℝ)) = bandSet (liftBands γ g r) →
        IsShadowDiagram (thickenedOrientation o) Prod.fst (fun i s => (γ i s, g i s)) D →
        Φ (SkeinModule.mk (thickenedOrientation o) R A L) =
          LoopSkein.mk SurfaceDiagram.IsTrivialLoop R A D) ∧
      ∀ {n : ℕ} {γ : Fin n → ℝ → F} {D : SurfaceDiagram (∅ : Set F)}, IsCurveSystem γ →
        D.carrier = ⋃ i, range (γ i) →
        Φ (curveClass o R A (⋃ i, range (γ i))) =
          LoopSkein.mk SurfaceDiagram.IsTrivialLoop R A D := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hfib := isFibred_fst hE o
  obtain ⟨Φ, hinj, hΦ⟩ := Export.exists_injective_linearMap_shadow (R := R) (A := A)
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3) isSectioned_fst hfib
  have key : ∀ {n : ℕ} {γ : Fin n → ℝ → F} {g : Fin n → ℝ → ℝ} {r : ℝ}
      {L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} {D : SurfaceDiagram (∅ : Set F)},
      IsDiagram (𝓡∂ 2) γ → (∀ i, ContDiff ℝ ∞ (g i)) → (∀ i, Periodic (g i) 1) →
      IsGap γ g r → (L : Set (F × ℝ)) = bandSet (liftBands γ g r) →
      IsShadowDiagram (thickenedOrientation o) Prod.fst (fun i s => (γ i s, g i s)) D →
      Φ (SkeinModule.mk (thickenedOrientation o) R A L) =
        LoopSkein.mk SurfaceDiagram.IsTrivialLoop R A D := by
    intro n γ g r L D hγ hgs hgp hr hL hD
    have hb := isBandFamily_liftBands hγ hgs hgp hr
    have hcore : (fun i s => liftBands γ g r i (s, 0)) = fun i s => (γ i s, g i s) := by
      funext i s
      simp
    refine Export.linearMap_mk_eq_of_vertical
      (isSmoothlyFibred_of_isSectioned hfib isSectioned_fst) contMDiff_fst (fun C hC => Or.inl hC)
      hΦ hb (SkeinStructure.Spanning.isRegularOver_of_isDiagram (isCoreSystem_of_isBandFamily hb)
        hγ) (fun i s => ?_) hL (hcore ▸ hD)
    have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ)) (f := Prod.fst) (s, (0 : ℝ))
      ((hγ.contMDiff i).mdifferentiableAt (by simp)) differentiableAt_fst.mdifferentiableAt
      ((0, 1) : ℝ × ℝ)
    refine h1.trans ?_
    rw [mfderiv_eq_fderiv, fderiv_fst]
    exact map_zero _
  refine ⟨Φ, hinj, key, fun {n γ D} hγ hD => ?_⟩
  have hgap : IsGap γ (fun _ _ => 0) 1 :=
    ⟨one_pos, fun i t j t' heq hne => absurd (hγ.eq_imp i j t t' heq) hne⟩
  have hb := isBandFamily_liftBands hγ.isDiagram (fun _ => contDiff_const) (fun _ _ => rfl) hgap
  rw [hγ.curveClass_eq_mk o R A (a := 0 - 1) (b := 0 + 1) (by norm_num) (L := ⟨_, n, _, hb, rfl⟩)
    (bandSet_verticalBand_const_const γ 0 one_pos)]
  refine key hγ.isDiagram (fun _ => contDiff_const) (fun _ _ => rfl) hgap rfl ⟨?_, ?_⟩
  · rw [hD]
    ext p
    simp
  · exact fun e ψ _ i j s s' heq _ hne => absurd (hγ.eq_imp i j s s' heq) hne

end FurtherProofs.ClosedPositivity
