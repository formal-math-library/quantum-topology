/-
The derivative of the gradient of the Chern-Simons-Dirac functional in terms of first order jets.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Functional
import Canon.Lemmas.SeibergWitten.MonopoleMap.Algebra

/-!
# The derivative of the gradient

The derivative of a smooth map of pairs is linear in the variation.  For the gradient of the
unperturbed Chern-Simons-Dirac functional it is a differential operator of first order: minus the
linearised Seiberg-Witten operator at the jet of the variation.

## Main results

* `FurtherProofs.MonopoleKnot.IsSmoothMap.fieldDerivative_add`,
  `FurtherProofs.MonopoleKnot.IsSmoothMap.fieldDerivative_smul`: the derivative is linear.
* `FurtherProofs.MonopoleKnot.fieldDerivative_gradient_jet`: the derivative of the gradient.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Linear

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {x h k : MonopoleFloer.Field Y}

/-- The derivative of a smooth map along a smooth variation, at each point. -/
theorem IsSmoothMap.hasDerivAt_line (hq : IsSmoothMap q) (hx : IsSmoothField x)
    (hh : IsSmoothField h) (y : Y) :
    HasDerivAt (fun s : ℝ => (q (x + s • h)).1 y) ((fieldDerivative q ![h] x).1 y) 0 ∧
      HasDerivAt (fun s : ℝ => (q (x + s • h)).2 y) ((fieldDerivative q ![h] x).2 y) 0 := by
  have hc := contDiff_of_isSmoothFamily (hq.isSmoothFamily (isSmoothFamily_add_smul hx hh)) y
  exact ⟨(hc.1.differentiable (by simp) 0).hasDerivAt, (hc.2.differentiable (by simp) 0).hasDerivAt⟩

/-- **The derivative of a smooth map is additive.** -/
theorem IsSmoothMap.fieldDerivative_add (hq : IsSmoothMap q) (hx : IsSmoothField x)
    (hh : IsSmoothField h) (hk : IsSmoothField k) :
    fieldDerivative q ![h + k] x = fieldDerivative q ![h] x + fieldDerivative q ![k] x := by
  set Z : ℝ × ℝ → MonopoleFloer.Field Y := fun p => x + p.1 • h + p.2 • k with hZ
  have hZs : IsSmoothFamily Z := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : (ℝ × ℝ) × Y => p.1.1 :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff.comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : (ℝ × ℝ) × Y => p.1.2 :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff.comp contMDiff_fst
    exact ⟨((hx.1.comp contMDiff_snd).add (h1.smul (hh.1.comp contMDiff_snd))).add
        (h2.smul (hk.1.comp contMDiff_snd)),
      ((hx.2.comp contMDiff_snd).add (h1.smul (hh.2.comp contMDiff_snd))).add
        (h2.smul (hk.2.comp contMDiff_snd))⟩
  have key : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℝ → V} {a b c : V},
      ContDiff ℝ ∞ f → HasDerivAt (fun s : ℝ => f (s, s)) a 0 →
      HasDerivAt (fun s : ℝ => f (s, 0)) b 0 → HasDerivAt (fun s : ℝ => f (0, s)) c 0 →
      a = b + c := fun {V} _ _ {f a b c} hf ha hb hc => by
    have hd : HasFDerivAt f (fderiv ℝ f 0) (0, 0) :=
      (hf.differentiable (by simp) 0).hasFDerivAt
    have h1 := hd.comp_hasDerivAt (0 : ℝ) (f := fun s : ℝ => (s, s))
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))
    have h2 := hd.comp_hasDerivAt (0 : ℝ) (f := fun s : ℝ => (s, (0 : ℝ)))
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    have h3 := hd.comp_hasDerivAt (0 : ℝ) (f := fun s : ℝ => ((0 : ℝ), s))
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id (0 : ℝ)))
    rw [ha.unique h1, hb.unique h2, hc.unique h3, ← map_add]
    simp
  have hc := fun y => contDiff_of_isSmoothFamily (hq.isSmoothFamily hZs) y
  have hhk : IsSmoothField (h + k) := ⟨hh.1.add hk.1, hh.2.add hk.2⟩
  have e1 : ∀ s : ℝ, x + s • (h + k) = Z (s, s) := fun s => by simp [hZ, smul_add, add_assoc]
  have e2 : ∀ s : ℝ, x + s • h = Z (s, 0) := fun s => by simp [hZ]
  have e3 : ∀ s : ℝ, x + s • k = Z (0, s) := fun s => by simp [hZ]
  have d1 := fun y => hq.hasDerivAt_line hx hhk y
  have d2 := fun y => hq.hasDerivAt_line hx hh y
  have d3 := fun y => hq.hasDerivAt_line hx hk y
  simp only [e1] at d1
  simp only [e2] at d2
  simp only [e3] at d3
  exact Prod.ext (funext fun y => key (hc y).1 (d1 y).1 (d2 y).1 (d3 y).1)
    (funext fun y => key (hc y).2 (d1 y).2 (d2 y).2 (d3 y).2)

/-- **The derivative of a smooth map is homogeneous.** -/
theorem IsSmoothMap.fieldDerivative_smul (hq : IsSmoothMap q) (hx : IsSmoothField x)
    (hh : IsSmoothField h) (c : ℝ) :
    fieldDerivative q ![c • h] x = c • fieldDerivative q ![h] x := by
  have hch : IsSmoothField (c • h) :=
    ⟨(c • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hh.1,
      (c • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hh.2⟩
  have d1 := fun y => hq.hasDerivAt_line hx hch y
  have d2 := fun y => hq.hasDerivAt_line hx hh y
  have key : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ → V} {a b : V},
      HasDerivAt (fun s : ℝ => f (s * c)) a 0 → HasDerivAt f b 0 → a = c • b :=
    fun {V} _ _ {f a b} ha hb => by
      have h0 : HasDerivAt (fun s : ℝ => s * c) c 0 := hasDerivAt_mul_const c
      rw [← zero_mul c] at hb
      exact ha.unique (HasDerivAt.scomp (0 : ℝ) hb h0)
  simp only [smul_smul] at d1
  exact Prod.ext (funext fun y => key (f := fun s => (q (x + s • h)).1 y) (d1 y).1 (d2 y).1)
    (funext fun y => key (f := fun s => (q (x + s • h)).2 y) (d1 y).2 (d2 y).2)

/-- The map that sends all pairs to zero is smooth. -/
theorem isSmoothMap_zero :
    IsSmoothMap fun _ : MonopoleFloer.Field Y => (0 : MonopoleFloer.Field Y) :=
  fun _ _ _ => isSmoothFamily_const ⟨contMDiff_const, contMDiff_const⟩

/-- The derivative of a sum of smooth maps. -/
theorem fieldDerivative_fun_add (hq : IsSmoothMap q) (hq' : IsSmoothMap q') (hx : IsSmoothField x)
    (hh : IsSmoothField h) : fieldDerivative (fun z => q z + q' z) ![h] x =
      fieldDerivative q ![h] x + fieldDerivative q' ![h] x := by
  have d1 := fun y => hq.hasDerivAt_line hx hh y
  have d2 := fun y => hq'.hasDerivAt_line hx hh y
  exact Prod.ext (funext fun y => ((d1 y).1.add (d2 y).1).deriv)
    (funext fun y => ((d1 y).2.add (d2 y).2).deriv)

end Linear

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {x h : MonopoleFloer.Field Y}

/-- The derivative of the gradient is that of the unperturbed one plus that of the perturbation. -/
theorem fieldDerivative_gradient_eq_add (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hq : IsSmoothMap q) (hx : IsSmoothField x) (hh : IsSmoothField h) :
    fieldDerivative (gradient he u q) ![h] x =
      fieldDerivative (gradient he u fun _ => 0) ![h] x + fieldDerivative q ![h] x := by
  have h1 : gradient he u q = fun z => gradient he u (fun _ => 0) z + q z :=
    funext fun z => gradient_eq_add he u q z
  rw [h1]
  exact fieldDerivative_fun_add (isSmoothMap_gradient hn isSmoothMap_zero) hq hx hh

/-- **The derivative of the unperturbed gradient** is minus the linearised Seiberg-Witten operator
at the jet of the variation, with the spinor halved. -/
theorem fieldDerivative_gradient_jet (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hx : IsSmoothField x) (hh : IsSmoothField h) (y : Y) :
    ((2 : ℝ) • (fieldDerivative (gradient he u fun _ => 0) ![h] x).2 y,
        (fieldDerivative (gradient he u fun _ => 0) ![h] x).1 y) =
      -tripleToPair (linearizationSymbol he u y ((2 : ℝ) • x.2 y) (x.1 y)
        (pairJetToTriple (doubledJet e h y))) := by
  have hd := (isSmoothMap_gradient hn isSmoothMap_zero).hasDerivAt_line hx hh y
  set L := tripleToPair (linearizationSymbol he u y ((2 : ℝ) • x.2 y) (x.1 y)
    (pairJetToTriple (doubledJet e h y))) with hL
  set B := (1 / 2 : ℝ) • tripleToPair (linearizationCross (direction he u y)
    (doubledJet e h y).1 (pairToTriple (doubledJet e h y).1)) with hB
  have h1 : ∀ s : ℝ, ((2 : ℝ) • (gradient he u (fun _ => 0) (x + s • h)).2 y,
      (gradient he u (fun _ => 0) (x + s • h)).1 y) =
        -(seibergWittenAt he u 0 y (doubledJet e x y)) + s • -L + s ^ 2 • -B := fun s => by
    have h2 := seibergWittenAt_doubledJet he u (isSmoothField_add_smul hx hh s) y
    have h3 : linearizationSymbol he u y (doubledJet e x y).1.1 (doubledJet e x y).1.2
        (pairJetToTriple (s • doubledJet e h y)) =
          s • linearizationSymbol he u y ((2 : ℝ) • x.2 y) (x.1 y)
            (pairJetToTriple (doubledJet e h y)) := by
      rw [map_smul, linearizationSymbol_smul]
      rfl
    rw [doubledJet_add_smul hx hh, seibergWittenAt_add, h3, map_smul, ← hL, Prod.smul_fst,
      map_smul, map_smul, map_smul, _root_.smul_apply, map_smul, map_smul] at h2
    refine neg_injective (Eq.trans ?_ (h2.symm.trans ?_))
    · simp
    · rw [hB]
      module
  have h2 := (((hasDerivAt_id (0 : ℝ)).smul_const (-L)).const_add
    (-(seibergWittenAt he u 0 y (doubledJet e x y)))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).smul_const (-B))
  have h3 := ((hd.2.const_smul (2 : ℝ)).prodMk hd.1).unique
    (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall h1))
  simpa using h3

end FurtherProofs.MonopoleKnot
