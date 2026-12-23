import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.DualLift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.LayoutGenerators

/-!
# The dual circles in a layout

A dual circle leaves the point where it crosses its partner to the left, runs above the line and
comes back from the right.  So run backwards it is the loop across the circle at that point, and
with the crossing points for base points the second generators of a layout are the dual circles
run backwards.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.dualBack`: a dual circle run
  backwards.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout.exists_dual_generators`: the
  generators. -/

noncomputable section

open Set FloerAnalysis HeegaardFloer.CurveFamily FundamentalGroup

open FurtherProofs.DInvariant.Surface.Johnson (genA genB)

open scoped Manifold ContDiff Topology unitInterval Real

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

open LinePlane

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ}
  {z : S} {D : Set S} {a b : Fin n → Circle → S} {stem : Fin n → ℝ → S} {β : Fin n → ℝ}
  (L : LineLayout z D a b stem β)

/-- A dual circle as a loop in the surface less the basepoint. -/
def dualOn (i : Fin n) : C(Circle, ↥({z}ᶜ : Set S)) :=
  ⟨fun t => ⟨b i t, fun e => L.dual_attaching.2.2.2 (mem_iUnion.2 ⟨i, ⟨t, e⟩⟩)⟩,
    (L.dual_attaching.1 i).isEmbedding.continuous.subtype_mk _⟩

/-- A dual circle run backwards. -/
def dualBack (i : Fin n) : C(Circle, ↥({z}ᶜ : Set S)) :=
  (L.dualOn i).comp ⟨fun t => t⁻¹, continuous_inv⟩

variable [NeZero n]

/-- **A crossing at which the dual circle is lifted represents it run backwards.** -/
theorem representsLoop_crossing {i : Fin n} {σ₀ τ : ℝ} (h : L.IsUpperPoint i τ)
    (hb : b i (Circle.exp σ₀) = a i (Circle.exp τ))
    (e : C(I, ↥(holedPlane L.centre L.radius))) (h0 : e 0 = L.rimPoint (sideA i) τ)
    (h1 : e 1 = L.rimPoint (sideB i) τ) (hup : ∀ t, 0 ≤ (e t : ℂ).im)
    (hmap : ∀ t, (L.closedMap (e t) : S) = b i (Circle.exp (σ₀ + 2 * π * t))) :
    RepresentsLoop (crossing h) (L.dualBack i) := by
  have hp : L.dualOn i (Circle.exp σ₀) = L.circleOn i (Circle.exp τ) := Subtype.ext hb
  let l : Path (L.circleOn i (Circle.exp τ)) (L.circleOn i (Circle.exp τ)) :=
    { toFun := fun t => L.dualOn i (Circle.exp (σ₀ + 2 * π * t))
      continuous_toFun := by fun_prop
      source' := by simpa using hp
      target' := by simpa [Circle.exp_add] using hp }
  let wA : halfPlane L.centre L.radius 1 :=
    ⟨L.rimPoint (sideA i) τ, show 0 ≤ 1 * (L.rimPoint (sideA i) τ : ℂ).im by simpa using h.1.le⟩
  let wB : halfPlane L.centre L.radius 1 :=
    ⟨L.rimPoint (sideB i) τ, show 0 ≤ 1 * (L.rimPoint (sideB i) τ : ℂ).im by simpa using h.2.le⟩
  let p : Path (wA : ↥(holedPlane L.centre L.radius)) wB := ⟨e, h0, h1⟩
  have hA : L.circleOn i (Circle.exp τ) = L.closedMap wA :=
    Subtype.ext ((L.closedMap_rimPoint _ τ).trans (by rw [L.sideCircle_sideA]; rfl)).symm
  have hB : L.circleOn i (Circle.exp τ) = L.closedMap wB :=
    Subtype.ext ((L.closedMap_rimPoint _ τ).trans (by rw [L.sideCircle_sideB]; rfl)).symm
  have hl : (approachA h).trans (Path.Homotopic.Quotient.mk l) = approachB h := by
    have hpl : Path.Homotopic.Quotient.mk l =
        ((Path.Homotopic.Quotient.mk p).map L.closedMap).cast hA hB := by
      rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
      exact congrArg Path.Homotopic.Quotient.mk
        (Path.ext (funext fun t => Subtype.ext (hmap t).symm))
    obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective
      (arc L.centre_im (.inl rfl) L.closedSummit wA)
    have htr : arc L.centre_im (.inl rfl) L.closedSummit wB =
        (Path.Homotopic.Quotient.mk q).trans (Path.Homotopic.Quotient.mk p) := by
      rw [hq, mk_eq_arc L.centre_im (.inl rfl) p fun t =>
        show 0 ≤ 1 * (e t : ℂ).im by simpa using hup t, arc_trans]
    rw [hpl, approachA, approachB, approach, approach]
    show (((arc L.centre_im (.inl rfl) L.closedSummit wA).map L.closedMap).cast rfl hA).trans
      (((Path.Homotopic.Quotient.mk p).map L.closedMap).cast hA hB) =
      ((arc L.centre_im (.inl rfl) L.closedSummit wB).map L.closedMap).cast rfl hB
    rw [htr, ← hq]
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast, Path.map_trans]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => by
      simp [Path.trans_apply]))
  have key : crossing h = fromPath (((approachA h).trans
      (Path.Homotopic.Quotient.mk l).symm).trans (approachA h).symm) := by
    rw [crossing, ← hl]
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (approachA h)
    rw [← hγ]
    simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      Path.trans_symm]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rw [key, ← Path.Homotopic.Quotient.mk_symm]
  exact L.representsLoop_approach _ _ (representsLoop_backwards (L.dualOn i) σ₀ _ fun _ => rfl)

/-- **The generators at the crossings**: the second generators are the dual circles run
backwards. -/
theorem exists_dual_generators : ∃ (τ : Fin n → ℝ) (h : ∀ i, L.IsUpperPoint i (τ i)),
    ∀ i, RepresentsLoop (L.generators h (genB i)) (L.dualBack i) := by
  choose σ₀ τ e hb h0 h1 hup hmap using L.exists_dualLift
  have hpt : ∀ i q, L.sideCircle q = a i →
      L.sideMap q (b i (Circle.exp (σ₀ i))) = L.rimPoint q (τ i) := fun i q hq => by
    show _ = L.sideMap q (L.sideCircle q _)
    rw [hq, hb]
  have h : ∀ i, L.IsUpperPoint i (τ i) := fun i => by
    obtain ⟨hu, hu'⟩ := L.dual_side_upper i (b i (Circle.exp (σ₀ i)))
      ⟨hb i ▸ mem_range_self _, mem_range_self _⟩
    rw [hpt i _ (L.sideCircle_sideA i)] at hu
    rw [hpt i _ (L.sideCircle_sideB i)] at hu'
    exact ⟨hu, hu'⟩
  refine ⟨τ, h, fun i => ?_⟩
  rw [generators, surfaceLift_genB]
  have := L.representsLoop_crossing (h i) (hb i) (e i)
    (Subtype.ext ((h0 i).trans (hpt i _ (L.sideCircle_sideA i))))
    (Subtype.ext ((h1 i).trans (hpt i _ (L.sideCircle_sideB i)))) (hup i) (hmap i)
  simpa using this.conj (L.lassoHom (L.spanA i))⁻¹

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.LineLayout
