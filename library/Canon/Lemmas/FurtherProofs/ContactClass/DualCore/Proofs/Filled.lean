/-
The surgery on the dual knot of a turned two-handle triple as a filling.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.SurfaceGenerates
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.MeridianExtension
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.SurgeredDiagram

/-!
# The surgery as a filling

The upper body of the first diagram of a turned two-handle triple is the upper body of the second
one after surgery on the knot: without the cores of the tubes they are the same, and the meridian
of the new core is a parallel of the old one.  So a local cocycle that is trivial on the parallels
extends over the new body, where the framing circle bounds a disc and all loops come from the
surface.

## Main results

* `FurtherProofs.ContactClass.DualCore.IsCoreSystem.isFilled`: the effect on loops.
-/

open scoped Manifold ContDiff Real
open Set Metric Topology Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

/-- A loop that comes from a simply connected space has the value one. -/
theorem holonomy_eq_one_of_factor {Y Z G : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [Group G] [SimplyConnectedSpace Z] {φ : Y → Y → G} (hφ : IsLocalCocycle φ) {F : Z → Y}
    (hF : Continuous F) {y : Y} (c : Path y y) {z : Z} (l : Path z z) (h : ∀ t, c t = F (l t)) :
    hφ.holonomy y (Path.Homotopic.Quotient.mk c) = 1 := by
  obtain rfl : y = F z := by simpa using h 0
  obtain rfl : c = l.map hF := Path.ext (funext h)
  rw [hφ.holonomy_map hF, Subsingleton.elim (Path.Homotopic.Quotient.mk l)
    (Path.Homotopic.Quotient.mk (Path.refl z))]
  exact map_one _

/-- Loops with the same points have the same value. -/
theorem holonomy_congr {Y G : Type*} [TopologicalSpace Y] [Group G] {φ : Y → Y → G}
    (hφ : IsLocalCocycle φ) {x y : Y} {c : Path x x} {d : Path y y} (h : ∀ t, c t = d t) :
    hφ.holonomy x (Path.Homotopic.Quotient.mk c) =
      hφ.holonomy y (Path.Homotopic.Quotient.mk d) := by
  obtain rfl : x = y := by simpa using h 0
  obtain rfl : c = d := Path.ext (funext h)
  rfl

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}
  {σ : TurnedTwoHandleTriple h D₀ J₀ D J} {n : ℕ} {b g : Fin (n + 1) → C(Circle, D₀.Surface)}

/-- **The surgery is the filling of the upper body along the parallels.** -/
theorem IsCoreSystem.isFilled (hs : IsCoreSystem σ b g) (hT : T.closedTube ⊆ D.upperBody)
    {i : C(D₀.Surface, ↥(D.upperBody \ range (K 0)))}
    (hi : ∀ x, (i x : X.carrier) = surfaceMap σ x) :
    IsFilled (puncturedTube T hT) i (curveLoop (g 0)) := by
  intro G _ ψ hψ hpar
  obtain ⟨E, hE, -, hEu⟩ := exists_dualTube σ
  have hET : E.tube.closedTube ⊆ D₀.upperBody := fun y hy =>
    (hEu y).2 (hT ((E.toBase_mem_closedTube_iff y).2 hy))
  -- the identification of the complements
  let e₀ : ↥(D₀.upperBody \ range (E.knot 0)) → ↥(D.upperBody \ range (K 0)) := fun y =>
    ⟨E.toBase y, (hEu _).1 y.2.1, fun h => y.2.2 ((E.toBase_mem_core_iff _).1 h)⟩
  have he₀ : Continuous e₀ := Continuous.subtype_mk (continuous_iff_continuousAt.2
    fun y : ↥(D₀.upperBody \ range (E.knot 0)) => ContinuousAt.comp (g := E.toBase)
      (E.contMDiffAt_toBase y y.2.2).continuousAt continuous_subtype_val.continuousAt) _
  have hsymm : ∀ x : ↥(D.upperBody \ range (K 0)),
      E.toBase.symm x ∈ D₀.upperBody \ range (E.knot 0) := fun x => by
    rw [mem_sdiff, hEu, ← E.toBase_mem_core_iff, E.toBase.apply_symm_apply]
    exact x.2
  let f : ↥(D.upperBody \ range (K 0)) → D₀.upperBody := fun x => ⟨E.toBase.symm x, (hsymm x).1⟩
  have hf : Continuous f := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (g := E.toBase.symm) (DualTube.contMDiffAt_symm_of_isLocalDiffeomorphAt
      (E.isLocalDiffeomorphAt_toBase (hsymm x).2)).continuousAt
        continuous_subtype_val.continuousAt) _
  obtain ⟨φ, hφ, hφψ⟩ := exists_extension_of_meridian E.tube hET
    (isLocalCocycle_comap hψ he₀) (p := (0, .ofCircle 1)) (by
      rw [← hψ.holonomy_map he₀, ← hpar (0, .ofCircle 1)]
      refine holonomy_congr hψ fun t => Subtype.ext ?_
      have hz : (⟨0, 2 * π * t⟩ : ℂ) = (2 * π * t : ℝ) * Complex.I := by
        apply Complex.ext <;> simp
      have h := E.toBase_dualPolarMap (0, ⟨0, 2 * π * t⟩)
      simp only [Knot.Tube.dualPolarMap, Knot.Tube.dualTurn_apply] at h
      change E.toBase (E.tube 0 (0, Circle.exp (2 * π * t) * (1 : Circle))) =
        T 0 (0 + 2 * π * t, (1 : Circle))
      rw [Circle.coe_exp, Circle.coe_one, mul_one, ← hz, h]
      simp [show (⟨0, 0⟩ : ℂ) = 0 from rfl])
  have hfψ : ∀ x z, φ (f x) (f z) = ψ x z := fun x z =>
    (hφψ ⟨_, hsymm x⟩ ⟨_, hsymm z⟩).trans (by simp [e₀])
  have key : ∀ {x} (l : Path x x), hφ.holonomy (f x) (Path.Homotopic.Quotient.mk (l.map hf)) =
      hψ.holonomy x (Path.Homotopic.Quotient.mk l) := fun {x} l => by
    have h := hφ.holonomy_map'_of_gauge hψ (f := f) (u := 1) (c := l) hf.continuousOn fun t =>
      Filter.Eventually.of_forall fun z => by simpa using hfψ _ _
    rwa [Pi.one_apply, inv_one, one_mul, mul_one] at h
  have hcs := D₀.isDiagram.complexStructure
  have hi₀ : ∀ x, (f (i x) : X₀.carrier) = D₀.inclusion x := fun x => by
    rw [Equiv.symm_apply_eq, hE, hi]
  refine ⟨?_, fun H hH l => ?_⟩ <;> rw [← key]
  · -- the framing circle bounds a disc
    obtain ⟨r, hr⟩ := hs.range_snd
    obtain ⟨F, hF, hFU, -, hFu⟩ := D₀.isDiagram.isPointed.upper_bounds (r 0)
    choose τ hτ using fun u => (hr 0).subset (mem_range_self u)
    have hτc : Continuous τ := by
      rw [(D₀.isDiagram.isPointed.upper_isEmbedding (r 0)).continuous_iff]
      have : (D₀.inclusion ∘ D₀.upper (r 0)) ∘ τ = D₀.inclusion ∘ g 0 := by
        funext u
        simp [hτ]
      rw [this]
      exact hcs.isEmbedding.continuous.comp (g 0).continuous
    have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    have hm : ∀ u, (τ u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u => by
      rw [mem_closedBall_zero_iff, Circle.norm_coe]
    let l : Path (⟨τ 1, hm 1⟩ : closedBall (0 : ℂ) 1) ⟨τ 1, hm 1⟩ :=
      ⟨⟨fun t => ⟨τ (Circle.exp (2 * π * t)), hm _⟩, by fun_prop⟩, by simp, by simp⟩
    refine holonomy_eq_one_of_factor hφ (F := fun z => ⟨F z, hFU (mem_range_self z)⟩)
      (hF.continuous.subtype_mk _) _ l fun t => Subtype.ext ?_
    change (f (i (g 0 (Circle.exp (2 * π * t)))) : X₀.carrier) = F (l t)
    rw [hi₀, hFu (l t) _ rfl, comp_apply, hτ]
  · -- the loops of the body come from its boundary surface
    have hmem : ∀ x, D₀.inclusion x ∈ D₀.lowerBody ∩ D₀.upperBody := fun x =>
      hcs.range_eq ▸ mem_range_self x
    let a : D₀.Surface ≃ₜ ↥(D₀.lowerBody ∩ D₀.upperBody) :=
      hcs.isEmbedding.toHomeomorph.trans (.setCongr hcs.range_eq)
    have hfa : ∀ x, f (i x) = inclusion inter_subset_right (a x) := fun x => Subtype.ext (hi₀ x)
    obtain ⟨γ, hγ⟩ : ∃ γ : Path (a (g 0 1)) (a (g 0 1)), Path.Homotopic.Quotient.mk
        (γ.map (continuous_inclusion inter_subset_right)) = Path.Homotopic.Quotient.mk
          ((l.map hf).cast (hfa _).symm (hfa _).symm) := by
      obtain ⟨q, hq⟩ := FarTopology.SkeinFloer.Splitting.surjective_map_surface_snd
        D₀.isDiagram.isPointed.isHeegaardSplitting (a (g 0 1)) (Path.Homotopic.Quotient.mk
          ((l.map hf).cast (hfa _).symm (hfa _).symm))
      obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
      exact ⟨γ, hq⟩
    let γ' : Path (g 0 1) (g 0 1) := (γ.map a.symm.continuous).cast
      (a.symm_apply_apply _).symm (a.symm_apply_apply _).symm
    have h1 := holonomy_congr hφ (c := l.map hf) (d := (l.map hf).cast (hfa _).symm (hfa _).symm)
      fun _ => rfl
    have h2 := holonomy_congr hφ (c := γ.map (continuous_inclusion inter_subset_right))
      (d := (γ'.map i.continuous).map hf) fun t => by
        change _ = f (i (a.symm (γ t)))
        rw [hfa, a.apply_symm_apply]
        rfl
    rw [h1, ← hγ, h2, key]
    exact hH γ'

end FurtherProofs.ContactClass.DualCore

end
