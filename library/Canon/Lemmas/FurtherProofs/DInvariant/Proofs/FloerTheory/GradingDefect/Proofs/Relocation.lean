import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerTheory.GradingDefect.CrossingCongr
import Canon.Lemmas.FloerAnalysis.CONT.DiagramPushforward
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.PointModel
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Order.CompletePartialOrder

/-!
# Diagrams read on another surface

An orientation preserving diffeomorphism onto the surface of a diagram, which need not be
holomorphic, gives a diagram of the same manifold on its source, with any embedded circles over
those of the diagram in any order, once no non-constant sphere passes through the generators.  A
generator over one of a structure has that structure.

## Main definitions

* `FloerTheory.GradingDefect.IsRelocation D e a b z`: the circles and point over those of `D`.
* `FurtherProofs.DInvariant.FloerTheory.GradingDefect.IsRelocation.diagram`: the diagram on the
  source.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.GradingDefect.isComplexHeegaardDiagram_of_range_eq`: the
  diagram, whatever the spheres. -/

open scoped Manifold ContDiff Topology

open Set Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.GradingDefect

open _root_.FloerTheory.GradingDefect

open FurtherProofs.DInvariant

/-- The velocity of a differentiable circle is its derivative along the angle. -/
private theorem velocity_eq_mfderiv_angle {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {c : Circle → X} {s : Circle}
    (h : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ : ℝ => c (s * Circle.exp θ)) 0) :
    velocity c s =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ : ℝ => c (s * Circle.exp θ)) 0 (1 : ℝ) := by
  have h1 : fderivWithin ℝ
      (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (0 : ℝ) (fun θ : ℝ => c (s * Circle.exp θ)))
      (range 𝓘(ℝ, ℝ)) (extChartAt 𝓘(ℝ, ℝ) (0 : ℝ) (0 : ℝ)) =
        fderiv ℝ (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) 0 := by
    simp [writtenInExtChartAt, Function.comp_def, chartAt_self_eq, fderivWithin_univ]
  exact (congrArg (fun A : ℝ →L[ℝ] ℂ => A 1) (h.mfderiv.trans h1)).symm

section Surface

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]

omit [RiemannSurface S] [RiemannSurface T] in
/-- A velocity that does not vanish is mapped by the derivative. -/
theorem velocity_comp_of_ne_zero {h : S → T} (hh : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h)
    {c : Circle → S} (hc : Continuous c) {s : Circle} (hv : velocity c s ≠ 0) :
    velocity (h ∘ c) s = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (c s) (velocity c s) := by
  have hd : DifferentiableAt ℝ (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) 0 :=
    differentiableAt_of_deriv_ne_zero hv
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ : ℝ => c (s * Circle.exp θ)) 0 :=
    (mdifferentiableAt_iff _ _).2
      ⟨(hc.comp (continuous_const.mul Circle.exp.continuous)).continuousAt, by
        simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq, differentiableWithinAt_univ]
          using hd⟩
  have key : ∀ (q : S) (_ : q = c s) (w : ℂ),
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h q w) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (c s) w := by
    rintro q rfl w
    rfl
  have hγ' := velocity_eq_mfderiv_angle hγ
  rw [velocity_eq_mfderiv_angle (c := h ∘ c) ((hh _).comp 0 hγ),
    show (fun θ : ℝ => (h ∘ c) (s * Circle.exp θ)) = h ∘ fun θ => c (s * Circle.exp θ) from rfl,
    mfderiv_comp 0 (hh _) hγ, hγ']
  exact key _ (by simp) _

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {H₁ H₂ : Set M} {ι : T → M}

/-- A complex structure on a Heegaard surface after an orientation preserving diffeomorphism is
one. -/
theorem isSurfaceComplexStructure_comp_diffeomorph (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
    (he : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det)
    (h : IsSurfaceComplexStructure o g H₁ H₂ ι) :
    IsSurfaceComplexStructure o g H₁ H₂ (ι ∘ e) where
  isHeegaardSplitting := h.isHeegaardSplitting
  isEmbedding := h.isEmbedding.comp e.toHomeomorph.isEmbedding
  contMDiff := h.contMDiff.comp e.contMDiff
  injective_mfderiv x := by
    rw [mfderiv_comp x (h.contMDiff.mdifferentiable (by simp) _)
      (e.contMDiff.mdifferentiable (by simp) _)]
    refine (h.injective_mfderiv _).comp ?_
    rw [← e.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (e.mfderivToContinuousLinearEquiv (by simp) x).injective
  range_eq := by rw [(show Surjective e from e.surjective).range_comp, h.range_eq]
  frame c c' s t ε hc hc' hx := by
    have hs : c' t = c s := by
      obtain ⟨-, -, -, -, -, ψ, -, -, -, h0, h0', -⟩ := hx
      exact (e.injective (h.isEmbedding.injective (h0.symm.trans h0'))).symm
    have hι := h.isEmbedding.comp e.toHomeomorph.isEmbedding
    have hcc : Continuous c := hι.continuous_iff.2 hx.2.1.continuous
    have hcc' : Continuous c' := hι.continuous_iff.2 hx.2.2.1.continuous
    have hd : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e := e.mdifferentiable (by simp)
    have hL : ∀ (p : S) (_ : p = c s),
        (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e p) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (c s) := by
      rintro p rfl
      rfl
    set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (c s) with hLdef
    have hinj : Injective L := fun u v huv => by
      have := (e.mfderivToContinuousLinearEquiv (n := ∞) (by simp) (c s)).injective
      exact this huv
    have e₁ : velocity (e ∘ c) s = L (velocity c s) := velocity_comp_of_ne_zero hd hcc hc
    have e₂ : velocity (e ∘ c') t = L (velocity c' t) :=
      (velocity_comp_of_ne_zero hd hcc' hc').trans
        (congrArg (fun A : ℂ →L[ℝ] ℂ => A (velocity c' t)) (hL _ hs))
    have hne : ∀ {v : ℂ}, v ≠ 0 → L v ≠ 0 := fun {v} hv h0 =>
      hv (hinj (h0.trans (map_zero L).symm))
    have h1 := h.frame (e ∘ c) (e ∘ c') s t ε (e₁ ▸ hne hc) (e₂ ▸ hne hc') hx
    rw [e₁, e₂, im_conj_map_mul, mul_left_comm] at h1
    exact pos_of_mul_pos_right h1 (he _).le

end Surface

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ}

/-- The embedded circles `a`, `b` and the point `z` of `S` lie, by the orientation preserving
diffeomorphism `e`, over those of the diagram, and no non-constant sphere passes through their
generators. -/
structure IsRelocation (D : AnalyticDiagram o) (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface)
    (a b : Fin (g + 1 - 1) → Circle → S) (z : S) : Prop where
  /-- The genus is that of the diagram. -/
  genus_eq : D.genus = g
  /-- The diffeomorphism preserves orientation. -/
  det_pos : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det
  /-- The first circles are smoothly embedded. -/
  lower_isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i)
  /-- The second circles are smoothly embedded. -/
  upper_isSmoothEmbedding : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i)
  /-- The first circles lie over the lower ones. -/
  lower_range : range (fun i => range (e ∘ a i)) = range (range ∘ D.lower)
  /-- The second circles lie over the upper ones. -/
  upper_range : range (fun i => range (e ∘ b i)) = range (range ∘ D.upper)
  /-- The point lies over the basepoint. -/
  basepoint_eq : e z = D.basepoint
  /-- No non-constant sphere passes through a generator. -/
  sphere_eq_const : ∀ u v : ℂ → SymmetricProductSpace S (g + 1 - 1),
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (g + 1 - 1) → ℂ) u →
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (g + 1 - 1) → ℂ) v →
    (∀ w : ℂ, w ≠ 0 → u w = v w⁻¹) →
    u 0 ∈ torus (range ∘ a) ∩ torus (range ∘ b) → ∀ w, u w = u 0

/-- Families of as many circles with the same images, the second of disjoint ones, differ by a
numbering. -/
theorem exists_perm_range_eq {X : Type*} {d : ℕ} {γ γ' : Fin d → Circle → X}
    (hγ : Pairwise fun i i' => Disjoint (range (γ i)) (range (γ i')))
    (h : range (range ∘ γ') = range (range ∘ γ)) :
    ∃ π : Equiv.Perm (Fin d), ∀ i, range (γ' i) = range (γ (π i)) := by
  choose ρ hρ using fun j => (h.symm ▸ mem_range_self j : (range ∘ γ) j ∈ range (range ∘ γ'))
  have hρi : Injective ρ := fun i j hij =>
    Transport.injective_range_of_disjoint hγ ((hρ i).symm.trans (hij ▸ hρ j))
  let π := Equiv.ofBijective ρ (Finite.injective_iff_bijective.1 hρi)
  exact ⟨π.symm, fun i => by
    conv_lhs => rw [← π.apply_symm_apply i]
    exact hρ _⟩

omit [Nonempty S] in
/-- Embedded circles and a point carried by an orientation preserving diffeomorphism onto those of
a diagram, in any order, form a diagram of the same manifold, whatever the spheres. -/
theorem isComplexHeegaardDiagram_of_range_eq {D : AnalyticDiagram o}
    {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} {a b : Fin (g + 1 - 1) → Circle → S} {z : S}
    (hg : D.genus = g) (he : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det)
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (hl : range (fun i => range (e ∘ a i)) = range (range ∘ D.lower))
    (hu : range (fun i => range (e ∘ b i)) = range (range ∘ D.upper)) (hz : e z = D.basepoint) :
    IsComplexHeegaardDiagram o g 1 D.lowerBody D.upperBody
      (fun i => (D.inclusion ∘ e) ∘ a i) (fun i => (D.inclusion ∘ e) ∘ b i)
      (fun _ => (D.inclusion ∘ e) z) (D.inclusion ∘ e) := by
  obtain rfl := hg
  obtain ⟨hA, hB, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨σ, hσ⟩ := exists_perm_range_eq hA.disjoint (γ' := fun i => e ∘ a i) hl
  obtain ⟨τ, hτ⟩ := exists_perm_range_eq hB.disjoint (γ' := fun i => e ∘ b i) hu
  have hcs := isSurfaceComplexStructure_comp_diffeomorph e he D.isDiagram.complexStructure
  have hemb : ∀ {c : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ ((D.inclusion ∘ e) ∘ c) := fun {c} hc => by
    obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc
    refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨hcs.contMDiff.comp h1, hcs.isEmbedding.injective.comp h2, fun x => ?_⟩
    rw [mfderiv_comp x (hcs.contMDiff.mdifferentiable (by simp) _)
      (h1.mdifferentiable (by simp) _)]
    exact (hcs.injective_mfderiv _).comp (h3 x)
  have ea : ∀ i, range ((D.inclusion ∘ e) ∘ a i) = range (D.inclusion ∘ D.lower (σ i)) :=
    fun i => by rw [comp_assoc, range_comp, range_comp D.inclusion, hσ]
  have eb : ∀ i, range ((D.inclusion ∘ e) ∘ b i) = range (D.inclusion ∘ D.upper (τ i)) :=
    fun i => by rw [comp_assoc, range_comp, range_comp D.inclusion, hτ]
  have hp := D.isDiagram.isPointed
  have hperm : Manifold3.IsPointedHeegaardDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower (σ i)) (fun i => D.inclusion ∘ D.upper (τ i))
      (fun _ => (D.inclusion ∘ e) z) := by
    have cα : Manifold3.circleSet (fun i => D.inclusion ∘ D.lower (σ i)) =
        Manifold3.circleSet fun i => D.inclusion ∘ D.lower i :=
      σ.surjective.iUnion_comp fun i => range (D.inclusion ∘ D.lower i)
    have cβ : Manifold3.circleSet (fun i => D.inclusion ∘ D.upper (τ i)) =
        Manifold3.circleSet fun i => D.inclusion ∘ D.upper i :=
      τ.surjective.iUnion_comp fun i => range (D.inclusion ∘ D.upper i)
    simp only [comp_apply, hz]
    exact
      { isHeegaardSplitting := hp.isHeegaardSplitting
        lower_isEmbedding := fun i => hp.lower_isEmbedding _
        upper_isEmbedding := fun i => hp.upper_isEmbedding _
        lower_subset := fun i => hp.lower_subset _
        upper_subset := fun i => hp.upper_subset _
        lower_disjoint := fun i j hij => hp.lower_disjoint (σ.injective.ne hij)
        upper_disjoint := fun i j hij => hp.upper_disjoint (τ.injective.ne hij)
        lower_bounds := fun i => hp.lower_bounds _
        upper_bounds := fun i => hp.upper_bounds _
        transverse := cα.symm ▸ cβ.symm ▸ hp.transverse
        basepoint_pos := hp.basepoint_pos
        basepoint_injective := hp.basepoint_injective
        basepoint_mem := cα.symm ▸ cβ.symm ▸ hp.basepoint_mem
        lower_component := cα.symm ▸ hp.lower_component
        upper_component := cβ.symm ▸ hp.upper_component }
  refine ⟨hperm.congr (fun i => (hemb (ha i)).isEmbedding)
    (fun i => (hemb (hb i)).isEmbedding) ea eb, hcs,
    fun i => hemb (ha i), fun i => hemb (hb i),
    fun i j s t hst => ?_⟩
  obtain ⟨s', hs'⟩ : (D.inclusion ∘ e) (a i s) ∈ range (D.inclusion ∘ D.lower (σ i)) :=
    ea i ▸ mem_range_self (f := (D.inclusion ∘ e) ∘ a i) s
  obtain ⟨t', ht'⟩ : (D.inclusion ∘ e) (b j t) ∈ range (D.inclusion ∘ D.upper (τ j)) :=
    eb j ▸ mem_range_self (f := (D.inclusion ∘ e) ∘ b j) t
  obtain ⟨ε, hε⟩ := D.isDiagram.exists_crossing (σ i) (τ j) s' t'
    (hs'.trans (hst.trans ht'.symm))
  exact exists_isHeegaardCrossing_of_range_eq hε (hemb (ha i)).isEmbedding
    (hemb (hb j)).isEmbedding (ea i) (eb j) hs'.symm ht'.symm

namespace IsRelocation

variable {D : AnalyticDiagram o} {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}
  {a b : Fin (g + 1 - 1) → Circle → S} {z : S}

/-- The circles and point over those of a diagram form a diagram of the same manifold. -/
theorem isComplexHeegaardDiagram (h : IsRelocation D e a b z) :
    IsComplexHeegaardDiagram o g 1 D.lowerBody D.upperBody
      (fun i => (D.inclusion ∘ e) ∘ a i) (fun i => (D.inclusion ∘ e) ∘ b i)
      (fun _ => (D.inclusion ∘ e) z) (D.inclusion ∘ e) :=
  isComplexHeegaardDiagram_of_range_eq h.genus_eq h.det_pos h.lower_isSmoothEmbedding
    h.upper_isSmoothEmbedding h.lower_range h.upper_range h.basepoint_eq

/-- Marked points, an open set and a metric exist for the circles. -/
theorem exists_data (h : IsRelocation D e a b z) :
    ∃ d : Set S × Set (SymmetricProductSpace S (g + 1 - 1)) ×
        Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p,
      z ∈ d.1 ∧ MeetsEveryRegion (range ∘ a) (range ∘ b) d.1 ∧
        Disjoint (closure d.2.1) (torus (range ∘ a) ∪ torus (range ∘ b)) ∧
        ∃ J, IsNearlySymmetric (range ∘ a) (range ∘ b) d.1 d.2.1 d.2.2 J := by
  obtain ⟨hA, hB, hAB⟩ := DiagramClasses.isCurveFamily_and_crosses h.isComplexHeegaardDiagram
    (a := a) (b := b) fun _ _ => ⟨rfl, rfl⟩
  have hsp := D.isDiagram.complexStructure.isHeegaardSplitting
  have : CompactSpace Y := hsp.compactSpace
  have : CompactSpace S := ⟨h.isComplexHeegaardDiagram.complexStructure.isEmbedding.isCompact_iff.2
    (by
      rw [image_univ, h.isComplexHeegaardDiagram.complexStructure.range_eq]
      exact (hsp.isClosed_fst.inter hsp.isClosed_snd).isCompact)⟩
  have hw := fun j => DiagramClasses.basepoint_notMem h.isComplexHeegaardDiagram
    (a := a) (b := b) (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ => z) (fun _ => rfl) 0 j
  obtain ⟨B, V, η, hzB, hmeet, hV, hJ⟩ := Diag.exists_analyticData hA hB hAB (finite_singleton z)
    (disjoint_singleton_left.2 fun hm => by
      obtain ⟨j, hj | hj⟩ := mem_iUnion.1 hm
      exacts [(hw j).1 hj, (hw j).2 hj])
  exact ⟨(B, V, η), hzB rfl, hmeet, hV, hJ⟩

/-- **The diagram on the source.** -/
@[reducible]
def diagram (h : IsRelocation D e a b z) : AnalyticDiagram o where
  genus := g
  lowerBody := D.lowerBody
  upperBody := D.upperBody
  Surface := S
  inclusion := D.inclusion ∘ e
  lower := a
  upper := b
  basepoint := z
  isDiagram := h.isComplexHeegaardDiagram
  sphere_eq_const := h.sphere_eq_const
  marked := h.exists_data.choose.1
  nearDiagonal := h.exists_data.choose.2.1
  metric := h.exists_data.choose.2.2
  exists_isNearlySymmetric := h.exists_data.choose_spec.2.2.2
  meetsEveryRegion := h.exists_data.choose_spec.2.1
  basepoint_mem_marked := h.exists_data.choose_spec.1
  disjoint_closure := h.exists_data.choose_spec.2.2.1

end IsRelocation

end FurtherProofs.DInvariant.FloerTheory.GradingDefect

end
