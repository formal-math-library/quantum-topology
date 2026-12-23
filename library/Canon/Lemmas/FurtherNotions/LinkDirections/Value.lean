/-
The relative skein modules of a bundle of intervals, for all directions of the framed points.
-/
import Canon.Lemmas.FurtherNotions.LinkDirections.Joint
import Canon.Lemmas.Skein.RelFibred.BasisOf
import Canon.Lemmas.Skein.RelFibred.CollaredForm
import Canon.Lemmas.Skein.RelFibred.DiagramMap
import Canon.Lemmas.Skein.RelFibred.Span.Framings
import Canon.Lemmas.SurfaceDiagram.BoundaryOrder

/-!
# Bundles of intervals and the directions of the framed points

Let `W` be an oriented bundle of intervals over a surface with boundary.  The value of a relative
framed link in the module of link diagrams of the surface (`Skein.RelFibred.IsRelLinkValue`) is read
from the germs of its bands along their centre lines.  So it does not notice when rectangles are
turned over, and a link which respects two choices of directions of the framed points has the same
value for both.  Hence the relative skein modules for all directions embed jointly in the module of
link diagrams, for framed points in standard position.  All other framed points are brought to
standard position through sub-arcs.

## Main results

* `FurtherNotions.LinkDirections.exists_isStandardEnds_turned`: standard ends with other directions.
* `FurtherNotions.LinkDirections.isParamValue_eq_of_turned`: the value of a link does not depend on the
  directions.
* `FurtherNotions.LinkDirections.injective_of_framing`: diagram maps are injective.
* `FurtherNotions.LinkDirections.embedJointly_of_isStandardEnds`, `exists_embedJointly`: the relative
  skein modules for all directions embed jointly.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.RelFibred

noncomputable section

namespace FurtherNotions.LinkDirections

section Charts

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {W : Type*}
  {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

/-- **A half-plane chart turned over.**  For a sign `ε` there is a half-plane chart with the same
domain, whose second coordinate is `ε` times the one of the given chart. -/
theorem exists_turned_chart {e : OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
    (he : SurfaceDiagram.IsSmoothChart (𝓡∂ 2) e) {ε : ℝ} (hε : |ε| = 1) :
    ∃ e' : OpenPartialHomeomorph F (EuclideanHalfSpace 2),
      SurfaceDiagram.IsSmoothChart (𝓡∂ 2) e' ∧ e'.source = e.source ∧
      (∀ σ t, halfPoint σ t ∈ e'.target ↔ halfPoint σ (ε * t) ∈ e.target) ∧
      ∀ σ t, e'.symm (halfPoint σ t) = e.symm (halfPoint σ (ε * t)) := by
  rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl
  · exact ⟨e, he, rfl, by simp, by simp⟩
  · have hf : ∀ σ t, SurfaceDiagram.flipChart.symm (halfPoint σ t) = halfPoint σ (-1 * t) := by
      intro σ t
      have h := SurfaceDiagram.flipChart_symm_pt (max σ 0) t (le_max_right _ _)
      rw [neg_one_mul]
      exact h
    refine ⟨e.trans SurfaceDiagram.flipChart, SurfaceDiagram.IsSmoothChart.trans he
      SurfaceDiagram.isSmoothChart_flipChart.1 SurfaceDiagram.isSmoothChart_flipChart.2,
      ?_, fun σ t => ?_, fun σ t => ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact inter_eq_left.2 fun x _ => SurfaceDiagram.mem_flipChart_source (e x)
    · rw [OpenPartialHomeomorph.trans_target, ← hf σ t]
      exact ⟨fun h => h.2, fun h => ⟨SurfaceDiagram.mem_flipChart_target _, h⟩⟩
    · rw [OpenPartialHomeomorph.coe_trans_symm, Function.comp_apply, hf]

/-- **Standard ends with other directions.**  Framed points in standard position, run through in
the directions `δ i`, are in standard position with respect to the charts turned over accordingly.
-/
theorem exists_isStandardEnds_turned (hst : IsStandardEnds s ξ χ) {δ : Fin k → ℝ}
    (hδ : ∀ i, |δ i| = 1) :
    ∃ χ' : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2),
      IsStandardEnds s (fun i t => ξ i (δ i * t)) χ' ∧ (∀ i, (χ' i).source = (χ i).source) ∧
      (∀ r, zone χ' r = zone χ r) ∧
      ∀ i σ t, collarBand s (χ' i) (σ, t) = collarBand s (χ i) (σ, δ i * t) := by
  choose χ' hχ' hsrc htgt hsymm using fun i => exists_turned_chart (hst.isSmoothChart i) (hδ i)
  have hs : ∀ i, δ i * δ i = 1 := fun i => mul_self_eq_one_of_abs_eq_one (hδ i)
  have hcol : ∀ i σ t, collarBand s (χ' i) (σ, t) = collarBand s (χ i) (σ, δ i * t) :=
    fun i σ t => congrArg s (hsymm i σ t)
  refine ⟨χ', ⟨hχ', fun i z hz => ?_, fun i j hij => ?_, fun i t ht => ?_⟩, hsrc, fun r => ?_, hcol⟩
  · rw [← halfPoint_eta z, htgt]
    refine hst.ball_subset i ?_
    have hz' : ‖z.1‖ < 2 := hz
    refine lt_of_le_of_lt (le_of_eq ?_) hz'
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two,
      halfPoint_val_zero, halfPoint_val_one, norm_mul, Real.norm_eq_abs (δ i), hδ i, one_mul,
      max_eq_left z.2]
  · change Disjoint (χ' i).source (χ' j).source
    rw [hsrc, hsrc]
    exact hst.disjoint hij
  · rw [hcol]
    exact hst.apply_eq i _ (sign_mul_mem (hδ i) ht)
  · refine iUnion_congr fun i => Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨halfPoint (z.1 0) (δ i * z.1 1), ⟨?_, ?_⟩, ?_⟩
      · rw [halfPoint_val_zero, max_eq_left z.2]
        exact hz.1
      · rw [halfPoint_val_one, abs_mul, hδ i, one_mul]
        exact hz.2
      · rw [← hsymm, halfPoint_eta]
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨halfPoint (z.1 0) (δ i * z.1 1), ⟨?_, ?_⟩, ?_⟩
      · rw [halfPoint_val_zero, max_eq_left z.2]
        exact hz.1
      · rw [halfPoint_val_one, abs_mul, hδ i, one_mul]
        exact hz.2
      · rw [hsymm, ← mul_assoc, hs, one_mul, halfPoint_eta]

end Charts

section Value

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {F : Type*} [TopologicalSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k n m : ℕ} {ξ : Fin k → ℝ → W}
  {χ χ' : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ δ' : Fin k → ℝ}
  {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- **Collared rectangles turned over.**  Rectangles which are collared for the directions `δ` are
collared for the directions `δ'` when those are turned over whose ends have other directions. -/
theorem isCollared_turn (hst : IsStandardEnds s (fun i t => ξ i (δ i * t)) χ)
    (hδ : ∀ i, |δ i| = 1)
    (hχ : ∀ i σ t, collarBand s (χ' i) (σ, t) = collarBand s (χ i) (σ, δ' i * δ i * t)) {r : ℝ}
    (hc : IsCollared s χ r a) {σ : Fin m → ℝ} (hσ : ∀ j, |σ j| = 1)
    (hj : ∀ j i i', Joins ξ δ (a j) i i' → δ' i = σ j * δ i ∧ δ' i' = σ j * δ i') :
    IsCollared s χ' r fun j p => a j (p.1, σ j * p.2) := by
  refine ⟨hc.1, hc.2.1, fun j => ?_⟩
  obtain ⟨i, i', h⟩ := hc.2.2 j
  have h0 : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hc.1.le⟩
  obtain ⟨e, e'⟩ := hj j i i' fun t ht => by
    have h1 := h 0 h0 t ht
    rw [sub_zero] at h1
    exact ⟨h1.1.trans (hst.apply_eq i (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).symm,
      h1.2.trans (hst.apply_eq i' t ht).symm⟩
  have hs : ∀ i, δ i * δ i = 1 := fun i => mul_self_eq_one_of_abs_eq_one (hδ i)
  refine ⟨i, i', fun τ hτ t ht => ?_⟩
  have h1 := h τ hτ _ (sign_mul_mem (hσ j) ht)
  refine ⟨h1.1.trans ?_, h1.2.trans ?_⟩
  · rw [hχ, e, mul_assoc (σ j), hs]
    congr 2
    ring
  · rw [hχ, e', mul_assoc (σ j), hs]
    congr 2
    ring

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] [TopologicalSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- Rectangles turned over have the same germs. -/
theorem sameGermsOver_turn (p : W → F) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W)
    {σ : Fin m → ℝ} (hσ : ∀ j, |σ j| = 1) :
    SameGermsOver p univ (relGerm b a) (relPer n m)
      (relGerm b fun j p => a j (p.1, σ j * p.2)) (relPer n m) := by
  have key : ∀ (a a' : Fin m → ℝ × ℝ → W), (∀ j p, a j p = a' j (p.1, σ j * p.2)) →
      GermsOver p univ (relGerm b a) (relPer n m) (relGerm b a') (relPer n m) := by
    intro a a' haa x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · refine fun τ hτ _ => ⟨_, τ, hτ, id, id, contDiffAt_id, by simp, rfl, contDiffAt_id, by simp,
        rfl, Filter.Eventually.of_forall fun s => Filter.Eventually.of_forall fun t => ?_⟩
      simp [relGerm]
    · have hσ0 : σ j ≠ 0 := fun h => by simpa [h] using hσ j
      refine fun τ hτ _ => ⟨_, τ, hτ, id, fun t => σ j * t, contDiffAt_id, by simp, rfl,
        contDiffAt_const.mul contDiffAt_id, ?_, mul_zero _,
        Filter.Eventually.of_forall fun s => Filter.Eventually.of_forall fun t => ?_⟩
      · rw [deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
        exact hσ0
      · simp [relGerm, haa]
  refine ⟨key _ _ fun j q => ?_, key _ _ fun j q => rfl⟩
  rw [← mul_assoc, mul_self_eq_one_of_abs_eq_one (hσ j), one_mul]

/-- **The value of a link does not depend on the directions.**  Two collared parametrisations of
one relative framed link, for the directions `δ` and `δ'` of the framed points, have the same
value. -/
theorem isParamValue_eq_of_turned (hp : Fibred.IsSmoothlyFibred o p)
    (hps : Fibred.IsSectioned I (𝓡∂ 2) p s) (hξ : IsFramedPoints I univ ξ) (hδ : ∀ i, |δ i| = 1)
    (hδ' : ∀ i, |δ' i| = 1) (hξ' : IsFramedPoints I univ fun i t => ξ i (δ' i * t))
    (hst : IsStandardEnds s (fun i t => ξ i (δ i * t)) χ)
    (hst' : IsStandardEnds s (fun i t => ξ i (δ' i * t)) χ') (hz : ∀ r, zone χ' r = zone χ r)
    (hχ : ∀ i σ t, collarBand s (χ' i) (σ, t) = collarBand s (χ i) (σ, δ' i * δ i * t))
    {n' m' : ℕ} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W}
    (h : IsRelLinkParam I univ (fun i t => ξ i (δ i * t)) b a)
    (h' : IsRelLinkParam I univ (fun i t => ξ i (δ' i * t)) b' a')
    (hL : bandSet b ∪ arcSet a = bandSet b' ∪ arcSet a') {r r' : ℝ} (hc : IsCollared s χ r a)
    (hc' : IsCollared s χ' r' a') {R : Type*} [CommRing R] {A : Rˣ} {Bd : Set F}
    (hBd : Bd = (𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0})
    {x x' : LoopSkein Surface.BoundsSmoothDisk R A Bd}
    (hx : IsParamValue R A Surface.BoundsSmoothDisk o p χ b a x)
    (hx' : IsParamValue R A Surface.BoundsSmoothDisk o p χ' b' a' x') : x = x' := by
  have hT : ∀ C : Set F, Surface.BoundsSmoothDisk C → Surface.BoundsSmoothDisk C := fun _ h => h
  obtain rfl : Bd = (𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = (fun i t => ξ i (δ' i * t)) i 0} := by
    simpa only [mul_zero] using hBd
  obtain ⟨σ, hσ, hj⟩ := exists_turn hξ hδ hδ' h ⟨n', m', b', a', h', hL⟩
  have h1 := isRelLinkParam_turn hξ hδ h hσ hj
  have hc1 := isCollared_turn hst hδ hχ hc hσ hj
  obtain ⟨y, hy⟩ := exists_isParamValue (R := R) (A := A) hp hps hst' hT h1 hc1
  exact (isParamValue_eq_of_sameGermsOver hp hps hst hst' hz h h1 hc hc1
    (sameGermsOver_turn p b a hσ) hx hy).trans
    (isParamValue_eq_of_eq hp hps hst' hT hξ' h1 h' ((arcSet_turn a hσ).symm ▸ hL) hc1 hc' hy hx')

/-- **A diagram map is injective.**  A linear map from the relative skein module to the module of
link diagrams of the surface is injective when it sends the class of every framing of a smooth
relative multicurve to a power of `-A³` times the class of this multicurve. -/
theorem injective_of_framing (hI : Module.finrank ℝ E = 3)
    (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) (hξ : IsFramedPoints I univ ξ)
    (hst : IsStandardEnds s ξ χ)
    (hsrc : ∀ i, ∃ x₀ : W, s '' (χ i).source ⊆ (chartAt H x₀).source)
    {R : Type*} [CommRing R] {A : Rˣ} {Bd : Set F}
    (hBd : Bd = (𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0})
    (Φ : Directed.RelSkeinModule o univ ξ R A →ₗ[R] LoopSkein Surface.BoundsSmoothDisk R A Bd)
    (hΦ : ∀ (C : Set F) (L : Set W), Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C →
      Directed.IsRelFramingOf I univ ξ L (s '' C) → ∀ D : SurfaceDiagram Bd, D.carrier = C →
        D.crossings = ∅ → ∃ m : ℤ, Φ (Directed.RelSkeinModule.mk o univ ξ R A L) =
          (((-(A ^ 3)) ^ m : Rˣ) : R) • LoopSkein.mk Surface.BoundsSmoothDisk R A D) :
    Function.Injective Φ := by
  subst hBd
  obtain ⟨Q, hQ, hU, hspan⟩ := exists_framings_span_eq_top hI o hE R A hξ hst hsrc
  obtain ⟨v, hv, hvD⟩ := exists_linearIndependent_loopSkein_smoothRelMulticurveClass
    {x : F | ∃ i, s x = ξ i 0} R A
  have hex : ∀ c : {c : Surface.SmoothRelMulticurveClass {x : F | ∃ i, s x = ξ i 0} //
      ∃ C ∈ c, ∃ L, Directed.IsRelFramingOf I univ ξ L (s '' C)},
      ∃ L, ∃ C ∈ c.1, Directed.IsRelFramingOf I univ ξ L (s '' C) := fun c => by
    obtain ⟨C, hC, L, hL⟩ := c.2
    exact ⟨L, C, hC, hL⟩
  choose L hL using hex
  obtain ⟨hli, hsp⟩ := linearIndependent_and_span_of_linearMap Φ hΦ hQ hU hspan Subtype.val L
    Subtype.val_injective hL fun C L' hC hL' =>
      ⟨⟨Surface.SmoothRelMulticurveClass.mk C hC, C, ⟨hC, rfl⟩, L', hL'⟩, hC, rfl⟩
  have hu : ∀ c, ∃ u : Rˣ, Φ (Directed.RelSkeinModule.mk o univ ξ R A (L c)) =
      u • (v ∘ Subtype.val) c := fun c => by
    obtain ⟨C, ⟨hC, hc⟩, hfr⟩ := hL c
    obtain ⟨D, rfl, h0⟩ := SurfaceDiagram.exists_carrier_eq_of_isSmoothRelMulticurve hC
    obtain ⟨m, hm⟩ := hΦ _ (L c) hC hfr D rfl h0
    exact ⟨(-(A ^ 3)) ^ m, by rw [hm, Function.comp_apply, ← hc, hvD D hC h0, Units.smul_def]⟩
  choose u hu using hu
  let b := Module.Basis.mk hli hsp.ge
  have hb : Φ ∘ b = u • (v ∘ Subtype.val) := funext fun c => by
    rw [Function.comp_apply, Module.Basis.mk_apply, hu, Pi.smul_apply']
  have hind : LinearIndependent R (Φ ∘ b) := hb ▸ (hv.comp _ Subtype.val_injective).units_smul u
  refine fun x y hxy => b.repr.injective (hind ?_)
  rwa [← Finsupp.apply_linearCombination, ← Finsupp.apply_linearCombination,
    b.linearCombination_repr, b.linearCombination_repr]

/-- **Framed points in standard position.**  Let `W` be an oriented bundle of intervals over a
surface, with framed points in standard position.  The relative skein modules for all directions of
the framed points embed jointly in the module of link diagrams of the surface: the values of a link
which respects two choices of directions are the same. -/
theorem embedJointly_of_isStandardEnds (hI : Module.finrank ℝ E = 3)
    (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) (hξ : IsFramedPoints I univ ξ)
    (hst : IsStandardEnds s ξ χ)
    (hsrc : ∀ i, ∃ x₀ : W, s '' (χ i).source ⊆ (chartAt H x₀).source)
    (o : Manifold.Orientation I W) (R : Type*) [CommRing R] (A : Rˣ) :
    EmbedJointly I o ξ R A (LoopSkein Surface.BoundsSmoothDisk R A
      ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0})) := by
  classical
  have hp : Fibred.IsSmoothlyFibred o p :=
    Fibred.isSmoothlyFibred_of_isIBundleWithZeroSection hI hE o
  have hps : Fibred.IsSectioned I (𝓡∂ 2) p s := hE.isSectioned
  have hT : ∀ C : Set F, Surface.BoundsSmoothDisk C → Surface.BoundsSmoothDisk C := fun _ h => h
  obtain ⟨Bd, hBd⟩ : ∃ Bd, Bd = (𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0} := ⟨_, rfl⟩
  rw [← hBd]
  have hBd' : ∀ δ : Fin k → ℝ, Bd = (𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i (δ i * 0)} :=
    fun δ => by simpa only [mul_zero] using hBd
  -- the charts for all directions
  have : Nonempty (Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)) := ⟨χ⟩
  choose! χ' hst' hsrc' hz' hcol' using fun (δ : Fin k → ℝ) (hδ : ∀ i, |δ i| = 1) =>
    exists_isStandardEnds_turned hst hδ
  have hχ : ∀ δ δ' : Fin k → ℝ, (∀ i, |δ i| = 1) → (∀ i, |δ' i| = 1) → ∀ i σ t,
      collarBand s (χ' δ' i) (σ, t) = collarBand s (χ' δ i) (σ, δ' i * δ i * t) := by
    intro δ δ' hδ hδ' i σ t
    rw [hcol' δ hδ, hcol' δ' hδ', ← mul_assoc, mul_comm (δ' i) (δ i), ← mul_assoc,
      mul_self_eq_one_of_abs_eq_one (hδ i), one_mul]
  -- the common values
  let V : Set W → LoopSkein Surface.BoundsSmoothDisk R A Bd := fun L =>
    if h : ∃ (x : LoopSkein Surface.BoundsSmoothDisk R A Bd) (δ : Fin k → ℝ) (n m : ℕ)
      (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (r : ℝ), (∀ i, |δ i| = 1) ∧
      IsRelLinkParam I univ (fun i t => ξ i (δ i * t)) b a ∧ IsCollared s (χ' δ) r a ∧
      L = bandSet b ∪ arcSet a ∧ IsParamValue R A Surface.BoundsSmoothDisk o p (χ' δ) b a x then
      h.choose else 0
  have hV : ∀ δ : Fin k → ℝ, (∀ i, |δ i| = 1) → ∀ (r : ℝ) (n m : ℕ) (b : Fin n → ℝ × ℝ → W)
      (a : Fin m → ℝ × ℝ → W), IsRelLinkParam I univ (fun i t => ξ i (δ i * t)) b a →
      IsCollared s (χ' δ) r a →
      IsRelLinkValue I R A Surface.BoundsSmoothDisk o p s (fun i t => ξ i (δ i * t)) (χ' δ)
        (bandSet b ∪ arcSet a) (V (bandSet b ∪ arcSet a)) := by
    intro δ hδ r n m b a h hc n' m' b' a' r' h' hc' hL
    have hex : ∀ {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} {r : ℝ},
        IsRelLinkParam I univ (fun i t => ξ i (δ i * t)) b a → IsCollared s (χ' δ) r a →
        ∃ x : LoopSkein Surface.BoundsSmoothDisk R A Bd,
          IsParamValue R A Surface.BoundsSmoothDisk o p (χ' δ) b a x := fun h hc => by
      rw [hBd' δ]
      exact exists_isParamValue hp hps (hst' δ hδ) hT h hc
    obtain ⟨x, hx⟩ := hex h hc
    have hVx : ∃ (x : LoopSkein Surface.BoundsSmoothDisk R A Bd) (δ : Fin k → ℝ) (n m : ℕ)
        (b' : Fin n → ℝ × ℝ → W) (a' : Fin m → ℝ × ℝ → W) (r : ℝ), (∀ i, |δ i| = 1) ∧
        IsRelLinkParam I univ (fun i t => ξ i (δ i * t)) b' a' ∧ IsCollared s (χ' δ) r a' ∧
        bandSet b ∪ arcSet a = bandSet b' ∪ arcSet a' ∧
        IsParamValue R A Surface.BoundsSmoothDisk o p (χ' δ) b' a' x :=
      ⟨x, δ, n, m, b, a, r, hδ, h, hc, rfl, hx⟩
    obtain ⟨δ₁, n₁, m₁, b₁, a₁, r₁, hδ₁, h₁, hc₁, hL₁, hx₁⟩ := hVx.choose_spec
    obtain ⟨y, hy⟩ := hex h' hc'
    have key := isParamValue_eq_of_turned hp hps hξ hδ₁ hδ (isFramedPoints_turn hξ hδ)
      (hst' δ₁ hδ₁) (hst' δ hδ) (fun r => (hz' δ hδ r).trans (hz' δ₁ hδ₁ r).symm)
      (hχ δ₁ δ hδ₁ hδ) h₁ h' (hL₁.symm.trans hL) hc₁ hc' hBd hx₁ hy
    have hVeq : V (bandSet b ∪ arcSet a) = hVx.choose := dif_pos hVx
    rw [hVeq, key]
    exact hy
  -- the diagram maps for all directions
  have hΦ : ∀ δ : Fin k → ℝ, ∃ Φ : Directed.RelSkeinModule o univ
      (fun i t => ξ i (δ i * t)) R A →ₗ[R] LoopSkein Surface.BoundsSmoothDisk R A Bd,
      (∀ i, |δ i| = 1) → Function.Injective Φ ∧
      ∀ (r : ℝ) (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
        IsRelLinkParam I univ (fun i t => ξ i (δ i * t)) b a → IsCollared s (χ' δ) r a →
        Φ (Directed.RelSkeinModule.mk o univ _ R A (bandSet b ∪ arcSet a)) =
          V (bandSet b ∪ arcSet a) := by
    intro δ
    by_cases hδ : ∀ i, |δ i| = 1
    · have hsrc₁ : ∀ i, ∃ x₀ : W, s '' (χ' δ i).source ⊆ (chartAt H x₀).source := fun i => by
        rw [hsrc' δ hδ]
        exact hsrc i
      obtain ⟨Φ, hΦ, hΦ'⟩ := exists_linearMap_of_isRelLinkValue hI hE (isFramedPoints_turn hξ hδ)
        (hst' δ hδ) hsrc₁ o (hBd' δ) V (hV δ hδ)
      exact ⟨Φ, fun _ => ⟨injective_of_framing hI hE (isFramedPoints_turn hξ hδ) (hst' δ hδ) hsrc₁
        (hBd' δ) Φ hΦ', hΦ⟩⟩
    · exact ⟨0, fun h => absurd h hδ⟩
  choose Φ hΦ using hΦ
  refine ⟨Φ, fun δ hδ => (hΦ δ hδ).1, fun δ δ' hδ hδ' L hL hL' => ?_⟩
  -- a collared link in the isotopy class
  obtain ⟨n, m, b, a, h, rfl⟩ := hL
  have hsrc₁ : ∀ i, ∃ x₀ : W, s '' (χ' δ i).source ⊆ (chartAt H x₀).source := fun i => by
    rw [hsrc' δ hδ]
    exact hsrc i
  obtain ⟨r, a', hfam, ha', hc⟩ := exists_family_isCollared hE (isFramedPoints_turn hξ hδ)
    (hst' δ hδ) hsrc₁ h
  have hiso := hfam.relBandIsotopic
  rw [arcSet_congr ha'] at hiso
  have hiso' := relBandIsotopic_of_isRelLink hξ hδ hδ' hiso hL'
  have h1 := hfam.2.2 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨σ, hσ, hj⟩ := exists_turn hξ hδ hδ' h1 hiso'.isRelLink_snd
  have e := (hΦ δ' hδ').2 r n m b _ (isRelLinkParam_turn hξ hδ h1 hσ hj)
    (isCollared_turn (hst' δ hδ) hδ (hχ δ δ' hδ hδ') hc hσ hj)
  rw [arcSet_turn _ hσ] at e
  rw [Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ _ R A hiso,
    Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ _ R A hiso',
    (hΦ δ hδ).2 r n m b _ h1 hc, e]

/-- **The relative skein modules of a bundle of intervals for all directions.**  Let `W` be an
oriented bundle of intervals over a surface every component of which meets the boundary.  The
relative skein modules for all directions of any framed points on the boundary of `W` embed jointly
in one module. -/
theorem exists_embedJointly (hI : Module.finrank ℝ E = 3) (o : Manifold.Orientation I W)
    (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hF : ∀ x : F, ∃ y ∈ connectedComponent x, y ∈ (𝓡∂ 2).boundary F) (R : Type*) [CommRing R]
    (A : Rˣ) (hξ : IsFramedPoints I univ ξ) :
    ∃ Bd : Set F, EmbedJointly I o ξ R A (LoopSkein Surface.BoundsSmoothDisk R A Bd) := by
  have hr : Equivalence fun ξ ξ' : Fin k → ℝ → W => ∀ Bd : Set F,
      EmbedJointly I o ξ R A (LoopSkein Surface.BoundsSmoothDisk R A Bd) ↔
        EmbedJointly I o ξ' R A (LoopSkein Surface.BoundsSmoothDisk R A Bd) :=
    ⟨fun _ _ => Iff.rfl, fun h Bd => (h Bd).symm, fun h h' Bd => (h Bd).trans (h' Bd)⟩
  have hsub : ∀ ξ : Fin k → ℝ → W, IsFramedPoints I univ ξ → ∀ i φ, IsSubArcParam φ →
      ∀ Bd : Set F, EmbedJointly I o ξ R A (LoopSkein Surface.BoundsSmoothDisk R A Bd) ↔
        EmbedJointly I o (Function.update ξ i (ξ i ∘ φ)) R A
          (LoopSkein Surface.BoundsSmoothDisk R A Bd) :=
    fun ξ hξ i φ hφ Bd => embedJointly_subArc_iff hξ i hφ
  obtain ⟨ξ₁, hξ₁, hb, h₁⟩ := exists_standard_of_subArc_rel hE hF hr hsub (fun ξ ξ' hξ h Bd =>
    ⟨fun h' => h'.of_eqOn (hξ.congr_univ fun i => (h i).symm) fun i => (h i).symm,
      fun h' => h'.of_eqOn hξ h⟩) hξ
  obtain ⟨ε, χ, hε, hξ₂, hst, hsrc⟩ := exists_isStandardEnds_shrink hE hξ₁ hb
  obtain ⟨-, h₂⟩ := rel_mul_of_subArc hr hsub hξ₁ hε
  exact ⟨_, (h₁ _).2 ((h₂ _).2 (embedJointly_of_isStandardEnds hI hE hξ₂ hst
    (fun i => ⟨_, hsrc i⟩) o R A))⟩

end Value

end FurtherNotions.LinkDirections
