/-
Fillings by singular solid tori are orbifolds of links.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RegularLift
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FramedTwisted
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Twisted
import Canon.Lemmas.FurtherProofs.TightWeb.HopfCollar
import Canon.Lemmas.FurtherProofs.WebHomology.GluedOrbifold
import Canon.Lemmas.FurtherProofs.WebHomology.HopfBifold

/-!
# Fillings as orbifolds of links

Solid tori are glued to a part of a three-manifold, and they are parts of the three-sphere with a
Hopf link.  The result is an orbifold with the angle `π` along the cores of the solid tori.

## Main results

* `FurtherProofs.TightWeb.IsHopfFilling.isOver`: the frames belong to the orientation.
* `FurtherProofs.TightWeb.IsHopfFilling.isBifold`: the angle is `π` along the cores.
* `FurtherProofs.TightWeb.IsHopfFilling.isTwistedAt`: the bundle is twisted there.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs

open Orbifold Orbifold.OrbifoldSpace

namespace Orbifold.MetricFrame

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [I'.Boundaryless] [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {j : OpenPartialHomeomorph X' X}

/-- Maps which keep the orientation of the frames lift near each point over a given one. -/
private theorem IsPositive.exists_lift (h : T'.IsPositive T j) {y : Cover I' X'}
    (hy : proj y ∈ j.source) : ∃ d : OpenPartialHomeomorph (Cover I' X') (Cover I X),
      y ∈ d.source ∧ T'.cover.IsPositive T.cover d ∧
        ∀ z ∈ d.source, proj (d z) = j (proj z) ∧ (d z ∈ regular ↔ z ∈ regular) := by
  obtain ⟨e, he, hp⟩ := h _ hy
  set b := base y
  have hb : lift (proj y) ∈ (move b).source := lift_mem_source y
  have hb' : move b (lift (proj y)) = y := move_base y
  have hbs : (move b).symm y = lift (proj y) := by rw [← hb', (move b).left_inv hb, hb']
  refine ⟨(move b).symm.trans e, ⟨hb' ▸ (move b).map_source hb, ?_⟩,
    (((MetricBundle.trivial T' ℝ).isIdentificationOn_move b).isIsometry
      dense_regular).isPositive.symm.trans hp, fun z hz => ⟨?_, ?_⟩⟩
  · show (move b).symm y ∈ e.source
    rw [hbs]
    exact he.lift_mem_source
  · have h1 := proj_move b ((move b).map_target hz.1)
    rw [(move b).right_inv hz.1] at h1
    exact (he.proj_apply hz.2).trans (congrArg j h1.symm)
  · have h1 := move_mem_regular_iff b ((move b).map_target hz.1)
    rw [(move b).right_inv hz.1] at h1
    exact (he.mem_regular_iff hz.2).trans h1.symm

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [OrbifoldSpace I N]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {T : MetricFrame I N n} {S : InstantonKnot.MetricFrame I Q n}
  {g : OpenPartialHomeomorph (Cover I N) Q} {y : Cover I N} {o : Manifold.Orientation I N}
  {o' : Manifold.Orientation I M} {p : Q → M} {q : N → M}

/-- The frames of an orbifold are positive if those of another manifold are. -/
private theorem frameSign_eq_one (hn : finrank ℝ E = n) (hg : T.cover.IsPositive S g)
    (hy : y ∈ g.source) (hpr : MDifferentiableAt I I (proj : Cover I N → N) y)
    (hp : MDifferentiableAt I I p (g y)) (hq : MDifferentiableAt I I q (proj y))
    (ho : o.PreservesAt o' q (proj y)) (h : ∀ᶠ z in 𝓝 y, q (proj z) = p (g z))
    (h1 : Manifold.frameSign (o'.toFun (p (g y)))
      (fun i => mfderiv I I p (g y) (S.frame (Fin.cast hn i) (g y))) = 1) :
    Manifold.frameSign (o.toFun (proj y))
      (fun i => mfderiv I I proj y (T.cover.frame (Fin.cast hn i) y)) = 1 := by
  subst hn
  obtain ⟨B, hB, h2⟩ := hg.exists_matrix _ hy
  let w : Fin (finrank ℝ E) → E := fun i => mfderiv I I p (g y) (S.frame i (g y))
  let v : Fin (finrank ℝ E) → E := fun i => mfderiv I I proj y (T.cover.frame i y)
  have h3 : Manifold.frameSign (V := E) (o'.toFun (q (proj y))) w = 1 :=
    (congrArg (fun z => Manifold.frameSign (V := E) (o'.toFun z) w) h.self_of_nhds).trans h1
  have h4 (i : Fin (finrank ℝ E)) : mfderiv I I q (proj y) (v i) = ∑ l, B i l • w l := by
    have e1 := mfderiv_comp y hq hpr
    have e2 := mfderiv_comp y hp
      ((hg.contMDiffOn.contMDiffAt (g.open_source.mem_nhds hy)).mdifferentiableAt (by simp))
    have e3 : (mfderiv I I (q ∘ proj) y : E →L[ℝ] E) = mfderiv I I (p ∘ g) y :=
      Filter.EventuallyEq.mfderiv_eq h
    refine (congrArg (fun L : E →L[ℝ] E => L (T.cover.frame i y))
      (e1.symm.trans (e3.trans e2))).trans ?_
    refine (congrArg (mfderiv I I p (g y)) (h2 i)).trans ?_
    exact (map_sum (mfderiv I I p (g y)) _ _).trans
      (Finset.sum_congr rfl fun l _ => map_smul (mfderiv I I p (g y)) _ _)
  exact (Manifold.frameSign_mfderiv_of_preservesAt ho rfl v).symm.trans
    ((congrArg (Manifold.frameSign (V := E) (o'.toFun (q (proj y)))) (funext h4)).trans
      (InstantonKnot.frameSign_sum_smul h3 hB))

end Orbifold.MetricFrame


namespace TightWeb

open Orbifold

private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Two manifolds look the same near two points. -/
private theorem exists_isLocalDiffeomorphAt {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] (w : M) (u : M') :
    ∃ g : M → M', g w = u ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g w := by
  let c := chartAt (EuclideanSpace ℝ (Fin 3)) w
  let c' := chartAt (EuclideanSpace ℝ (Fin 3)) u
  let e := c.trans ((Homeomorph.addRight (c' u - c w)).toOpenPartialHomeomorph.trans c'.symm)
  have hw : w ∈ e.source := by
    refine ⟨mem_chart_source _ w, mem_univ _, ?_⟩
    show c w + (c' u - c w) ∈ c'.target
    rw [add_sub_cancel]
    exact c'.map_source (mem_chart_source _ u)
  have h (v : EuclideanSpace ℝ (Fin 3)) : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (· + v) univ :=
    (contDiff_id.add contDiff_const).contMDiff.contMDiffOn
  refine ⟨e, ?_, Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn e ?_ ?_ hw⟩
  · show c'.symm (c w + (c' u - c w)) = u
    rw [add_sub_cancel]
    exact c'.left_inv (mem_chart_source _ u)
  · exact (contMDiffOn_chart_symm.comp' (h _)).comp' contMDiffOn_chart
  · exact contMDiffOn_chart_symm.comp' ((h _).comp' contMDiffOn_chart)

/-- Orbifolds over three-manifolds look the same near regular points. -/
private theorem exists_isLocalDiffeomorphAt_of_mem_regular {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [OrbifoldSpace (𝓡 3) M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [OrbifoldSpace (𝓡 3) M'] {w : Cover (𝓡 3) M}
    (hw : w ∈ regular) (hpw : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ proj w) {u : Cover (𝓡 3) M'}
    (hu : u ∈ regular) (hpu : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ proj u) :
    ∃ q : M → M', q (proj w) = proj u ∧
      OrbifoldSpace.IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) q (proj w) ∧
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ q (proj w) ∧ ∀ᶠ z in 𝓝 (proj w),
        z ∈ proj '' (regular : Set (Cover (𝓡 3) M)) ∧
          q z ∈ proj '' (regular : Set (Cover (𝓡 3) M')) := by
  obtain ⟨f, hfw, hf⟩ := exists_isLocalDiffeomorphAt w u
  have h1 : hpw.localInverse (proj w) = w := hpw.localInverse_eventuallyEq_left.self_of_nhds
  have h2 : Tendsto hpw.localInverse (𝓝 (proj w)) (𝓝 w) := by
    have h2 := hpw.localInverse_contMDiffAt.continuousAt
    rwa [ContinuousAt, h1] at h2
  have h3 : ∀ᶠ v in 𝓝 w, v ∈ regular ∧ f v ∈ regular :=
    (isOpen_regular.eventually_mem hw).and (hf.contMDiffAt.continuousAt.eventually_mem
      (isOpen_regular.mem_nhds (hfw.symm ▸ hu)))
  have h4 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (proj ∘ f) w := hf.comp (𝓡 3) M' (hfw.symm ▸ hpu)
  have hq : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (proj ∘ f ∘ hpw.localInverse) (proj w) :=
    hpw.localInverse_isLocalDiffeomorphAt.comp (𝓡 3) M' (h1.symm ▸ h4)
  refine ⟨_, ?_, ?_, hq, ?_⟩
  · rw [comp_apply, comp_apply, h1, hfw]
  · obtain ⟨Φ, hΦ, hqΦ⟩ := hq
    obtain ⟨e, he⟩ := exists_isLift_proj (j := Φ.toOpenPartialHomeomorph) hΦ hf <| by
      filter_upwards [h3, hpw.localInverse_eventuallyEq_left,
        continuous_proj.continuousAt.eventually_mem (Φ.open_source.mem_nhds hΦ)] with v h5 h6 h7
      exact ⟨(congrArg (fun v => proj (f v)) h6.symm).trans (hqΦ h7), iff_of_true h5.2 h5.1⟩
    exact he.isLocalDiffeomorphAt.congr_of_eventuallyEq
      (hqΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hΦ))
  · filter_upwards [hpw.localInverse_eventuallyEq_right, h2.eventually h3] with z h5 h6
      using ⟨⟨_, h6.1, h5⟩, _, h6.2, rfl⟩

/-- The cores of the tubes are the circles of the Hopf link. -/
private theorem sphereMap_hopfTube {s : Bool} {p : Circle × ℂ} :
    (sphereMap (hopfTube s p)).1 = 0 ∨ (sphereMap (hopfTube s p)).2 = 0 ↔ p.2 = 0 := by
  have h1 : 0 < 1 + ‖p.2‖ ^ 2 := by positivity
  have h2 : (√(1 + ‖p.2‖ ^ 2))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 h1).ne'
  have h3 := p.1.coe_ne_zero
  rw [Ne, Complex.ext_iff] at h3
  cases s <;> simp_all [hopfTube, sphereMap, Complex.ext_iff]

variable {N Z ι μ : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {oN : Manifold.Orientation (𝓡 3) N} {oZ : Manifold.Orientation (𝓡 3) Z}
  {U : ι → (Circle × Circle) × ℝ → Z} {V : μ → Circle × ℂ → N} {j : N → Z} {m : μ → ι × Bool}

namespace IsTorusCut

variable (hV : IsTorusCut oN oZ V j U m) {k : μ} {t : N → S3}
  (ht : ∀ p, ‖p.2‖ < 2 → t (V k p) = hopfTube (m k).2 p)
include hV ht

/-- The solid tori in the three-sphere. -/
theorem isLocalDiffeomorphAt_of_eq {p : Circle × ℂ} (hp : ‖p.2‖ < 2) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ t (V k p) :=
  Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hV.isLocalDiffeomorph_tube k p)
    (isLocalDiffeomorph_hopfTube _ p) <| by
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp] with q hq
        using ht q hq

private theorem preservesAt_of_eq {p : Circle × ℂ} (hp : ‖p.2‖ < 2) :
    oN.PreservesAt (Manifold.sphereOrientation 3) t (V k p) := by
  let q₀ : Circle × ℂ := (1, (3 / 2 : ℝ) * (1 : Circle))
  have h0 : ‖q₀.2‖ = 3 / 2 := by simp [q₀]
  let ψ : S3 → Z := extend hopfCollar (U (m k).1) fun _ => j (V k q₀)
  have hψ (g) : ψ (hopfCollar g) = U (m k).1 g := injective_hopfCollar.extend_apply _ _ _
  have h1 {q : Circle × ℂ} (hq : 1 < ‖q.2‖) (hq' : ‖q.2‖ < 2) : ∃ g, t (V k q) = hopfCollar g ∧
      j (V k q) = U (m k).1 g := by
    obtain ⟨a, w⟩ := q
    obtain ⟨b, hb⟩ : ∃ b : Circle, w = ‖w‖ * b :=
      ⟨Circle.exp w.arg, by rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩
    exact ⟨_, (ht _ hq').trans ((congrArg (fun w => hopfTube (m k).2 (a, w)) hb).trans
      (hopfTube_mul _ a b (one_pos.trans hq))),
      (congrArg (fun w => j (V k (a, w))) hb).trans (hV.apply_tube k a b _ hq hq')⟩
  have h2 : 1 < ‖q₀.2‖ := by rw [h0]; norm_num
  have h3 : ‖q₀.2‖ < 2 := by rw [h0]; norm_num
  obtain ⟨g, hg, hg'⟩ := h1 h2 h3
  have hD : V k q₀ ∉ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1} := fun h => by
    obtain ⟨l, q, hq, h⟩ := mem_iUnion.1 h
    obtain rfl : l = k := by
      by_contra hl
      exact disjoint_left.1 (hV.disjoint_tube hl) ⟨q, rfl⟩ ⟨q₀, h.symm⟩
    exact h2.not_ge ((hV.isOpenEmbedding_tube l).injective h ▸ hq)
  have h4 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ (hopfCollar g) :=
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorph_hopfCollar g)
      (hV.isLocalDiffeomorph _ g) (.of_forall hψ)
  have h5 : (Manifold.sphereOrientation 3).PreservesAt oZ ψ (hopfCollar g) :=
    (preserves_hopfCollar g).of_comp_right
      ((hV.preserves _ g).congr_of_eventuallyEq (.of_forall fun g => (hψ g).symm))
      (h4.mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_hopfCollar g).mdifferentiableAt (by simp))
  have h6 : j =ᶠ[𝓝 (V k q₀)] ψ ∘ t := by
    have h7 : IsOpen {q : Circle × ℂ | 1 < ‖q.2‖ ∧ ‖q.2‖ < 2} :=
      (isOpen_lt continuous_const continuous_snd.norm).inter
        (isOpen_lt continuous_snd.norm continuous_const)
    filter_upwards [((hV.isOpenEmbedding_tube k).isOpenMap _ h7).mem_nhds
      (mem_image_of_mem _ ⟨h2, h3⟩)]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨g, hg, hg'⟩ := h1 hq.1 hq.2
    rw [comp_apply, hg, hψ, hg']
  have h7 : oN.PreservesAt (Manifold.sphereOrientation 3) t (V k q₀) :=
    Manifold.Orientation.PreservesAt.of_comp_left (hg ▸ h5)
      ((hV.preservesAt _ hD).congr_of_eventuallyEq h6)
      (hg ▸ h4.mdifferentiableAt (by simp))
      ((hV.isLocalDiffeomorphAt_of_eq ht h3).mdifferentiableAt (by simp))
  have h8 : IsPreconnected (V k '' {p | ‖p.2‖ < 2}) := by
    refine IsPreconnected.image ?_ _ (hV.isOpenEmbedding_tube k).continuous.continuousOn
    have h9 : {p : Circle × ℂ | ‖p.2‖ < 2} = univ ×ˢ Metric.ball 0 2 := by
      ext p
      simp
    rw [h9]
    exact isPreconnected_univ.prod (convex_ball _ _).isPreconnected
  refine h7.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) h8 ?_
    (mem_image_of_mem _ h3) (mem_image_of_mem _ hp)
  rintro _ ⟨q, hq, rfl⟩
  exact hV.isLocalDiffeomorphAt_of_eq ht hq

end IsTorusCut

variable [OrbifoldSpace (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)]
  {T₀ : MetricFrame (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3}
  {F₀ : QuaternionBundle T₀} {P : Z → Matrix (Fin 2) (Fin 2) ℂ} {Y : Type} [TopologicalSpace Y]
  [OrbifoldSpace (𝓡 3) Y] {T : MetricFrame (𝓡 3) Y 3} {F : QuaternionBundle T} {a : Z → Y}
  {b : ι → OpenPartialHomeomorph (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) Y}
  {u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Circle × Circle) Y} [OrbifoldSpace (𝓡 3) N]
  {TN : MetricFrame (𝓡 3) N 3} {FN : QuaternionBundle TN}
  {U₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

namespace IsHopfFilling

variable (h : IsHopfFilling F₀ F a V j m FN)
include h

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- Outside the solid tori the orbifold is a part of the manifold `Z`. -/
private theorem exists_isPositive (hY : IsHopfSum F₀ oZ P U F a b u) {y : Cover (𝓡 3) N}
    (hy : proj y ∉ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1}) :
    ∃ (TZ : InstantonKnot.MetricFrame (𝓡 3) Z 3) (g : OpenPartialHomeomorph (Cover (𝓡 3) N) Z),
      TZ.IsOriented oZ ∧ y ∈ g.source ∧ TN.cover.IsPositive TZ g ∧
        (∀ᶠ z in 𝓝 y, j (proj z) = g z) ∧ (IsSharp (𝓡 3) Y → y ∈ regular) := by
  obtain ⟨TZ, FZ, hTZ, -, hw⟩ := hY.isWindow
  obtain ⟨J, hJ, hJ', hF⟩ := h.agreesAt hy
  obtain ⟨d, hd, hdp, hdz⟩ := hF.isPositive.exists_lift hJ
  have h1 : proj (d y) = a (j (proj y)) := (hdz y hd).1.trans hJ'.self_of_nhds
  obtain ⟨σ, hσ, hσy, hσa, hσF⟩ := hw.exists_sheet h1
  have h2 : d y ∈ σ.target := hσy ▸ σ.map_source hσ
  refine ⟨TZ, d.trans σ.symm, hTZ, ⟨hd, h2⟩, hdp.trans hσF.isIsometry.isPositive.symm, ?_,
    fun hs => (hdz y hd).2.1 (hs _ ⟨σ.target, σ.open_target.mem_nhds h2, fun v hv w hw' e => ?_⟩)⟩
  · filter_upwards [(d.trans σ.symm).open_source.mem_nhds ⟨hd, h2⟩,
      continuous_proj.continuousAt.eventually hJ'] with z hz hz'
    have h3 : d z ∈ σ.target := hz.2
    refine hw.isOpenEmbedding.injective ?_
    show a (j (proj z)) = a (σ.symm (d z))
    rw [← hσa _ (σ.map_target h3), σ.right_inv h3, (hdz z hz.1).1, hz']
  · rw [← σ.right_inv hv, ← σ.right_inv hw', hσa _ (σ.map_target hv), hσa _ (σ.map_target hw')] at e
    rw [← σ.right_inv hv, ← σ.right_inv hw', hw.isOpenEmbedding.injective e]

/-- Near the solid tori the orbifold is a part of the three-sphere. -/
private theorem exists_tube_lift (hV : IsTorusCut oN oZ V j U m) {y : Cover (𝓡 3) N}
    (hy : proj y ∈ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1}) :
    ∃ (t : OpenPartialHomeomorph N S3)
      (d : OpenPartialHomeomorph (Cover (𝓡 3) N) (Cover (𝓡 3) S3)),
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ t (proj y) ∧
        oN.PreservesAt (Manifold.sphereOrientation 3) t (proj y) ∧ y ∈ d.source ∧
        TN.cover.IsPositive T₀.cover d ∧
        ∀ z ∈ d.source, t (proj z) = proj (d z) ∧ (d z ∈ regular ↔ z ∈ regular) := by
  obtain ⟨k, p, hp, hpy⟩ := mem_iUnion.1 hy
  replace hp : ‖p.2‖ < 2 := lt_of_le_of_lt hp one_lt_two
  obtain ⟨t, ht, ht', hF⟩ := h.exists_tube k
  have hyt : proj y ∈ t.source := by
    rw [ht, ← hpy]
    exact mem_image_of_mem _ hp
  obtain ⟨d, hd, hdp, hdz⟩ := hF.isPositive.exists_lift hyt
  exact ⟨t, d, hpy ▸ hV.isLocalDiffeomorphAt_of_eq ht' hp, hpy ▸ hV.preservesAt_of_eq ht' hp, hd,
    hdp, fun z hz => ⟨(hdz z hz).1.symm, (hdz z hz).2⟩⟩

/-- The projection of the orbifold is smooth. -/
private theorem contMDiffAt_proj (h₀ : IsHopfSphere F₀ U₀) (hY : IsHopfSum F₀ oZ P U F a b u)
    (hV : IsTorusCut oN oZ V j U m) (y : Cover (𝓡 3) N) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ proj y := by
  by_cases hy : proj y ∈ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1}
  · obtain ⟨t, d, ht, -, hd, hdp, hdz⟩ := h.exists_tube_lift hV hy
    refine (ht.contMDiffAt_comp_iff_left continuous_proj.continuousAt).1
      ((h₀.isHopfOver.isHopfSpace.contMDiff_proj.contMDiffAt.comp y (hdp.contMDiffOn.contMDiffAt
        (d.open_source.mem_nhds hd))).congr_of_eventuallyEq ?_)
    filter_upwards [d.open_source.mem_nhds hd] with z hz using (hdz z hz).1
  · obtain ⟨TZ, g, -, hg, hgp, hgz, -⟩ := h.exists_isPositive hY hy
    exact ((hV.isLocalDiffeomorphAt _ hy).contMDiffAt_comp_iff_left
      continuous_proj.continuousAt).1 ((hgp.contMDiffOn.contMDiffAt
        (g.open_source.mem_nhds hg)).congr_of_eventuallyEq hgz)

/-- The frames of a filling belong to the orientation of the manifold. -/
theorem isOver (h₀ : IsHopfSphere F₀ U₀) (hY : IsHopfSum F₀ oZ P U F a b u)
    (hV : IsTorusCut oN oZ V j U m) : TN.IsOver oN := by
  obtain ⟨hn, h1⟩ := h₀.isHopfOver.isOver
  refine ⟨hn, fun y hy => ?_⟩
  have hp := (h.contMDiffAt_proj h₀ hY hV y).mdifferentiableAt (by simp)
  by_cases hyD : proj y ∈ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1}
  · obtain ⟨t, d, ht, hto, hd, hdp, hdz⟩ := h.exists_tube_lift hV hyD
    refine MetricFrame.frameSign_eq_one hn hdp hd hp
      (h₀.isHopfOver.isHopfSpace.contMDiff_proj.mdifferentiableAt (by simp))
      (ht.mdifferentiableAt (by simp)) hto ?_ (h1 _ ((hdz y hd).2.2 hy))
    filter_upwards [d.open_source.mem_nhds hd] with z hz using (hdz z hz).1
  · obtain ⟨TZ, g, ⟨_, hTZ⟩, hg, hgp, hgz, -⟩ := h.exists_isPositive hY hyD
    refine MetricFrame.frameSign_eq_one (p := id) hn hgp hg hp mdifferentiableAt_id
      ((hV.isLocalDiffeomorphAt _ hyD).mdifferentiableAt (by simp)) (hV.preservesAt _ hyD) hgz ?_
    rw [mfderiv_id]
    exact hTZ _

/-- **A filling is an orbifold** with the angle `π` along the cores of the solid tori. -/
theorem isBifold (h₀ : IsHopfSphere F₀ U₀) (hY : IsHopfSum F₀ oZ P U F a b u)
    (hV : IsTorusCut oN oZ V j U m) (hs : IsSharp (𝓡 3) Y) :
    WebHomology.IsBifold (⋃ k, range fun c => V k (c, 0)) ∅ := by
  have hB := h₀.isHopfOver.isHopfSpace.isBifold h₀.isHopfOver.isHopfMap
  refine hB.of_isLocalDiffeomorphAt fun x => ?_
  by_cases hx : x ∈ ⋃ k, V k '' {p | ‖p.2‖ ≤ 1}
  · obtain ⟨k, p, hp, rfl⟩ := mem_iUnion.1 hx
    replace hp : ‖p.2‖ < 2 := lt_of_le_of_lt hp one_lt_two
    obtain ⟨t, ht, ht', hF⟩ := h.exists_tube k
    have hxt : V k p ∈ t.source := ht ▸ mem_image_of_mem _ hp
    refine ⟨t.symm, t (V k p), t.left_inv hxt, ?_, ?_, ?_⟩
    · obtain ⟨e, he, -⟩ := hF.isPositive.symm _ (t.map_source hxt)
      exact he.isLocalDiffeomorphAt
    · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
        (hV.isLocalDiffeomorphAt_of_eq ht' hp)
        ((Diffeomorph.refl (𝓡 3) N ∞).isLocalDiffeomorph _) ?_
      filter_upwards [t.open_source.mem_nhds hxt] with z hz using t.left_inv hz
    · filter_upwards [t.open_target.mem_nhds (t.map_source hxt)] with z hz
      have h1 := t.map_target hz
      rw [ht] at h1
      obtain ⟨q, hq, hqz⟩ := h1
      have h2 : z = hopfTube (m k).2 q := by rw [← ht' q hq, hqz, t.right_inv hz]
      refine ⟨?_, .rfl⟩
      rw [← hqz, h2, sphereMap_hopfTube]
      refine ⟨fun h3 => ?_, fun h3 => mem_iUnion_of_mem k ⟨q.1, congrArg (V k)
        (Prod.ext rfl h3.symm)⟩⟩
      obtain ⟨l, c, h4⟩ := mem_iUnion.1 h3
      obtain rfl : l = k := by
        by_contra hl
        exact disjoint_left.1 (hV.disjoint_tube hl) ⟨_, rfl⟩ ⟨q, h4.symm⟩
      rw [← (hV.isOpenEmbedding_tube l).injective h4]
  · rw [← proj_lift (I := 𝓡 3) x] at hx ⊢
    obtain ⟨TZ, g, -, hg, hgp, hgz, hr⟩ := h.exists_isPositive hY hx
    have hj := hV.isLocalDiffeomorphAt _ hx
    have hp : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ proj (lift x : Cover (𝓡 3) N) := by
      have h1 := Manifold.isLocalDiffeomorphAt_of_symm_contMDiffOn g hgp.contMDiffOn
        hgp.contMDiffOn_symm hg
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (h1.comp (𝓡 3) N
        (hgz.self_of_nhds ▸ hj.localInverse_isLocalDiffeomorphAt)) ?_
      filter_upwards [hgz, continuous_proj.continuousAt.eventually
        hj.localInverse_eventuallyEq_left] with z hz hz'
      exact (congrArg hj.localInverse hz.symm).trans hz'
    have : Nonempty (Cover (𝓡 3) S3) := ⟨lift (hopfTube true (1, 0))⟩
    obtain ⟨w, hw⟩ := (dense_regular (I := 𝓡 3) (X := S3)).nonempty
    obtain ⟨q, h1, h2, h3, h4⟩ := exists_isLocalDiffeomorphAt_of_mem_regular hw
      (hB.isLocalDiffeomorphAt ((hB.mem_regular_iff w).1 hw)) (hr hs) hp
    refine ⟨q, _, h1, h2, h3, h4.mono ?_⟩
    rintro _ ⟨⟨v, hv, rfl⟩, v', hv', hqv⟩
    refine ⟨iff_of_false (fun h5 => ?_) ((hB.mem_regular_iff _).1 hv), .rfl⟩
    obtain ⟨k, c, hc⟩ := mem_iUnion.1 h5
    replace hc : V k (c, 0) = proj v' := hc.trans hqv.symm
    have h6 : ‖((c, 0) : Circle × ℂ).2‖ < 2 := by simp
    obtain ⟨t, ht, ht', hF⟩ := h.exists_tube k
    obtain ⟨d, hd, -, hdz⟩ := hF.isPositive.exists_lift (y := v') <| by
      rw [ht, ← hc]
      exact mem_image_of_mem _ h6
    refine (hB.mem_regular_iff _).1 ((hdz _ hd).2.2 hv') ?_
    rw [(hdz _ hd).1, ← hc, ht' _ h6]
    exact sphereMap_hopfTube.2 rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] in
/-- The bundle of a filling is twisted along the cores. -/
theorem isTwistedAt (h₀ : IsHopfSphere F₀ U₀) (k : μ) (c : Circle) :
    FN.toMetricBundle.IsTwistedAt (V k (c, 0)) := by
  have h1 : ‖((c, 0) : Circle × ℂ).2‖ < 2 := by simp
  obtain ⟨t, ht, ht', hF⟩ := h.exists_tube k
  refine MetricBundle.IsCovered.isTwistedAt hF.isCovered (ht ▸ mem_image_of_mem _ h1) ?_
  refine h₀.isHopfOver.isTwistedAt h₀.isHopfOver.isHopfMap h₀.isHopfOver.isHopfSpace ?_
  rw [ht' _ h1]
  exact sphereMap_hopfTube.2 rfl

end IsHopfFilling

end TightWeb

end FurtherProofs
