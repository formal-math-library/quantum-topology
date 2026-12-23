/-
The diagram drawn by a moving link is the link diagram of the link.
-/
import Canon.Lemmas.Diagram.MarkedImageUnique
import Canon.Lemmas.Links3.Proofs.Knot.VerticalCharts
import Canon.Lemmas.Links3.Proofs.Skein.RegularShadow
import Canon.Lemmas.Skein.Fibred.ShadowUnique
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.Diagram

/-!
# The diagram drawn by a moving link

At a time of general position a moving link in an interval bundle over a surface draws a diagram
with marked pairs of corners (`Canon.SurfaceFamily.diagram`).  This is the official diagram of the
link (`Export.IsLinkDiagramOver`).  The former is given by parametrised curves and the latter by a
subset of the surface, so the comparison is about the picture of the former.

## Main definition and results

* `Published3.Links.MovingSurfaceLink.IsPicture`: the picture of a diagram with marked pairs of
  corners.
* `Published3.Links.MovingSurfaceLink.isLinkDiagramOver_iff`: the official diagram of the link is
  the picture of the diagram that the moving link draws.
* `Published3.Links.MovingSurfaceLink.existsUnique_isPicture`: there is exactly one.
-/

noncomputable section

namespace Published3.Links.MovingSurfaceLink

open Canon Filter Set Topology
open Skein.Fibred Skein.SurfaceDiagram
open scoped Manifold ContDiff

section Axes

variable {F : Type*} [TopologicalSpace F] {α β : ℝ → F}
  {κ κ' e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}

/-- Coordinates with the same axes have the same quadrants. -/
theorem germ_eq_of_axes {x : F} (hα : ContinuousAt α 0) (hβ : ContinuousAt β 0) (hαx : α 0 = x)
    (hβx : β 0 = x) (hx : x ∈ κ.source) (hx' : x ∈ κ'.source)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), κ (α t) = !₂[t, 0] ∧ κ (β t) = !₂[0, t])
    (h' : ∀ᶠ t in 𝓝 (0 : ℝ), κ' (α t) = !₂[t, 0] ∧ κ' (β t) = !₂[0, t]) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    ((fun q => 0 < ε * (κ q 0 * κ q 1) : F → Prop) : Germ (𝓝 x) Prop) =
      ((fun q => 0 < ε * (κ' q 0 * κ' q 1) : F → Prop) : Germ (𝓝 x) Prop) := by
  rcases hε with rfl | rfl
  · simpa using Diagram.MarkedDiagram.germ_mul_pos_eq_of_axes hα hβ hαx hβx hx hx' h h'
  -- the other two quadrants are reflected to the first two
  have key : ∀ {κ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))},
      (∀ᶠ t in 𝓝 (0 : ℝ), κ (α t) = !₂[t, 0] ∧ κ (β t) = !₂[0, t]) →
      ∀ᶠ t in 𝓝 (0 : ℝ), κ.transHomeomorph planeMirror (α (-t)) = !₂[t, 0] ∧
        κ.transHomeomorph planeMirror (β t) = !₂[0, t] := fun {κ} h => by
    have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using tendsto_neg (0 : ℝ)
    filter_upwards [h, hneg.eventually h] with t ht ht'
    constructor
    · change planeMirror (κ (α (-t))) = _
      rw [ht'.1]
      ext i
      fin_cases i <;> simp [planeMirror]
    · change planeMirror (κ (β t)) = _
      rw [ht.2]
      ext i
      fin_cases i <;> simp [planeMirror]
  have h1 := Diagram.MarkedDiagram.germ_mul_pos_eq_of_axes (α := fun t => α (-t))
    (e := κ.transHomeomorph planeMirror) (e' := κ'.transHomeomorph planeMirror) (p := x)
    (hα.comp_of_eq continuous_neg.continuousAt neg_zero) hβ (by simpa using hαx) hβx hx hx' (key h)
    (key h')
  simpa [planeMirror] using h1

/-- In corner coordinates the two branches are the axes. -/
theorem eventually_axes {s t : ℝ} (hα : ContinuousAt α s) (hβ : ContinuousAt β t) (hαβ : α s = β t)
    (hκ : IsCrossingChart e (fun u => e (α u)) (fun u => e (β u)) s t (α s) κ) :
    ∀ᶠ u in 𝓝 (0 : ℝ), κ (α (s + u)) = !₂[u, 0] ∧ κ (β (t + u)) = !₂[0, u] := by
  obtain ⟨r, hr, h⟩ := hκ.exists_forall_eq
  have near : ∀ {γ : ℝ → F} {s₀ : ℝ}, ContinuousAt γ s₀ → γ s₀ = α s →
      ∀ᶠ u in 𝓝 (0 : ℝ), γ (s₀ + u) ∈ κ.source := fun {γ s₀} hγ hγs =>
    (hγ.comp_of_eq (continuous_const.add continuous_id).continuousAt
      (add_zero s₀)).preimage_mem_nhds
        (by simpa [hγs] using κ.open_source.mem_nhds hκ.mem_source)
  filter_upwards [near hα rfl, near hβ hαβ.symm, Metric.ball_mem_nhds (0 : ℝ) hr] with u hu hu' hur
  have hur' : |u| < r := by simpa using hur
  constructor
  · refine h _ (by simpa using hur') (by simpa using hr) _ hu ?_
    rw [cornerMap_of_apply_one_eq_zero (congrArg e hαβ) (by simp)]
    simp
  · refine h _ (by simpa using hr) (by simpa using hur') _ hu' ?_
    rw [cornerMap_of_apply_zero_eq_zero (by simp)]
    simp

end Axes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold J ∞ M] {F : Type*} [TopologicalSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

open Classical in
/-- The link diagram `S` is the **picture** of the diagram `D` with marked pairs of corners: it
consists of the curves of `D` and marks the same corners.  In coordinates in which the branches at a
vertex are the axes, these are the quadrants where the product of the coordinates is positive if `D`
marks the corner between the two velocities, and the other two quadrants if not. -/
structure IsPicture [T2Space F] (D : Canon.MarkedDiagram (𝓡∂ 2) F)
    (S : Skein.SurfaceDiagram (∅ : Set F)) : Prop where
  carrier_eq : S.carrier = {y | ∃ i t, D.curve i t = y}
  exists_chart : ∀ a b, D.IsDouble a b →
    ∃ κ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)), IsSmoothChart (𝓡 2) κ ∧
      D.curve a.1 a.2 ∈ κ.source ∧
      (∀ᶠ u in 𝓝 (0 : ℝ), κ (D.curve a.1 (a.2 + u)) = !₂[u, 0] ∧
        κ (D.curve b.1 (b.2 + u)) = !₂[0, u]) ∧
      S.mark (D.curve a.1 a.2) = ((fun q => 0 < (if D.IsMarked a b then 1 else -1) *
        (κ q 0 * κ q 1) : F → Prop) : Germ (𝓝 (D.curve a.1 a.2)) Prop)

variable {hM : Module.finrank ℝ E = 3} {o : ManifoldOrientation J M} {p : M → F}
  {A : Canon.FibreAtlas (𝓡∂ 2) J hM o p} {G : SurfaceFamily A} {τ : ℝ}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- At every time a moving link consists of disjoint embedded closed curves in the interior. -/
theorem isCoreSystem (hτ : τ ∈ Icc (0 : ℝ) 1) : IsCoreSystem J fun i t => G.curve i (τ, t) := by
  refine ⟨fun i => (G.contMDiff i).comp (contDiff_const.prodMk contDiff_id).contMDiff,
    fun i t => G.periodic i τ t, fun i t => ?_, fun i j s t h => G.injective τ hτ i j s t h,
    fun i t => FibreAtlas.isInteriorPoint_of_proj A (A.mem_base _) (G.isInteriorPoint τ hτ i t)⟩
  refine (injective_iff_map_eq_zero (mfderiv 𝓘(ℝ) J (fun u => G.curve i (τ, u)) t)).2
    fun (u : ℝ) hu => ?_
  by_contra hne
  refine G.immersed τ hτ i t ?_
  have h1 : mfderiv 𝓘(ℝ) J (fun u => G.curve i (τ, u)) t (u⁻¹ • u : ℝ) = 0 :=
    (map_smul _ _ _).trans (by rw [hu, smul_zero])
  rwa [smul_eq_mul, inv_mul_cancel₀ hne] at h1

/-- At a time of general position the shadows of a moving link are regular. -/
theorem hasRegularShadows (h : G.IsGenericAt τ) :
    Export.HasRegularShadows (Manifold.Orientation.ofOther o) p fun i t => G.curve i (τ, t) := by
  have hd : ∀ i t, MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun u => p (G.curve i (τ, u))) t := fun i t =>
    ((G.contMDiff_shadow i).comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiable
      (by simp) t
  have he := (VerticalChart.isVerticallyFibred A).2
  refine ⟨fun e ψ hψ i s hs h0 => ?_, fun e ψ hψ i j s t hs hst hne => ?_,
    fun i j k s t u hst htu => ?_⟩
  · obtain ⟨D, hD, hDe⟩ := exists_injective_deriv_eq (he e ψ hψ) hs
    rw [hDe _ s rfl (hd i s)] at h0
    exact h.immersed (i, s) (hD (h0.trans (map_zero D).symm))
  · obtain ⟨D, hD, hDe⟩ := exists_injective_deriv_eq (he e ψ hψ) hs
    rw [hDe _ s rfl (hd i s), hDe _ t hst.symm (hd j t)]
    exact (linearIndependent_pair_map_iff hD _ _).2 (h.transverse (i, s) (j, t) ⟨hst, hne⟩)
  · by_contra hne
    rw [not_or, not_or] at hne
    exact hne.2.2 (h.noTriple (j, t) (i, s) (k, u) ⟨hst.symm, fun h' => hne.1 h'.symm⟩
      ⟨htu, hne.2.1⟩)

open Classical in
/-- At a double point of the projection the corners swept from the upper to the lower branch, read
in any vertical coordinates, are those that the moving link marks. -/
theorem exists_germ_cornerSet (hτ : τ ∈ Icc (0 : ℝ) 1) (h : G.IsGenericAt τ)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsFibreChart (Manifold.Orientation.ofOther o) p e ψ) {a b : Fin G.numComponents × ℝ}
    (hab : G.IsMeeting τ a b) (hs : G.shadow a.1 (τ, a.2) ∈ e.source) :
    ∃ κ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)), IsSmoothChart (𝓡 2) κ ∧
      G.shadow a.1 (τ, a.2) ∈ κ.source ∧
      (∀ᶠ u in 𝓝 (0 : ℝ), κ (G.shadow a.1 (τ, a.2 + u)) = !₂[u, 0] ∧
        κ (G.shadow b.1 (τ, b.2 + u)) = !₂[0, u]) ∧
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀,
        (chartHeight ψ (G.curve b.1 (τ, b.2)) < chartHeight ψ (G.curve a.1 (τ, a.2)) →
          (fun q => q ∈ cornerSet e (fun u => e (G.shadow a.1 (τ, u)))
            (fun u => e (G.shadow b.1 (τ, u))) a.2 b.2 η) =ᶠ[𝓝 (G.shadow a.1 (τ, a.2))]
          fun q => 0 < (if G.IsMarkedAt τ a b then 1 else -1) * (κ q 0 * κ q 1)) ∧
        (chartHeight ψ (G.curve a.1 (τ, a.2)) < chartHeight ψ (G.curve b.1 (τ, b.2)) →
          (fun q => q ∈ cornerSet e (fun u => e (G.shadow b.1 (τ, u)))
            (fun u => e (G.shadow a.1 (τ, u))) b.2 a.2 η) =ᶠ[𝓝 (G.shadow a.1 (τ, a.2))]
          fun q => 0 < (if G.IsMarkedAt τ a b then 1 else -1) * (κ q 0 * κ q 1)) := by
  have hp := VerticalChart.isSmoothlyFibred A
  have hc := isCoreSystem (G := G) hτ
  have hs' : G.shadow b.1 (τ, b.2) ∈ e.source := hab.1 ▸ hs
  have hcont : ∀ i, Continuous fun u => G.shadow i (τ, u) := fun i =>
    hp.1.continuous_comp_core hc i
  have hdet := Diagram.planeDet_ne_zero_of_linearIndependent ((hasRegularShadows h).2.1 e ψ
    (VerticalChart.iff_isFibreChart.2 hψ) a.1 b.1 a.2 b.2 hs hab.1 hab.2)
  have he := congrArg e hab.1
  obtain ⟨κ, hκ, hκs⟩ := exists_isCrossingChart (hp.2 e ψ hψ)
    (hψ.eventually_contDiffAt_comp_core hp.1 hc hs)
    (hψ.eventually_contDiffAt_comp_core hp.1 hc hs') hs he hdet
  -- the marks as signs
  have hd : ∀ i t, MDifferentiableAt 𝓘(ℝ) J (fun u => G.curve i (τ, u)) t := fun i t =>
    (hc.1 i).mdifferentiable (by simp) t
  have hm := (FibreAtlas.isMarkedAt_iff (a := a) (b := b) hτ).trans
    (VerticalChart.isPositiveCrossing_iff hψ (hp.2 e ψ hψ) (hd a.1 a.2) (hd b.1 b.2) hab.1
      (hψ.mem_range _ (hc.2.2.2.2 a.1 a.2) hs) (hψ.mem_range _ (hc.2.2.2.2 b.1 b.2) hs'))
  have key : ∀ c X Y : ℝ, c ≠ 0 → (G.IsMarkedAt τ a b ↔ 0 < c) →
      (0 < X * (c * Y) ↔ 0 < (if G.IsMarkedAt τ a b then 1 else -1) * (X * Y)) :=
    fun c X Y hc0 hc' => by
      rw [mul_left_comm]
      split_ifs with hmk
      · rw [one_mul, mul_pos_iff_of_pos_left (hc'.1 hmk)]
      · have hneg : c < 0 := lt_of_le_of_ne (not_lt.1 (mt hc'.2 hmk)) hc0
        rw [← neg_mul_neg, mul_pos_iff_of_pos_left (neg_pos.2 hneg), neg_one_mul]
  obtain ⟨η₀, hη₀, hη⟩ := hκ.exists_eventuallyEq
  refine ⟨κ, hκs, hκ.mem_source, eventually_axes (hcont a.1).continuousAt (hcont b.1).continuousAt
    hab.1 hκ, η₀, hη₀, fun η hηη => ⟨fun hlt => ?_, fun hlt => ?_⟩⟩
  · refine (EventuallyEq.of_eq (funext fun q => propext mem_cornerSet_iff)).trans
      ((hη η hηη.1 hηη.2.le fun x => 0 < x 0 * (_ * x 1)).trans
        (.of_eq (funext fun q => propext (key _ _ _ hdet ?_))))
    rw [hm, mul_pos_iff_of_pos_right (sub_pos.2 hlt)]
    rfl
  · refine (EventuallyEq.of_eq (funext fun q => propext (mem_cornerSet_swap_iff he))).trans
      ((hη η hηη.1 hηη.2.le fun x => 0 < x 1 * (_ * x 0)).trans
        (.of_eq (funext fun q => propext ((key _ _ _ ?_ ?_).trans (by rw [mul_comm (κ q 1)])))))
    · rw [Diagram.planeDet_swap]
      exact neg_ne_zero.2 hdet
    · rw [hm, Diagram.planeDet_swap, neg_mul_comm, neg_sub,
        mul_pos_iff_of_pos_right (sub_pos.2 hlt)]
      rfl

variable [T2Space F]

/-- **The diagram drawn by a moving link** at a time of general position is the official diagram of
the link at that time: a link diagram on the surface is the diagram of the link exactly when it is
the picture of the diagram drawn. -/
theorem isLinkDiagramOver_iff (hτ : τ ∈ Icc (0 : ℝ) 1) (h : G.IsGenericAt τ)
    (S : Skein.SurfaceDiagram (∅ : Set F)) :
    Export.IsLinkDiagramOver (Manifold.Orientation.ofOther o) p (fun i t => G.curve i (τ, t)) S ↔
      IsPicture (G.diagram hτ h) S := by
  have hp := VerticalChart.isSmoothlyFibred A
  have hc := isCoreSystem (G := G) hτ
  constructor
  · rintro ⟨-, -, -, hcar, hmark⟩
    refine ⟨hcar, fun a b (hab : G.IsMeeting τ a b) => ?_⟩
    obtain ⟨e, ψ, hψ, hs⟩ := hp.1 _ (hc.2.2.2.2 a.1 a.2)
    obtain ⟨κ, hκ, hx, hax, η₀, hη₀, hη⟩ := exists_germ_cornerSet hτ h hψ hab hs
    refine ⟨κ, hκ, hx, hax, ?_⟩
    have hs' : G.shadow b.1 (τ, b.2) ∈ e.source := hab.1 ▸ hs
    have hne := hψ.chartHeight_ne (hψ.mem_range _ (hc.2.2.2.2 a.1 a.2) hs)
      (hψ.mem_range _ (hc.2.2.2.2 b.1 b.2) hs') hab.1 fun h' => hab.2 (hc.2.2.2.1 _ _ _ _ h')
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hba : ∀ y, G.shadow b.1 (τ, b.2) = y → ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ η ∈ Ioo 0 η₁,
          S.mark y = ((fun q => q ∈ cornerSet e (fun u => e (G.shadow b.1 (τ, u)))
            (fun u => e (G.shadow a.1 (τ, u))) b.2 a.2 η : F → Prop) : Germ (𝓝 y) Prop) := by
        rintro _ rfl
        exact hmark e ψ (VerticalChart.iff_isFibreChart.2 hψ) b.1 a.1 b.2 a.2 hab.1.symm hs'
          (fun h' => hab.2 (SameParam.symm h')) hlt
      obtain ⟨η₁, hη₁, hη'⟩ := hba _ hab.1.symm
      obtain ⟨η, h0, hlt'⟩ := exists_between (lt_min hη₀ hη₁)
      exact (hη' η ⟨h0, hlt'.trans_le (min_le_right _ _)⟩).trans
        (Germ.coe_eq.2 ((hη η ⟨h0, hlt'.trans_le (min_le_left _ _)⟩).2 hlt))
    · obtain ⟨η₁, hη₁, hη'⟩ := hmark e ψ (VerticalChart.iff_isFibreChart.2 hψ) a.1 b.1 a.2 b.2
        hab.1 hs hab.2 hlt
      obtain ⟨η, h0, hlt'⟩ := exists_between (lt_min hη₀ hη₁)
      exact (hη' η ⟨h0, hlt'.trans_le (min_le_right _ _)⟩).trans
        (Germ.coe_eq.2 ((hη η ⟨h0, hlt'.trans_le (min_le_left _ _)⟩).1 hlt))
  · intro hS
    refine ⟨VerticalChart.isVerticallyFibred A, hc, hasRegularShadows h, hS.carrier_eq,
      fun e ψ hψ i j s t hst hs hne hlt => ?_⟩
    obtain ⟨κ, -, hx, hax, η₀, hη₀, hη⟩ := exists_germ_cornerSet hτ h
      (VerticalChart.iff_isFibreChart.1 hψ) (a := (i, s)) (b := (j, t)) ⟨hst, hne⟩ hs
    obtain ⟨κ', -, hx', hax', hm⟩ := hS.exists_chart (i, s) (j, t) ⟨hst, hne⟩
    refine ⟨η₀, hη₀, fun η hηη => hm.trans (Eq.trans ?_ (Germ.coe_eq.2 ((hη η hηη).1 hlt)).symm)⟩
    have hcont : ∀ i s, ContinuousAt (fun u => G.shadow i (τ, s + u)) 0 := fun i s =>
      ((hp.1.continuous_comp_core hc i).comp (continuous_const.add continuous_id)).continuousAt
    refine germ_eq_of_axes (hcont i s) (hcont j t)
      (congrArg (fun u => G.shadow i (τ, u)) (add_zero s))
      ((congrArg (fun u => G.shadow j (τ, u)) (add_zero t)).trans hst.symm) hx' hx hax' hax ?_
    split_ifs <;> simp

/-- The diagram drawn by a moving link has exactly one picture. -/
theorem existsUnique_isPicture [T2Space M] (hτ : τ ∈ Icc (0 : ℝ) 1) (h : G.IsGenericAt τ) :
    ∃! S, IsPicture (G.diagram hτ h) S := by
  have hp := VerticalChart.isSmoothlyFibred A
  have hc := isCoreSystem (G := G) hτ
  have hreg : IsRegularOver (Manifold.Orientation.ofOther o) p (fun i t => G.curve i (τ, t))
      univ := by
    simpa only [Export.HasRegularShadows, IsRegularOver, VerticalChart.iff_isFibreChart, mem_univ,
      true_implies] using hasRegularShadows h
  have key : ∀ S, IsPicture (G.diagram hτ h) S ↔
      IsShadowDiagram (Manifold.Orientation.ofOther o) p (fun i t => G.curve i (τ, t)) S :=
    fun S => by
      rw [← isLinkDiagramOver_iff, Export.IsLinkDiagramOver,
        and_iff_right (VerticalChart.isVerticallyFibred A), and_iff_right hc,
        and_iff_right (hasRegularShadows h)]
      simp only [VerticalChart.iff_isFibreChart]
      rfl
  simp only [key]
  obtain ⟨S, hS⟩ := exists_isShadowDiagram hp hc hreg
  exact ⟨S, hS, fun S' hS' => hS'.unique hp hc hreg hS⟩

end Published3.Links.MovingSurfaceLink
