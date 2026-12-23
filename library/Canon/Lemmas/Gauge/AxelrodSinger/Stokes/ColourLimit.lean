/-
The coloured edges converge on the faces of a piece.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.AngularPullback
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.ColourExtension
import Canon.Lemmas.Manifold3.KKT.Anomaly.Extension.Lift

/-!
# Coloured edges on a face

In the coordinates at one scale of a division of a piece into blocks the coloured edges of a polar
family converge as the scale tends to zero, boundedly on compact sets of offsets without
collisions.  No block contains the point at infinity, as no place of the piece is there.  Inside a
block the pair lifts to polar coordinates in the chart at its place by a map that is linear at
scale zero, so the limit is the boundary value of the component pulled back by that map; between
two blocks the points stay apart.

## Main results

* `Gauge.AxelrodSinger.blockPart_eq_boundaryValue`: the value inside a block.
* `Gauge.AxelrodSinger.IsPolarFamily.hasPairLimit_colourFaceTwoForm`: one pair.
* `Gauge.AxelrodSinger.IsPolarFamily.hasScaledLimit_colourFaceForms`: the convergence.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module Manifold Jacobi Jacobi.PointClusters
open scoped Manifold ContDiff Topology
open Manifold3.KKT (familyModel familyPull pieceMap position BlockMap HasPairLimit)

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {B : LinearMap.BilinForm ℝ E} {o : Manifold.Orientation (𝓡 3) M}
  {τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
  {Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {U : Set M} {s : M → P.E}
  {m : ℕ} {ι : Type*} [DecidableEq ι] {cl : Option (Fin m) → ι} (f : BlockMap cl)
  {f₀ : E3 → M} {r ε : ℝ} {z : Fin m → M}

/-- The polar coordinates of the pair `a`, `b` of a block at scale zero, with the parameter. -/
def blockLift (a b : Fin m) : ℝ × (Fin m → E3) →L[ℝ] ℝ × PolarSpace :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap ((position (f.first (some a))).prod
    ((0 : (Fin m → E3) →L[ℝ] ℝ).prod (f.offsetVector (some b, some a))))

variable {a b : Fin m} {t : ℝ} {q : Fin m → E3} (hza : z a ≠ f₀ 0)
  (hq : position (f.first (some a)) q ∈ (extChartAt (𝓡 3) (z a)).target)
include hza hq

omit [DecidableEq ι] in
/-- The differential of a block is that of the place in polar coordinates after the lift. -/
theorem blockDifferential_eq :
    blockDifferential f₀ z f a q =
      (placeDifferential (z a) (blockLift f a b (t, q))).comp (blockLift f a b) := by
  have hm := mfderiv_chart_symm (z a) hq
  unfold blockDifferential
  rw [placeMap_finite hza]
  refine ContinuousLinearMap.ext fun v => Prod.ext rfl ?_
  exact DFunLike.congr_fun hm (position (f.first (some a)) v.2)

omit [DecidableEq ι] in
/-- The one-form of the family at the place of a block is the one in polar coordinates pulled
back. -/
theorem blockConnection_eq :
    blockConnection f₀ z f α a (t, q) =
      (familyConnection α (z a) (blockLift f a b (t, q))).comp (blockLift f a b) := by
  unfold blockConnection familyConnection
  rw [blockDifferential_eq f hza hq (t := t) (b := b), blockPlace, placeMap_finite hza]
  rfl

omit [DecidableEq ι] in
/-- The direction in a block is the framed direction of the polar coordinates. -/
theorem blockDirection_eq :
    blockDirection f₀ z f τ a b (t, q) = Manifold.framedDirection (z a) (τ t)
      (position (f.first (some a)) q, f.offsetVector (some b, some a) q) := by
  have hm := mfderiv_chart_symm (z a) hq
  show (τ t (placeMap f₀ (z a) (position (f.first (some a)) q))).symm
      (mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap f₀ (z a)) (position (f.first (some a)) q)
        (f.offsetVector (some b, some a) q)) = _
  rw [placeMap_finite hza, Manifold3.KKT.framedDirection_of_eq rfl]
  exact congrArg _ (DFunLike.congr_fun hm _)

omit [DecidableEq ι] in
/-- **The value inside a block** is the boundary value of the component pulled back by the
lift. -/
theorem blockPart_eq_boundaryValue (hd : IsFamilyData o τ α)
    (hδ : f.offsetVector (some b, some a) q ≠ 0) (ξ ζ : E) :
    blockDiagonalPart s f₀ z f ρ a ξ ζ (t, q) -
        B ξ ζ • angularForm (blockDirection f₀ z f τ a b) (blockConnection f₀ z f α a) (t, q) =
      (componentBoundaryValue B τ α ρ (z a) s ξ ζ
        (blockLift f a b (t, q))).compContinuousLinearMap (blockLift f a b) := by
  have hpl : blockPlace f₀ z f a q = (chartPair (z a) (blockLift f a b (t, q)).2).1 := by
    rw [blockPlace, placeMap_finite hza]
    rfl
  have hnear : ∀ᶠ w in 𝓝 (t, q),
      position (f.first (some a)) w.2 ∈ (extChartAt (𝓡 3) (z a)).target :=
    ((position (f.first (some a))).continuous.comp continuous_snd).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target (z a)).mem_nhds hq)
  set D : ℝ × PolarSpace → EuclideanSpace ℝ (Fin 3) :=
    fun v => Manifold.framedDirection (z a) (τ v.1) (v.2.1, v.2.2.2) with hD
  have hDs : ContDiffAt ℝ ∞ D (blockLift f a b (t, q)) :=
    (hd.contDiffAt_framedDirection (z a)
      (w := (t, position (f.first (some a)) q, f.offsetVector (some b, some a) q)) hq).comp
        (blockLift f a b (t, q)) (f := fun v : ℝ × PolarSpace => (v.1, v.2.1, v.2.2.2))
        (contDiffAt_fst.prodMk ((contDiffAt_fst.comp _ contDiffAt_snd).prodMk
          ((contDiffAt_snd.comp _ contDiffAt_snd).comp _ contDiffAt_snd)))
  have hD0 : D (blockLift f a b (t, q)) ≠ 0 := fun h0 =>
    hδ (Manifold3.KKT.eq_zero_of_framedDirection_eq_zero hq h0)
  have hang : angularForm (blockDirection f₀ z f τ a b) (blockConnection f₀ z f α a) (t, q) =
      (angularForm D (familyConnection α (z a))
        (blockLift f a b (t, q))).compContinuousLinearMap (blockLift f a b) := by
    rw [← angularForm_compLinear (blockLift f a b) hDs (hd.contDiffAt_familyConnection (z a) hq)
      hD0]
    refine angularForm_congr ?_ ?_
    · filter_upwards [hnear] with w hw
      exact blockDirection_eq f (t := w.1) (q := w.2) (b := b) hza hw
    · filter_upwards [hnear] with w hw
      exact blockConnection_eq f (t := w.1) (q := w.2) (b := b) hza hw
  rw [hang, blockDiagonalPart, hpl, blockDifferential_eq f hza hq (t := t) (b := b),
    componentBoundaryValue]
  ext v
  rfl

omit hza hq t q

variable [T2Space M] {N : Set (Fin m → E3)} {q₀ : Fin m → E3}
  (he : IsEndParametrisation o f₀) (hr : r ≤ 1) (hε : IsRadius f₀ r z ε)
  (hz : ∀ v, z v ≠ f₀ 0)
  (hzU : ∀ v, ∀ u ∈ Metric.closedBall (placeCentre f₀ (z v)) ε, placeMap f₀ (z v) u ∈ U)
  (hcl : ∀ a b, cl a = cl b ↔ place f₀ z a = place f₀ z b)
  (hN : ∀ x ∈ N, ∀ v, x v ∈ Metric.closedBall (placeCentre f₀ (z v)) ε)
  (h : IsPolarFamily Θ B τ α Ω ρ) (hs : IsParallelSection Θ U s) (hd : IsFamilyData o τ α)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [DecidableEq ι] in
include hz hcl in
/-- No block contains the point at infinity. -/
theorem first_ne_none (v : Fin m) : f.first (some v) ≠ none := fun e =>
  hz v (f.place_eq_of_first_eq hcl (a := some v) (b := none) (e.trans f.first_none.symm))

variable (hq₀ : q₀ ∈ f.genericSet N) (hab : a ≠ b) (ξ ζ : E)
include he hr hε hz hzU hcl hN h hs hd hq₀ hab

omit he hr [T2Space M] in
/-- Two points inside one block. -/
theorem IsPolarFamily.hasPairLimit_block (heq : f.first (some a) = f.first (some b)) :
    HasPairLimit (familyComponent Ω s ξ ζ) (f.scaledPoint f₀ z a) (f.scaledPoint f₀ z b)
      (colourFaceTwoForm Ω B s f₀ z f τ α ρ ξ ζ a b) q₀ := by
  have hzab : z b = z a := (f.place_eq_of_first_eq hcl heq).symm
  set c₀ : E3 := position (f.first (some a)) q₀ with hc₀
  set φ := extChartAt (𝓡 3) (z a) with hφ
  have hmem : c₀ ∈ Metric.closedBall (placeCentre f₀ (z a)) ε :=
    f.position_first_mem_ball hε hN hq₀ (some a)
  have hsymm : placeMap f₀ (z a) = φ.symm := placeMap_finite (hz a)
  have hct : c₀ ∈ φ.target := hε.mem_target (some a) (hz a) c₀ hmem
  have hopen : IsOpen (φ.target ∩ φ.symm ⁻¹' U) :=
    (continuousOn_extChartAt_symm (z a)).isOpen_inter_preimage
      (isOpen_extChartAt_target (z a)) hs.1
  have hc₀V : c₀ ∈ φ.target ∩ φ.symm ⁻¹' U := ⟨hct, by
    show φ.symm c₀ ∈ U
    rw [← hsymm]
    exact hzU a c₀ hmem⟩
  let δ : (Fin m → E3) →L[ℝ] E3 := f.offsetVector (some b, some a)
  let u : ℝ × (Fin m → E3) → E3 := fun p => f.scaleMap p.1 p.2 a
  have hu : ∀ p : ℝ × (Fin m → E3),
      u p = position (f.first (some a)) p.2 + p.1 • f.offset (some a) p.2 := fun p => by
    simp [u, BlockMap.scaleMap]
  have hub : ∀ p : ℝ × (Fin m → E3), f.scaleMap p.1 p.2 b = u p + p.1 • δ p.2 := fun p => by
    simp only [hu, δ, BlockMap.offsetVector, BlockMap.scaleMap, ContinuousLinearMap.pi_apply,
      add_apply, smul_apply, sub_apply, smul_sub, heq]
    abel
  have hud : ContDiff ℝ ∞ u := by
    rw [funext hu]
    exact ((position _).contDiff.comp contDiff_snd).add
      (contDiff_fst.smul ((f.offset _).contDiff.comp contDiff_snd))
  let L : ℝ × (Fin m → E3) → PolarSpace := fun p => (u p, p.1, δ p.2)
  have hL : ContDiff ℝ ∞ L :=
    hud.prodMk (contDiff_fst.prodMk (δ.contDiff.comp contDiff_snd))
  have hδ0 : δ q₀ ≠ 0 :=
    f.offsetVector_ne_zero hq₀ (fun e => hab (Option.some_inj.1 e).symm) heq.symm
  have hev : ∀ᶠ p in 𝓝 ((0 : ℝ), q₀),
      L p ∈ chartPairDomain (z a) U := by
    have h1 : Tendsto u (𝓝 ((0 : ℝ), q₀)) (𝓝 c₀) :=
      hud.continuous.tendsto' _ _ (by simp [hu, hc₀])
    have h2 : Tendsto (fun p : ℝ × (Fin m → E3) => u p + p.1 • δ p.2) (𝓝 ((0 : ℝ), q₀)) (𝓝 c₀) :=
      (hud.continuous.add (continuous_fst.smul (δ.continuous.comp continuous_snd))).tendsto' _ _
        (by simp [hu, hc₀])
    have h3 : ∀ᶠ p : ℝ × (Fin m → E3) in 𝓝 ((0 : ℝ), q₀), δ p.2 ≠ 0 :=
      (δ.continuous.comp continuous_snd).continuousAt.preimage_mem_nhds
        (isOpen_compl_singleton.mem_nhds hδ0)
    filter_upwards [h1.eventually (hopen.mem_nhds hc₀V), h2.eventually (hopen.mem_nhds hc₀V), h3]
      with p p1 p2 p3
    exact ⟨p1.1, p2.1, p1.2, p2.2, p3⟩
  refine Manifold3.KKT.hasPairLimit_of_extendsAs (h.extendsAs_familyComponent hs (z a) ξ ζ)
    (L := L) (Eventually.of_forall fun p => hL.contDiffAt) (hev.mono fun p hp _ => hp)
    (Eventually.of_forall fun p hp _ => hp) (Eventually.of_forall fun p => ?_) ?_ 0
    (Eventually.of_forall fun x => rfl) ?_
  · refine Prod.ext ?_ ?_
    · exact congrFun hsymm (u p)
    · show placeMap f₀ (z b) (f.scaleMap p.1 p.2 b) = φ.symm (u p + p.1 • δ p.2)
      rw [hzab, hub, hsymm]
  · filter_upwards [hev] with p hp _
    have hdiff : ∀ w ∈ φ.target, MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) φ.symm w := fun w hw =>
      ((contMDiffOn_extChartAt_symm (n := ∞) (z a)).contMDiffAt
        ((isOpen_extChartAt_target (z a)).mem_nhds hw)).mdifferentiableAt (by simp)
    exact mdifferentiableAt_pair (fun q : E3 × ℝ × E3 => q.1)
      (fun q : E3 × ℝ × E3 => q.1 + q.2.1 • q.2.2) (by fun_prop) (by fun_prop)
      (hdiff _ hp.1) (hdiff _ hp.2.1)
  · have h0 : ∀ᶠ x in 𝓝 q₀, L (0, x) ∈ chartPairDomain (z a) U :=
      ((continuous_const.prodMk continuous_id).tendsto' q₀ ((0 : ℝ), q₀) rfl).eventually hev
    filter_upwards [h0] with x hx t
    have hL0 : ∀ y : Fin m → E3, L (0, y) = ((position (f.first (some a))).prod
        ((0 : (Fin m → E3) →L[ℝ] ℝ).prod δ)) y := fun y => by
      show (u (0, y), (0 : ℝ), δ y) = _
      rw [hu]
      simp
    have hx1 : position (f.first (some a)) x ∈ φ.target := by
      have := hx.1
      rwa [hL0] at this
    have hx2 : δ x ≠ 0 := by
      have := hx.2.2.2.2
      rwa [hL0] at this
    rw [colourFaceTwoForm, if_pos heq, blockPart_eq_boundaryValue f (hz a) hx1 hd hx2,
      funext hL0, ContinuousLinearMap.fderiv, hL0 x]
    rfl

/-- **One pair of a piece converges on a face.** -/
theorem IsPolarFamily.hasPairLimit_colourFaceTwoForm :
    HasPairLimit (familyComponent Ω s ξ ζ) (f.scaledPoint f₀ z a) (f.scaledPoint f₀ z b)
      (colourFaceTwoForm Ω B s f₀ z f τ α ρ ξ ζ a b) q₀ := by
  by_cases heq : f.first (some a) = f.first (some b)
  · exact h.hasPairLimit_block f hε hz hzU hcl hN hs hd hq₀ hab ξ ζ heq
  have hsm := fun v => (f.eventually_contMDiffAt_scaledPoint hε hN hq₀ he hr v).mono
    fun p hp => hp.2
  have hmemU : ∀ v, f.scaledPoint f₀ z v (0, q₀) ∈ U := fun v => by
    rw [f.scaledPoint_zero]
    exact hzU v _ (f.position_first_mem_ball hε hN hq₀ (some v))
  have hne : f.scaledPoint f₀ z a (0, q₀) ≠ f.scaledPoint f₀ z b (0, q₀) := by
    rw [f.scaledPoint_zero, f.scaledPoint_zero]
    exact f.placeMap_first_ne hε hN hq₀ he hr hcl heq
  exact (Manifold3.KKT.hasPairLimit_of_apart (isOpen_parameterDistinctPairs hs.1)
    (h.contDiffOn_familyComponent hs ξ ζ) (hsm a) (hsm b) (fun t => ⟨hmemU a, hmemU b, hne⟩)
    fun t t' x y hxy => hxy).congr
      (Eventually.of_forall fun x t => by rw [colourFaceTwoForm, if_neg heq])

omit hcl h hs hd hab hzU hz

omit [T2Space M] in
/-- Near scale zero a coloured edge in the coordinates of the scale is the pull-back by its pair
of points. -/
theorem eventually_scaledForms_pieceColourForms {κ : Type*} (e : κ → E)
    (D : Jacobi.Diagram (Fin m) Empty) (c : Fin m × Fin 3 → κ) (k : Fin m × Fin 3) :
    ∀ᶠ p in 𝓝 ((0 : ℝ), q₀), ∀ t : ℝ, ∀ u v : ℝ × (Fin m → E3),
      f.scaledForms (pieceColourForms Ω e D s f₀ z c) p.1 k (t, p.2) u v =
        familyPull (familyComponent Ω s (e (c k)) (e (c (D.slotPair k))))
          (fun x => f.scaledPoint f₀ z k.1 (p.1, x))
          (fun x => f.scaledPoint f₀ z (D.slotPair k).1 (p.1, x)) (t, p.2) ![u, v] := by
  filter_upwards [f.eventually_contMDiffAt_scaledPoint hε hN hq₀ he hr k.1,
    f.eventually_contMDiffAt_scaledPoint hε hN hq₀ he hr (D.slotPair k).1] with p h1 h2 t u v
  have hdiff : ∀ w : Fin m,
      ContMDiffAt 𝓘(ℝ, E3) (𝓡 3) ∞ (placeMap f₀ (z w)) (f.scaleMap p.1 p.2 w) →
      MDifferentiableAt 𝓘(ℝ, Fin m → E3) (𝓡 3) (fun x : Fin m → E3 => pieceMap f₀ z x w)
        (f.scaleMap p.1 p.2) := fun w hw =>
    (hw.comp (f.scaleMap p.1 p.2) (contDiff_apply ℝ E3 w).contMDiff.contMDiffAt).mdifferentiableAt
      (by simp)
  have hcomp := Manifold3.KKT.familyPull_comp
    (Ω := familyComponent Ω s (e (c k)) (e (c (D.slotPair k)))) (t := t) (g := f.scaleMap p.1)
    (q := p.2) (hdiff k.1 h1.1) (hdiff _ h2.1) (f.scaleMap p.1).differentiableAt
  rw [ContinuousLinearMap.fderiv] at hcomp
  simp only [BlockMap.scaledForms, Manifold3.KKT.pullForms, pieceColourForms,
    Manifold3.KKT.pieceForms, ContinuousLinearMap.bilinearComp_apply,
    Manifold3.KKT.twoFormBilin_apply]
  refine Eq.trans ?_ (DFunLike.congr_fun hcomp ![u, v]).symm
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

omit hq₀

include hcl h hs hd hzU hz in
/-- **The coloured edges converge on the faces of a piece.** -/
theorem IsPolarFamily.hasScaledLimit_colourFaceForms {κ : Type*} (e : κ → E)
    {D : Jacobi.Diagram (Fin m) Empty} (hD : D.HasNoLoop) (c : Fin m × Fin 3 → κ) {J : Set ℝ}
    (hJ : IsCompact J) :
    f.HasScaledLimit D.tailSlots (pieceColourForms Ω e D s f₀ z c)
      (colourFaceForms Ω e D B s f₀ z f τ α ρ c) J N := by
  let cmp : Fin m × Fin 3 → (q : ℝ × (M × M)) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ :=
    fun k => familyComponent Ω s (e (c k)) (e (c (D.slotPair k)))
  have hlim : ∀ q ∈ f.genericSet N, ∀ k : Fin m × Fin 3,
      HasPairLimit (cmp k) (f.scaledPoint f₀ z k.1) (f.scaledPoint f₀ z (D.slotPair k).1)
        (colourFaceTwoForm Ω B s f₀ z f τ α ρ (e (c k)) (e (c (D.slotPair k))) k.1
          (D.slotPair k).1) q := fun q hq k =>
    h.hasPairLimit_colourFaceTwoForm f he hr hε hz hzU hcl hN hs hd hq
      (slot_ends_ne hD k) _ _
  refine ⟨fun t _ q hq k _ u v => ?_, fun t _ k _ q hq => ?_, fun Q hQ hQN => ?_⟩
  · have hev : ∀ᶠ σ in 𝓝[>] (0 : ℝ),
        familyPull (cmp k) (fun x => f.scaledPoint f₀ z k.1 (σ, x))
          (fun x => f.scaledPoint f₀ z (D.slotPair k).1 (σ, x)) (t, q) ![u, v] =
        f.scaledForms (pieceColourForms Ω e D s f₀ z c) σ k (t, q) u v :=
      (((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) ((0 : ℝ), q) rfl).eventually
        (eventually_scaledForms_pieceColourForms f he hr hε hN hq e D c k)).filter_mono
          nhdsWithin_le_nhds |>.mono fun σ hσ => (hσ t u v).symm
    refine Tendsto.congr' hev ?_
    rw [show colourFaceForms Ω e D B s f₀ z f τ α ρ c k (t, q) u v =
      colourFaceTwoForm Ω B s f₀ z f τ α ρ (e (c k)) (e (c (D.slotPair k))) k.1
        (D.slotPair k).1 (t, q) ![u, v] from Manifold3.KKT.twoFormBilin_apply _ u v]
    exact ((continuous_eval_const ![u, v]).tendsto _).comp ((hlim q hq k).tendsto t)
  · have hlin := Manifold3.KKT.isBoundedLinearMap_twoFormBilin (X := ℝ × (Fin m → E3))
    exact ((IsBoundedLinearMap.continuous (𝕜 := ℝ) (E := (ℝ × (Fin m → E3)) [⋀^Fin 2]→L[ℝ] ℝ)
      (F := (ℝ × (Fin m → E3)) →L[ℝ] (ℝ × (Fin m → E3)) →L[ℝ] ℝ) hlin).continuousAt.comp
        ((hlim q hq k).continuousAt t)).continuousWithinAt
  · refine hQ.induction_on
      (p := fun S => ∃ C : ℝ, ∀ᶠ σ in 𝓝[>] (0 : ℝ), ∀ t ∈ J, ∀ q ∈ S, ∀ k ∈ D.tailSlots, ∀ u v,
        |f.scaledForms (pieceColourForms Ω e D s f₀ z c) σ k (t, q) u v| ≤ C * ‖u‖ * ‖v‖)
      ⟨0, Eventually.of_forall fun _ t _ q hq => absurd hq (notMem_empty q)⟩
      (fun S S' hss ⟨C, hC⟩ => ⟨C, hC.mono fun _ hσ t ht q hq => hσ t ht q (hss hq)⟩)
      (fun S S' ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', (hC.and hC').mono fun _ hσ t ht q hq k hk u v =>
        hq.elim (fun h1 => (hσ.1 t ht q h1 k hk u v).trans (by gcongr; exact le_max_left _ _))
          fun h1 => (hσ.2 t ht q h1 k hk u v).trans (by gcongr; exact le_max_right _ _)⟩)
      fun q₀ hq₀ => ?_
    choose V hV C hC using fun k : Fin m × Fin 3 => (hlim q₀ (hQN hq₀) k).bounded hJ
    have heq := eventually_all.2 fun k : Fin m × Fin 3 =>
      eventually_scaledForms_pieceColourForms (Ω := Ω) (s := s) f he hr hε hN (hQN hq₀) e D c k
    rw [nhds_prod_eq] at heq
    obtain ⟨pa, hpa, pb, hpb, hpab⟩ := eventually_prod_iff.1 heq
    refine ⟨(⋂ k, V k) ∩ {q | pb q}, mem_nhdsWithin_of_mem_nhds (inter_mem (iInter_mem.2 hV) hpb),
      ∑ k, |C k|, ?_⟩
    filter_upwards [eventually_all.2 hC, hpa.filter_mono nhdsWithin_le_nhds] with σ hσ hpas
      t ht q hq k _ u v
    rw [hpab hpas hq.2 k t u v, ← Manifold3.KKT.twoFormBilin_apply]
    refine (Manifold3.KKT.abs_twoFormBilin_le _ u v).trans (by
      gcongr
      exact ((hσ k t ht q (mem_iInter.1 hq.1 k)).trans (le_abs_self _)).trans
        (Finset.single_le_sum (f := fun k => |C k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)))

end Gauge.AxelrodSinger

end
