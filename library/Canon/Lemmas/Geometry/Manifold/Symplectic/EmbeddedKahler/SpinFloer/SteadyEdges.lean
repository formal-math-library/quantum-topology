/-
Frames of submanifolds with spin structures along families of strips.
-/
import Canon.Lemmas.BareCurves.Linear.ThreefoldFrames
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.LateFrames
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.Edges
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.StripGauge

/-!
# Frames along families of strips

The frames of a submanifold have the topology of their vectors in the surrounding manifold.  So the
frames along the edges of a family of strips with fixed ends form a homotopy of paths of frames, and
a spin structure carries one frame to another along all of them or along none.

## Main definition

* `SpinFloer.SpinSubmanifold.ambient`: the vectors of a frame in the surrounding manifold.

## Main results

* `Supplements.homotopic_linePath`: families of curves on the real line.
* `Manifold.isOrientedFrame_of_preconnectedSpace`: positive frames along a connected space.
* `SpinFloer.SpinSubmanifold.isInducing_ambient`: the topology of the frames.
* `SpinFloer.SpinSubmanifold.exists_frameMap`: frames along a connected space.
* `SpinFloer.SpinSubmanifold.IsSpinEdge.of_isSteadyRepFamily`: frames along edges.
-/

open Set Function Module Filter
open Manifold (OrientedFrameBundle RigidSpinStructure IsOrientedFrame)
open Supplements (linePath linePath_sigmoid eq_or_eq_or_exists_sigmoid)
open HeegaardFloer
open unitInterval
open scoped Manifold ContDiff Topology

noncomputable section

namespace Supplements

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- **A family of curves** with the same limits at the ends, uniformly, does not change the homotopy
class of the path. -/
theorem homotopic_linePath {G : I × ℝ → X} (hG : Continuous G)
    (hx : ∀ U ∈ 𝓝 x, ∀ᶠ t in atBot, ∀ τ, G (τ, t) ∈ U)
    (hy : ∀ U ∈ 𝓝 y, ∀ᶠ t in atTop, ∀ τ, G (τ, t) ∈ U) {p q : Path x y}
    (hp : ∀ t, p (sigmoid t) = G (0, t)) (hq : ∀ t, q (sigmoid t) = G (1, t)) : p.Homotopic q := by
  let K : ℝ → C(I, X) := fun t => ⟨fun τ => G (τ, t), by fun_prop⟩
  have hK : Continuous K := ContinuousMap.continuous_of_continuous_uncurry _ (by
    exact hG.comp continuous_swap)
  have hl {l : Filter ℝ} {z : X} (h : ∀ U ∈ 𝓝 z, ∀ᶠ t in l, ∀ τ, G (τ, t) ∈ U) :
      Tendsto K l (𝓝 (ContinuousMap.const I z)) :=
    ContinuousMap.tendsto_nhds_compactOpen.2 fun S _ U hU hz => by
      obtain rfl | ⟨τ, hτ⟩ := S.eq_empty_or_nonempty
      · exact .of_forall fun _ => mapsTo_empty _ _
      · exact (h U (hU.mem_nhds (hz hτ))).mono fun t ht τ _ => ht τ
  let P := linePath hK (hl hx) (hl hy)
  have hP (t τ) : P (sigmoid t) τ = G (τ, t) := by rw [linePath_sigmoid]; rfl
  have h0 (τ) : P 0 τ = x := by rw [P.source]; rfl
  have h1 (τ) : P 1 τ = y := by rw [P.target]; rfl
  have hpq {p : Path x y} {τ : I} (h : ∀ t, p (sigmoid t) = G (τ, t)) (s : I) : P s τ = p s := by
    obtain rfl | rfl | ⟨t, rfl⟩ := eq_or_eq_or_exists_sigmoid s
    · rw [h0, p.source]
    · rw [h1, p.target]
    · rw [h, hP]
  exact ⟨{ toFun a := P a.2 a.1
           continuous_toFun := by fun_prop
           map_zero_left := hpq hp
           map_one_left := hpq hq
           prop' := by
            rintro τ _ (rfl | rfl)
            exacts [(h0 τ).trans p.source.symm, (h1 τ).trans p.target.symm] }⟩

end Supplements

namespace Manifold

/-- Tangent vectors at one point that are limits of the same vectors are equal. -/
theorem eq_of_tendsto_tangentBundle {E H M α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I₀ : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I₀ 1 M] {L : Filter α} [L.NeBot] {F : α → TangentBundle I₀ M} {x : M}
    {v w : TangentSpace I₀ x} (hv : Tendsto F L (𝓝 ⟨x, v⟩)) (hw : Tendsto F L (𝓝 ⟨x, w⟩)) :
    v = w := by
  let e := trivializationAt E (TangentSpace I₀) x
  have h : ∀ u : TangentSpace I₀ x, (⟨x, u⟩ : TangentBundle I₀ M) ∈ e.source := fun u =>
    FiberBundle.mem_trivializationAt_proj_source (x := (⟨x, u⟩ : TangentBundle I₀ M))
  have h1 := tendsto_nhds_unique ((e.tendsto_nhds_iff (h v)).1 hv).2
    ((e.tendsto_nhds_iff (h w)).1 hw).2
  exact eq_of_heq (Bundle.TotalSpace.mk.inj (e.injOn (h v) (h w) (Prod.ext
    ((e.coe_fst (h v)).trans (e.coe_fst (h w)).symm) h1))).2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I₀ : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I₀ 1 M]
  {o : Manifold.Orientation I₀ M}

omit [FiniteDimensional ℝ E] in
/-- A basis is a positive frame exactly if it has the orientation. -/
theorem isOrientedFrame_basis {x : M} (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I₀ x)) :
    IsOrientedFrame o (x, fun k => ⟨x, b k⟩) ↔ b.orientation = o.toFun x := by
  refine ⟨fun ⟨b', hb', h⟩ => ?_, fun h => ⟨b, h, fun _ => rfl⟩⟩
  obtain rfl : b = b' := Basis.eq_of_apply_eq fun k =>
    eq_of_heq (Bundle.TotalSpace.mk.inj (h k)).2
  exact hb'

/-- **Continuous frames** over a connected space are positive at all points or at none. -/
theorem isOrientedFrame_of_preconnectedSpace {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {m : Y → M} (hm : Continuous m)
    {b : ∀ y, Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I₀ (m y))}
    (hb : ∀ k, Continuous fun y => (⟨m y, b y k⟩ : TangentBundle I₀ M)) {y₀ : Y}
    (h : (b y₀).orientation = o.toFun (m y₀)) (y : Y) :
    (b y).orientation = o.toFun (m y) := by
  have ho (o : Manifold.Orientation I₀ M) : IsOpen {y | (b y).orientation = o.toFun (m y)} :=
    isOpen_iff_mem_nhds.2 fun y₀ hy₀ => by
      filter_upwards [BareCurves.eventually_isOrientedFrame (o := o) hm.continuousAt
        (F := fun y k => b y k) (fun k => (hb k).continuousAt) ((isOrientedFrame_basis _).2 hy₀)]
        with y hy using (isOrientedFrame_basis _).1 hy
  have hc : {y | (b y).orientation = (-o).toFun (m y)}ᶜ =
      {y | (b y).orientation = o.toFun (m y)} := by
    ext y
    refine ⟨fun hy => ((b y).orientation_eq_or_eq_neg (o.toFun (m y))).elim (fun h => h.symm)
      fun h => absurd ?_ hy, fun hy hy' => Module.Ray.ne_neg_self _ ((Eq.symm hy).trans hy')⟩
    show _ = -o.toFun (m y)
    rw [h]
    exact (neg_neg (b y).orientation).symm
  exact (IsClopen.eq_univ ⟨hc ▸ (ho (-o)).isClosed_compl, ho o⟩ ⟨y₀, h⟩).ge (mem_univ y)

end Manifold

namespace SpinFloer.SpinSubmanifold

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {T : Set M} (A : SpinSubmanifold d T)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The vectors of the complex linear extension. -/
theorem complexFrame_single (f : A.Frame) (k : Fin d) :
    A.complexFrame f (Pi.single k 1) = A.deriv f.1.1 (f.vec (Fin.cast (by simp) k)) := by
  rw [complexFrame_apply, A.vec_eq_basis f]
  simp [Pi.single_apply]

/-- The point and the vectors of a frame in the surrounding manifold. -/
def ambient (f : A.Frame) : M × (Fin d → TangentBundle 𝓘(ℝ, Fin d → ℂ) M) :=
  (A.incl f.1.1, fun k => ⟨A.incl f.1.1, A.complexFrame f (Pi.single k 1)⟩)

/-- Frames have the topology of their vectors in the surrounding manifold. -/
theorem isInducing_ambient : Topology.IsInducing A.ambient := by
  have h1 : Topology.IsInducing (tangentMap (𝓡 d) 𝓘(ℝ, Fin d → ℂ) A.incl) :=
    BareCurves.isInducing_tangentMap A.isSmoothEmbedding.isEmbedding.isInducing
      (A.isSmoothEmbedding.contMDiff.of_le (by simp)) A.injective_deriv
  let e : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))) ≃ Fin d := finCongr (by simp)
  have h2 := (A.isSmoothEmbedding.isEmbedding.isInducing.prodMap
    (Topology.IsInducing.piMap fun _ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))) => h1)).comp
      (Topology.IsInducing.subtypeVal (t := {p | IsOrientedFrame A.orientation p}))
  have h3 := ((Homeomorph.refl M).prodCongr (Homeomorph.piCongrLeft
    (Y := fun _ => TangentBundle 𝓘(ℝ, Fin d → ℂ) M) e)).isInducing.comp h2
  refine (congrArg Topology.IsInducing (funext fun f => ?_)).mpr h3
  refine congrArg (Prod.mk (A.incl f.1.1)) (funext fun k => ?_)
  rw [complexFrame_single]
  exact congrArg (tangentMap (𝓡 d) 𝓘(ℝ, Fin d → ℂ) A.incl)
    (OrientedFrameBundle.totalSpaceMk_vec f (e.symm k))

variable {A}

/-- **Frames along a connected space.** Continuous complex linear frames of the manifold that carry
the real vectors to the tangent spaces of the submanifold are frames of it if one of them is. -/
theorem exists_frameMap {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] {m : Y → M}
    {F : Y → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hm : ∀ y, m y ∈ T)
    (hF : ∀ v, Continuous fun y => (⟨m y, F y v⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) M))
    (hI : ∀ y, Commute (F y) (FloerAnalysis.Gauge.mulI d)) (hi : ∀ y, Injective (F y))
    (hT : ∀ y, ∀ v ∈ realVectors d, F y v ∈ tangentVectors T (m y)) {y₀ : Y} {f : A.Frame}
    (hf : A.incl f.1.1 = m y₀) (hfF : ∀ v, F y₀ v = A.complexFrame f v) :
    ∃ H : C(Y, A.Frame), ∀ y, A.incl (H y).1.1 = m y ∧ ∀ v, F y v = A.complexFrame (H y) v := by
  choose s hs using fun y => A.range_eq.symm ▸ hm y
  have hsm : ∀ y k, F y (Pi.single k 1) ∈ range (A.deriv (s y)) := fun y k => by
    rw [A.range_deriv, hs]
    refine hT y _ fun j => ?_
    rw [Pi.single_apply]
    split_ifs <;> simp
  choose w hw using hsm
  let e : Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))) ≃ Fin d := finCongr (by simp)
  have hsum (y : Y) (v : Fin d → ℂ) : F y v = ∑ k, v k • F y (Pi.single k 1) := by
    conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
    exact Finset.sum_congr rfl fun k _ => FloerAnalysis.Orientation.map_complex_smul (hI y) _ _
  have hli (y : Y) : LinearIndependent ℝ (w y) := by
    refine Fintype.linearIndependent_iff.2 fun g hg k => ?_
    have h1 : F y (fun k => (g k : ℂ)) = 0 := by
      rw [hsum, ← map_zero (A.deriv (s y)), ← hg, map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, hw, Complex.coe_smul]
    exact Complex.ofReal_eq_zero.1 (congrFun (hi y (h1.trans (map_zero _).symm)) k)
  let b₁ (y : Y) :
      Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))) ℝ (EuclideanSpace ℝ (Fin d)) :=
    (basisOfLinearIndependentOfCardEqFinrank' (w y) (hli y) (by simp)).reindex e.symm
  have hb (y i) : b₁ y i = w y (e i) := by
    rw [Basis.reindex_apply, coe_basisOfLinearIndependentOfCardEqFinrank']
    rfl
  let b (y : Y) : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin d)))) ℝ (TangentSpace (𝓡 d) (s y)) :=
    b₁ y
  have hin : Topology.IsInducing (tangentMap (𝓡 d) 𝓘(ℝ, Fin d → ℂ) A.incl) :=
    BareCurves.isInducing_tangentMap A.isSmoothEmbedding.isEmbedding.isInducing
      (A.isSmoothEmbedding.contMDiff.of_le (by simp)) A.injective_deriv
  have hsc : Continuous s := A.isSmoothEmbedding.isEmbedding.isInducing.continuous_iff.2
    (((FiberBundle.continuous_proj _ _).comp (hF 0)).congr fun y => (hs y).symm)
  have hbc (i) : Continuous fun y => (⟨s y, b y i⟩ : TangentBundle (𝓡 d) A.S) := by
    refine hin.continuous_iff.2 ((hF (Pi.single (e i) 1)).congr fun y => ?_)
    rw [← hw, ← hb, ← hs]
    rfl
  have h₀ : (b y₀).orientation = A.orientation.toFun (s y₀) := by
    obtain ⟨⟨x, u⟩, b', hb', hu⟩ := f
    obtain rfl : x = s y₀ := A.isSmoothEmbedding.isEmbedding.injective (hf.trans (hs y₀).symm)
    refine hb' ▸ congrArg Basis.orientation (Basis.eq_of_apply_eq fun i => ?_)
    refine A.injective_deriv (s y₀) ?_
    have h1 := (hw y₀ (e i)).trans ((hfF _).trans (A.complexFrame_single _ _))
    rw [← hb] at h1
    refine h1.trans (congrArg (A.deriv (s y₀)) ?_)
    exact congrArg (fun t : TangentBundle (𝓡 d) A.S => (t.2 : EuclideanSpace ℝ (Fin d))) (hu i)
  have ho := Manifold.isOrientedFrame_of_preconnectedSpace hsc hbc h₀
  refine ⟨⟨fun y => ⟨(s y, fun i => ⟨s y, b y i⟩), b y, ho y, fun _ => rfl⟩,
    (hsc.prodMk (continuous_pi hbc)).subtype_mk _⟩, fun y => ⟨hs y, fun v => ?_⟩⟩
  rw [hsum, complexFrame, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => congrArg (v k • ·) ?_
  rw [← hw]
  exact congrArg (A.deriv (s y)) (hb y (e.symm k)).symm

section Families

open FloerAnalysis FloerAnalysis.Orientation

variable {T₀ T₁ : Set M} {x y : M} {φ : WhitneyClass T₀ T₁ x y} {r : ℝ → StripRep d M}
  {f g : A.Frame}

/-- **Frames along an edge** are carried along steady families of strips with complex frames. -/
theorem IsSpinEdge.of_isSteadyRepFamily (hr : IsSteadyRepFamily φ r)
    (hI : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, Commute ((r τ).frame p) (Gauge.mulI d)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hT : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, (r τ).map (s, t) ∈ T ∧
      (r τ).frame (s, t) '' realVectors d = tangentVectors T ((r τ).map (s, t)))
    (hf : A.incl f.1.1 = x) (hg : A.incl g.1.1 = y)
    (h : A.IsSpinEdge f g (fun t => (r 0).map (s, t)) fun t v => (r 0).frame (s, t) v) :
    A.IsSpinEdge f g (fun t => (r 1).map (s, t)) fun t v => (r 1).frame (s, t) v := by
  obtain ⟨γ, hγ, hm⟩ := h
  have hstrip (t : ℝ) : ((s, t) : ℝ × ℝ) ∈ strip := ⟨hs, mem_univ _⟩
  obtain ⟨H, hH⟩ := A.exists_frameMap (Y := I × ℝ) (m := fun a => (r a.1).map (s, a.2))
    (F := fun a => (r a.1).frame (s, a.2)) (fun a => (hT a.1 a.1.2 a.2).1)
    (fun v => hr.isContinuousFamily.1.comp_continuous
      (f := fun a : I × ℝ => ((a.1 : ℝ), ((s, a.2) : ℝ × ℝ), v)) (by fun_prop)
      fun a => ⟨a.1.2, hstrip a.2, mem_univ _⟩)
    (fun a => hI a.1 a.1.2 _ (hstrip a.2))
    (fun a => (ContinuousLinearMap.isUnit_iff_bijective.1
      (isUnit_frame (hr.isOver a.1 a.1.2) (hstrip a.2))).1)
    (fun a v hv => (hT a.1 a.1.2 a.2).2 ▸ mem_image_of_mem _ hv) (y₀ := (0, 0)) (hm 0).1 (hm 0).2
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hend {z : M} {ε : ℤˣ} {k : A.Frame} (hk : A.incl k.1.1 = z)
      (hu : StripRep.HasUniformEnd r z ε) (he : ∀ τ ∈ Icc (0 : ℝ) 1, (r τ).HasEnd z ε)
      (hl : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ l, EndLimit ((r 0).frameInChart z) l ε →
        EndLimit ((r τ).frameInChart z) l ε)
      (hγk : Tendsto (fun t => γ (sigmoid t)) (comap (fun t => ((ε : ℤ) : ℝ) * t) atTop) (𝓝 k)) :
      ∀ U ∈ 𝓝 k, ∀ᶠ t in comap (fun t => ((ε : ℤ) : ℝ) * t) atTop, ∀ τ : I, H (τ, t) ∈ U := by
    subst hk
    obtain ⟨-, l, -, -, -, hl0, -⟩ := exists_rep_end (hr.isOver 0 h0) (he 0 h0)
    have ht := tendsto_frame_end hr.isOver hu he (fun τ hτ => hl τ hτ l hl0) hs
    have hlk (j : Fin d) : l s (Pi.single j 1) = A.complexFrame k (Pi.single j 1) := by
      have h1 := (ht (Pi.single j 1)).comp (tendsto_comap_iff.2 tendsto_comap :
        Tendsto (fun t => ((0 : I), t)) (comap (fun t => ((ε : ℤ) : ℝ) * t) atTop) _)
      have h2 := tendsto_pi_nhds.1
        ((A.isInducing_ambient.tendsto_nhds_iff.1 hγk).snd_nhds) j
      have : (comap (fun t => ((ε : ℤ) : ℝ) * t) atTop).NeBot := NeBot.comap_of_surj inferInstance
        fun t => ⟨((ε : ℤ) : ℝ) * t, by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp⟩
      refine Manifold.eq_of_tendsto_tangentBundle h1 (h2.congr fun t => ?_)
      obtain ⟨e, e'⟩ := hm t
      exact (congrArg (Bundle.TotalSpace.mk (A.incl (γ (sigmoid t)).1.1)) (e' _).symm).trans
        (congrArg (fun q : M => (⟨q, (r 0).frame (s, t) (Pi.single j 1)⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) M)) e)
    have key : Tendsto H (comap (fun a : I × ℝ => ((ε : ℤ) : ℝ) * a.2) atTop) (𝓝 k) := by
      refine A.isInducing_ambient.tendsto_nhds_iff.2
        (Tendsto.prodMk_nhds (((FiberBundle.continuous_proj _ _).tendsto _).comp (ht 0) |>.congr
          fun a => (hH a).1.symm) (tendsto_pi_nhds.2 fun j => ?_))
      have h1 := ht (Pi.single j 1)
      rw [hlk] at h1
      refine h1.congr fun a => ?_
      rw [(hH a).2, ← (hH a).1]
    intro U hU
    obtain ⟨V, hV, hVU⟩ := mem_comap.1 (key hU)
    exact mem_comap.2 ⟨V, hV, fun t ht τ => hVU ht⟩
  have hH0 (t : ℝ) : H (0, t) = γ (sigmoid t) := frame_ext ((hH _).1.trans (hm t).1.symm) fun v =>
    ((hH _).2 v).symm.trans ((hm t).2 v)
  have hbot : comap (fun t => (((-1 : ℤˣ) : ℤ) : ℝ) * t) atTop = atBot := by simp
  have htop : comap (fun t => (((1 : ℤˣ) : ℤ) : ℝ) * t) atTop = atTop := by
    simpa using comap_id' (α := ℝ)
  have hleft := hend hf hr.isContinuousFamily.2.2.1 (fun τ hτ => (hr.isOver τ hτ).2.2.2.2.2.1)
    hr.left (((γ.continuous.tendsto' 0 f γ.source).comp tendsto_sigmoid_atBot).mono_left hbot.le)
  have hright := hend hg hr.isContinuousFamily.2.2.2 (fun τ hτ => (hr.isOver τ hτ).2.2.2.2.2.2)
    hr.right (((γ.continuous.tendsto' 1 g γ.target).comp tendsto_sigmoid_atTop).mono_left htop.le)
  rw [hbot] at hleft
  rw [htop] at hright
  let γ' : Path f g := linePath (f := fun t => H (1, t)) (by fun_prop)
    (fun U hU => (hleft U hU).mono fun t ht => ht 1) fun U hU => (hright U hU).mono fun t ht => ht 1
  have hγ' (t) : γ' (sigmoid t) = H (1, t) := linePath_sigmoid _ _ _ t
  refine ⟨γ', ?_, fun t => ?_⟩
  · rw [← hγ]
    exact (A.spin.map_homotopic (Supplements.homotopic_linePath H.continuous hleft hright
      (fun t => (hH0 t).symm) hγ')).symm
  · rw [hγ']
    exact hH (1, t)

end Families

end SpinFloer.SpinSubmanifold
