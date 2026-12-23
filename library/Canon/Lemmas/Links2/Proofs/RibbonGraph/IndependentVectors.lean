/-
Smooth vectors along a square in a thickened surface that are independent of given ones.
-/
import Canon.Lemmas.Links2.Proofs.RibbonGraph.SquareLift
import Canon.Lemmas.Links2.Proofs.SkeinCategory.VectorCalculus
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Independent vectors along a square

Let `a` be smooth vectors without zeros along a smooth square in `M × ℝ`, for an oriented surface
`M`. Smooth vectors that are independent of `a`, given near two opposite sides of the square, extend
to the square: the vectors independent of a given one are a connected set, so continuous ones exist
by the covering homotopy property, and the smooth vectors on one side of a plane are a convex set.

## Main results

* `Published2.Links.RibbonGraph.exists_independent_square`: continuous vectors.
* `Published2.Links.RibbonGraph.exists_isSmoothAlongAt_independent`: smooth vectors.
-/

open Set Filter Function TopologicalSpace Bundle RibbonGraphB FurtherNotions.SurfaceDeformation
open Published2.Links.SkeinCategory
open scoped ContDiff Topology Manifold

noncomputable section

namespace Published2.Links.RibbonGraph

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- The coordinates `(ξ₁, ξ₂, τ)` of a tangent vector of `M × ℝ`. -/
def tangentCoords (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × ℝ) : ℝ × ℝ × ℝ :=
  ((ξ.1.snd : ℝ × ℝ).1, (ξ.1.snd : ℝ × ℝ).2, ξ.2)

/-- The tangent vector of `M × ℝ` over the point `p` of `M` with the coordinates `v`. -/
abbrev tangentAt (p : M) (v : ℝ × ℝ × ℝ) : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × ℝ :=
  (⟨p, (v.1, v.2.1)⟩, v.2.2)

/-- The vectors along the map `φ` that are independent of the vectors `a`. -/
abbrev IndependentVector {X : Type*} (φ : X → M) (a : X → ℝ × ℝ × ℝ) : Type _ :=
  {q : X × TangentBundle 𝓘(ℝ, ℝ × ℝ) M × ℝ //
    q.2.1.proj = φ q.1 ∧ LinearIndependent ℝ ![a q.1, tangentCoords q.2]}

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

/-- The coordinates of a tangent vector in a trivialisation are those in a chart. -/
theorem trivializationAt_snd_eq {x : M} {ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × ℝ}
    (h : ξ.1.proj ∈ (chartAt (ℝ × ℝ) x).source) :
    ((trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x ξ.1).2.1,
      (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x ξ.1).2.2, ξ.2) =
      mapDeriv (chartAt (ℝ × ℝ) x) ξ.1.proj (tangentCoords ξ) := by
  have : (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x ξ.1).2 =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (chartAt (ℝ × ℝ) x) ξ.1.proj ξ.1.snd := by
    rw [mfderiv_chartAt_eq_tangentCoordChange h]
    rfl
  rw [this]
  rfl

/-- The coordinates of tangent vectors in a chart are continuous. -/
theorem continuousOn_trivializationAt (x : M) :
    ContinuousOn (fun ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × ℝ =>
      ((trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x ξ.1).2.1,
        (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x ξ.1).2.2, ξ.2))
      {ξ | ξ.1.proj ∈ (chartAt (ℝ × ℝ) x).source} := by
  have h : ContinuousOn (fun ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × ℝ =>
      trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x ξ.1)
      {ξ | ξ.1.proj ∈ (chartAt (ℝ × ℝ) x).source} :=
    (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x).continuousOn.comp
      continuous_fst.continuousOn fun ξ hξ => (Trivialization.mem_source _).2 hξ
  exact h.snd.fst.prodMk (h.snd.snd.prodMk continuous_snd.continuousOn)

/-- Independent vectors are carried along a map. -/
theorem exists_transport {X : Type*} [TopologicalSpace X] {φ : X → M} {a : X → ℝ × ℝ × ℝ}
    (ha : Continuous fun z => tangentAt (φ z) (a z))
    (h0 : ∀ z, a z ≠ 0) (z₀ : X) :
    ∃ U : Set X, IsOpen U ∧ z₀ ∈ U ∧ ∃ T : IndependentVector φ a → X → IndependentVector φ a,
      ContinuousOn (fun z : IndependentVector φ a × X => T z.1 z.2) {z | z.1.1.1 ∈ U ∧ z.2 ∈ U} ∧
      (∀ q b', q.1.1 ∈ U → b' ∈ U → (T q b').1.1 = b') ∧ ∀ q, q.1.1 ∈ U → T q q.1.1 = q := by
  set x := φ z₀
  set e := trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ) (M := M)) x
  have hbase : e.baseSet = (chartAt (ℝ × ℝ) x).source := rfl
  -- the coordinates in the chart around `x`
  let c : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × ℝ → ℝ × ℝ × ℝ := fun ξ => ((e ξ.1).2.1, (e ξ.1).2.2, ξ.2)
  have hc : ContinuousOn c {ξ | ξ.1.proj ∈ e.baseSet} := continuousOn_trivializationAt x
  let A : X → ℝ × ℝ × ℝ := fun z => c (tangentAt (φ z) (a z))
  have hφ : Continuous φ := (FiberBundle.continuous_proj (ℝ × ℝ) _).comp ha.fst
  have hA : ContinuousOn A (φ ⁻¹' e.baseSet) := hc.comp ha.continuousOn fun z hz => hz
  have hcoord : ∀ ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × ℝ, ξ.1.proj ∈ e.baseSet →
      c ξ = mapDeriv (chartAt (ℝ × ℝ) x) ξ.1.proj (tangentCoords ξ) := fun ξ hξ =>
    trivializationAt_snd_eq hξ
  have hA' : ∀ z, φ z ∈ e.baseSet → A z = mapDeriv (chartAt (ℝ × ℝ) x) (φ z) (a z) := fun z hz =>
    hcoord _ hz
  have hx : φ z₀ ∈ e.baseSet := mem_chart_source (ℝ × ℝ) x
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ × ℝ × ℝ →L[ℝ] ℝ, ℓ (A z₀) ≠ 0 := by
    refine SeparatingDual.exists_ne_zero' _ fun h => h0 z₀ (mapDeriv_chart_injective hx ?_)
    rw [← hA' z₀ hx, h, map_zero]
  set U : Set X := φ ⁻¹' e.baseSet ∩ A ⁻¹' {v | ℓ v ≠ 0} with hU
  have hUo : IsOpen U := hA.isOpen_inter_preimage (e.open_baseSet.preimage hφ)
    (isOpen_ne.preimage ℓ.continuous)
  -- move the vector, keeping its component along `a`
  let η : IndependentVector φ a → X → ℝ × ℝ × ℝ := fun q z =>
    c q.1.2 + (ℓ (c q.1.2) / ℓ (A q.1.1)) • (A z - A q.1.1)
  let τ : IndependentVector φ a → X → TangentBundle 𝓘(ℝ, ℝ × ℝ) M × ℝ := fun q z =>
    (e.toOpenPartialHomeomorph.symm (φ z, ((η q z).1, (η q z).2.1)), (η q z).2.2)
  have hproj : ∀ q z, z ∈ U → (τ q z).1.proj = φ z := fun q z hz => e.proj_symm_apply' hz.1
  have hcτ : ∀ q z, z ∈ U → c (τ q z) = η q z := fun q z hz => by
    change ((e (τ q z).1).2.1, (e (τ q z).1).2.2, (η q z).2.2) = _
    rw [e.apply_symm_apply' hz.1]
  have hτ : ∀ q z, q.1.1 ∈ U → z ∈ U → LinearIndependent ℝ ![a z, tangentCoords (τ q z)] := by
    intro q z hq hz
    rw [LinearIndependent.pair_iff' (h0 z)]
    intro k hk
    have hk' : k • A z = η q z := by
      rw [← hcτ q z hz, hcoord _ (by rw [hproj q z hz]; exact hz.1), ← hk, map_smul, hproj q z hz,
        hA' z hz.1]
    have hk0 : k = ℓ (c q.1.2) / ℓ (A q.1.1) := by
      have h := congrArg ℓ hk'
      rw [map_smul, map_add, map_smul, map_sub, smul_eq_mul, smul_eq_mul, mul_sub,
        div_mul_cancel₀ _ hq.2] at h
      exact mul_right_cancel₀ hz.2 (by linarith)
    have hq' : c q.1.2 = k • A q.1.1 := by
      have h : k • A z = c q.1.2 + k • (A z - A q.1.1) := by
        rw [hk', hk0]
      rw [smul_sub] at h
      linear_combination (exp := 1) -h
    refine (LinearIndependent.pair_iff' (h0 q.1.1)).1 q.2.2 k
      (mapDeriv_chart_injective (x := x) (p := φ q.1.1) hq.1 ?_)
    rw [map_smul, ← hA' _ hq.1, ← hq', hcoord _ (by rw [q.2.1]; exact hq.1), q.2.1]
  classical
  let T : IndependentVector φ a → X → IndependentVector φ a := fun q z =>
    if h : q.1.1 ∈ U ∧ z ∈ U then ⟨(z, τ q z), hproj q z h.2, hτ q z h.1 h.2⟩ else q
  have hT : ∀ q z, q.1.1 ∈ U → z ∈ U → (T q z).1 = (z, τ q z) := fun q z hq hz =>
    congrArg Subtype.val (dif_pos ⟨hq, hz⟩)
  refine ⟨U, hUo, ⟨hx, hℓ⟩, T, ?_, fun q z hq hz => congrArg Prod.fst (hT q z hq hz),
    fun q hq => Subtype.ext ((hT q _ hq hq).trans (Prod.ext rfl ?_))⟩
  · refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr
      (f := fun w : IndependentVector φ a × X => (w.2, τ w.1 w.2)) ?_ fun w hw => hT _ _ hw.1 hw.2)
    have h1 : Continuous fun w : IndependentVector φ a × X => w.1.1 :=
      continuous_subtype_val.comp continuous_fst
    have h2 : ContinuousOn (fun w : IndependentVector φ a × X => c w.1.1.2)
        {w | w.1.1.1 ∈ U ∧ w.2 ∈ U} :=
      hc.comp h1.snd.continuousOn fun w hw => by
        change w.1.1.2.1.proj ∈ e.baseSet
        rw [w.1.2.1]
        exact hw.1.1
    have h3 : ContinuousOn (fun w : IndependentVector φ a × X => A w.1.1.1)
        {w | w.1.1.1 ∈ U ∧ w.2 ∈ U} := hA.comp h1.fst.continuousOn fun w hw => hw.1.1
    have h4 : ContinuousOn (fun w : IndependentVector φ a × X => A w.2)
        {w | w.1.1.1 ∈ U ∧ w.2 ∈ U} := hA.comp continuous_snd.continuousOn fun w hw => hw.2.1
    have h5 : ContinuousOn (fun w : IndependentVector φ a × X => η w.1 w.2)
        {w | w.1.1.1 ∈ U ∧ w.2 ∈ U} :=
      h2.add (((ℓ.continuous.comp_continuousOn h2).div (ℓ.continuous.comp_continuousOn h3)
        fun w hw => hw.1.2).smul (h4.sub h3))
    refine continuous_snd.continuousOn.prodMk (ContinuousOn.prodMk ?_ h5.snd.snd)
    exact e.toOpenPartialHomeomorph.continuousOn_symm.comp
      ((hφ.comp continuous_snd).continuousOn.prodMk (h5.fst.prodMk h5.snd.fst))
      fun w hw => e.mem_target.2 hw.2.1
  · have h1 : η q q.1.1 = c q.1.2 := by
      change c q.1.2 + _ • (A q.1.1 - A q.1.1) = _
      rw [sub_self, smul_zero, add_zero]
    have h2 : q.1.2.1 ∈ e.source := e.mem_source.2 (by rw [q.2.1]; exact hq.1)
    refine Prod.ext ?_ (congrArg (fun v => v.2.2) h1)
    change e.toOpenPartialHomeomorph.symm (φ q.1.1, ((η q q.1.1).1, (η q q.1.1).2.1)) = _
    rw [h1, ← q.2.1]
    exact e.symm_apply_mk_proj h2

/-- The vectors at a point that are independent of a given one are joined by paths. -/
theorem exists_path_fibre {X : Type*} [TopologicalSpace X] {φ : X → M} {a : X → ℝ × ℝ × ℝ}
    (h0 : ∀ z, a z ≠ 0) (p q : IndependentVector φ a) (h : p.1.1 = q.1.1) :
    ∃ δ : Path p q, ∀ s, (δ s).1.1 = p.1.1 := by
  obtain ⟨⟨z, ⟨m, v⟩, τ⟩, hm, hp⟩ := p
  obtain ⟨⟨z', ⟨m', v'⟩, τ'⟩, hm', hq⟩ := q
  obtain rfl : z = z' := h
  obtain rfl : m = φ z := hm
  obtain rfl : m' = φ z := hm'
  have hpc : IsPathConnected {v | LinearIndependent ℝ ![a z, v]} := by
    have e : {v | LinearIndependent ℝ ![a z, v]} =
        ((Submodule.span ℝ {a z} : Submodule ℝ (ℝ × ℝ × ℝ)) : Set (ℝ × ℝ × ℝ))ᶜ := by
      ext v
      rw [mem_ofPred_eq, LinearIndependent.pair_iff' (h0 z), mem_compl_iff, SetLike.mem_coe,
        Submodule.mem_span_singleton, not_exists]
    rw [e]
    refine isPathConnected_compl_of_one_lt_codim (Module.lt_rank_of_lt_finrank ?_)
    have h1 := (Submodule.span ℝ {a z} : Submodule ℝ (ℝ × ℝ × ℝ)).finrank_quotient_add_finrank
    rw [finrank_span_singleton (h0 z)] at h1
    simp at h1
    omega
  obtain ⟨γ, hγ⟩ := hpc.joinedIn _ hp _ hq
  refine ⟨⟨⟨fun s => ⟨(z, tangentAt (φ z) (γ s)), rfl, hγ s⟩, ?_⟩, ?_, ?_⟩,
    fun s => rfl⟩
  · refine Continuous.subtype_mk (continuous_const.prodMk (Continuous.prodMk ?_ (by fun_prop))) _
    exact (FiberBundle.continuous_totalSpaceMk (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) (φ z)).comp
      (by fun_prop : Continuous fun s => ((γ s).1, (γ s).2.1))
  · exact Subtype.ext (congrArg (fun v => (z, tangentAt (φ z) v)) γ.source)
  · exact Subtype.ext (congrArg (fun v => (z, tangentAt (φ z) v)) γ.target)

/-- **Vectors over a square with two prescribed sides.** Continuous vectors along two opposite sides
of a square that are independent of the vectors `a` extend to the square. -/
theorem exists_independent_square {φ : unitInterval × unitInterval → M}
    {a : unitInterval × unitInterval → ℝ × ℝ × ℝ}
    (ha : Continuous fun z => tangentAt (φ z) (a z))
    (h0 : ∀ z, a z ≠ 0) {w w' : unitInterval → ℝ × ℝ × ℝ}
    (hw : Continuous fun t => tangentAt (φ (t, 0)) (w t))
    (hw' : Continuous fun t => tangentAt (φ (t, 1)) (w' t))
    (hi : ∀ t, LinearIndependent ℝ ![a (t, 0), w t])
    (hi' : ∀ t, LinearIndependent ℝ ![a (t, 1), w' t]) :
    ∃ b : unitInterval × unitInterval → ℝ × ℝ × ℝ, (Continuous fun z => tangentAt (φ z) (b z)) ∧
      (∀ z, LinearIndependent ℝ ![a z, b z]) ∧ (∀ t, b (t, 0) = w t) ∧ ∀ t, b (t, 1) = w' t := by
  let g : C(unitInterval, IndependentVector φ a) :=
    ⟨fun t => ⟨((t, 0), tangentAt (φ (t, 0)) (w t)), rfl, hi t⟩,
      Continuous.subtype_mk ((continuous_id.prodMk continuous_const).prodMk hw) _⟩
  let g' : C(unitInterval, IndependentVector φ a) :=
    ⟨fun t => ⟨((t, 1), tangentAt (φ (t, 1)) (w' t)), rfl, hi' t⟩,
      Continuous.subtype_mk ((continuous_id.prodMk continuous_const).prodMk hw') _⟩
  obtain ⟨H, hH, hH0, hH1⟩ := exists_lift_square (pr := fun q : IndependentVector φ a => q.1.1)
    (exists_transport ha h0) (exists_path_fibre h0) ⟨Prod.swap, continuous_swap⟩ g g'
    (fun t => rfl) fun t => rfl
  have e : ∀ z : unitInterval × unitInterval, (H (z.2, z.1)).1.1 = z := fun z => hH (z.2, z.1)
  refine ⟨fun z => tangentCoords (H (z.2, z.1)).1.2, ?_, fun z => ?_, fun t => ?_, fun t => ?_⟩
  · have h : Continuous fun z : unitInterval × unitInterval => (H (z.2, z.1)).1.2 := by fun_prop
    refine h.congr fun z => ?_
    have h1 : (H (z.2, z.1)).1.2.1.proj = φ z := (H (z.2, z.1)).2.1.trans (congrArg φ (e z))
    rw [← h1]
    rfl
  · have h := (H (z.2, z.1)).2.2
    rwa [e] at h
  · change tangentCoords (H (0, t)).1.2 = _
    rw [hH0]
    rfl
  · change tangentCoords (H (1, t)).1.2 = _
    rw [hH1]
    rfl

/-- The coordinates of continuous vectors along a map are continuous. -/
theorem continuousAt_mapDeriv {X : Type*} [TopologicalSpace X] {φ : X → M} {b : X → ℝ × ℝ × ℝ}
    {z : X}
    (h : ContinuousAt (fun y => tangentAt (φ y) (b y)) z) :
    ContinuousAt (fun y => mapDeriv (chartAt (ℝ × ℝ) (φ z)) (φ y) (b y)) z := by
  have hx : φ z ∈ (chartAt (ℝ × ℝ) (φ z)).source := mem_chart_source (ℝ × ℝ) (φ z)
  have hφ : ContinuousAt φ z := (FiberBundle.continuous_proj (ℝ × ℝ) _).continuousAt.comp h.fst
  have ho : {ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × ℝ | ξ.1.proj ∈ (chartAt (ℝ × ℝ) (φ z)).source} ∈
      𝓝 (tangentAt (φ z) (b z)) :=
    ((chartAt (ℝ × ℝ) (φ z)).open_source.preimage
      ((FiberBundle.continuous_proj (ℝ × ℝ) _).comp continuous_fst)).mem_nhds hx
  refine ContinuousAt.congr (ContinuousAt.comp
    (g := fun ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × ℝ =>
      ((trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) (φ z) ξ.1).2.1,
        (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) (φ z) ξ.1).2.2, ξ.2))
    ((continuousOn_trivializationAt (φ z)).continuousAt ho) h) ?_
  filter_upwards [hφ ((chartAt (ℝ × ℝ) (φ z)).open_source.mem_nhds hx)] with y hy
  exact trivializationAt_snd_eq hy

/-- Smooth vectors along a map are a continuous map into the tangent bundle. -/
theorem continuousAt_of_isSmoothAlongAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → M × ℝ} {n : E → ℝ × ℝ × ℝ} {z : E} (h : IsSmoothAlongAt f n univ z) :
    ContinuousAt (fun y => tangentAt (f y).1 (n y)) z :=
  ((continuousWithinAt_univ _ _).1 h.1.continuousWithinAt).prodMk
    ((continuousWithinAt_univ _ _).1 h.2.continuousWithinAt)

/-- The determinant of three vectors does not change when they are permuted cyclically. -/
theorem det3_rotate (u v w : ℝ × ℝ × ℝ) : det3 v w u = det3 u v w := by
  simp only [det3]
  ring

/-- Two of three vectors with a determinant that is not zero are independent. -/
theorem linearIndependent_of_det3 {u v w : ℝ × ℝ × ℝ} (h : det3 u v w ≠ 0) :
    LinearIndependent ℝ ![u, v] := by
  have hu : u ≠ 0 := fun hu => h (by rw [hu, det3_zero_left])
  refine (LinearIndependent.pair_iff' hu).2 fun k hk => h ?_
  rw [← hk, ← det3_rotate, ← det3_rotate]
  simpa using det3_combination w u 0 k

/-- **Smooth vectors along a square with prescribed values near two sides.** -/
theorem exists_isSmoothAlongAt_independent [IsOrientedAtlas M] {f : ℝ × ℝ → M × ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun z => (f z).1) {a : ℝ × ℝ → ℝ × ℝ × ℝ}
    (ha : ∀ z, IsSmoothAlongAt f a univ z) (h0 : ∀ z ∈ unitSquare, a z ≠ 0)
    {W : Bool → ℝ × ℝ → ℝ × ℝ × ℝ}
    (hW : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ z in 𝓝 (t, level e), IsSmoothAlongAt f (W e) univ z)
    (hi : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![a (t, level e), W e (t, level e)]) :
    ∃ n : ℝ × ℝ → ℝ × ℝ × ℝ, (∀ z, IsSmoothAlongAt f n univ z) ∧
      (∀ z ∈ unitSquare, LinearIndependent ℝ ![a z, n z]) ∧
      ∃ ε > 0, ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, |s - level e| ≤ ε → n (t, s) = W e (t, s) := by
  have hW0 : ∀ e, Continuous fun t : unitInterval =>
      tangentAt (f ((t : ℝ), level e)).1 (W e (t, level e)) := fun e =>
    continuous_iff_continuousAt.2 fun t =>
      (continuousAt_of_isSmoothAlongAt (hW e t t.2).self_of_nhds).comp
        (f := fun t : unitInterval => ((t : ℝ), level e)) (by fun_prop)
  -- continuous vectors on the square
  obtain ⟨b, hb, hab, hb0, hb1⟩ := exists_independent_square
    (φ := fun z : unitInterval × unitInterval => (f ((z.1 : ℝ), (z.2 : ℝ))).1)
    (a := fun z => a ((z.1 : ℝ), (z.2 : ℝ))) (w := fun t => W false ((t : ℝ), 0))
    (w' := fun t => W true ((t : ℝ), 1)) (continuous_iff_continuousAt.2 fun z =>
      (continuousAt_of_isSmoothAlongAt (ha _)).comp
        (f := fun z : unitInterval × unitInterval => ((z.1 : ℝ), (z.2 : ℝ))) (by fun_prop))
    (fun z => h0 _ ⟨z.1.2, z.2.2⟩) (hW0 false) (hW0 true) (fun t => hi false t t.2)
    fun t => hi true t t.2
  let P : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hPc : Continuous P := continuous_projIcc
  have hP : ∀ z ∈ unitSquare, ((P z.1 : ℝ), (P z.2 : ℝ)) = z := fun z hz =>
    Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one hz.1))
      (congrArg Subtype.val (projIcc_of_mem zero_le_one hz.2))
  have hQ : IsClosed unitSquare := isClosed_Icc.prod isClosed_Icc
  have hac : ∀ {n : ℝ × ℝ → ℝ × ℝ × ℝ} {S : Set (ℝ × ℝ)} {z}, IsSmoothAlongAt f n univ z →
      ContinuousWithinAt (fun y => mapDeriv (chartAt (ℝ × ℝ) (f z).1) (f y).1 (n y)) S z :=
    fun h => (continuousAt_mapDeriv (φ := fun z => (f z).1)
      (continuousAt_of_isSmoothAlongAt h)).continuousWithinAt
  have hbc : ∀ z ∈ unitSquare, ContinuousWithinAt (fun y =>
      mapDeriv (chartAt (ℝ × ℝ) (f z).1) (f y).1 (b (P y.1, P y.2))) unitSquare z := fun z hz => by
    have h := (continuousAt_mapDeriv (φ := fun y : ℝ × ℝ => (f ((P y.1 : ℝ), (P y.2 : ℝ))).1)
      (b := fun y => b (P y.1, P y.2)) (z := z)
      (hb.comp ((hPc.comp continuous_fst).prodMk (hPc.comp continuous_snd))).continuousAt
      ).continuousWithinAt (s := unitSquare)
    simp only [hP z hz] at h
    refine h.congr (fun y hy => ?_) ?_
    · rw [hP y hy]
    · rw [hP z hz]
  have hab' : ∀ z ∈ unitSquare, LinearIndependent ℝ ![a z, b (P z.1, P z.2)] := fun z hz => by
    have h := hab (P z.1, P z.2)
    rwa [hP z hz] at h
  -- smooth vectors on one side of the plane of `a` and these
  obtain ⟨c, hc, hcpos, -⟩ := exists_isSmoothAlongAt_det3_pos hf hQ isClosed_empty (w := a)
    (fun z _ => hac (ha z)) hbc hab' (fun z hz => absurd hz (notMem_empty z))
    fun z hz => absurd hz.2 (notMem_empty z)
  have hbW : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, b (P t, P (level e)) = W e (t, level e) := fun e t ht => by
    have ht' : (P t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
    cases e
    · refine (congrArg (fun x => b (P t, x)) (projIcc_left zero_le_one)).trans
        ((hb0 (P t)).trans ?_)
      rw [ht']
      rfl
    · refine (congrArg (fun x => b (P t, x)) (projIcc_right zero_le_one)).trans
        ((hb1 (P t)).trans ?_)
      rw [ht']
      rfl
  -- strips at the two sides
  have hstrip : ∀ e, ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, |s - level e| ≤ ε →
      (∀ᶠ z in 𝓝 (t, s), IsSmoothAlongAt f (W e) univ z) ∧
        0 < det3 (c (t, s)) (a (t, s)) (W e (t, s)) := by
    intro e
    let O : Set (ℝ × ℝ) := {z | ∀ᶠ y in 𝓝 z, (∀ᶠ x in 𝓝 y, IsSmoothAlongAt f (W e) univ x) ∧
      0 < det3 (c y) (a y) (W e y)}
    have hO : IsOpen O := isOpen_setOfPred_eventually_nhds
    have hsub : Icc (0 : ℝ) 1 ×ˢ {level e} ⊆ O := by
      rintro ⟨t, s⟩ ⟨ht, hs⟩
      obtain rfl : s = level e := hs
      have hz : ((t, level e) : ℝ × ℝ) ∈ unitSquare := ⟨ht, level_mem_Icc e⟩
      have h1 : 0 < det3 (c (t, level e)) (a (t, level e)) (W e (t, level e)) := by
        have h := hcpos _ hz
        rw [hbW e t ht] at h
        refine h.trans_eq ?_
        simp only [det3]
        ring
      have h2 := eventually_det3_pos hf.continuous (S := univ) (hac (hc (t, level e)))
        (hac (ha (t, level e))) (hac (hW e t ht).self_of_nhds) h1
      rw [nhdsWithin_univ] at h2
      exact (hW e t ht).eventually_nhds.and h2
    obtain ⟨ε, hε, hεO⟩ :=
      (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open hO hsub
    refine ⟨ε, hε, fun t ht s hs => ?_⟩
    have : ((t, s) : ℝ × ℝ) ∈ O := hεO (Metric.mem_cthickening_of_dist_le _ (t, level e) _ _
      ⟨ht, rfl⟩ (by simpa [Prod.dist_eq, Real.dist_eq] using hs))
    exact this.self_of_nhds
  choose ε hε hstrip using hstrip
  obtain ⟨δ, hδ, hδε, hδ2⟩ : ∃ δ > 0, (∀ e, δ ≤ ε e) ∧ δ < 1 / 2 := by
    refine ⟨min (min (ε false) (ε true)) (1 / 4), lt_min (lt_min (hε _) (hε _)) (by norm_num),
      fun e => (min_le_left _ _).trans ?_, (min_le_right _ _).trans_lt (by norm_num)⟩
    cases e
    exacts [min_le_left _ _, min_le_right _ _]
  let Z : Set (ℝ × ℝ) := {z | z.1 ∈ Icc (0 : ℝ) 1} ∩ ⋃ e, {z | |z.2 - level e| ≤ δ}
  have hZ : IsClosed Z := (isClosed_Icc.preimage continuous_fst).inter
    (isClosed_iUnion_of_finite fun e => isClosed_le (by fun_prop) continuous_const)
  let w : ℝ × ℝ → ℝ × ℝ × ℝ := fun z => if z.2 < 1 / 2 then W false z else W true z
  have hwW : ∀ e z, |z.2 - level e| ≤ δ → ∀ᶠ y in 𝓝 z, w y = W e y := by
    rintro (_ | _) z hz
    · have h : z.2 < 1 / 2 := by
        have := (abs_le.1 hz).2
        simp only [level] at this
        norm_num at this
        linarith
      filter_upwards [continuous_snd.continuousAt.eventually (eventually_lt_nhds h)] with y hy
      exact if_pos hy
    · have h : 1 / 2 < z.2 := by
        have := (abs_le.1 hz).1
        simp only [level] at this
        norm_num at this
        linarith
      filter_upwards [continuous_snd.continuousAt.eventually (eventually_gt_nhds h)] with y hy
      exact if_neg hy.not_gt
  have hca : ∀ z ∈ unitSquare, LinearIndependent ℝ ![c z, a z] := fun z hz =>
    linearIndependent_of_det3 (by
      rw [det3_rotate, det3_rotate]
      exact (hcpos z hz).ne')
  obtain ⟨n, hn, hnpos, hnZ⟩ := exists_isSmoothAlongAt_det3_pos hf hQ hZ (w := w)
    (fun z _ => hac (hc z)) (fun z _ => hac (ha z)) hca (fun z hz => by
      obtain ⟨hz1, e, hz2⟩ := hz.imp_right mem_iUnion.1
      refine ⟨W e, ?_⟩
      filter_upwards [(hstrip e z.1 hz1 z.2 (hz2.trans (hδε e))).1, hwW e z hz2] with y h1 h2
      exact ⟨h1, fun _ => h2.symm⟩) fun z hz => by
      obtain ⟨hz1, e, hz2⟩ := hz.2.imp_right mem_iUnion.1
      rw [(hwW e z hz2).self_of_nhds]
      exact (hstrip e z.1 hz1 z.2 (hz2.trans (hδε e))).2
  refine ⟨n, hn, fun z hz => linearIndependent_of_det3 (w := c z) ?_, δ, hδ, fun e t ht s hs =>
    (hnZ (t, s) ⟨ht, mem_iUnion.2 ⟨e, hs⟩⟩).trans (hwW e (t, s) hs).self_of_nhds⟩
  rw [det3_rotate]
  exact (hnpos z hz).ne'

end Published2.Links.RibbonGraph
