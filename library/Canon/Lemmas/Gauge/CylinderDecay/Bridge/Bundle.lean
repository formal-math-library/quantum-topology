/-
A bundle of a three-dimensional group and its connections in coordinate systems.
-/
import Canon.Gauge.MatrixBundle.HalfCylinder
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.Charts
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.ChartForms
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.GaugePair

/-!
# A bundle in coordinate systems

A bundle with a Lie frame is, in finitely many coordinate systems inside members of its cover, a
bundle of a coordinate model: the changes of trivialisation act by conjugation, and the components
of a connection form a connection of the model with the same curvature.

## Main definitions

* `Gauge.CylinderDecay.transitionIn`: a transition function in coordinates.
* `Gauge.CylinderDecay.localForm`: the components of a form in the fibre.
* `Gauge.CylinderDecay.Charts.bundleRot`: the changes of trivialisation of the fibre.
* `Gauge.CylinderDecay.IsPresentation`: a model made from coordinate systems and the bundle.

## Main results

* `Gauge.CylinderDecay.toAlg_curv_localForm`: the curvature in coordinates.
* `Gauge.CylinderDecay.IsPresentation.isConn_localForm`: connections of the bundle are connections
  of the model.
-/

open scoped Manifold ContDiff Topology
open Filter Set

set_option maxSynthPendingDepth 3

noncomputable section

universe u w

namespace Gauge.CylinderDecay

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : MatrixBundle.{w} (𝓡 3) M G} {ψ : OpenPartialHomeomorph M Coord} {x : Coord}

variable (P) in
/-- A transition function of the bundle in coordinates. -/
def transitionIn (ψ : OpenPartialHomeomorph M Coord) (i j : P.ι) (y : Coord) : 𝔸 :=
  P.transition i j (ψ.symm y)

/-- Transition functions in coordinates are changes of trivialisation. -/
theorem isGaugePair_transitionIn (h : IsSmoothSystem ψ) (i j : P.ι) :
    IsGaugePair G (transitionIn P ψ i j) (transitionIn P ψ j i)
      (ψ.target ∩ ψ.symm ⁻¹' (P.baseSet i ∩ P.baseSet j)) where
  isOpen := ψ.isOpen_inter_preimage_symm ((P.isOpen_baseSet i).inter (P.isOpen_baseSet j))
  smooth := contMDiffOn_iff_contDiffOn.1 ((P.contMDiffOn_transition i j).comp
    (h.contMDiffOn_symm.mono inter_subset_left) fun _ hy => hy.2)
  smooth_inv := contMDiffOn_iff_contDiffOn.1 ((P.contMDiffOn_transition j i).comp
    (h.contMDiffOn_symm.mono inter_subset_left) fun _ hy => ⟨hy.2.2, hy.2.1⟩)
  mem _ hy := P.transition_mem i j _ hy.2
  mem_inv _ hy := P.transition_mem j i _ ⟨hy.2.2, hy.2.1⟩
  mul_inv _ hy := (P.transition_mul i j i _ ⟨hy.2, hy.2.1⟩).trans (P.transition_self i _ hy.2.1)
  inv_mul _ hy := (P.transition_mul j i j _ ⟨⟨hy.2.2, hy.2.1⟩, hy.2.2⟩).trans
    (P.transition_self j _ hy.2.2)

/-- The cocycle law in coordinates. -/
theorem transitionIn_mul {i j k : P.ι} (hi : ψ.symm x ∈ P.baseSet i) (hj : ψ.symm x ∈ P.baseSet j)
    (hk : ψ.symm x ∈ P.baseSet k) :
    transitionIn P ψ i j x * transitionIn P ψ j k x = transitionIn P ψ i k x :=
  P.transition_mul i j k _ ⟨⟨hi, hj⟩, hk⟩

/-- The cocycle law in coordinates near a point. -/
theorem transitionIn_mul_eventuallyEq (h : IsSmoothSystem ψ) {i j k : P.ι} (hx : x ∈ ψ.target)
    (hi : ψ.symm x ∈ P.baseSet i) (hj : ψ.symm x ∈ P.baseSet j)
    (hk : ψ.symm x ∈ P.baseSet k) :
    (fun y => transitionIn P ψ i j y * transitionIn P ψ j k y) =ᶠ[𝓝 x] transitionIn P ψ i k := by
  filter_upwards [(h.contMDiffAt_symm hx).continuousAt.preimage_mem_nhds
    ((((P.isOpen_baseSet i).inter (P.isOpen_baseSet j)).inter (P.isOpen_baseSet k)).mem_nhds
      ⟨⟨hi, hj⟩, hk⟩)] with y hy
  exact transitionIn_mul hy.1.1 hy.1.2 hy.2

/-- The components of a connection change by the action of the transition function. -/
theorem coordOneForm_transition (h : IsSmoothSystem ψ) (A : P.Connection) {i j : P.ι}
    (hx : x ∈ ψ.target) (hi : ψ.symm x ∈ P.baseSet i) (hj : ψ.symm x ∈ P.baseSet j) (l : Fin 3) :
    coordOneForm ψ (A.form j) l x = transport (transitionIn P ψ i j) (transitionIn P ψ j i)
      (coordOneForm ψ (A.form i) l x) l x := by
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, 𝔸) (P.transition i j) (ψ.symm x) :=
    ((P.contMDiffOn_transition i j).contMDiffAt
      (((P.isOpen_baseSet i).inter (P.isOpen_baseSet j)).mem_nhds ⟨hi, hj⟩)).mdifferentiableAt
        (by simp)
  rw [coordOneForm_apply, coordOneForm_apply, A.compatible i j _ ⟨hi, hj⟩, transport]
  congr 2
  exact (h.pd_comp_symm hx hd l).symm

/-- The components of a connection lie in the Lie algebra. -/
theorem coordOneForm_mem_lieAlgebra (A : P.Connection) {k : P.ι} (hk : ψ.symm x ∈ P.baseSet k)
    (l : Fin 3) : coordOneForm ψ (A.form k) l x ∈ lieAlgebra G := by
  rw [coordOneForm_apply]
  exact A.mem_lieAlgebra k _ hk _

/-- The components in the fibre of a one-form in coordinates. -/
def localForm (L : LieFrame G) (ψ : OpenPartialHomeomorph M Coord)
    (η : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] 𝔸) (l : Fin 3) (x : Coord) : Fib :=
  L.coord (coordOneForm ψ η l x)

variable (L : LieFrame G)

/-- The element of a component of a connection. -/
theorem toAlg_localForm (A : P.Connection) {k : P.ι} (hk : ψ.symm x ∈ P.baseSet k) (l : Fin 3) :
    L.toAlg (localForm L ψ (A.form k) l x) = coordOneForm ψ (A.form k) l x :=
  L.toAlg_coord (coordOneForm_mem_lieAlgebra A hk l)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The components of a smooth form are smooth. -/
theorem contDiffOn_coordOneForm {s : Set Coord}
    {η : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] 𝔸}
    (hη : ContDiffOn ℝ ∞ (coordForm ψ η) s) (l : Fin 3) :
    ContDiffOn ℝ ∞ (coordOneForm ψ η l) s :=
  (ContinuousAlternatingMap.apply ℝ Coord 𝔸
    (![Pi.single l 1] : Fin 1 → Coord)).contDiff.comp_contDiffOn hη

/-- The components of a connection are smooth. -/
theorem contDiffOn_localForm (h : IsSmoothSystem ψ) (A : P.Connection) (k : P.ι) (l : Fin 3) :
    ContDiffOn ℝ ∞ (localForm L ψ (A.form k) l) (ψ.target ∩ ψ.symm ⁻¹' P.baseSet k) :=
  L.coord.contDiff.comp_contDiffOn
    (contDiffOn_coordOneForm (h.contDiffOn_coordForm (P.isOpen_baseSet k) (A.smoothOn k)) l)

/-- The components of a connection on the half cylinder are smooth in time and space. -/
theorem contDiffOn_localForm_spatial (h : IsSmoothSystem ψ)
    (A : MatrixBundle.HalfCylinderConnection P) (k : P.ι) (hk : ψ.source ⊆ P.baseSet k)
    (l : Fin 3) :
    ContDiffOn ℝ ∞ (fun q : ℝ × Coord => localForm L ψ ((A.spatial q.1).form k) l q.2)
      (Ici 0 ×ˢ ψ.target) := by
  have h1 := h.contDiffOn_pullback_family (η := fun s => (A.spatial s).form k)
    (P.isOpen_baseSet k) (fun p₀ => A.smoothOn_spatial k p₀)
  have e : ψ.target ∩ ψ.symm ⁻¹' P.baseSet k = ψ.target :=
    inter_eq_left.2 fun y hy => hk (ψ.map_target hy)
  rw [e] at h1
  exact (L.coord ∘L ContinuousAlternatingMap.apply ℝ Coord 𝔸
    (![Pi.single l 1] : Fin 1 → Coord)).contDiff.comp_contDiffOn h1

/-- The exterior derivative of a one-form on two standard vectors. -/
theorem coordForm_extDeriv_single (h : IsSmoothSystem ψ) {U : Set M} (hU : IsOpen U)
    {η : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] 𝔸}
    (hη : ∀ p₀ : M, ContDiffOn ℝ ∞ (Manifold.formInChartB (𝓡 3) p₀ η)
      ((extChartAt (𝓡 3) p₀).target ∩ (extChartAt (𝓡 3) p₀).symm ⁻¹' U))
    (hx : x ∈ ψ.target) (hxU : ψ.symm x ∈ U) (a b : Fin 3) :
    coordForm ψ (Manifold.extDeriv (𝓡 3) η) x ![Pi.single a 1, Pi.single b 1] =
      pd a (coordOneForm ψ η b) x - pd b (coordOneForm ψ η a) x := by
  rw [h.coordForm_extDeriv hU hη hx hxU, ← Manifold.extDeriv_self]
  exact Manifold.extDeriv_oneForm_apply
    (((h.contDiffOn_coordForm hU hη).contDiffAt
      ((ψ.isOpen_inter_preimage_symm hU).mem_nhds ⟨hx, hxU⟩)).differentiableAt (by simp)) _ _

omit [IsManifold (𝓡 3) ∞ M] in
/-- The wedge product of two one-forms on two standard vectors. -/
theorem coordForm_wedgeOne_single (B : 𝔸 →L[ℝ] 𝔸 →L[ℝ] 𝔸)
    (η η' : (p : M) → TangentSpace (𝓡 3) p [⋀^Fin 1]→L[ℝ] 𝔸) (x : Coord) (a b : Fin 3) :
    coordForm ψ (Manifold.wedgeOne (𝓡 3) B η η') x ![Pi.single a 1, Pi.single b 1] =
      B (coordOneForm ψ η a x) (coordOneForm ψ η' b x) -
        B (coordOneForm ψ η b x) (coordOneForm ψ η' a x) := by
  have h := congrFun (Manifold.pullback_wedgeOne (I := 𝓘(ℝ, Coord)) ψ.symm B η η') x
  exact (congrArg (fun T : Coord [⋀^Fin 2]→L[ℝ] 𝔸 => T ![Pi.single a 1, Pi.single b 1]) h).trans
    (Manifold.wedgeOne_apply_one (I := 𝓘(ℝ, Coord)) B _ _ x
      (Pi.single a 1 : Coord) (Pi.single b 1 : Coord))

/-- The curvature on two standard vectors. -/
theorem coordForm_curvature_single (h : IsSmoothSystem ψ) (A : P.Connection) {k : P.ι}
    (hx : x ∈ ψ.target) (hk : ψ.symm x ∈ P.baseSet k) (a b : Fin 3) :
    coordForm ψ (A.curvature k) x ![Pi.single a 1, Pi.single b 1] =
      pd a (coordOneForm ψ (A.form k) b) x - pd b (coordOneForm ψ (A.form k) a) x +
        (coordOneForm ψ (A.form k) a x * coordOneForm ψ (A.form k) b x -
          coordOneForm ψ (A.form k) b x * coordOneForm ψ (A.form k) a x) := by
  have h1 := congrFun (Manifold.pullback_add (I := 𝓘(ℝ, Coord)) (I' := 𝓡 3) ψ.symm
    (Manifold.extDeriv (𝓡 3) (A.form k))
    (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ 𝔸) (A.form k) (A.form k))) x
  refine (congrArg (fun T : Coord [⋀^Fin 2]→L[ℝ] 𝔸 => T ![Pi.single a 1, Pi.single b 1]) h1).trans
    ?_
  exact congrArg₂ (· + ·)
    (coordForm_extDeriv_single h (P.isOpen_baseSet k) (A.smoothOn k) hx hk a b)
    (coordForm_wedgeOne_single (ψ := ψ) (ContinuousLinearMap.mul ℝ 𝔸) (A.form k) (A.form k) x a b)

/-- **The curvature in coordinates.** -/
theorem toAlg_curv_localForm (h : IsSmoothSystem ψ) (A : P.Connection) {k : P.ι}
    (hx : x ∈ ψ.target) (hk : ψ.symm x ∈ P.baseSet k) (l : Fin 3) :
    L.toAlg (curv (localForm L ψ (A.form k)) l x) =
      coordForm ψ (A.curvature k) x ![Pi.single (l + 1) 1, Pi.single (l + 2) 1] := by
  have hs := ψ.isOpen_inter_preimage_symm (P.isOpen_baseSet k)
  have hd : ∀ a b, L.toAlg (pd a (localForm L ψ (A.form k) b) x) =
      pd a (coordOneForm ψ (A.form k) b) x := fun a b => by
    rw [← pd_clm_comp L.toAlg
      (differentiableAt_of_contDiffOn hs (contDiffOn_localForm L h A k b) ⟨hx, hk⟩)]
    exact pd_congr
      (Filter.eventuallyEq_of_mem (hs.mem_nhds ⟨hx, hk⟩) fun y hy => toAlg_localForm L A hy.2 b) a
  rw [coordForm_curvature_single h A hx hk, curv, map_add, map_sub, L.toAlg_br, hd, hd,
    toAlg_localForm L A hk, toAlg_localForm L A hk]

/-- An alternating two-form on coordinate space that vanishes on the three pairs of standard
vectors in cyclic order is zero. -/
theorem twoForm_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : Coord [⋀^Fin 2]→L[ℝ] V)
    (h : ∀ l : Fin 3, T ![Pi.single (l + 1) 1, Pi.single (l + 2) 1] = 0) : T = 0 := by
  have hsw : ∀ u v : Coord, T ![v, u] = -T ![u, v] := fun u v => by
    have h1 := T.toAlternatingMap.map_swap ![u, v] (show (0 : Fin 2) ≠ 1 by decide)
    rw [show ![u, v] ∘ Equiv.swap (0 : Fin 2) 1 = ![v, u] from
      funext fun t => by fin_cases t <;> rfl] at h1
    exact h1
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    (Module.Basis.ext_alternating (Pi.basisFun ℝ (Fin 3)) fun v hv => ?_)
  have hne : v 0 ≠ v 1 := fun e => absurd (hv e) (by decide)
  rw [show (fun i => Pi.basisFun ℝ (Fin 3) (v i)) = ![Pi.single (v 0) 1, Pi.single (v 1) 1] from
    funext fun i => by fin_cases i <;> simp [Pi.basisFun_apply]]
  show T _ = 0
  have h0 : T ![Pi.single (1 : Fin 3) 1, Pi.single (2 : Fin 3) 1] = 0 := h 0
  have h1 : T ![Pi.single (2 : Fin 3) 1, Pi.single (0 : Fin 3) 1] = 0 := h 1
  have h2 : T ![Pi.single (0 : Fin 3) 1, Pi.single (1 : Fin 3) 1] = 0 := h 2
  revert hne
  generalize v 0 = a
  generalize v 1 = b
  intro hne
  fin_cases a <;> fin_cases b <;> first | exact (hne rfl).elim | assumption | skip
  all_goals rw [hsw, neg_eq_zero]; assumption

/-- The curvature vanishes at a point if it does in coordinates there. -/
theorem curvature_eq_zero_of_curv (h : IsSmoothSystem ψ) (A : P.Connection) {k : P.ι}
    (hx : x ∈ ψ.target) (hk : ψ.symm x ∈ P.baseSet k)
    (h0 : ∀ l, curv (localForm L ψ (A.form k)) l x = 0) : A.curvature k (ψ.symm x) = 0 := by
  have hT : coordForm ψ (A.curvature k) x = 0 := twoForm_eq_zero _ fun l => by
    rw [← toAlg_curv_localForm L h A hx hk, h0, map_zero]
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h1 := congrArg (fun T : Coord [⋀^Fin 2]→L[ℝ] 𝔸 =>
    T fun j => mfderiv (𝓡 3) 𝓘(ℝ, Coord) ψ (ψ.symm x) (v j)) hT
  replace h1 : A.curvature k (ψ.symm x) (fun j => mfderiv 𝓘(ℝ, Coord) (𝓡 3) ψ.symm x
      (mfderiv (𝓡 3) 𝓘(ℝ, Coord) ψ (ψ.symm x) (v j))) = 0 := h1
  refine Eq.trans (congrArg (A.curvature k (ψ.symm x)) (funext fun j => ?_)) h1
  have h2 := h.mfderiv_symm_mfderiv (ψ.map_target hx) (v j)
  rw [ψ.right_inv hx] at h2
  exact h2.symm

variable {o : Manifold.Orientation (𝓡 3) M} {ι : Type} [Fintype ι] (C : Charts o P.baseSet ι)

/-- The changes of trivialisation of the fibre between two coordinate systems. -/
def Charts.bundleRot (L : LieFrame G) (γ δ : ι) (x : Coord) : Fib →L[ℝ] Fib :=
  L.adjoint (transitionIn P (C.ψ γ) (C.index γ) (C.index δ) x)
    (transitionIn P (C.ψ γ) (C.index δ) (C.index γ) x)

/-- An overlap lies where both trivialisations are defined. -/
theorem Charts.chartOverlap_subset (γ δ : ι) : chartOverlap (C.ψ γ) (C.ψ δ) ⊆
    (C.ψ γ).target ∩ (C.ψ γ).symm ⁻¹' (P.baseSet (C.index γ) ∩ P.baseSet (C.index δ)) :=
  fun _ hx => ⟨hx.1, C.source_subset γ ((C.ψ γ).map_target hx.1), C.source_subset δ hx.2⟩

/-- The transition function of two systems on their overlap. -/
theorem Charts.isGaugePair_overlap (γ δ : ι) :
    IsGaugePair G (transitionIn P (C.ψ γ) (C.index γ) (C.index δ))
      (transitionIn P (C.ψ γ) (C.index δ) (C.index γ)) (chartOverlap (C.ψ γ) (C.ψ δ)) :=
  (isGaugePair_transitionIn (C.smooth γ) _ _).mono (C.isOpen_chartOverlap γ δ)
    (C.chartOverlap_subset γ δ)

/-- The changes of trivialisation are smooth. -/
theorem Charts.contDiffOn_bundleRot (γ δ : ι) :
    ContDiffOn ℝ ∞ (C.bundleRot L γ δ) (chartOverlap (C.ψ γ) (C.ψ δ)) :=
  (C.isGaugePair_overlap γ δ).contDiffOn_adjoint L

/-- A system changes to itself by the identity of the fibre. -/
theorem Charts.bundleRot_self (γ : ι) {x : Coord} (hx : x ∈ (C.ψ γ).target) :
    C.bundleRot L γ γ x = ContinuousLinearMap.id ℝ Fib := by
  rw [Charts.bundleRot, transitionIn,
    P.transition_self _ _ (C.source_subset γ ((C.ψ γ).map_target hx)), L.adjoint_one]

variable [CompleteSpace 𝔸]

/-- The changes of trivialisation are rotations. -/
theorem Charts.isRot_bundleRot (γ δ : ι) {x : Coord} (hx : x ∈ chartOverlap (C.ψ γ) (C.ψ δ)) :
    IsRot (C.bundleRot L γ δ x) :=
  (C.isGaugePair_overlap γ δ).isRot_adjoint L hx

/-- The changes of trivialisation compose. -/
theorem Charts.bundleRot_trans (γ δ ε : ι) {x : Coord}
    (hx : x ∈ chartOverlap (C.ψ γ) (C.ψ δ))
    (hx' : chartChange (C.ψ γ) (C.ψ δ) x ∈ chartOverlap (C.ψ δ) (C.ψ ε)) :
    C.bundleRot L γ ε x =
      C.bundleRot L γ δ x ∘L C.bundleRot L δ ε (chartChange (C.ψ γ) (C.ψ δ) x) := by
  have hp := C.isGaugePair_overlap δ ε
  rw [Charts.bundleRot, Charts.bundleRot, Charts.bundleRot,
    ← L.adjoint_mul _ _ (hp.mem _ hx') (hp.mem_inv _ hx') (hp.mul_inv _ hx') (hp.inv_mul _ hx')]
  have e := C.symm_chartChange hx
  have hγ := C.source_subset γ ((C.ψ γ).map_target hx.1)
  have hδ := C.source_subset δ hx.2
  have hε : (C.ψ γ).symm x ∈ P.baseSet (C.index ε) := C.source_subset ε (e ▸ hx'.2)
  simp only [transitionIn, e]
  rw [P.transition_mul _ _ _ _ ⟨⟨hγ, hδ⟩, hε⟩, P.transition_mul _ _ _ _ ⟨⟨hε, hδ⟩, hγ⟩]

/-- A coordinate model with the overlaps, changes and boxes of the coordinate systems and the
changes of trivialisation of the bundle. -/
structure IsPresentation (Y : Model ι) (C : Charts o P.baseSet ι) (L : LieFrame G) : Prop where
  /-- The domains are the images of the coordinates. -/
  Q_eq : ∀ γ, Y.Q γ = (C.ψ γ).target
  /-- The overlaps are those of the coordinate systems. -/
  O_eq : ∀ γ δ, Y.O γ δ = chartOverlap (C.ψ γ) (C.ψ δ)
  /-- The changes of coordinates are those of the coordinate systems. -/
  τ_eq : ∀ γ δ, Y.τ γ δ = chartChange (C.ψ γ) (C.ψ δ)
  /-- The lower corners are those of the coordinate systems. -/
  lo_eq : Y.lo = C.lo
  /-- The upper corners are those of the coordinate systems. -/
  hi_eq : Y.hi = C.hi
  /-- The changes of trivialisation are those of the bundle. -/
  g_eq : ∀ γ δ, ∀ x ∈ Y.O γ δ, Y.g γ δ x = C.bundleRot L γ δ x

variable {C}

omit [CompleteSpace 𝔸] in
/-- The trivialisation of a system changes to that of another with the law of the model. -/
theorem IsPresentation.pd_g_apply {Y : Model ι} (hY : IsPresentation Y C L) {γ δ : ι} {x : Coord}
    (hx : x ∈ Y.O γ δ) (l : Fin 3) (v : Fib) :
    pd l (Y.g γ δ) x v = pd l (C.bundleRot L γ δ) x v := by
  rw [pd_congr (Filter.eventuallyEq_of_mem ((Y.isOpen_O γ δ).mem_nhds hx) (hY.g_eq γ δ))]

/-- **A connection of the bundle is a connection of the model.** -/
theorem IsPresentation.isConn_localForm {Y : Model ι} (hY : IsPresentation Y C L)
    (A : P.Connection) :
    Y.IsConn fun γ => localForm L (C.ψ γ) (A.form (C.index γ)) where
  smooth γ l := by
    rw [hY.Q_eq]
    exact (contDiffOn_localForm L (C.smooth γ) A _ l).mono fun y hy =>
      ⟨hy, C.source_subset γ ((C.ψ γ).map_target hy)⟩
  trans γ δ x hx l v := by
    rw [hY.pd_g_apply L hx, hY.g_eq γ δ x hx, hY.τ_eq]
    rw [hY.O_eq] at hx
    refine (C.isGaugePair_overlap γ δ).frame_identity L hx l ?_ v
    obtain ⟨hxt, hxs⟩ := hx
    have hγ := C.source_subset γ ((C.ψ γ).map_target hxt)
    have hδ := C.source_subset δ hxs
    have hδ' : (C.ψ δ).symm (chartChange (C.ψ γ) (C.ψ δ) x) ∈ P.baseSet (C.index δ) :=
      C.source_subset δ ((C.ψ δ).map_target ((C.ψ δ).map_source hxs))
    rw [toAlg_localForm L A hγ, ← coordOneForm_transition (C.smooth γ) A hxt hγ hδ,
      (C.smooth γ).coordOneForm_eq_sum (C.smooth δ) _ hxt hxs, map_sum]
    simp only [map_smul, toAlg_localForm L A hδ']
    rfl

end Gauge.CylinderDecay

end
