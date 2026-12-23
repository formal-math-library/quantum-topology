/-
Stokes' formula for a form of top degree on configurations given in pieces by coloured products.
-/
import Canon.Lemmas.Manifold3.KKT.Stokes.GlobalSumFlux

/-!
# The variation of an integral of coloured products

A form of degree `3 m` on `ℝ` times configurations, in the coordinates of every piece a
combination of products of closed two-forms on the slots that are bounded on trees and have
limits on the faces: the integrals of its slices vary by minus the faces of the pieces, since the
fluxes of the weights cancel.  The two-forms may depend on the piece and on a colour; only their
combination has to fit together, as for a flat bundle read in parallel sections about the places.

## Main definitions

* `Manifold3.KKT.levelFlux`: the flux of an alternating form through a level set.
* `Manifold3.KKT.densityOf`, `Manifold3.KKT.fluxOf`: the density and the flux of a weight of a
  form on configurations with parameter.
* `Manifold3.KKT.IsColouredReading`: the form in the coordinates of a piece.

## Main results

* `Manifold3.KKT.isIntegralOverConfigurations_iff_sum_ownPieces`
* `Manifold3.KKT.isIntegralOverConfigurations_densityOf_iff`
* `Manifold3.KKT.sub_eq_neg_sum_faces`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory Manifold Jacobi Jacobi.PointClusters Function
open scoped Manifold ContDiff Topology Interval ENNReal

noncomputable section

namespace Manifold3.KKT

open Jacobi.Diagram (IsIntegralOverConfigurations IsLinearTopForm)

variable {m : ℕ}

section Flux

variable {H : Type*} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The flux of a form on `ℝ × E` through the level set of a linear form. -/
def levelFlux (A : (ℝ × E) [⋀^H]→ₗ[ℝ] ℝ) (ℓ : E →ₗ[ℝ] ℝ) : E [⋀^H]→ₗ[ℝ] ℝ :=
  A.compLinearMap (ℓ.prod LinearMap.id) - A.compLinearMap (LinearMap.inr ℝ ℝ E)

/-- The expansion of the flux along the vectors. -/
theorem levelFlux_apply [Fintype H] [DecidableEq H] (A : (ℝ × E) [⋀^H]→ₗ[ℝ] ℝ) (ℓ : E →ₗ[ℝ] ℝ)
    (w : H → E) : levelFlux A ℓ w = ∑ a, ℓ (w a) *
      A (Function.update (fun b => ((0 : ℝ), w b)) a ((1 : ℝ), (0 : E))) := by
  have e : (fun b => ((ℓ (w b) : ℝ), w b)) =
      fun b => ((0 : ℝ), w b) + ℓ (w b) • ((1 : ℝ), (0 : E)) := by
    funext b; simp
  have h := Jacobi.Convergence.alternatingMap_add_smul A
    (fun b => ((0 : ℝ), w b)) (fun b => ℓ (w b)) ((1 : ℝ), (0 : E))
  rw [← e] at h
  show A (fun b => ((ℓ (w b) : ℝ), w b)) - A (fun b => ((0 : ℝ), w b)) = _
  rw [h, add_sub_cancel_left]

end Flux

/-- An alternating form on the tangent vectors of configurations is a form of top degree. -/
theorem isLinearTopForm_alternating {M : Type*}
    (A : (Fin m → M) → (Fin m → E3) [⋀^Fin m × Fin 3]→ₗ[ℝ] ℝ) :
    IsLinearTopForm fun x u => A x fun c => Pi.single c.1 (u c) := by
  intro x u G
  let g : (Fin m → E3) →ₗ[ℝ] Fin m → E3 := LinearMap.pi fun v => G v ∘ₗ LinearMap.proj v
  have hg : (fun c : Fin m × Fin 3 => Pi.single c.1 (G c.1 (u c))) =
      g ∘ fun c : Fin m × Fin 3 => Pi.single c.1 (u c) := by
    funext c v
    by_cases h : v = c.1
    · subst h; simp [g]
    · simp [g, Pi.single_eq_of_ne h]
  show A x _ = _ * A x _
  rw [hg, (A x).eq_smul_basis_det (slotBasis m)]
  simp only [AlternatingMap.smul_apply, Module.Basis.det_comp, smul_eq_mul]
  rw [show LinearMap.det g = ∏ v, LinearMap.det (G v) from LinearMap.det_pi G]
  ring

section Integrable

variable {p : Fin m × Fin 3 → Fin m × Fin 3} {T : Finset (Fin m × Fin 3)}
  (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) {ι : Type*} [DecidableEq ι]
  {cl : Option (Fin m) → ι}
  {β : Fin m × Fin 3 → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {I : Set ℝ} {U : Set (Fin m → R3)} {W : (Fin m → R3) → ℝ}

/-- The integral of the flux of a weight is integrable in the parameter. -/
theorem intervalIntegrable_integral_fluxDensity (hW : ContDiff ℝ 1 W) (hWc : HasCompactSupport W)
    (hWU : tsupport W ⊆ U)
    (hdiam : ∀ w ∈ tsupport W, ∀ a b : Option (Fin m), cl a = cl b →
      ‖a.elim 0 w - b.elim 0 w‖ ≤ 1)
    (hC1 : ∀ h ∈ T, ∀ t, ∀ x ∈ U, x ∈ separatedSet cl → ContDiffAt ℝ 1 (β h) (t, x))
    (hbdd : IsTreeBounded cl T β I (tsupport W)) {a b : ℝ} (hab : [[a, b]] ⊆ I) :
    IntervalIntegrable (fun t => ∫ x, fluxDensity hp hT β (t, x) (fderiv ℝ W x)) volume a b := by
  obtain ⟨C, hC, hle⟩ := exists_bound_sliceDensity hp hT hW hWc hdiam hbdd
  let f : ℝ × (Fin m → R3) → ℝ := fun q => fluxDensity hp hT β q (fderiv ℝ W q.2)
  set S : Set (ℝ × (Fin m → R3)) := {q | ∀ c ∈ clusterPairs cl, pairVector c q.2 ≠ 0} with hS
  have hSo : IsOpen S := by
    simp only [hS, ofPred_forall]
    exact isOpen_biInter_finset fun c _ =>
      isOpen_ne.preimage ((pairVector c).continuous.comp continuous_snd)
  have hfc : ContinuousOn f S := by
    rintro ⟨t, x⟩ hq
    refine ContinuousAt.continuousWithinAt ?_
    have hs : x ∈ separatedSet cl := fun u v huv hcl heq =>
      hq (u, v) ((mem_clusterPairs cl).2 ⟨huv, hcl⟩) (by rw [pairVector_apply, heq, sub_self])
    by_cases hx : x ∈ tsupport W
    · exact continuousAt_fluxDensity _ _ (γ := fun q : ℝ × (Fin m → R3) => (q.1, q.2))
        (fun h hh => (hC1 h hh t x (hWU hx) hs).continuousAt)
        ((hW.continuous_fderiv one_ne_zero).comp continuous_snd).continuousAt
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(continuous_snd.tendsto (t, x)).eventually
        ((notMem_tsupport_iff_eventuallyEq.1 hx).fderiv (𝕜 := ℝ))] with q hq'
      simp [f, hq', fluxDensity, fluxForm_apply]
  classical
  have hmeas : StronglyMeasurable (S.piecewise f fun _ => 0) :=
    (hfc.measurable_piecewise continuousOn_const hSo.measurableSet).stronglyMeasurable
  have haesm : AEStronglyMeasurable (fun t => ∫ x, f (t, x)) (volume : Measure ℝ) := by
    refine hmeas.integral_prod_right'.aestronglyMeasurable.congr
      (Eventually.of_forall fun t => integral_congr_ae ?_)
    filter_upwards [ae_separatedSet (cl := cl)] with x hx
    have hmem : (t, x) ∈ S := fun c hc h0 => by
      obtain ⟨huv, hcl⟩ := (mem_clusterPairs cl).1 hc
      exact hx c.1 c.2 huv hcl (sub_eq_zero.1 (by rwa [← pairVector_apply]))
    simp [piecewise, hmem]
  refine intervalIntegrable_iff.2
    (IntegrableOn.of_bound measure_Ioc_lt_top haesm.restrict C.toReal ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  refine (norm_integral_le_lintegral_norm _).trans (ENNReal.toReal_mono hC ?_)
  simp only [ofReal_norm]
  exact (hle t (hab (uIoc_subset_uIcc ht))).2

end Integrable

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A form of degree `3 m` on `ℝ` times configurations, on the vectors of the preferred charts. -/
abbrev ParameterForm (m : ℕ) (M : Type*) :=
  ℝ → (Fin m → M) → (ℝ × (Fin m → E3)) [⋀^Fin m × Fin 3]→ₗ[ℝ] ℝ

/-- The slice of a form on configurations with parameter. -/
def densityOf (Θ : ParameterForm m M) (t : ℝ) (x : Fin m → M) (u : Fin m × Fin 3 → E3) : ℝ :=
  Θ t x fun c => ((0 : ℝ), Pi.single c.1 (u c))

/-- The flux of the differential of a function of configurations through such a form. -/
def fluxOf (Θ : ParameterForm m M) (φ : (Fin m → M) → ℝ) (t : ℝ) (x : Fin m → M)
    (u : Fin m × Fin 3 → E3) : ℝ :=
  levelFlux (Θ t x) (tupleDeriv φ x : (Fin m → E3) →ₗ[ℝ] ℝ) fun c => Pi.single c.1 (u c)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The slices are forms of top degree. -/
theorem isLinearTopForm_densityOf (Θ : ParameterForm m M) (t : ℝ) :
    IsLinearTopForm (densityOf Θ t) :=
  isLinearTopForm_alternating fun x => (Θ t x).compLinearMap (LinearMap.inr ℝ ℝ (Fin m → E3))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The fluxes are forms of top degree. -/
theorem isLinearTopForm_fluxOf (Θ : ParameterForm m M) (φ : (Fin m → M) → ℝ) (t : ℝ) :
    IsLinearTopForm (fluxOf Θ φ t) :=
  isLinearTopForm_alternating fun x => levelFlux (Θ t x) (tupleDeriv φ x : (Fin m → E3) →ₗ[ℝ] ℝ)

/-- The differential of the coordinates of a piece. -/
def tupleTangent (e : E3 → M) (z : Fin m → M) (w : Fin m → E3) :
    (Fin m → E3) →ₗ[ℝ] Fin m → E3 :=
  LinearMap.pi fun v =>
    (show E3 →L[ℝ] E3 from mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z v)) (w v)).toLinearMap ∘ₗ
      LinearMap.proj v

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential takes the motions of the slots to the frames of the piece. -/
theorem tupleTangent_screenVector (e : E3 → M) (z : Fin m → M) (w : Fin m → E3)
    (c : Fin m × Fin 3) :
    tupleTangent e z w (screenVector c) = Pi.single c.1 (pieceFrame e z w c) := by
  funext v
  by_cases h : v = c.1
  · subst h
    rw [Pi.single_eq_same]
    show mfderiv 𝓘(ℝ, E3) (𝓡 3) (placeMap e (z c.1)) (w c.1) (screenVector c c.1) = _
    rw [screenVector, Pi.single_eq_same]
    rfl
  · simp [tupleTangent, screenVector, Pi.single_eq_of_ne h]

variable {C : Type*} [Fintype C] {p : Fin m × Fin 3 → Fin m × Fin 3}
  {T : Finset (Fin m × Fin 3)} (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)

/-- In the coordinates of a piece the form is the combination with coefficients `a` of the
products of the two-forms of the colours. -/
def IsColouredReading (Θ : ParameterForm m M) (e : E3 → M) (z : Fin m → M) (ε : ℝ) (a : C → ℝ)
    (β : C → Fin m × Fin 3 → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ) : Prop :=
  ∀ t, ∀ w ∈ pieceBox e z ε, ∀ v : Fin m × Fin 3 → ℝ × (Fin m → E3),
    Θ t (pieceMap e z w) (fun c => ((v c).1, tupleTangent e z w (v c).2)) =
      ∑ i, a i * edgeForm hp hT (formsAt (β i) (t, w)) v

variable {o : Manifold.Orientation (𝓡 3) M} {e : E3 → M} {r : ℝ}

section Piece

variable {Θ : ParameterForm m M} {z : Fin m → M} {ε : ℝ} {a : C → ℝ}
  {β : C → Fin m × Fin 3 → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {φ : (Fin m → M) → ℝ}
  (hB : IsColouredReading hp hT Θ e z ε a β)
include hB

omit [IsManifold (𝓡 3) ∞ M] in
/-- The slice in the coordinates of the piece. -/
theorem densityOf_pieceMap (t : ℝ) {w : Fin m → E3} (hw : w ∈ pieceBox e z ε) :
    densityOf Θ t (pieceMap e z w) (pieceFrame e z w) =
      ∑ i, a i * sliceDensity hp hT (β i) (t, w) := by
  refine Eq.trans ?_ (hB t w hw fun c => ((0 : ℝ), screenVector c))
  simp only [densityOf, tupleTangent_screenVector]

variable (he : IsEndParametrisation o e) (hr : r ≤ 1) (hε : IsRadius e r z ε)
  (hφ : IsSmoothOnTuples φ)
include he hr hε hφ

/-- The flux in the coordinates of the piece. -/
theorem fluxOf_pieceMap (t : ℝ) {w : Fin m → E3} (hw : w ∈ pieceBox e z ε) :
    fluxOf Θ φ t (pieceMap e z w) (pieceFrame e z w) =
      ∑ i, a i * fluxDensity hp hT (β i) (t, w) (fderiv ℝ (pieceWeight e z ε φ) w) := by
  have hd : ∀ v, fderiv ℝ (pieceWeight e z ε φ) w v =
      tupleDeriv φ (pieceMap e z w) (tupleTangent e z w v) := fun v => by
    have heq : pieceWeight e z ε φ =ᶠ[𝓝 w] fun w => φ (pieceMap e z w) := by
      filter_upwards [(isOpen_pieceBox e z ε).mem_nhds hw] with x hx
      exact pieceWeight_of_mem hx
    rw [heq.fderiv_eq, fderiv_comp_pieceMap he hr hε hφ hw]
    rfl
  have h1 := hB t w hw fun c => ((fderiv ℝ (pieceWeight e z ε φ) w (screenVector c) : ℝ),
    screenVector c)
  have h2 := hB t w hw fun c => ((0 : ℝ), screenVector c)
  simp only [hd, tupleTangent_screenVector] at h1 h2
  show Θ t _ (fun c => (tupleDeriv φ (pieceMap e z w) (Pi.single c.1 (pieceFrame e z w c)),
      Pi.single c.1 (pieceFrame e z w c))) -
    Θ t _ (fun c => ((0 : ℝ), Pi.single c.1 (pieceFrame e z w c))) = _
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_sub]
  refine congrArg (a i * ·) ?_
  show _ = edgeForm hp hT (formsAt (β i) (t, w))
      (fun c => ((fderiv ℝ (pieceWeight e z ε φ) w (screenVector c) : ℝ), screenVector c)) -
    edgeForm hp hT (formsAt (β i) (t, w)) (fun c => ((0 : ℝ), screenVector c))
  simp only [hd, tupleTangent_screenVector]

omit hB hφ in
/-- The flux vanishes at configurations outside the piece. -/
theorem fluxOf_eq_zero [T2Space M] (hK : IsPieceSupported e z ε φ) (t : ℝ) {x : Fin m → M}
    (hx : x ∉ pieceMap e z '' pieceBox e z ε) (u : Fin m × Fin 3 → E3) :
    fluxOf Θ φ t x u = 0 := by
  obtain ⟨K, hKc, hKB, h0⟩ := hK
  have hc : IsClosed (pieceMap e z '' K) :=
    (hKc.image_of_continuousOn (continuousOn_pi.2 fun v w hw =>
      (continuousAt_pieceMap he hr hε (hKB hw) v).continuousWithinAt)).isClosed
  have hev : ∀ᶠ y in 𝓝 (tupleCentre x), φ (tuplePoint x y) = 0 := by
    have hcont : ContinuousAt (tuplePoint x) (tupleCentre x) :=
      continuousAt_pi.2 fun v => (contMDiffAt_tuplePoint x v).continuousAt
    have hmem : tuplePoint x (tupleCentre x) ∈ (pieceMap e z '' K)ᶜ := by
      rw [tuplePoint_centre]
      exact fun h => hx (image_mono hKB h)
    exact Eventually.mono (hcont.preimage_mem_nhds (hc.isOpen_compl.mem_nhds hmem))
      fun y hy => h0 _ hy
  have hd : tupleDeriv φ x = 0 := by
    rw [tupleDeriv, (show (fun y => φ (tuplePoint x y)) =ᶠ[𝓝 (tupleCentre x)] fun _ => (0 : ℝ) from
      hev).fderiv_eq]
    exact fderiv_const_apply (0 : ℝ)
  simp [fluxOf, hd, levelFlux_apply]

end Piece

section Pieces

variable [T2Space M] [CompactSpace M] {κ : Type*} [Fintype κ] {e : κ → E3 → M}
  {z : κ → Fin m → M} {ε : κ → ℝ} {ρ : κ → (Fin m → M) → ℝ}

/-- The integral over configurations is the sum of the weighted piece integrals, every piece with
a parametrisation of its own about a point apart from its places. -/
theorem isIntegralOverConfigurations_iff_sum_ownPieces
    (he : ∀ k, IsEndParametrisation o (e k)) (hr : r ≤ 1)
    (hε : ∀ k, IsRadius (e k) r (z k) (ε k))
    {F : (Fin m → M) → (Fin m × Fin 3 → E3) → ℝ} (hF : IsLinearTopForm F)
    (hρ : ∀ x, ∑ k, ρ k x = 1)
    (hsupp : ∀ k x, x ∉ pieceMap (e k) (z k) '' pieceBox (e k) (z k) (ε k) → ρ k x = 0)
    (hint : ∀ k, IntegrableOn
      (fun w => ρ k (pieceMap (e k) (z k) w) *
        F (pieceMap (e k) (z k) w) (pieceFrame (e k) (z k) w))
      (pieceBox (e k) (z k) (ε k))) (s : ℝ) :
    IsIntegralOverConfigurations o F s ↔
      s = ∑ k, pieceIntegral o (e k) (z k) (ε k) fun x u => ρ k x * F x u := by
  have h : IsIntegralOverConfigurations o F
      (∑ k, pieceIntegral o (e k) (z k) (ε k) fun x u => ρ k x * F x u) := by
    have hsum := isIntegralOverConfigurations_finsetSum fun k =>
      isIntegralOverConfigurations_pieceIntegral (o := o) (he k) hr (hε k)
        (isTopForm_weight hF (ρ k)) (hint k) fun x _ hn u => by rw [hsupp k x hn, zero_mul]
    convert hsum using 1
    funext x u
    rw [← Finset.sum_mul, hρ x, one_mul]
  exact ⟨fun hs => hs.unique h, fun hs => hs ▸ h⟩

end Pieces

section Sum

variable [T2Space M] [CompactSpace M] {κ : Type*} [Fintype κ] {ι : Type*} [DecidableEq ι]
  {Θ : ParameterForm m M} {e : κ → E3 → M} {z : κ → Fin m → M} {ε : κ → ℝ} {ρ : κ → (Fin m → M) → ℝ}
  {cl : κ → Option (Fin m) → ι} {a : C → ℝ}
  {β : κ → C → Fin m × Fin 3 → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {I : Set ℝ}
  (he : ∀ k, IsEndParametrisation o (e k)) (hr : r ≤ 1) (hε : ∀ k, IsRadius (e k) r (z k) (ε k))
  (hρ1 : ∀ x, ∑ k, ρ k x = 1) (hρs : ∀ k, IsSmoothOnTuples (ρ k))
  (hρK : ∀ k, IsPieceSupported (e k) (z k) (ε k) (ρ k))
  (hdiam : ∀ k, ∀ w ∈ tsupport (pieceWeight (e k) (z k) (ε k) (ρ k)), ∀ u v : Option (Fin m),
    cl k u = cl k v → ‖u.elim 0 w - v.elim 0 w‖ ≤ 1)
  (hB : ∀ k, IsColouredReading hp hT Θ (e k) (z k) (ε k) a (β k))
  (hC1 : ∀ k i, ∀ h ∈ T, ∀ t, ∀ x ∈ pieceBox (e k) (z k) (ε k), x ∈ separatedSet (cl k) →
    ContDiffAt ℝ 1 (β k i h) (t, x))
  (hbdd : ∀ k i, IsTreeBounded (cl k) T (β k i) I (tsupport (pieceWeight (e k) (z k) (ε k) (ρ k))))
include he hr hε hρs hρK hdiam hC1 hbdd

omit [T2Space M] [CompactSpace M] [Fintype κ] [Fintype C] in
/-- The products and the fluxes of the pieces are integrable. -/
theorem integrable_coloured (k : κ) (i : C) {t : ℝ} (ht : t ∈ I) :
    Integrable (fun x => pieceWeight (e k) (z k) (ε k) (ρ k) x *
        sliceDensity hp hT (β k i) (t, x)) ∧
      Integrable fun x => fluxDensity hp hT (β k i) (t, x)
        (fderiv ℝ (pieceWeight (e k) (z k) (ε k) (ρ k)) x) :=
  integrable_sliceDensity hp hT
    ((contDiff_pieceWeight (he k) hr (hε k) (hρs k) (hρK k)).of_le (by simp))
    (hasCompactSupport_pieceWeight (he k) hr (hε k) (hρK k))
    (tsupport_pieceWeight (he k) hr (hε k) (hρK k)).2 (hdiam k) (hC1 k i) (hbdd k i) ht

include hρ1 hB

/-- **The integral of a slice is the sum over the pieces and the colours.** -/
theorem isIntegralOverConfigurations_densityOf_iff {t : ℝ} (ht : t ∈ I) (s : ℝ) :
    IsIntegralOverConfigurations o (densityOf Θ t) s ↔
      s = ∑ k, pieceSign o (e k) (z k) * ∑ i, a i * ∫ x, pieceWeight (e k) (z k) (ε k) (ρ k) x *
        sliceDensity hp hT (β k i) (t, x) := by
  have hi := fun k i => (integrable_coloured hp hT he hr hε hρs hρK hdiam hC1 hbdd k i ht).1
  have heq : ∀ k, EqOn
      (fun w => ρ k (pieceMap (e k) (z k) w) *
        densityOf Θ t (pieceMap (e k) (z k) w) (pieceFrame (e k) (z k) w))
      (fun w => ∑ i, a i *
        (pieceWeight (e k) (z k) (ε k) (ρ k) w * sliceDensity hp hT (β k i) (t, w)))
      (pieceBox (e k) (z k) (ε k)) := fun k w hw => by
    simp only [densityOf_pieceMap hp hT (hB k) t hw, pieceWeight_of_mem hw, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hbox := fun k => (isOpen_pieceBox (e k) (z k) (ε k)).measurableSet
  rw [isIntegralOverConfigurations_iff_sum_ownPieces he hr hε (isLinearTopForm_densityOf Θ t)
    hρ1 (fun k x hx => (hρK k).eq_zero hx)
    (fun k => ((integrable_finsetSum Finset.univ fun i _ =>
      (hi k i).const_mul (a i)).integrableOn).congr_fun (heq k).symm (hbox k)) s]
  refine Eq.congr_right (Finset.sum_congr rfl fun k _ => ?_)
  rw [pieceIntegral]
  refine congrArg (pieceSign o (e k) (z k) * ·) ?_
  rw [setIntegral_congr_fun (hbox k) (heq k),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => Finset.sum_eq_zero fun i _ =>
      mul_eq_zero_of_right _ (mul_eq_zero_of_left (indicator_of_notMem hx _) _)),
    integral_finsetSum _ fun i _ => (hi k i).const_mul (a i)]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-- **The fluxes of the weights cancel.** -/
theorem sum_pieceSign_mul_sum_flux {t : ℝ} (ht : t ∈ I) :
    ∑ k, pieceSign o (e k) (z k) * ∑ i, a i * ∫ x, fluxDensity hp hT (β k i) (t, x)
      (fderiv ℝ (pieceWeight (e k) (z k) (ε k) (ρ k)) x) = 0 := by
  have hi := fun k i => (integrable_coloured hp hT he hr hε hρs hρK hdiam hC1 hbdd k i ht).2
  have hint : ∀ k, IsIntegralOverConfigurations o (fluxOf Θ (ρ k) t)
      (pieceSign o (e k) (z k) * ∑ i, a i * ∫ x, fluxDensity hp hT (β k i) (t, x)
        (fderiv ℝ (pieceWeight (e k) (z k) (ε k) (ρ k)) x)) := by
    intro k
    have hbox := (isOpen_pieceBox (e k) (z k) (ε k)).measurableSet
    have hG : EqOn (fun w => fluxOf Θ (ρ k) t (pieceMap (e k) (z k) w) (pieceFrame (e k) (z k) w))
        (fun w => ∑ i, a i * fluxDensity hp hT (β k i) (t, w)
          (fderiv ℝ (pieceWeight (e k) (z k) (ε k) (ρ k)) w)) (pieceBox (e k) (z k) (ε k)) :=
      fun w hw => fluxOf_pieceMap hp hT (hB k) (he k) hr (hε k) (hρs k) t hw
    have h0 : ∀ x ∉ pieceBox (e k) (z k) (ε k), ∑ i, a i * fluxDensity hp hT (β k i) (t, x)
        (fderiv ℝ (pieceWeight (e k) (z k) (ε k) (ρ k)) x) = 0 := fun x hx => by
      have hd : fderiv ℝ (pieceWeight (e k) (z k) (ε k) (ρ k)) x = 0 := by
        rw [(notMem_tsupport_iff_eventuallyEq.1 fun h => hx
          ((tsupport_pieceWeight (he k) hr (hε k) (hρK k)).2 h)).fderiv_eq (f := fun _ => (0 : ℝ))]
        exact fderiv_const_apply (0 : ℝ)
      simp [hd, fluxDensity, fluxForm_apply]
    have h := isIntegralOverConfigurations_pieceIntegral (he k) hr (hε k)
      (isLinearTopForm_fluxOf Θ (ρ k) t) (o := o)
      (((integrable_finsetSum Finset.univ fun i _ =>
        (hi k i).const_mul (a i)).integrableOn).congr_fun hG.symm hbox)
      fun x _ hx u => fluxOf_eq_zero (he k) hr (hε k) (hρK k) t hx u
    rw [pieceIntegral, setIntegral_congr_fun hbox hG,
      setIntegral_eq_integral_of_forall_compl_eq_zero h0,
      integral_finsetSum _ fun i _ => (hi k i).const_mul (a i)] at h
    simp only [integral_const_mul] at h
    exact h
  refine Diagram.IsIntegralOverConfigurations.unique
    (isIntegralOverConfigurations_finsetSum hint)
    (Diagram.isIntegralOverConfigurations_zero fun x u => ?_)
  simp only [fluxOf, levelFlux_apply, ContinuousLinearMap.coe_coe]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [← Finset.sum_mul, ← sum_apply, sum_tupleDeriv hρ1 hρs x]
  simp

open scoped Classical in
/-- **The variation of the integral is minus the faces of the pieces.** -/
theorem sub_eq_neg_sum_faces [∀ k, Fintype (BlockMap (cl k))]
    (hclosed : ∀ k i, ∀ h ∈ T, ∀ t, ∀ x ∈ pieceBox (e k) (z k) (ε k), x ∈ separatedSet (cl k) →
      ∀ u v w, fderiv ℝ (β k i h) (t, x) u v w + fderiv ℝ (β k i h) (t, x) v w u +
        fderiv ℝ (β k i h) (t, x) w u v = 0)
    {γ : ∀ k, C → BlockMap (cl k) → Fin m × Fin 3 → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
    (hlim : ∀ k i, ∀ f : BlockMap (cl k), f.Nontrivial →
      f.HasScaledLimit T (β k i) (γ k i f) I (pieceBox (e k) (z k) (ε k)))
    {t₀ t₁ : ℝ} (hI : [[t₀, t₁]] ⊆ I) {s₀ s₁ : ℝ}
    (h₀ : IsIntegralOverConfigurations o (densityOf Θ t₀) s₀)
    (h₁ : IsIntegralOverConfigurations o (densityOf Θ t₁) s₁) :
    s₁ - s₀ = -∑ k, pieceSign o (e k) (z k) * ∑ i, a i * ∫ t in t₀..t₁,
      ∑ f ∈ Finset.univ.filter (BlockMap.Nontrivial (cl := cl k)),
        ∫ q, f.faceDensity hp hT (pieceWeight (e k) (z k) (ε k) (ρ k)) (γ k i f) t q := by
  have hsum := fun t ht s => isIntegralOverConfigurations_densityOf_iff hp hT he hr hε hρ1 hρs hρK
    hdiam hB hC1 hbdd (t := t) ht s
  rw [(hsum t₁ (hI right_mem_uIcc) s₁).1 h₁, (hsum t₀ (hI left_mem_uIcc) s₀).1 h₀,
    ← Finset.sum_sub_distrib]
  have hW : ∀ k, ContDiff ℝ 1 (pieceWeight (e k) (z k) (ε k) (ρ k)) := fun k =>
    (contDiff_pieceWeight (he k) hr (hε k) (hρs k) (hρK k)).of_le (by simp)
  have hWc := fun k => hasCompactSupport_pieceWeight (he k) hr (hε k) (hρK k)
  have hWU := fun k => (tsupport_pieceWeight (he k) hr (hε k) (hρK k)).2
  have hloc := fun k i => local_stokes hp hT (hW k) (hWc k) (hWU k) (hdiam k) (hC1 k i) (hbdd k i)
    (isOpen_pieceBox _ _ _) (hclosed k i) (hlim k i) hI
  have hflux : ∑ k, pieceSign o (e k) (z k) * ∑ i, a i * ∫ t in t₀..t₁, ∫ x,
      fluxDensity hp hT (β k i) (t, x) (fderiv ℝ (pieceWeight (e k) (z k) (ε k) (ρ k)) x) = 0 := by
    simp only [Finset.mul_sum, ← intervalIntegral.integral_const_mul]
    have hii := fun k i => ((intervalIntegrable_integral_fluxDensity hp hT (hW k) (hWc k) (hWU k)
      (hdiam k) (hC1 k i) (hbdd k i) hI).const_mul (a i)).const_mul (pieceSign o (e k) (z k))
    rw [Finset.sum_congr rfl fun k _ =>
        (intervalIntegral.integral_finsetSum fun i _ => hii k i).symm,
      ← intervalIntegral.integral_finsetSum fun k _ => ?_]
    swap
    · rw [← Finset.sum_fn]
      exact IntervalIntegrable.sum _ fun i _ => hii k i
    refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
    have h := sum_pieceSign_mul_sum_flux hp hT he hr hε hρ1 hρs hρK hdiam hB hC1 hbdd (hI ht)
    simpa only [Finset.mul_sum] using h
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_)
    ((Finset.sum_sub_distrib _ _).trans ((congrArg₂ (· - ·) (Finset.sum_neg_distrib _) hflux).trans
      (sub_zero _)))
  rw [← mul_sub, ← mul_neg, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  linear_combination a i * hloc k i

end Sum

end Manifold3.KKT

end
