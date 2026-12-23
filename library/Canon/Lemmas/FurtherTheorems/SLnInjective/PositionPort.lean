/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceThick
import Canon.Lemmas.QuantumTrace.SLn.InteriorEdges
import Canon.Lemmas.Skein.Wall.OrientedWallDisc
import Canon.Lemmas.Skein.Wall.WallDisc

/-!
# Wall charts at the ports of interior edges

The half-plane chart of a face is defined on both sides of an interior edge near the port.  It is
injective on the whole window there and preserves orientation, so the window, stretched over the
plane, is the domain of a wall chart of the interior edges.

## Main definitions

* `FurtherTheorems.SLnInjective.squeeze`: the line squeezed into `(-1/2, 1/2)`.
* `FurtherTheorems.SLnInjective.toPort`: the plane squeezed into the window at a port.

## Main results

* `Skein.IsOrientedWallDisc.exists_isWallChart`: wall charts from parametrisations by the plane.
* `FurtherTheorems.SLnInjective.IsFaceCharts.apply_toPort`: the half-turn between the two sides.
* `FurtherTheorems.SLnInjective.IsFaceCharts.exists_isWallChart`: the wall chart at a port.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein Skein.KRel Real

noncomputable section

/-- **Wall charts from parametrisations.**  An injective oriented wall disc with values in the
interior is the inverse of the base chart of a wall chart. -/
theorem Skein.IsOrientedWallDisc.exists_isWallChart {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] {o : Manifold.Orientation I S} {A : Set S}
    {c : EuclideanSpace ℝ (Fin 2) → S} (h : IsOrientedWallDisc o A c) (hinj : Injective c)
    (hint : ∀ v, I.IsInteriorPoint (c v)) :
    ∃ e ψ, IsWallChart o A e ψ ∧ ⇑e.symm = c := by
  obtain ⟨e, hes, het, hec, hsm, hsm'⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
    (f := c) isOpen_univ hinj.injOn fun v _ => h.isLocalDiffeomorphAt v
  have hleft : ∀ v, e.symm (c v) = v := fun v => by
    rw [← hec]
    exact e.left_inv (hes ▸ mem_univ v)
  refine ⟨e.symm, fun q => (c !₂[q 0, q 1], q 2), ⟨⟨hes, ?_, fun q => ?_, fun p q hpq => ?_,
    fun q => ?_, fun q => ?_, fun x _ hx => ?_⟩, fun q => rfl, fun x hx => ?_⟩, hec⟩
  · exact (h.1.prodMap contMDiff_id).comp isOrientedBall_splitEuclidean.1
  · exact Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.PreservesAt.prodMap (h.2.1 _)
        (Manifold.Orientation.preservesAt_id Manifold3.realLine _)
        (h.1.mdifferentiableAt (by simp)) mdifferentiableAt_id)
      (preserves_splitEuclidean q)
      ((h.1.mdifferentiableAt (by simp)).prodMap' mdifferentiableAt_id)
      (isOrientedBall_splitEuclidean.1.mdifferentiableAt (by simp))
  · have h1 := hinj (congrArg Prod.fst hpq)
    have h2 : p 2 = q 2 := congrArg Prod.snd hpq
    ext i
    fin_cases i
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
    · exact h2
  · have h1 : (c !₂[q 0, q 1], q 2) ∈ I.interior S ×ˢ (𝓘(ℝ, ℝ).interior ℝ) :=
      ⟨hint _, BoundarylessManifold.isInteriorPoint⟩
    rw [← ModelWithCorners.interior_prod] at h1
    exact h1
  · exact congrFun hec.symm _
  · obtain ⟨v, -, hv⟩ : x.1 ∈ c '' univ := het ▸ hx
    refine ⟨!₂[v 0, v 1, x.2], Prod.ext ((congrArg c ?_).trans hv) rfl⟩
    ext i
    fin_cases i <;> rfl
  · obtain ⟨v, -, rfl⟩ : x ∈ c '' univ := het ▸ hx
    rw [h.2.2.2 v, hleft v]

namespace FurtherTheorems.SLnInjective

/-- The line squeezed into the interval `(-1/2, 1/2)`. -/
def squeeze (t : ℝ) : ℝ :=
  arctan t / π

/-- The squeezed line lies in the interval. -/
theorem squeeze_mem (t : ℝ) : squeeze t ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by
  have h1 := neg_pi_div_two_lt_arctan t
  have h2 := arctan_lt_pi_div_two t
  constructor
  · rw [squeeze, lt_div_iff₀ pi_pos]
    linarith
  · rw [squeeze, div_lt_iff₀ pi_pos]
    linarith

/-- Every point of the interval is reached. -/
theorem squeeze_tan {s : ℝ} (hs : s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    squeeze (tan (π * s)) = s := by
  have h3 := pi_pos
  rw [squeeze, arctan_tan (by nlinarith [hs.1]) (by nlinarith [hs.2]),
    mul_div_cancel_left₀ _ h3.ne']

/-- The squeezing is odd. -/
theorem squeeze_neg (t : ℝ) : squeeze (-t) = -squeeze t := by
  rw [squeeze, squeeze, arctan_neg, neg_div]

/-- The line is squeezed with positive speed. -/
theorem hasDerivAt_squeeze (t : ℝ) : HasDerivAt squeeze (1 / (1 + t ^ 2) / π) t :=
  (hasDerivAt_arctan t).div_const π

/-- The speed is positive. -/
theorem squeeze_deriv_pos (t : ℝ) : 0 < 1 / (1 + t ^ 2) / π := by
  have := pi_pos
  positivity

/-- The line is squeezed smoothly. -/
theorem contDiff_squeeze : ContDiff ℝ ∞ squeeze :=
  contDiff_arctan.div_const π

/-- The squeezing is increasing. -/
theorem strictMono_squeeze : StrictMono squeeze := fun _ _ h =>
  div_lt_div_of_pos_right (arctan_strictMono h) pi_pos

/-- The origin stays. -/
theorem squeeze_zero : squeeze 0 = 0 := by
  simp [squeeze]

/-- The plane squeezed into the window at the port of the side `k`. -/
def toPort (k : Fin 3) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[squeeze (v 0), portPlace k + squeeze (v 1)]

/-- The plane is squeezed smoothly. -/
theorem contDiff_toPort (k : Fin 3) : ContDiff ℝ ∞ (toPort k) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_squeeze.comp (contDiff_piLp_apply (p := 2) (i := (0 : Fin 2)))
  · exact contDiff_const.add
      (contDiff_squeeze.comp (contDiff_piLp_apply (p := 2) (i := (1 : Fin 2))))

/-- The plane is squeezed injectively. -/
theorem toPort_injective (k : Fin 3) : Injective (toPort k) := fun v w h => by
  have h0 : squeeze (v 0) = squeeze (w 0) := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
  have h1 : portPlace k + squeeze (v 1) = portPlace k + squeeze (w 1) :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
  ext i
  fin_cases i
  · exact strictMono_squeeze.injective h0
  · exact strictMono_squeeze.injective (add_left_cancel h1)

/-- The half-plane stays. -/
theorem toPort_pos (k : Fin 3) {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 < v 0) : 0 < toPort k v 0 :=
  squeeze_zero ▸ strictMono_squeeze hv

/-- The plane is squeezed without change of orientation. -/
theorem preserves_toPort (k : Fin 3) :
    (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2)
      (toPort k) := by
  intro v
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hd : ∀ i j : Fin 2, fderiv ℝ (toPort k) v (EuclideanSpace.single j (1 : ℝ)) i =
      if i = j then 1 / (1 + v i ^ 2) / π else 0 := by
    intro i j
    have h1 : HasFDerivAt (fun w => toPort k w i)
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp
          (fderiv ℝ (toPort k) v)) v :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp v
        ((contDiff_toPort k).differentiable (by simp) v).hasFDerivAt
    have h2 : HasFDerivAt (fun w => toPort k w i) ((1 / (1 + v i ^ 2) / π) •
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) v := by
      have h3 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => squeeze (w i))
          ((1 / (1 + v i ^ 2) / π) •
            (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) v :=
        (hasDerivAt_squeeze (v i)).comp_hasFDerivAt (f := fun w : EuclideanSpace ℝ (Fin 2) => w i) v
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      fin_cases i
      · exact h3
      · exact h3.const_add _
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ =>
      L (EuclideanSpace.single j (1 : ℝ))) (h1.unique h2)).trans ?_
    simp
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, hd]
  simpa using mul_pos (squeeze_deriv_pos (v 0)) (squeeze_deriv_pos (v 1))

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : Surface.IdealTriangulation S F E}

/-- An interior edge has a second side. -/
theorem exists_second_side {f : F} {k : Fin 3} (h : ¬ lam.IsBoundaryEdge (lam.side f k)) :
    ∃ g l, (f, k) ≠ (g, l) ∧ lam.side f k = lam.side g l := by
  by_contra hcon
  push Not at hcon
  exact h ⟨(f, k), rfl, fun p hp => by_contra fun hne => hcon p.1 p.2 (Ne.symm hne) hp.symm⟩

variable [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {κ : F → EuclideanSpace ℝ (Fin 2) → S}

namespace IsFaceCharts

variable (hk : IsFaceCharts o lam κ)
include hk

/-- The open half-plane goes to the open face. -/
theorem exists_faceMap_eq (f : F) {p : EuclideanSpace ℝ (Fin 2)} (hp : 0 < p 0) :
    ∃ x : Surface.idealTriangle, (∀ i, 0 < (x : Fin 3 → ℝ) i) ∧ lam.faceMap f x = κ f p := by
  have h : κ f p ∈ κ f '' {p | 0 < p 0} := mem_image_of_mem _ hp
  rwa [hk.image_eq] at h

/-- The open half-plane goes off the edges. -/
theorem notMem_edgeSet (f : F) {p : EuclideanSpace ℝ (Fin 2)} (hp : 0 < p 0) (e : E) :
    κ f p ∉ lam.edgeSet e := by
  obtain ⟨x, hx, h⟩ := hk.exists_faceMap_eq f hp
  exact h ▸ lam.faceMap_notMem_edgeSet_of_pos hx e

/-- The charts of the faces are injective together. -/
theorem eq_of_pos {f g : F} {p q : EuclideanSpace ℝ (Fin 2)} (hp : 0 < p 0) (hq : 0 < q 0)
    (h : κ f p = κ g q) : f = g ∧ p = q := by
  obtain rfl := hk.eq_of_apply_eq hp hq h
  exact ⟨rfl, hk.injOn f hp hq h⟩

variable {f g : F} {k l : Fin 3}

/-- **The half-turn.**  In the squeezed windows the charts of two glued sides differ by the
half-turn about the port. -/
theorem apply_toPort (hne : (f, k) ≠ (g, l)) (hs : lam.side f k = lam.side g l)
    (v : EuclideanSpace ℝ (Fin 2)) : κ f (toPort k v) = κ g (toPort l (-v)) := by
  refine (hk.glued f k g l hne hs _ (squeeze_mem (v 0)) _ (squeeze_mem (v 1))).trans ?_
  simp only [toPort, PiLp.neg_apply, squeeze_neg, sub_eq_add_neg]

/-- The line in the window is sent to the edge. -/
theorem toPort_mem_edgeSet {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 = 0) :
    κ f (toPort k v) ∈ lam.edgeSet (lam.side f k) := by
  obtain ⟨τ, -, h⟩ := hk.exists_side f k
  refine Surface.IdealTriangulation.mem_edgeSet_iff_isSidePoint.2
    ⟨f, k, τ (squeeze (v 1)), rfl, ?_⟩
  simpa only [toPort, hv, squeeze_zero] using h _ (squeeze_mem (v 1))

variable (hb : ¬ lam.IsBoundaryEdge (lam.side f k))
include hb

/-- In the window the interior edges are the line. -/
theorem toPort_mem_interiorEdgeSet_iff (v : EuclideanSpace ℝ (Fin 2)) :
    κ f (toPort k v) ∈ lam.interiorEdgeSet ↔ v 0 = 0 := by
  have key : ∀ (g : F) (l : Fin 3) (w : EuclideanSpace ℝ (Fin 2)), 0 < w 0 →
      κ g (toPort l w) ∉ lam.interiorEdgeSet := by
    intro g l w hw h
    obtain ⟨e, he⟩ := mem_iUnion.1 h
    exact hk.notMem_edgeSet g (toPort_pos l hw) e.1 he
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨⟨_, hb⟩, hk.toPort_mem_edgeSet h⟩⟩
  rcases lt_trichotomy (v 0) 0 with h0 | h0 | h0
  · obtain ⟨g, l, hne, hs⟩ := exists_second_side hb
    rw [hk.apply_toPort hne hs] at h
    exact absurd h (key g l (-v) (by simpa using h0))
  · exact h0
  · exact absurd h (key f k v h0)

/-- In the window the chart is injective. -/
theorem injective_toPort : Injective fun v => κ f (toPort k v) := by
  obtain ⟨g, l, hne, hs⟩ := exists_second_side hb
  -- a point on each side of the line
  have hmix : ∀ v w : EuclideanSpace ℝ (Fin 2), 0 < v 0 → w 0 < 0 →
      κ f (toPort k v) ≠ κ f (toPort k w) := by
    intro v w hv hw h
    rw [hk.apply_toPort hne hs w] at h
    obtain ⟨rfl, h2⟩ := hk.eq_of_pos (toPort_pos k hv) (toPort_pos l (by simpa using hw)) h
    have h3 : portPlace k + squeeze (v 1) = portPlace l + squeeze (-w 1) :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h2
    have h4 := squeeze_mem (v 1)
    have h5 := squeeze_mem (-w 1)
    refine hne (Prod.ext rfl ?_)
    show k = l
    obtain ⟨a, b⟩ := h4
    obtain ⟨c, d⟩ := h5
    fin_cases k <;> fin_cases l <;>
      first | rfl | (norm_num [portPlace] at h3; linarith)
  intro v w h
  replace h : κ f (toPort k v) = κ f (toPort k w) := h
  have hiff := hk.toPort_mem_interiorEdgeSet_iff hb v
  rw [h, hk.toPort_mem_interiorEdgeSet_iff hb w] at hiff
  rcases lt_trichotomy (v 0) 0 with hv | hv | hv <;> rcases lt_trichotomy (w 0) 0 with hw | hw | hw
  · rw [hk.apply_toPort hne hs v, hk.apply_toPort hne hs w] at h
    exact neg_injective (toPort_injective l
      (hk.eq_of_pos (toPort_pos l (by simpa using hv)) (toPort_pos l (by simpa using hw)) h).2)
  · exact absurd (hiff.1 hw) hv.ne
  · exact absurd h.symm (hmix w v hw hv)
  · exact absurd (hiff.2 hv) hw.ne
  · obtain ⟨τ, hτ, hside⟩ := hk.exists_side f k
    have h1 := hside _ (squeeze_mem (v 1))
    have h2 := hside _ (squeeze_mem (w 1))
    have hv' : toPort k v = !₂[0, portPlace k + squeeze (v 1)] := by
      simp only [toPort, hv, squeeze_zero]
    have hw' : toPort k w = !₂[0, portPlace k + squeeze (w 1)] := by
      simp only [toPort, hw, squeeze_zero]
    rw [hv', hw'] at h
    rw [← h] at h2
    have h3 := strictMono_squeeze.injective
      (hτ.injOn (squeeze_mem (v 1)) (squeeze_mem (w 1)) (h1.param_eq h2))
    ext i
    fin_cases i
    · exact hv.trans hw.symm
    · exact h3
  · exact absurd (hiff.2 hv) hw.ne'
  · exact absurd h (hmix v w hv hw)
  · exact absurd (hiff.1 hw) hv.ne'
  · exact toPort_injective k (hk.eq_of_pos (toPort_pos k hv) (toPort_pos k hw) h).2

/-- In the window the chart is smooth and preserves orientation. -/
theorem preservesAt_window {p : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2))
    (h1 : p 1 - portPlace k ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ (κ f) p ∧
      (Manifold.Orientation.euclidean 2).PreservesAt o (κ f) p := by
  rcases lt_trichotomy (p 0) 0 with hp | hp | hp
  · obtain ⟨g, l, hne, hs⟩ := exists_second_side hb
    -- the half-turn between the two windows
    set T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun q =>
      -q + !₂[0, portPlace l + portPlace k] with hT
    have hT0 : ∀ q, T q 0 = -q 0 := fun q => by simp [hT]
    have hT1 : ∀ q, T q 1 = portPlace l - (q 1 - portPlace k) := fun q => by
      simp [hT]
      ring
    have hTs : ContMDiffAt (𝓡 2) (𝓡 2) ∞ T p := (contDiff_neg.add contDiff_const).contMDiff p
    have hTp : 0 < T p 0 := by rw [hT0]; linarith
    have hor : (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
        T p := by
      have h2 := (Manifold.Orientation.euclidean_preserves_neg_iff 2).2 even_two p
      rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos] at h2 ⊢
      rwa [show fderiv ℝ T p = fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) => -q) p from
        fderiv_add_const _]
    have heq : κ f =ᶠ[𝓝 p] κ g ∘ T := by
      have hc : ∀ i : Fin 2, Continuous fun q : EuclideanSpace ℝ (Fin 2) => q i := fun i =>
        PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
      filter_upwards [((hc 0).continuousAt (x := p)).preimage_mem_nhds (isOpen_Ioo.mem_nhds h0),
        (((hc 1).sub continuous_const).continuousAt (x := p)).preimage_mem_nhds
          (isOpen_Ioo.mem_nhds h1)] with q hq0 hq1
      have h2 := hk.glued f k g l hne hs (q 0) hq0 (q 1 - portPlace k) hq1
      rw [comp_apply]
      convert h2 using 2
      · ext i
        fin_cases i <;> simp
      · ext i
        fin_cases i
        · simpa using hT0 q
        · simpa using hT1 q
    have h2 := hk.contMDiffAt g (T p) hTp
    exact ⟨(h2.comp p hTs).congr_of_eventuallyEq heq,
      (Manifold.Orientation.PreservesAt.comp (hk.preservesAt g (T p) hTp) hor
        (h2.mdifferentiableAt (by simp))
        (hTs.mdifferentiableAt (by simp))).congr_of_eventuallyEq heq.symm⟩
  · have h := hk.interior_port f k hb _ h1
    rwa [show (!₂[0, portPlace k + (p 1 - portPlace k)] : EuclideanSpace ℝ (Fin 2)) = p by
      ext i
      fin_cases i
      · exact hp.symm
      · simp] at h
  · exact ⟨hk.contMDiffAt f p hp, hk.preservesAt f p hp⟩

/-- On the squeezed plane the chart is smooth and preserves orientation. -/
theorem preservesAt_toPort (v : EuclideanSpace ℝ (Fin 2)) :
    ContMDiffAt (𝓡 2) (𝓡∂ 2) ∞ (fun v => κ f (toPort k v)) v ∧
      (Manifold.Orientation.euclidean 2).PreservesAt o (fun v => κ f (toPort k v)) v := by
  have hd : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (toPort k) v := (contDiff_toPort k).contMDiff v
  obtain ⟨h1, h2⟩ := hk.preservesAt_window hb (p := toPort k v) (squeeze_mem (v 0))
    (by simpa [toPort] using squeeze_mem (v 1))
  exact ⟨h1.comp v hd, Manifold.Orientation.PreservesAt.comp h2 (preserves_toPort k v)
    (h1.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))⟩

/-- In the window the chart takes its values in the interior. -/
theorem isInteriorPoint_toPort (v : EuclideanSpace ℝ (Fin 2)) :
    (𝓡∂ 2).IsInteriorPoint (κ f (toPort k v)) := by
  refine ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun h => ?_
  have h1 : κ f (toPort k v) ∈ (𝓡∂ 2).boundary S := h
  rw [lam.boundary_eq_iUnion_edgeSet] at h1
  obtain ⟨e, he, hv⟩ := mem_iUnion₂.1 h1
  rcases lt_trichotomy (v 0) 0 with h0 | h0 | h0
  · obtain ⟨g, l, hne, hs⟩ := exists_second_side hb
    rw [hk.apply_toPort hne hs] at hv
    exact hk.notMem_edgeSet g (toPort_pos l (by simpa using h0)) e hv
  · exact disjoint_left.1 lam.disjoint_interiorEdgeSet_boundary
      ((hk.toPort_mem_interiorEdgeSet_iff hb v).2 h0) h
  · exact hk.notMem_edgeSet f (toPort_pos k h0) e hv

/-- **The wall chart at a port.**  The window at the port of an interior edge, stretched over the
plane, is the domain of a wall chart of the interior edges. -/
theorem exists_isWallChart : ∃ e ψ, IsWallChart o lam.interiorEdgeSet e ψ ∧
    ∀ v, e.symm v = κ f (toPort k v) := by
  obtain ⟨e, ψ, h, he⟩ := IsOrientedWallDisc.exists_isWallChart (o := o)
    (A := lam.interiorEdgeSet) (c := fun v => κ f (toPort k v))
    ⟨fun v => (hk.preservesAt_toPort hb v).1, fun v => (hk.preservesAt_toPort hb v).2,
      (hk.injective_toPort hb).injOn, hk.toPort_mem_interiorEdgeSet_iff hb⟩
    (hk.injective_toPort hb) (hk.isInteriorPoint_toPort hb)
  exact ⟨e, ψ, h, congrFun he⟩

end IsFaceCharts

end FurtherTheorems.SLnInjective
