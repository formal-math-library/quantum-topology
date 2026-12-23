/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.GermMove
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionInteriorStraight
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionPort

/-!
# The pictures at the ports of interior edges

A web that crosses an interior edge only at its port, in straight strands with upward framing, is
near the edge the picture of standard position, on both sides of the edge.

## Main results

* `FurtherTheorems.SLnInjective.exists_forall_mem_frames_iff`: the strands on a strip along a wall.
* `FurtherTheorems.SLnInjective.hasPicture_port`: the picture at a port.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Skein Skein.KRel Skein.SLnCut Skein.Fibred Skein.WebPicture Real

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Space → S × ℝ}

/-- The points of the strand through `r`. -/
theorem mem_crossLine_fst {b : Bool} {r : Space} {z : TangentPair (𝓡 3) Space}
    (hz : z ∈ crossLine b r) : z.1 1 = r 1 ∧ z.1 2 = r 2 := by
  obtain ⟨t, ht⟩ := mem_iUnion.1 hz
  rw [fst_of_mem_upRay ht]
  exact ⟨rfl, rfl⟩

/-- **Straight strands on a strip.**  If in a wall chart the crossings of a web with the wall at
the places `|x₁| ≤ M` are straight strands, then the web consists of these strands in a strip. -/
theorem exists_forall_mem_frames_iff [T2Space S] (hψ : IsWallChart o A ch ψ)
    {W : FramedWeb (𝓡∂ 2) S n} {ι : Type*} [Finite ι] {r : ι → Space} (hinj : Injective r)
    (hr : ∀ i, r i 0 = 0) {b : ι → Bool} {M : ℝ}
    (hW : ∀ q, ψ q ∈ W.carrier → q 0 = 0 → |q 1| ≤ M → ∃ i, q = r i)
    (hs : ∀ i, ∀ᶠ q in 𝓝 (r i), ∀ z : TangentPair (𝓡 3) Space, z.1 = q →
      (tangentPairMap ψ z ∈ W.frames ↔ z ∈ crossLine (b i) (r i))) :
    ∃ δ > 0, ∀ q : Space, |q 0| < δ → |q 1| ≤ M → ∀ z : TangentPair (𝓡 3) Space, z.1 = q →
      (tangentPairMap ψ z ∈ W.frames ↔ ∃ i, z ∈ crossLine (b i) (r i)) := by
  have hF := hψ.isFibreChart
  have hc : ∀ i : Fin 3, Continuous fun q : Space => q i := fun i =>
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hs' : ∀ i, ∀ᶠ q in 𝓝 (r i), ∀ z : TangentPair (𝓡 3) Space, z.1 = q →
      (tangentPairMap ψ z ∈ W.frames ↔ ∃ j, z ∈ crossLine (b j) (r j)) := by
    intro i
    have h1 : ∀ᶠ q in 𝓝 (r i), ∀ j, j ≠ i → (q 1, q 2) ≠ (r j 1, r j 2) := by
      rw [eventually_all]
      intro j
      by_cases hj : j = i
      · exact Eventually.of_forall fun q h => absurd hj h
      · have h2 : (r i 1, r i 2) ≠ (r j 1, r j 2) := fun h => hj (hinj (by
          ext l
          fin_cases l
          · exact (hr j).trans (hr i).symm
          · exact (congrArg Prod.fst h).symm
          · exact (congrArg Prod.snd h).symm))
        filter_upwards [((hc 1).prodMk (hc 2)).continuousAt.eventually_ne h2] with q hq _ using hq
    filter_upwards [hs i, h1] with q hq hq' z hz
    rw [hq z hz]
    refine ⟨fun h => ⟨i, h⟩, ?_⟩
    rintro ⟨j, hj⟩
    obtain rfl : j = i := by_contra fun hne => hq' j hne (by
      rw [← hz, (mem_crossLine_fst hj).1, (mem_crossLine_fst hj).2])
    exact hj
  choose U hU hUo hUr using fun i => eventually_nhds_iff.1 (hs' i)
  -- the rest of the web in the strip keeps a distance from the wall
  set D : Set Space := {q | |q 0| ≤ 1 ∧ |q 1| ≤ M ∧ ψ q ∈ W.carrier} \ ⋃ i, U i
  have hWc := isCompact_carrier W
  have hD : IsCompact D := by
    refine Metric.isCompact_of_isClosed_isBounded ((?_ : IsClosed _).sdiff (isOpen_iUnion hUo)) ?_
    · exact (isClosed_le (hc 0).abs continuous_const).inter
        ((isClosed_le (hc 1).abs continuous_const).inter
          (hWc.isClosed.preimage hF.contMDiff.continuous))
    · obtain ⟨C, hC⟩ := (hWc.image continuous_snd).isBounded.exists_norm_le
      refine (Metric.isBounded_closedBall (x := (0 : Space))
        (r := √(1 ^ 2 + M ^ 2 + C ^ 2))).subset ?_
      rintro q ⟨⟨h0, h1, h2⟩, -⟩
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      refine Real.sqrt_le_sqrt ?_
      have h3 : ‖q 2‖ ≤ C := by
        rw [← hψ.height q]
        exact hC _ (mem_image_of_mem _ h2)
      gcongr
      exacts [h0, h1]
  have hD0 : ∀ q ∈ D, 0 < |q 0| := by
    rintro q ⟨⟨-, h1, h2⟩, hqU⟩
    refine abs_pos.2 fun h0 => hqU ?_
    obtain ⟨i, rfl⟩ := hW q h2 h0 h1
    exact mem_iUnion.2 ⟨i, hUr i⟩
  obtain ⟨δ₁, hδ₁, h₁⟩ : ∃ δ > 0, ∀ q ∈ D, δ ≤ |q 0| := by
    rcases D.eq_empty_or_nonempty with hE | hE
    · exact ⟨1, one_pos, fun q hq => by rw [hE] at hq; exact hq.elim⟩
    · obtain ⟨q, hq, hmin⟩ := hD.exists_isMinOn hE (hc 0).abs.continuousOn
      exact ⟨|q 0|, hD0 q hq, fun p hp => hmin hp⟩
  -- the strands stay near the crossings
  have h₂ : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, (!₂[t, r i 1, r i 2] : Space) ∈ U i := by
    rw [eventually_all]
    intro i
    have h3 : Continuous fun t : ℝ => (!₂[t, r i 1, r i 2] : Space) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => by fin_cases l <;> fun_prop)
    refine h3.continuousAt.preimage_mem_nhds ((hUo i).mem_nhds ?_)
    convert hUr i using 1
    ext l
    fin_cases l
    exacts [(hr i).symm, rfl, rfl]
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.eventually_nhds_iff.1 h₂
  refine ⟨min (min δ₁ δ₂) 1, by positivity, fun q hq0 hq1 z hz => ?_⟩
  obtain ⟨⟨h3, h4⟩, h5⟩ : (|q 0| < δ₁ ∧ |q 0| < δ₂) ∧ |q 0| < 1 := by
    simpa only [lt_min_iff] using hq0
  constructor
  · intro h
    have hqW : ψ q ∈ W.carrier := ⟨_, h, by rw [← hz]; rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (by_contra fun hqU => absurd (h₁ q ⟨⟨h5.le, hq1, hqW⟩, hqU⟩)
      (not_le.2 h3) : q ∈ ⋃ i, U i)
    exact (hU i q hi z hz).1 h
  · rintro ⟨i, hi⟩
    have h6 : q = !₂[q 0, r i 1, r i 2] := by
      ext l
      fin_cases l
      · rfl
      · exact hz ▸ (mem_crossLine_fst hi).1
      · exact hz ▸ (mem_crossLine_fst hi).2
    refine (hU i q ?_ z hz).2 ⟨i, hi⟩
    rw [h6]
    exact h₂ (by rwa [Real.dist_eq, sub_zero]) i

/-- Every pair of tangent vectors over a wall chart has coordinates. -/
theorem exists_tangentPairMap_eq (hψ : IsWallChart o A ch ψ) {q : Space}
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hx : x.1 = ψ q) :
    ∃ z : TangentPair (𝓡 3) Space, z.1 = q ∧ tangentPairMap ψ z = x := by
  obtain ⟨p, v, w⟩ := x
  obtain rfl : p = ψ q := hx
  exact ⟨⟨q, fibreCoord ψ (ψ q) v, fibreCoord ψ (ψ q) w⟩, rfl, tangentPair_ext rfl
    (mfderiv_fibreCoord hψ.isFibreChart q v) (mfderiv_fibreCoord hψ.isFibreChart q w)⟩

/-- The coordinates of a thickened face at the port of the side `l`, from those of a wall chart
there that runs in the direction `σ`. -/
def portMap (ε : Fin 3 → ℝ) (l : Fin 3) (σ : ℝ) (q : Space) : Space :=
  !₂[squeeze (σ * q 0), portPlace l + squeeze (σ * q 1),
    q 2 - heightTilt ε (portPlace l + squeeze (σ * q 1))]

/-- The change of coordinates is smooth. -/
theorem contDiff_portMap (ε : Fin 3 → ℝ) (l : Fin 3) (σ : ℝ) : ContDiff ℝ ∞ (portMap ε l σ) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : Space => q i := fun i => contDiff_piLp_apply (p := 2)
  have h1 : ContDiff ℝ ∞ fun q : Space => portPlace l + squeeze (σ * q 1) :=
    contDiff_const.add (contDiff_squeeze.comp (contDiff_const.mul (hc 1)))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [contDiff_squeeze.comp (contDiff_const.mul (hc 0)), h1,
    (hc 2).sub ((contDiff_heightTilt ε).comp h1)]

/-- The change of coordinates moves straight strands to straight strands. -/
theorem tangentPairMap_portMap (ε : Fin 3 → ℝ) (l : Fin 3) (σ : ℝ) (q : Space) (c : ℝ) :
    tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (portMap ε l σ) '' upRay q (c • !₂[1, 0, 0]) =
      upRay (portMap ε l σ q) ((σ * c) • !₂[1, 0, 0]) := by
  have hd : HasFDerivAt (portMap ε l σ) (fderiv ℝ (portMap ε l σ) q) q :=
    ((contDiff_portMap ε l σ).differentiable (by simp) q).hasFDerivAt
  have h0 : fderiv ℝ (portMap ε l σ) q !₂[1, 0, 0] =
      !₂[1 / (1 + (σ * q 0) ^ 2) / π * σ, 0, 0] := by
    refine (hd.hasLineDerivAt !₂[1, 0, 0]).unique ?_
    have h1 : HasDerivAt (fun t : ℝ => squeeze (σ * (q 0 + t)))
        (1 / (1 + (σ * q 0) ^ 2) / π * σ) 0 := by
      have h2 : HasDerivAt (fun t : ℝ => σ * (q 0 + t)) σ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (q 0)).const_mul σ
      have h3 := hasDerivAt_squeeze (σ * (q 0 + 0))
      rw [add_zero] at h3
      exact h3.comp_of_eq 0 h2 (by simp)
    refine (EuclideanSurface.hasDerivAt_vec3 h1 (hasDerivAt_const (0 : ℝ)
      (portPlace l + squeeze (σ * q 1))) (hasDerivAt_const (0 : ℝ)
      (q 2 - heightTilt ε (portPlace l + squeeze (σ * q 1))))).congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_)
    simp [portMap]
  have h2 : fderiv ℝ (portMap ε l σ) q (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    have h3 := EuclideanSurface.hasDerivAt_vec3 (hasDerivAt_const (0 : ℝ) (squeeze (σ * q 0)))
      (hasDerivAt_const (0 : ℝ) (portPlace l + squeeze (σ * q 1)))
      (((hasDerivAt_id (0 : ℝ)).const_add (q 2)).sub_const
        (heightTilt ε (portPlace l + squeeze (σ * q 1))))
    refine ((hd.hasLineDerivAt _).unique (h3.congr_of_eventuallyEq
      (Eventually.of_forall fun t => ?_))).trans ?_
    · simp [portMap]
    · ext i
      fin_cases i <;> simp
  rw [tangentPairMap_image_upRay one_pos (c := 0) (by rw [h2, one_smul, zero_smul, add_zero]),
    map_smul, h0, ← upRay_smul _ ((σ * c) • !₂[1, 0, 0]) (squeeze_deriv_pos (σ * q 0))]
  congr 1
  ext i
  fin_cases i <;> simp
  ring

/-- The rays of the strands through a port. -/
theorem mem_portPicture_iff {k : Fin 3} {w : List Bool} {z : TangentPair (𝓡 3) Space} :
    z ∈ portPicture k w ↔ ∃ (j : Fin w.length) (t : ℝ),
      z ∈ upRay !₂[t, strandPlace k w.length j, 0] (dirSign (w.get j) • !₂[1, 0, 0]) := by
  simp only [portPicture, oriented_upLine, mem_iUnion]

variable {F E : Type*} {lam : Surface.IdealTriangulation S F E}
  {κ : F → EuclideanSpace ℝ (Fin 2) → S}

/-- **The picture at a port.**  Let a wall chart at the port of an interior edge run, up to the
direction `σ`, along the coordinates of the face `g`.  If a web is in a strip there a union of
straight strands at the places and heights of standard position, then it has the picture of
standard position in the coordinates of the face. -/
theorem hasPicture_port (hk : IsFaceCharts o lam κ) {g : F} {l : Fin 3}
    (hb : ¬ lam.IsBoundaryEdge (lam.side g l)) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hψ : IsWallChart o A ch ψ)
    (hψg : ∀ q, ψ q = (κ g (toPort l !₂[σ * q 0, σ * q 1]), q 2)) {W : FramedWeb (𝓡∂ 2) S n}
    {ι : Type*} {r : ι → Space} {b : ι → Bool} {δ : ℝ}
    (h : ∀ q : Space, |q 0| < δ → |squeeze (q 1)| < 3 / 8 → ∀ z : TangentPair (𝓡 3) Space, z.1 = q →
      (tangentPairMap ψ z ∈ W.frames ↔ ∃ i, z ∈ crossLine (b i) (r i)))
    (hv : ∀ q : Space, |q 0| < δ → |squeeze (q 1)| < 3 / 8 → ψ q ∉ W.vertices) {ε : Fin 3 → ℝ}
    {w : List Bool} (e : ι ≃ Fin w.length)
    (h1 : ∀ i, squeeze (σ * r i 1) = strandPos w.length (e i) / 4)
    (h2 : ∀ i, r i 2 = heightTilt ε (strandPlace l w.length (e i)))
    (h3 : ∀ i, dirSign (w.get (e i)) = σ * dirSign (b i)) :
    W.HasPicture (thickChart (κ g) ε) {p | !₂[p 0, p 1] ∈ portWindow l (squeeze δ)}
      (portPicture l w) ∅ fun _ => ∅ := by
  have hσσ : ∀ x : ℝ, σ * (σ * x) = x := by
    rcases hσ with rfl | rfl <;> intro x <;> ring
  have hsq : ∀ x, squeeze (σ * x) = σ * squeeze x := by
    rcases hσ with rfl | rfl <;> intro x
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, squeeze_neg]
  have hσa : ∀ x : ℝ, |σ * x| = |x| := by
    rcases hσ with rfl | rfl <;> intro x <;> simp
  have habs : ∀ x, |squeeze x| = squeeze |x| := fun x => by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg (squeeze_zero ▸ strictMono_squeeze.monotone hx)]
    · rw [abs_of_nonpos hx, abs_of_nonpos (squeeze_zero ▸ strictMono_squeeze.monotone hx),
        squeeze_neg]
  set B : Set Space := {p | !₂[p 0, p 1] ∈ portWindow l (squeeze δ)} with hB
  -- the change of coordinates
  have hG : thickChart (κ g) ε ∘ portMap ε l σ = ψ := funext fun q => by
    rw [hψg]
    exact Prod.ext rfl (sub_add_cancel _ _)
  have hGB : ∀ q : Space, portMap ε l σ q ∈ B ↔ |q 0| < δ ∧ |squeeze (q 1)| < 3 / 8 := fun q => by
    show |squeeze (σ * q 0)| < squeeze δ ∧
      |portPlace l + squeeze (σ * q 1) - portPlace l| < 3 / 8 ↔ _
    rw [add_sub_cancel_left, habs, hσa, hsq, hσa, strictMono_squeeze.lt_iff_lt]
  have hBG : ∀ p ∈ B, ∃ q, portMap ε l σ q = p := by
    rintro p ⟨hp0, hp1⟩
    have h4 := squeeze_mem δ
    replace hp0 : |p 0| < squeeze δ := hp0
    replace hp1 : |p 1 - portPlace l| < 3 / 8 := hp1
    rw [abs_lt] at hp0 hp1
    have h5 : squeeze (tan (π * p 0)) = p 0 := squeeze_tan ⟨by linarith [h4.2], by linarith [h4.2]⟩
    have h6 : squeeze (tan (π * (p 1 - portPlace l))) = p 1 - portPlace l :=
      squeeze_tan ⟨by linarith, by linarith⟩
    refine ⟨!₂[σ * tan (π * p 0), σ * tan (π * (p 1 - portPlace l)), p 2 + heightTilt ε (p 1)], ?_⟩
    ext i
    fin_cases i
    · show squeeze (σ * (σ * tan (π * p 0))) = p 0
      rw [hσσ, h5]
    · show portPlace l + squeeze (σ * (σ * tan (π * (p 1 - portPlace l)))) = p 1
      rw [hσσ, h6, add_sub_cancel]
    · show p 2 + heightTilt ε (p 1) -
        heightTilt ε (portPlace l + squeeze (σ * (σ * tan (π * (p 1 - portPlace l))))) = p 2
      rw [hσσ, h6, add_sub_cancel, add_sub_cancel_right]
  have hcomp : ∀ z : TangentPair (𝓡 3) Space, tangentPairMap ψ z =
      tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (thickChart (κ g) ε)
        (tangentPairMap (J' := 𝓡 3) (portMap ε l σ) z) := fun z => by
    rw [← hG]
    refine tangentPairMap_comp_apply ((contMDiffAt_thickChart (hk.preservesAt_window hb
      (squeeze_mem _) ?_).1).mdifferentiableAt (by simp))
      ((contDiff_portMap ε l σ).contMDiff.mdifferentiableAt (by simp))
    show portPlace l + squeeze (σ * z.1 1) - portPlace l ∈ _
    rw [add_sub_cancel_left]
    exact squeeze_mem _
  -- the strands in the two coordinates
  have hrays : ∀ i (t : ℝ), portMap ε l σ !₂[t, r i 1, r i 2] =
      !₂[squeeze (σ * t), strandPlace l w.length (e i), 0] := fun i t => by
    ext j
    fin_cases j
    · rfl
    · show portPlace l + squeeze (σ * r i 1) = _
      rw [h1]
      rfl
    · show r i 2 - heightTilt ε (portPlace l + squeeze (σ * r i 1)) = 0
      rw [h1, h2, sub_eq_zero]
      rfl
  refine ⟨?_, ?_, fun m => ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, p, hp, hpx⟩
      obtain ⟨q, rfl⟩ := hBG p hp
      obtain ⟨h5, h6⟩ := (hGB q).1 hp
      obtain ⟨z, hz, rfl⟩ := exists_tangentPairMap_eq hψ (q := q) (hpx.symm.trans (congrFun hG q))
      obtain ⟨i, hi⟩ := (h q h5 h6 z hz).1 hx
      obtain ⟨t, ht⟩ := mem_iUnion.1 hi
      refine ⟨_, ⟨mem_portPicture_iff.2 ⟨e i, squeeze (σ * t), ?_⟩, ?_⟩, (hcomp z).symm⟩
      · rw [← hrays, h3, ← tangentPairMap_portMap]
        exact mem_image_of_mem _ ht
      · show portMap ε l σ z.1 ∈ B
        rwa [hz]
    · rintro ⟨y, ⟨hy, hyB⟩, rfl⟩
      obtain ⟨j, t, hy⟩ := mem_portPicture_iff.1 hy
      obtain ⟨i, rfl⟩ := e.surjective j
      obtain ⟨q, hq⟩ := hBG y.1 hyB
      have hy1 := hq.trans (fst_of_mem_upRay hy)
      have hq1 : q 1 = r i 1 := by
        have h4 : portPlace l + squeeze (σ * q 1) = strandPlace l w.length (e i) :=
          congrArg (fun v : Space => v 1) hy1
        rw [strandPlace, ← h1, add_right_inj, strictMono_squeeze.injective.eq_iff] at h4
        rw [← hσσ (q 1), h4, hσσ]
      have hq2 : q 2 = r i 2 := by
        have h4 : q 2 - heightTilt ε (portPlace l + squeeze (σ * q 1)) = 0 :=
          congrArg (fun v : Space => v 2) hy1
        rw [hq1, h1, sub_eq_zero] at h4
        rw [h4, h2]
        rfl
      have hqr : q = !₂[q 0, r i 1, r i 2] := by
        ext j
        fin_cases j
        exacts [rfl, hq1, hq2]
      rw [← hy1, h3, ← tangentPairMap_portMap] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      obtain ⟨h5, h6⟩ := (hGB q).1 (by rw [hq]; exact hyB)
      rw [← hcomp]
      refine ⟨(h q h5 h6 z (fst_of_mem_upRay hz)).2 ⟨i, mem_iUnion.2 ⟨q 0, ?_⟩⟩, _, hyB, ?_⟩
      · rwa [← hqr]
      · exact congrFun hG z.1
  · rw [empty_inter, image_empty]
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨hx, p, hp, rfl⟩
    obtain ⟨q, rfl⟩ := hBG p hp
    obtain ⟨h5, h6⟩ := (hGB q).1 hp
    exact hv q h5 h6 (congrFun hG q ▸ hx)
  · rw [empty_inter, image_empty]
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨hx, p, hp, rfl⟩
    obtain ⟨q, rfl⟩ := hBG p hp
    refine disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S)) (fst_mem_interior hψ q) ?_
    have h7 := (W.states_subset hx).2
    rwa [show thickChart (κ g) ε (portMap ε l σ q) = ψ q from congrFun hG q] at h7

end FurtherTheorems.SLnInjective
