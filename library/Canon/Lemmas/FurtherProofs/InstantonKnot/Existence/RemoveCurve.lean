/-
Sections and gauge transformations off a curve extend over it.
-/
import Canon.Lemmas.GaugeAnalysis.WebCompactForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.BundleFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.OffCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.ThinSet

/-!
# Removing the curve

The lift of a bundle with `w₂` dual to a curve is given off the curve, and so is what its frame
reads: sections and gauge transformations of the trivial bundle.  In the charts of the bundle they
solve linear equations whose coefficients are smooth on the whole chart, and so they extend over the
curve, which almost all segments miss.

## Main results

* `FurtherProofs.InstantonKnot.exists_isZeroForm_of_covDeriv`: sections whose covariant derivative
  extends over the curve.
* `FurtherProofs.InstantonKnot.exists_isBundleIso_of_gaugeTransform`: gauge transformations that
  carry a connection to a connection.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace InstantonWeb InstantonWeb.FlatModel GaugeAnalysis GaugeAnalysis.Marking
open InstantonFloer.Closed (OrientedFrame Form gaugeGroup gaugeTransform)
open InstantonFloer.Admissible (IsTransverseCurve)
open FarTopology.Excision.ParallelFrame FurtherProofs.InstantonKnot.Official

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] starModule_quaternion_real

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {θ : M → ℂ} {w : Set M} {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)}

/-- A curve is thin in each chart. -/
theorem isThinIn_preimage_chart (hw : IsTransverseCurve (𝓡 3) θ w) (i : A.Index) :
    IsThinIn (A.chart i ⁻¹' w) (A.domain i) := by
  obtain ⟨n, c, -, -, rfl, -⟩ := hw
  refine isThinIn_of_curves (n := n) (by simp) fun x hx => ?_
  obtain ⟨ρ, -, -, -, N, hN, -, hρ⟩ := exists_injOn_chartSection (I := 𝓡 3) i hx
  refine ⟨N, hN, fun k t => ρ.toFun (c k (Circle.exp t)), fun k =>
    {t : ℝ | c k (Circle.exp t) ∈ ρ.baseSet}, fun k t ht => ?_, fun z hz => ?_⟩
  · have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun t : ℝ => c k (Circle.exp t)) t :=
      ((c k).contMDiff.comp contMDiff_circleExp).contMDiffAt
    exact ((ρ.contMDiffOn_toFun.contMDiffAt (ρ.isOpen_baseSet.mem_nhds ht)).comp t
      h1).contDiffAt.of_le (by simp)
  · obtain ⟨k, q, hq⟩ := mem_iUnion.1 hz.1
    obtain ⟨t, rfl⟩ := Circle.exp_surjective q
    refine mem_iUnion.2 ⟨k, t, ?_, ?_⟩
    · show c k (Circle.exp t) ∈ ρ.baseSet
      rw [hq]
      exact (hρ z hz.2).1
    · show ρ.toFun (c k (Circle.exp t)) = z
      rw [hq]
      exact (hρ z hz.2).2

omit [IsManifold (𝓡 3) ∞ M] in
/-- The part of a chart off a curve is open. -/
theorem isOpen_domain_sdiff (hw : IsClosed w) (i : A.Index) :
    IsOpen (A.domain i \ A.chart i ⁻¹' w) :=
  (A.continuousOn_chart i).isOpen_inter_preimage (A.isOpen_domain i) hw.isOpen_compl

/-- The derivative of a field that is turned by another one, for a product `m` and a linear map. -/
private theorem fderiv_product {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : V →L[ℝ] V →L[ℝ] V) (l : V →L[ℝ] V) {ρ S : Coord 3 → V} {x : Coord 3}
    (hρ : DifferentiableAt ℝ ρ x) (hS : DifferentiableAt ℝ S x) (c : Coord 3) :
    fderiv ℝ (fun r => m (m (ρ r) (S r)) (l (ρ r))) x c =
      m (m (ρ x) (S x)) (l (fderiv ℝ ρ x c)) +
        m (m (ρ x) (fderiv ℝ S x c) + m (fderiv ℝ ρ x c) (S x)) (l (ρ x)) := by
  have h1 := ((m.hasFDerivAt.comp x hρ.hasFDerivAt).clm_apply hS.hasFDerivAt)
  have h2 := (m.hasFDerivAt.comp x h1).clm_apply (l.hasFDerivAt.comp x hρ.hasFDerivAt)
  exact (congrArg (fun T : Coord 3 →L[ℝ] V => T c) h2.fderiv).trans (by simp)

/-- The derivative of a field of endomorphisms that is turned by a field of rotations. -/
theorem fderiv_turned {ρ S : Coord 3 → End3} {x c : Coord 3} (hρ : DifferentiableAt ℝ ρ x)
    (hS : DifferentiableAt ℝ S x) {C C' b b' β : End3} (hC : star C = -C) (hb : star b = -b)
    (h : fderiv ℝ ρ x c = ρ x * C - b * ρ x) (h' : fderiv ℝ ρ x c = ρ x * C' - b' * ρ x)
    (hd : fderiv ℝ S x c = S x * C - C' * S x + β) :
    fderiv ℝ (fun r => ρ r * S r * star (ρ r)) x c = ρ x * S x * star (ρ x) * b -
      b' * (ρ x * S x * star (ρ x)) + ρ x * β * star (ρ x) := by
  refine (fderiv_product (ContinuousLinearMap.compL ℝ (Coord 3) (Coord 3) (Coord 3))
    (starL' ℝ : End3 ≃L[ℝ] End3).toContinuousLinearMap hρ hS c).trans ?_
  change ρ x * S x * star (fderiv ℝ ρ x c) +
    (ρ x * fderiv ℝ S x c + fderiv ℝ ρ x c * S x) * star (ρ x) = _
  rw [hd, h, star_sub_end3, star_mul, star_mul, hC, hb, ← h, h']
  noncomm_ring

/-- The extension over a thin set, for a product `m` on any space of values. -/
private theorem exists_extension_of_product {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (m : V →L[ℝ] V →L[ℝ] V) {K D : Set (Coord 3)} (hK : IsThinIn K D)
    (hD : IsOpen D) (hDK : IsOpen (D \ K)) {B B' b : Coord 3 → Fin 3 → V}
    (hB : ∀ μ, ContDiffOn ℝ ∞ (fun x => B x μ) D) (hB' : ∀ μ, ContDiffOn ℝ ∞ (fun x => B' x μ) D)
    (hb : ∀ μ, ContDiffOn ℝ ∞ (fun x => b x μ) D) {f : Coord 3 → V}
    (hf : ∀ x ∈ D \ K, DifferentiableAt ℝ f x ∧
      ∀ μ, pderiv μ f x = m (f x) (B x μ) - m (B' x μ) (f x) + b x μ) :
    ∃ g : Coord 3 → V, ContDiffOn ℝ ∞ g D ∧ EqOn g f (D \ K) ∧
      ∀ x ∈ D, ∀ μ, pderiv μ g x = m (g x) (B x μ) - m (B' x μ) (g x) + b x μ := by
  let Λ : Coord 3 → Coord 3 →L[ℝ] V →L[ℝ] V := fun x =>
    ∑ μ, (EuclideanSpace.proj (𝕜 := ℝ) μ).smulRight (m.flip (B x μ) - m (B' x μ))
  let β : Coord 3 → Coord 3 →L[ℝ] V := fun x =>
    ∑ μ, (EuclideanSpace.proj (𝕜 := ℝ) μ).smulRight (b x μ)
  have hΛ : ∀ x c T, Λ x c T = ∑ μ, c μ • (m T (B x μ) - m (B' x μ) T) := fun x c T => by
    simp [Λ]
  have hβ : ∀ x c, β x c = ∑ μ, c μ • b x μ := fun x c => by simp [β]
  obtain ⟨g, hg, hgf, hgd⟩ := hK.exists_extension (Λ := Λ) (b := β) (f := f) hD hDK
    (ContDiffOn.sum fun μ _ => contDiffOn_const.smulRight
      ((m.flip.contDiff.comp_contDiffOn (hB μ)).sub (m.contDiff.comp_contDiffOn (hB' μ))))
    (ContDiffOn.sum fun μ _ => contDiffOn_const.smulRight (hb μ)) fun x hx => by
      refine (hf x hx).1.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun c => ?_)
      rw [fderiv_eq_sum_pderiv, _root_.add_apply, ContinuousLinearMap.flip_apply, hΛ, hβ,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun μ _ => by rw [(hf x hx).2, smul_add, add_comm]
  refine ⟨g, hg, hgf, fun x hx μ => ?_⟩
  rw [pderiv, (hgd x hx).fderiv, _root_.add_apply, ContinuousLinearMap.flip_apply, hΛ, hβ]
  simp [add_comm]

/-- **Fields off the curve extend** if they solve a linear equation in the charts. -/
theorem exists_extension_of_pderiv (hwc : IsClosed w) (hw : IsTransverseCurve (𝓡 3) θ w)
    {B B' b : FrameOneForm A} (hB : ∀ i μ, ContDiffOn ℝ ∞ (fun x => B i x μ) (A.domain i))
    (hB' : ∀ i μ, ContDiffOn ℝ ∞ (fun x => B' i x μ) (A.domain i))
    (hb : ∀ i μ, ContDiffOn ℝ ∞ (fun x => b i x μ) (A.domain i)) {f : FrameZeroForm A}
    (hf : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∉ w → DifferentiableAt ℝ (f i) x ∧
      ∀ μ, pderiv μ (f i) x = f i x * B i x μ - B' i x μ * f i x + b i x μ) :
    ∃ g : FrameZeroForm A, (∀ i, ContDiffOn ℝ ∞ (g i) (A.domain i)) ∧
      (∀ i, ∀ x ∈ A.domain i, A.chart i x ∉ w → g i x = f i x) ∧
        ∀ i, ∀ x ∈ A.domain i, ∀ μ,
          pderiv μ (g i) x = g i x * B i x μ - B' i x μ * g i x + b i x μ := by
  choose g hg hgf hgd using fun i => exists_extension_of_product
    (ContinuousLinearMap.compL ℝ (Coord 3) (Coord 3) (Coord 3)) (isThinIn_preimage_chart hw i)
    (A.isOpen_domain i) (isOpen_domain_sdiff hwc i) (hB i) (hB' i) (hb i) (f := f i)
    fun x hx => hf i x hx.1 hx.2
  exact ⟨g, hg, fun i x hx hxw => hgf i ⟨hx, hxw⟩, hgd⟩

section Turned

variable {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {P : BifoldBundle A} {U : Opens M}
  {L : SpinLift P U} (σ : LiftFrame L) {B B' b : FrameOneForm A} {i : A.Index} {x : Coord 3}

open LiftFrame (components)

/-- The components of a frame span. -/
theorem exists_sum_components (hx : x ∈ A.domain i) (c : Coord 3) : ∃ l : Fin 3 → ℝ,
    c = ∑ a, l a • components A i x (e.toFun a (A.chart i x)) := by
  let f : Coord 3 →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart i) x
  let β := e.isFrame.toBasisAt (mem_univ (A.chart i x))
  refine ⟨β.repr (f c), (A.bijective_mfderiv i x hx (isRegularPoint_of_mem hx).2).1 ?_⟩
  show f c = f (∑ a, β.repr (f c) a • components A i x (e.toFun a (A.chart i x)))
  rw [map_sum]
  refine (β.sum_repr (f c)).symm.trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [map_smul]
  exact congrArg (β.repr (f c) a • ·) ((IsLocalFrameOn.toBasisAt_coe _ _ a).trans
    (mfderiv_components (isRegularPoint_of_mem hx) _).symm)

/-- A field off the curve, turned by the frame of the bundle. -/
theorem pderiv_turned (hB : P.IsConnection B) (hB' : P.IsConnection B') (hx : x ∈ A.domain i)
    (hU : A.chart i x ∈ U) {S : Coord 3 → End3} (hS : DifferentiableAt ℝ S x) {β : Fin 3 → End3}
    (hd : ∀ a, fderiv ℝ S x (components A i x (e.toFun a (A.chart i x))) =
      S x * skewOf (σ.form e B a ⟨_, hU⟩) - skewOf (σ.form e B' a ⟨_, hU⟩) * S x + β a)
    (hβ : ∀ a, σ.turn i x * β a =
      (∑ μ, components A i x (e.toFun a (A.chart i x)) μ • b i x μ) * σ.turn i x) (μ : Fin 3) :
    pderiv μ (fun r => σ.turn i r * S r * star (σ.turn i r)) x =
      σ.turn i x * S x * star (σ.turn i x) * B i x μ -
        B' i x μ * (σ.turn i x * S x * star (σ.turn i x)) + b i x μ := by
  have hsk : ∀ c : Coord 3, star (∑ μ, c μ • B i x μ) = -∑ μ, c μ • B i x μ := fun c => by
    rw [star_sum_end3, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun μ _ => by rw [star_smul_end3, hB.2.2.1, smul_neg]
  obtain ⟨q, hq⟩ := σ.exists_lifts_turn hx
  have hρ := (σ.contDiffAt_turn hx hU).differentiableAt (by simp)
  set T := σ.turn i x * S x * star (σ.turn i x)
  have key : ∀ a, fderiv ℝ (fun r => σ.turn i r * S r * star (σ.turn i r)) x
      (components A i x (e.toFun a (A.chart i x))) = ∑ μ,
        components A i x (e.toFun a (A.chart i x)) μ • (T * B i x μ - B' i x μ * T + b i x μ) :=
    fun a => by
      rw [fderiv_turned hρ hS (star_skewOf _) (hsk _) (σ.fderiv_turn e hB hx hU a)
        (σ.fderiv_turn e hB' hx hU a) (hd a), hβ, mul_assoc _ (σ.turn i x), (lifts_star hq).2,
        mul_one, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun μ _ => by
        rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← smul_add]
  obtain ⟨l, hl⟩ := exists_sum_components e hx (EuclideanSpace.single μ 1)
  have h := congrArg (fun c : Coord 3 => ∑ μ, c μ • (T * B i x μ - B' i x μ * T + b i x μ)) hl
  rw [pderiv, hl, map_sum]
  simp only [map_smul, key]
  simp only [PiLp.single_apply, ite_smul, one_smul, zero_smul_end3, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  rw [h, Finset.sum_congr rfl fun a _ => Finset.smul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  generalize T * B i x ν - B' i x ν * T + b i x ν = X
  simp [Finset.sum_smul, smul_smul]

/-- A function on the open set, read in a chart. -/
theorem fderiv_comp_chart {ξ : U → ℍ[ℝ]} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) {f : M → ℍ[ℝ]}
    (hf : ∀ u : U, f u = ξ u) (hx : x ∈ A.domain i) (hU : A.chart i x ∈ U) :
    DifferentiableAt ℝ (fun r => f (A.chart i r)) x ∧
      ∀ a, fderiv ℝ (fun r => f (A.chart i r)) x (components A i x (e.toFun a (A.chart i x))) =
        (openFrame e U).deriv a ξ ⟨_, hU⟩ := by
  obtain rfl : (fun u : U => f u) = ξ := funext hf
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) f (A.chart i x) :=
    (contMDiffAt_subtype_iff.1 (hξ ⟨_, hU⟩)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart i) x :=
    (A.contMDiffAt_chart i _ hx (isRegularPoint_of_mem hx).2).mdifferentiableAt (by simp)
  refine ⟨(h1.comp x h2).differentiableAt, fun a => ?_⟩
  have h3 := mfderiv_comp x h1 h2
  have h4 := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓘(ℝ, ℍ[ℝ])) (f := (Subtype.val : U → M))
    (⟨_, hU⟩ : U) h1 (contMDiff_subtype_val.mdifferentiable (n := ∞) (by simp) _)
  rw [mfderiv_eq_fderiv] at h3
  rw [Manifold.mfderiv_opens_subtype_val] at h4
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] := mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) f (A.chart i x)
  exact (congrArg (fun T : Coord 3 →L[ℝ] ℍ[ℝ] => T (components A i x (e.toFun a _))) h3).trans
    ((congrArg D (mfderiv_components (isRegularPoint_of_mem hx) _)).trans
      (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] => T (e.toFun a _)) h4).symm)

end Turned

/-- Skew maps of commutators. -/
theorem skewOf_lie (p q : ℍ[ℝ]) : skewOf ⁅p, q⁆ = skewOf p * skewOf q - skewOf q * skewOf p := by
  refine ContinuousLinearMap.ext fun v => imQuaternion_injective ?_
  rw [show (skewOf p * skewOf q - skewOf q * skewOf p) v =
    skewOf p (skewOf q v) - skewOf q (skewOf p v) from rfl,
    show ∀ u v, imQuaternion (u - v) = imQuaternion u - imQuaternion v from
      map_sub imQuaternionCLM]
  simp only [imQuaternion_skewOf, Ring.lie_def]
  noncomm_ring

section Remove

variable {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {P : BifoldBundle A}
  (hw : IsClosed w) {L : SpinLift P (offCurve hw)} (σ : LiftFrame L) {B B' b : FrameOneForm A}

open LiftFrame (components)

/-- **Extension over the curve.**  A field of endomorphisms off the curve, given in a frame of the
lift, extends over the curve if it solves a linear equation with coefficients that extend. -/
theorem exists_extension_of_frame (hwθ : IsTransverseCurve (𝓡 3) θ w) (hB : P.IsConnection B)
    (hB' : P.IsConnection B') (hb : P.IsOneForm b) {S : M → End3}
    (hS : ∀ i, ∀ x ∈ A.domain i, ∀ hU : A.chart i x ∈ offCurve hw,
      DifferentiableAt ℝ (fun r => S (A.chart i r)) x ∧ ∃ β : Fin 3 → End3,
        (∀ a, fderiv ℝ (fun r => S (A.chart i r)) x
          (components A i x (e.toFun a (A.chart i x))) =
            S (A.chart i x) * skewOf (σ.form e B a ⟨_, hU⟩) -
              skewOf (σ.form e B' a ⟨_, hU⟩) * S (A.chart i x) + β a) ∧
        ∀ a, σ.turn i x * β a =
          (∑ μ, components A i x (e.toFun a (A.chart i x)) μ • b i x μ) * σ.turn i x) :
    ∃ g : FrameZeroForm A, (∀ i, ContDiffOn ℝ ∞ (g i) (A.domain i)) ∧
      (∀ i, ∀ x ∈ A.domain i, A.chart i x ∉ w →
        g i x = σ.turn i x * S (A.chart i x) * star (σ.turn i x)) ∧
      (∀ i, ∀ x ∈ A.domain i, ∀ μ,
        pderiv μ (g i) x = g i x * B i x μ - B' i x μ * g i x + b i x μ) ∧
      ∀ i j, ∀ x ∈ A.domain i, ∀ y ∈ A.domain j, A.chart i x = A.chart j y →
        g j y * P.transition i j x y = P.transition i j x y * g i x := by
  obtain ⟨g, hg, hgF, hgd⟩ := exists_extension_of_pderiv hw hwθ hB.1 hB'.1 hb.1
    (f := fun i r => σ.turn i r * S (A.chart i r) * star (σ.turn i r)) fun i x hx hxw => by
      have hU : A.chart i x ∈ offCurve hw := (mem_offCurve hw).2 hxw
      obtain ⟨hd, β, hβ, hβ'⟩ := hS i x hx hU
      have hρ := (σ.contDiffAt_turn hx hU).differentiableAt (by simp)
      exact ⟨(hρ.mul hd).mul ((starL' ℝ : End3 ≃L[ℝ] End3).differentiableAt.comp x hρ),
        pderiv_turned e σ hB hB' hx hU hd hβ hβ'⟩
  refine ⟨g, hg, hgF, hgd, fun i j x hx y hy he => ?_⟩
  obtain ⟨V, ψ, hV, hxV, hVi, rfl, hψj, hψ, hch⟩ := A.exists_lift i j x hx y hy he
  obtain ⟨h, hh, hhe⟩ := P.exists_extension i j V ψ ⟨hV, hVi, hψj, hψ, hch⟩
  have hT : ∀ r ∈ V, h r = P.transition i j r (ψ r) := fun r hr =>
    hhe r hr (isRegularPoint_of_mem (hVi hr)).2
  have hcl : V ⊆ closure (V ∩ (A.domain i \ A.chart i ⁻¹' w)) := fun r hr =>
    hV.inter_closure ⟨hr, (isThinIn_preimage_chart hwθ i).subset_closure (A.isOpen_domain i)
      (hVi hr)⟩
  have key : EqOn (fun r => g j (ψ r) * h r) (fun r => h r * g i r) V := by
    refine EqOn.of_subset_closure (s := V ∩ (A.domain i \ A.chart i ⁻¹' w)) ?_
      (((hg j).continuousOn.comp hψ.continuousOn hψj).mul hh.continuousOn)
      (hh.continuousOn.mul ((hg i).continuousOn.mono hVi)) inter_subset_left hcl
    rintro r ⟨hr, hri, hrw⟩
    have hrw' : A.chart i r ∉ w := hrw
    have hU : A.chart i r ∈ offCurve hw := (mem_offCurve hw).2 hrw'
    have hrj := hψj hr
    obtain ⟨q, hq⟩ := exists_lifts (P.isRotation i j r (ψ r) (isRegularPoint_of_mem hri)
      (isRegularPoint_of_mem hrj) (hch r hr).symm)
    show g j (ψ r) * h r = h r * g i r
    rw [hgF j _ hrj (by rwa [hch r hr]), hgF i r hri hrw', hT r hr, hch r hr,
      ← σ.transition_mul_turn hri hrj (hch r hr).symm hU, star_mul]
    simp only [mul_assoc, star_mul_self_of_lifts hq, mul_one]
  have h := key hxV
  simp only [hT x hxV] at h
  exact h

/-- **A section off the curve whose covariant derivative extends over the curve extends.** -/
theorem exists_isZeroForm_of_covDeriv (hwθ : IsTransverseCurve (𝓡 3) θ w) (hB : P.IsConnection B)
    (hb : P.IsOneForm b) {ξ : offCurve hw → ℍ[ℝ]} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ)
    (hre : ∀ u, (ξ u).re = 0)
    (h : InstantonFloer.Closed.covDeriv (openFrame e _) (σ.form e B) ξ = σ.read e b) :
    ∃ γ, P.IsZeroForm γ ∧ (∀ i, ∀ x ∈ A.domain i, ∀ μ, covDeriv B γ i x μ = b i x μ) ∧
      ∀ p ∈ L.pieces, ∀ x ∈ p.2, ∀ u : offCurve hw, A.chart p.1 x = u →
        spinValue (γ p.1 x) = σ.toFun p x * ξ u * star (σ.toFun p x) := by
  classical
  set f : M → ℍ[ℝ] := Function.extend Subtype.val ξ 0
  have hf : ∀ u : offCurve hw, f u = ξ u := fun u => Subtype.val_injective.extend_apply _ _ u
  obtain ⟨g, hg, hgf, hgd, hgt⟩ := exists_extension_of_frame e hw σ hwθ hB hB hb
    (S := fun m => skewOf (f m)) fun i x hx hU => by
      obtain ⟨hd, hd'⟩ := fderiv_comp_chart e hξ hf hx hU
      refine ⟨skewOf.differentiableAt.comp x hd, fun a => skewOf (σ.read e b a ⟨_, hU⟩),
        fun a => ?_, fun a => σ.turn_mul_skewOf_read e hb hx hU a⟩
      have h1 := congrFun (congrFun h a) ⟨_, hU⟩
      rw [InstantonFloer.Closed.covDeriv, ← eq_sub_iff_add_eq, ← hd' a, ← hf ⟨_, hU⟩] at h1
      refine (congrArg (fun T : Coord 3 →L[ℝ] End3 => T _)
        (skewOf.hasFDerivAt.comp x hd.hasFDerivAt).fderiv).trans ?_
      rw [ContinuousLinearMap.comp_apply, h1, map_sub, skewOf_lie]
      abel
  have hskew : ∀ i, ∀ x ∈ A.domain i, star (g i x) = -g i x := fun i => by
    refine EqOn.of_subset_closure (s := A.domain i \ A.chart i ⁻¹' w) (fun x hx => ?_)
      ((starL' ℝ : End3 ≃L[ℝ] End3).continuous.comp_continuousOn (hg i).continuousOn)
      (hg i).continuousOn.neg sdiff_subset
      ((isThinIn_preimage_chart hwθ i).subset_closure (A.isOpen_domain i))
    beta_reduce
    rw [hgf i x hx.1 hx.2, star_mul, star_mul, star_star, star_skewOf, neg_mul, mul_neg, mul_assoc]
  let γ : FrameZeroForm A := fun i => (A.domain i).indicator (g i)
  have hγ : ∀ {i x}, x ∈ A.domain i → γ i x = g i x := fun hx => indicator_of_mem hx _
  refine ⟨γ, ⟨fun i => (hg i).congr fun x hx => hγ hx, fun i x hx => indicator_of_notMem hx _,
    fun i x => ?_, fun i j V ψ hl r hr _ => ?_⟩, fun i x hx μ => ?_, fun p hp x hx u hu => ?_⟩
  · by_cases hx : x ∈ A.domain i
    · rw [hγ hx, hskew i x hx]
    · rw [show γ i x = 0 from indicator_of_notMem hx _, star_zero_end3, neg_zero]
  · rw [hγ (hl.2.1 hr), hγ (hl.2.2.1 hr)]
    exact hgt i j r (hl.2.1 hr) _ (hl.2.2.1 hr) (hl.2.2.2.2 r hr).symm
  · rw [covDeriv, pderiv_congr (eventually_of_mem ((A.isOpen_domain i).mem_nhds hx)
      fun r hr => hγ hr), hgd i x hx, hγ hx]
    abel
  · have hx' := ((L.isOpen_piece p hp).2 x hx).1
    have hxw : A.chart p.1 x ∉ w := (mem_offCurve hw).1 (hu ▸ u.2)
    have hq := liftsRotation_conjTurn (σ.norm_eq_one p hp x hx)
    rw [hγ hx'.1, hgf _ _ hx'.1 hxw, hu, hf, σ.turn_eq hx'.1 hp hx rfl, P.transition_self _ _ hx',
      star_one, one_mul, ← skewOf_conj hq, mul_assoc, (lifts_star hq).2, mul_one, spinValue_skewOf,
      imQuaternion_vecPart (imQuaternion_vecPart (hre u) ▸ re_conj _ _)]

/-- **A gauge transformation off the curve that carries a connection to a connection extends** to
one of the bundle, of determinant one. -/
theorem exists_isBundleIso_of_gaugeTransform (hwθ : IsTransverseCurve (𝓡 3) θ w)
    (hB : P.IsConnection B) (hB' : P.IsConnection B') {h : offCurve hw → ℍ[ℝ]}
    (hh : h ∈ gaugeGroup (offCurve hw))
    (heq : gaugeTransform (openFrame e _) h (σ.form e B) = σ.form e B') :
    ∃ τ, P.IsBundleIso P τ ∧ Carries τ B B' ∧ L.IsCompatible L (univ \ (∅ ∪ w)) τ := by
  classical
  set f : M → ℍ[ℝ] := Function.extend Subtype.val h 1
  have hf : ∀ u : offCurve hw, f u = h u := fun u => Subtype.val_injective.extend_apply _ _ u
  have hf1 : ∀ m ∈ offCurve hw, ‖f m‖ = 1 := fun m hm => (hf ⟨m, hm⟩).symm ▸ hh.2 _
  obtain ⟨g, hg, hgf, hgd, hgt⟩ := exists_extension_of_frame e hw σ hwθ hB hB' (b := 0)
    isOneForm_zero
    (S := fun m => conjTurn (star (f m))) fun i x hx hU => by
      obtain ⟨hd, hd'⟩ := fderiv_comp_chart e hh.1 hf hx hU
      refine ⟨(contDiff_conjTurn.differentiable (by simp) _).comp x hd.star, 0, fun a => ?_,
        fun a => by simp⟩
      rw [Pi.zero_apply, add_zero]
      have hu := unit_mul_star (hf1 _ hU)
      have hα := (isConnection_form e σ hB a).2 ⟨_, hU⟩
      have hβ := (isConnection_form e σ hB' a).2 ⟨_, hU⟩
      have h1 := congrFun (congrFun heq a) ⟨_, hU⟩
      rw [gaugeTransform, ← hd' a, ← hf ⟨_, hU⟩, inv_eq_of_mul_eq_one_right hu.1] at h1
      refine fderiv_conjTurn (g := fun r => star (f (A.chart i r))) hd.star hα hβ ?_
      refine (congrArg (fun T : Coord 3 →L[ℝ] ℍ[ℝ] => T _) hd.hasFDerivAt.star.fderiv).trans ?_
      change star (fderiv ℝ (fun r => f (A.chart i r)) x _) = _
      have hD : fderiv ℝ (fun r => f (A.chart i r)) x
          (components A i x (e.toFun a (A.chart i x))) = f (A.chart i x) *
            σ.form e B' a ⟨_, hU⟩ - σ.form e B a ⟨_, hU⟩ * f (A.chart i x) := by
        rw [← h1, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, hu.1, one_mul, one_mul,
          add_sub_cancel_left]
      rw [hD, star_sub, star_mul, star_mul, Quaternion.star_eq_neg.2 hα,
        Quaternion.star_eq_neg.2 hβ]
      noncomm_ring
  have hlift : ∀ p ∈ L.pieces, ∀ x ∈ p.2, LiftsRotation
      (σ.toFun p x * star (f (A.chart p.1 x)) * star (σ.toFun p x)) (g p.1 x) := fun p hp x hx => by
    obtain ⟨hx', hU⟩ := (L.isOpen_piece p hp).2 x hx
    have hq := liftsRotation_conjTurn (σ.norm_eq_one p hp x hx)
    rw [hgf _ _ hx'.1 ((mem_offCurve hw).1 hU), σ.turn_eq hx'.1 hp hx rfl,
      P.transition_self _ _ hx', star_one, one_mul]
    exact lifts_mul (lifts_mul hq (liftsRotation_conjTurn (by rw [norm_star, hf1 _ hU])))
      (lifts_star hq).1
  refine ⟨g, ⟨hg, ?_, ?_⟩, fun i x hx μ => ?_, fun p q x y =>
    σ.toFun q y * star (f (A.chart p.1 x)) * star (σ.toFun p x), ?_, ?_, ?_⟩
  · intro i
    have hcl := (isThinIn_preimage_chart hwθ i).subset_closure (A.isOpen_domain i)
    have hc := (hg i).continuousOn
    have hrot : ∀ x ∈ A.domain i \ A.chart i ⁻¹' w, IsRotation (g i x) := fun x hx => by
      obtain ⟨q, hq⟩ := σ.exists_lifts_turn hx.1
      rw [hgf i x hx.1 hx.2]
      exact isRotation_of_lifts (lifts_mul (lifts_mul hq (liftsRotation_conjTurn (by
        rw [norm_star, hf1 _ ((mem_offCurve hw).2 hx.2)]))) (lifts_star hq).1)
    have h1 : EqOn (fun x => star (g i x) * g i x) (fun _ => 1) (A.domain i) :=
      EqOn.of_subset_closure (fun x hx => (hrot x hx).1)
        (((starL' ℝ : End3 ≃L[ℝ] End3).continuous.comp_continuousOn hc).mul hc)
        continuousOn_const sdiff_subset hcl
    have h2 : EqOn (fun x => (g i x).det) (fun _ => 1) (A.domain i) :=
      EqOn.of_subset_closure (fun x hx => (hrot x hx).2)
        (ContinuousLinearMap.continuous_det.comp_continuousOn hc) continuousOn_const sdiff_subset
        hcl
    exact fun x hx => ⟨h1 hx, h2 hx⟩
  · exact fun i j x y hx hy he => (hgt i j x hx.1 y hy.1 he).symm
  · rw [hgd i x hx]
    simp
  · intro p hp q hq x hx y hy he _
    beta_reduce
    rw [← σ.lift_mul p hp q hq x hx y hy he, mul_assoc, mul_assoc, ← mul_assoc (σ.toFun p x)]
    exact lifts_mul (L.liftsRotation p hp q hq x hx y hy he) (hlift p hp x hx)
  · intro p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e₁ e₂ e₃ _
    beta_reduce
    have h1 := unit_mul_star (σ.norm_eq_one p' hp' x' hx')
    have h2 := unit_mul_star (σ.norm_eq_one p hp x hx)
    have h3 : star (σ.toFun p' x') * L.lift p p' x x' = star (σ.toFun p x) := by
      rw [← mul_one (star (σ.toFun p' x') * _), ← h2.1, ← mul_assoc, mul_assoc (star _),
        σ.lift_mul p hp p' hp' x hx x' hx' e₁, h1.2, one_mul]
    rw [mul_assoc, h3, ← σ.lift_mul q hq q' hq' y hy y' hy' (e₂.symm.trans e₃), e₁]
    simp only [mul_assoc]
  · intro p hp q hq V ψ hl r hr
    obtain ⟨⟨hrV, hrp⟩, hrq, hrw⟩ := hr
    have h1 := (fderiv_comp_chart e hh.1 hf (hl.2.1 hrV) hrw).1.continuousAt
    have h2 : ContinuousAt (fun r => σ.toFun q (ψ r)) r :=
      ((σ.contDiffOn_toFun q hq).continuousOn.continuousAt
        ((L.isOpen_piece q hq).1.mem_nhds hrq)).comp
          (hl.2.2.2.1.continuousOn.continuousAt (hl.1.mem_nhds hrV))
    have h3 := (σ.contDiffOn_toFun p hp).continuousOn.continuousAt
      ((L.isOpen_piece p hp).1.mem_nhds hrp)
    exact ((h2.mul h1.star).mul h3.star).continuousWithinAt

end Remove

end FurtherProofs.InstantonKnot
