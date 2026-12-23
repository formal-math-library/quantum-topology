/-
Flat discs in a piece of a four-manifold from a dual sphere in a covering.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Canon.Lemmas.DiscEmbedding.Proofs.Main.SheetDiscs
import Canon.Lemmas.DiscEmbedding.Proofs.Tower.NodeStep
import Canon.Lemmas.FurtherProofs.CyclicFour.Proofs.SphereTransfer

/-!
# A flat disc in a piece

Let a piece of a four-manifold have a simply connected quotient covering with cyclic group.  A
generic disc of the piece with a framed sphere in the covering which meets one lift of the disc with
number one, and the other lifts and its own translates with number zero, can be exchanged for a flat
disc with the same tube over its circle.

## Main results

* `FurtherProofs.CyclicFour.exists_flatDisc_piece`: the flat disc.
* `FurtherProofs.CyclicFour.exists_comp_eq_univUnitBall`: round fibres.
-/

open Set Function Filter Topology Metric Manifold DiscEmbedding
open OpenPartialHomeomorph (univUnitBall)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.CyclicFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The plane. -/
private abbrev P₂ : Type := EuclideanSpace ℝ (Fin 2)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- **A flat disc in a piece.** -/
theorem exists_flatDisc_piece {M E E' Γ : Type*} {K : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
    [TopologicalSpace K] [T2Space K] [SecondCountableTopology K]
    [ChartedSpace (EuclideanHalfSpace 4) K] [IsManifold (𝓡∂ 4) ∞ K]
    [TopologicalSpace E] [ChartedSpace (EuclideanHalfSpace 4) E] [IsManifold (𝓡∂ 4) ∞ E]
    [TopologicalSpace E'] [SimplyConnectedSpace E'] [Group Γ] [IsCyclic Γ] [DecidableEq Γ]
    [MulAction Γ E] [MulAction Γ E'] {p : E' → K} (hp : IsQuotientCoveringMap p Γ)
    {j : K → M} {P : E → M} {i : E' → E} (oM : Manifold.Orientation (𝓡∂ 4) M)
    (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 j) (hjb : ∀ x, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) j x))
    (hP : ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 P) (hPb : ∀ e, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) P e))
    (hji : Injective j) (hi : Injective i) (hiG : ∀ (x : Γ) e, i (x • e) = x • i e)
    (hPG : ∀ (x : Γ) e, P (x • e) = P e) (horb : ∀ a b : E, P a = P b → ∃ x : Γ, x • a = b)
    (hpi : ∀ e, P (i e) = j (p e))
    {T : P₂ × P₂ → K} (hTg : IsGenericDiscImmersion fun w => T (w, 0))
    (hTn : IsNormalThickening (fun w => T (w, 0)) T)
    {g : FramedImmersedSphere E} {gl : S2 × P₂ → E'} (hglc : Continuous gl)
    (hgl : ∀ q, i (gl q) = g.toFun q)
    (hgs : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ fun q => p (gl q))
    (hint : ∀ q, p (gl q) ∈ (𝓡∂ 4).interior K)
    (hd : HasTransverseDoublePointsOn (𝓡 2) (fun x => P (g.core x)) univ)
    {fl : P₂ → E} {fl' : P₂ → E'} (hfc : Continuous fl') {R : ℝ} (hR : 0 < R)
    (hfi : ∀ w, i (fl' w) = fl (R • univUnitBall w))
    (hfT : ∀ w, p (fl' w) = T (univUnitBall w, 0))
    (hout : ∀ w, R ≤ ‖w‖ → ∀ q, P (fl w) ≠ P (g.toFun q))
    (hfs : ∀ x : Γ, MDifferentiable (𝓡 2) (𝓡∂ 4) fun a => x • fl a)
    (hcs : ∀ x : Γ, MDifferentiable (𝓡 2) (𝓡∂ 4) fun a => x • g.core a)
    (hfg : ∀ᶠ v in 𝓝[≠] (0 : P₂), ∀ x : Γ,
      Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (fun a => x • fl a) (g.pushoff v) ∧
      intersectionNumber (Manifold.Orientation.euclidean 2) (sphereOrientation 2)
        (oM.comap P hP hPb) (fun a => x • fl a) (g.pushoff v) = if x = 1 then 1 else 0)
    (hgg : ∀ᶠ v in 𝓝[≠] (0 : P₂), ∀ x : Γ,
      Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (fun a => x • g.core a) (g.pushoff v) ∧
      intersectionNumber (sphereOrientation 2) (sphereOrientation 2) (oM.comap P hP hPb)
        (fun a => x • g.core a) (g.pushoff v) = 0)
    (hμ : ∑ᶠ p ∈ {p : S2 × S2 | p.1 ≠ p.2}, intersectionSign (sphereOrientation 2)
      (sphereOrientation 2) (oM.comap P hP hPb) g.core g.core p.1 p.2 = 0) :
    ∃ (e : closedBall (0 : P₂) 1 × P₂ → K) (r : P₂ → P₂), Continuous e ∧ Injective e ∧
      Continuous r ∧ Injective r ∧ r 0 = 0 ∧
      ∀ (x : closedBall (0 : P₂) 1) v, ‖(x : P₂)‖ = 1 → e (x, v) = T ((x : P₂), r v) := by
  classical
  obtain ⟨g', hg'⟩ := exists_framedSphere_piece hj hjb hP hPb g hgs
    (funext fun q => (hpi (gl q)).symm.trans (congrArg P (hgl q))) hint hd
  have hg'' : ∀ q, P (g.toFun q) = j (g'.toFun q) := fun q => by
    rw [hg', ← hpi, hgl]
  have hfP : ∀ (x : Γ) w, P (x • i (fl' w)) = j (T (univUnitBall w, 0)) := fun x w => by
    rw [hPG, hpi, hfT]
  have hcP : ∀ (x : Γ) a, P (x • i (gl (a, 0))) = j (g'.core a) := fun x a => by
    rw [hPG, hpi]
    exact congrArg j (congrFun hg' (a, 0)).symm
  have := (inferInstance : IsManifold (𝓡∂ 4) ∞ K).of_le (m := 1) (by simp)
  have hsq : MDifferentiable (𝓡 2) (𝓡 2) (univUnitBall : P₂ → P₂) :=
    OpenPartialHomeomorph.contDiff_univUnitBall.contMDiff.mdifferentiable one_ne_zero
  have hTd : MDifferentiable (𝓡 2) (𝓡∂ 4) ((fun w => T (w, 0)) ∘ univUnitBall) := fun w => by
    have hw := univUnitBall.map_source (mem_univ w)
    exact ((hTg.contMDiffOn.contMDiffAt (closedBall_mem_nhds_of_mem hw)).mdifferentiableAt
      (by simp)).comp w (hsq w)
  have hpush : ∀ v, MDifferentiable (𝓡 2) (𝓡∂ 4) (g.pushoff v) := fun v =>
    (DiscEmbedding.contMDiff_pushoff g v).mdifferentiable one_ne_zero
  have hnum := eventually_sheetNumber_piece (n := fun x => if x = 1 then 1 else 0) (oM := oM)
    hj hjb hP hPb hji hi hiG horb hgl hg'' (f := (fun w => T (w, 0)) ∘ univUnitBall) (fl := fl') hTd
    (fun x => by
      simp only [hfi]
      exact (hfs x).comp
        (((contDiff_const_smul R).contMDiff.mdifferentiable one_ne_zero).comp hsq))
    hfP (hfg.mono fun v hv x => by
      have h := intersectionNumber_squeeze (o := oM.comap P hP hPb) (hfs x) (hpush v) hR
        (fun w hw b he => hout w hw (b, v) (by rw [← hPG x, he]; rfl)) (hv x).1
      simp only [hfi]
      exact ⟨h.1, h.2.trans (hv x).2⟩)
  have hgl0 : ∀ a, i (gl (a, 0)) = g.core a := fun a => hgl (a, 0)
  have hself := eventually_sheetNumber_piece (n := fun _ => 0) (oM := oM)
    hj hjb hP hPb hji hi hiG horb hgl hg'' (f := g'.core) (fl := fun u => gl (u, 0))
    ((DiscEmbedding.contMDiff_pushoff g' 0).mdifferentiable one_ne_zero)
    (fun x => by simpa only [hgl0] using hcs x) hcP (by simpa only [hgl0] using hgg)
  have hdouble := finsum_doublePoints_piece (oM := oM) hj hjb hP hPb hji hi hgl hg''
  obtain ⟨e, r, he, -⟩ := exists_flatDiscs_of_sheetDuals hp (oM.comap j hj hjb) (ι := Unit)
    (fun _ w => T (w, 0)) (fun _ => T) (fun _ => g') (fun _ => fl') (fun _ => gl)
    (fun _ => ⟨hTg, hTn⟩) (fun i j h => (h (Subsingleton.elim i j)).elim) (fun _ => ⟨hfc, hfT⟩)
    (fun _ => ⟨hglc, fun q => by rw [hg']⟩)
    (fun i j => hnum.mono fun v hv => ⟨hv.1, fun x => by
      convert hv.2 x using 2
      simp⟩)
    (fun i j => hself) (fun i => by convert hdouble.trans hμ)
    (isNodeStep (oM.comap j hj hjb))
  obtain ⟨hflat, hr, hri, hr0, -, her⟩ := he ()
  exact ⟨e (), r (), hflat.isOpenEmbedding.continuous, hflat.isOpenEmbedding.injective, hr, hri,
    hr0, her⟩

/-- The unit circle. -/
private abbrev S1 : Type := sphere (0 : ℂ) 1

/-- The function has a continuous logarithm. -/
private def HasLog {X : Type*} [TopologicalSpace X] (f : X → ℂ) : Prop :=
  ∃ L : X → ℂ, Continuous L ∧ ∀ x, Complex.exp (L x) = f x

/-- Nearby functions without zeros on a compact space have logarithms together. -/
private theorem eventually_hasLog_iff {T X : Type*} [TopologicalSpace T] [TopologicalSpace X]
    [CompactSpace X] {H : T → X → ℂ} (hH : Continuous fun q : T × X => H q.1 q.2) {t : T}
    (ht : ∀ x, H t x ≠ 0) : ∀ᶠ s in 𝓝 t, (HasLog (H s) ↔ HasLog (H t)) := by
  have hc : ∀ s, Continuous (H s) := fun s => by
    have h : Continuous fun x : X => (s, x) := by fun_prop
    exact hH.comp h
  have hs : ∀ᶠ s in 𝓝 t, ∀ x ∈ (univ : Set X), H s x / H t x ∈ Complex.slitPlane := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun x _ => ?_
    have hg : ContinuousAt (fun z : T × X => H t z.2) (t, x) :=
      ((hc t).comp continuous_snd).continuousAt
    have h : ContinuousAt (fun z : T × X => H z.1 z.2 / H t z.2) (t, x) :=
      ContinuousAt.div hH.continuousAt hg (ht x)
    have h1 : H t x / H t x ∈ Complex.slitPlane := by
      rw [div_self (ht x)]
      exact Complex.one_mem_slitPlane
    exact h.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds h1)
  filter_upwards [hs] with s hs
  have hd : Continuous fun x => H s x / H t x := (hc s).div (hc t) ht
  have hl : Continuous fun x => Complex.log (H s x / H t x) :=
    hd.clog fun x => hs x (mem_univ x)
  have he : ∀ x, Complex.exp (Complex.log (H s x / H t x)) = H s x / H t x := fun x =>
    Complex.exp_log (Complex.slitPlane_ne_zero (hs x (mem_univ x)))
  constructor
  · rintro ⟨L, hL, h⟩
    refine ⟨fun x => L x - Complex.log (H s x / H t x), hL.sub hl, fun x => ?_⟩
    have h0 : H s x ≠ 0 := by
      rw [← h x]
      exact Complex.exp_ne_zero _
    change Complex.exp (L x - Complex.log (H s x / H t x)) = H t x
    rw [Complex.exp_sub, h, he, div_div_eq_mul_div, mul_div_cancel_left₀ _ h0]
  · rintro ⟨L, hL, h⟩
    refine ⟨fun x => L x + Complex.log (H s x / H t x), hL.add hl, fun x => ?_⟩
    change Complex.exp (L x + Complex.log (H s x / H t x)) = H s x
    rw [Complex.exp_add, h, he, ← mul_div_assoc, mul_div_cancel_left₀ _ (ht x)]

/-- Logarithms go along homotopies without zeros. -/
private theorem hasLog_of_homotopy {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {H : ℝ → X → ℂ} (hH : Continuous fun q : ℝ × X => H q.1 q.2) (h0 : ∀ t x, H t x ≠ 0)
    {a b : ℝ} (h : HasLog (H a)) : HasLog (H b) := by
  have hev : ∀ t, ∀ᶠ s in 𝓝 t, (HasLog (H s) ↔ HasLog (H t)) := fun t =>
    eventually_hasLog_iff hH (h0 t)
  have hcl : IsClopen {t | HasLog (H t)} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun t ht => ?_),
      isOpen_iff_mem_nhds.2 fun t ht => ?_⟩
    · filter_upwards [hev t] with s hs
      intro h
      exact ht (hs.1 h)
    · filter_upwards [hev t] with s hs
      exact hs.2 ht
  exact eq_univ_iff_forall.1 (hcl.eq_univ ⟨a, h⟩) b

/-- The range of a continuous injection of the complex plane is a neighbourhood of the image of
the origin. -/
private theorem range_mem_nhds {f : ℂ → ℂ} (hf : Continuous f) (hi : Injective f) :
    range f ∈ 𝓝 (f 0) := by
  by_contra hn
  have : CompactSpace S1 := isCompact_iff_compactSpace.1 (isCompact_sphere (0 : ℂ) 1)
  have hX : ∀ z : S1, (z : ℂ) ≠ 0 := fun z h => by
    have h1 : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  have hv : Continuous fun q : ℝ × S1 => (q.2 : ℂ) := continuous_subtype_val.comp continuous_snd
  have ht : Continuous fun q : ℝ × S1 => (q.1 : ℂ) :=
    Complex.continuous_ofReal.comp continuous_fst
  -- a value `c` near `f 0` which is not taken
  have hc1 : Continuous fun q : ℂ × S1 => f (q.2 : ℂ) - q.1 :=
    (hf.comp (continuous_subtype_val.comp continuous_snd)).sub continuous_fst
  have h1 := eventually_hasLog_iff (H := fun (c : ℂ) (z : S1) => f (z : ℂ) - c) hc1 (t := f 0)
    (fun z => sub_ne_zero.2 (hi.ne (hX z)))
  obtain ⟨c, hc, hcr⟩ : ∃ c, (HasLog (fun z : S1 => f (z : ℂ) - c) ↔
      HasLog (fun z : S1 => f (z : ℂ) - f 0)) ∧ c ∉ range f := by
    by_contra h
    have h2 : ∀ᶠ c in 𝓝 (f 0), c ∈ range f := h1.mono fun c hc =>
      Classical.byContradiction fun hcr => h ⟨c, hc, hcr⟩
    exact hn h2
  -- shrink the circle to the origin
  have hc2 : Continuous fun q : ℝ × S1 => f ((q.1 : ℂ) * (q.2 : ℂ)) - c :=
    (hf.comp (ht.mul hv)).sub continuous_const
  have h2 : HasLog (fun z : S1 => f (z : ℂ) - c) := by
    have h := hasLog_of_homotopy (H := fun (t : ℝ) (z : S1) => f ((t : ℂ) * (z : ℂ)) - c) hc2
      (fun t z => sub_ne_zero.2 fun h => hcr ⟨_, h⟩) (a := 0) (b := 1)
      ⟨fun _ => Complex.log (f 0 - c), continuous_const, fun z =>
        (Complex.exp_log (sub_ne_zero.2 fun h => hcr ⟨0, h⟩)).trans (by simp)⟩
    simpa using h
  -- go over to an odd function
  have hc3 : Continuous fun q : ℝ × S1 =>
      f ((1 - (q.1 : ℂ)) * (q.2 : ℂ)) - f (-(q.1 : ℂ) * (q.2 : ℂ)) :=
    (hf.comp ((continuous_const.sub ht).mul hv)).sub (hf.comp (ht.neg.mul hv))
  have h3 := hc.1 h2
  obtain ⟨L, hL, hLe⟩ := hasLog_of_homotopy
    (H := fun (t : ℝ) (z : S1) => f ((1 - (t : ℂ)) * (z : ℂ)) - f (-(t : ℂ) * (z : ℂ))) hc3
    (fun t z => sub_ne_zero.2 fun h => hX z (by linear_combination hi h)) (a := 0) (b := 1 / 2)
    (by simpa using h3)
  have hneg : ∀ z w : S1, (w : ℂ) = -(z : ℂ) → Complex.exp (L w) = -Complex.exp (L z) :=
    fun z w hw => by
      have e1 : (1 - ((1 / 2 : ℝ) : ℂ)) * (w : ℂ) = -((1 / 2 : ℝ) : ℂ) * (z : ℂ) := by
        rw [hw]
        push_cast
        ring
      have e2 : -((1 / 2 : ℝ) : ℂ) * (w : ℂ) = (1 - ((1 / 2 : ℝ) : ℂ)) * (z : ℂ) := by
        rw [hw]
        push_cast
        ring
      have hw' : Complex.exp (L w) = f ((1 - ((1 / 2 : ℝ) : ℂ)) * (w : ℂ)) -
        f (-((1 / 2 : ℝ) : ℂ) * (w : ℂ)) := hLe w
      have hz' : Complex.exp (L z) = f ((1 - ((1 / 2 : ℝ) : ℂ)) * (z : ℂ)) -
        f (-((1 / 2 : ℝ) : ℂ) * (z : ℂ)) := hLe z
      rw [hw', hz', e1, e2, neg_sub]
  -- an odd function on the circle has no logarithm
  let γ : ℝ → S1 := fun θ => ⟨Complex.exp (θ * Complex.I),
    mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I θ)⟩
  have hγ0 : Continuous fun θ : ℝ => Complex.exp (θ * Complex.I) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hγ : Continuous γ := hγ0.subtype_mk _
  have hπ : ∀ θ : ℝ, (γ (θ + Real.pi) : ℂ) = -(γ θ : ℂ) := fun θ => by
    change Complex.exp (((θ + Real.pi : ℝ) : ℂ) * Complex.I) = -Complex.exp (θ * Complex.I)
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  have hper : ∀ θ : ℝ, γ (θ + Real.pi + Real.pi) = γ θ := fun θ =>
    Subtype.ext (by rw [hπ, hπ, neg_neg])
  let φ : ℝ → ℝ := fun θ => (L (γ (θ + Real.pi)) - L (γ θ)).im
  have hadd : Continuous fun θ : ℝ => θ + Real.pi := by fun_prop
  have hφ : Continuous φ :=
    Complex.continuous_im.comp ((hL.comp (hγ.comp hadd)).sub (hL.comp hγ))
  have hodd : φ (0 + Real.pi) = -φ 0 := by
    change (L (γ (0 + Real.pi + Real.pi)) - L (γ (0 + Real.pi))).im =
      -(L (γ (0 + Real.pi)) - L (γ 0)).im
    rw [hper, ← Complex.neg_im, neg_sub]
  have hzero : (0 : ℝ) ∈ range φ := by
    rcases le_total (φ 0) 0 with h0 | h0
    · have h0' : 0 ≤ φ (0 + Real.pi) := by
        rw [hodd]
        exact neg_nonneg.2 h0
      exact intermediate_value_univ 0 (0 + Real.pi) hφ ⟨h0, h0'⟩
    · have h0' : φ (0 + Real.pi) ≤ 0 := by
        rw [hodd]
        exact neg_nonpos.2 h0
      exact intermediate_value_univ (0 + Real.pi) 0 hφ ⟨h0', h0⟩
  obtain ⟨θ, hθ⟩ := hzero
  have hθ' : (L (γ (θ + Real.pi)) - L (γ θ)).im = 0 := hθ
  have hD : Complex.exp (L (γ (θ + Real.pi)) - L (γ θ)) = -1 := by
    rw [Complex.exp_sub, hneg _ _ (hπ θ), neg_div, div_self (Complex.exp_ne_zero _)]
  have hre := congrArg Complex.re hD
  rw [Complex.exp_re, hθ', Real.cos_zero, mul_one] at hre
  have hpos := Real.exp_pos (L (γ (θ + Real.pi)) - L (γ θ)).re
  rw [hre] at hpos
  norm_num at hpos

/-- Invariance of domain in the plane. -/
private theorem isOpenMap_plane {r : P₂ → P₂} (hr : Continuous r) (hri : Injective r) :
    IsOpenMap r := by
  obtain ⟨e⟩ : Nonempty (ℂ ≃ₗᵢ[ℝ] P₂) := ⟨Complex.orthonormalBasisOneI.repr⟩
  have hu : Continuous (univUnitBall : P₂ → P₂) :=
    (OpenPartialHomeomorph.contDiff_univUnitBall (n := 0)).continuous
  intro U hU
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  let q : ℂ → P₂ := fun z => x + ε • univUnitBall (e z)
  have hq : Continuous q := continuous_const.add ((hu.comp e.continuous).const_smul ε)
  have hqi : Injective q := fun z w h => by
    have h' : x + ε • univUnitBall (e z) = x + ε • univUnitBall (e w) := h
    have h'' : ε • univUnitBall (e z) = ε • univUnitBall (e w) := add_left_cancel h'
    exact e.injective (univUnitBall.injOn (mem_univ (e z)) (mem_univ (e w))
      (smul_right_injective _ hε.ne' h''))
  have hq0 : q 0 = x := by simp [q]
  have hqb : ∀ z, q z ∈ ball x ε := fun z => by
    have h := mem_ball_zero_iff.1 (univUnitBall.map_source (mem_univ (e z)))
    change x + ε • univUnitBall (e z) ∈ ball x ε
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_lt_of_lt_one_right hε h
  have h : range (fun z => e.symm (r (q z))) ∈ 𝓝 (e.symm (r (q 0))) :=
    range_mem_nhds (f := fun z => e.symm (r (q z))) (e.symm.continuous.comp (hr.comp hq))
      (e.symm.injective.comp (hri.comp hqi))
  rw [hq0] at h
  refine mem_of_superset (e.symm.continuous.continuousAt.preimage_mem_nhds h) ?_
  rintro y ⟨z, hz⟩
  exact ⟨q z, hball (hqb z), e.symm.injective hz⟩

/-- **Round fibres.** A continuous injection of the plane which fixes the origin becomes a squeeze
onto a small disc after a continuous injection. -/
theorem exists_comp_eq_univUnitBall {r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hr : Continuous r) (hri : Injective r) (hr0 : r 0 = 0) :
    ∃ (c : ℝ) (s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)), 0 < c ∧ Continuous s ∧
      Injective s ∧ ∀ v, r (s v) = c • univUnitBall v := by
  have ho : IsOpenMap r := isOpenMap_plane hr hri
  have he := (IsOpenEmbedding.of_continuous_injective_isOpenMap hr hri ho).isEmbedding
  obtain ⟨c, hc, hball⟩ := Metric.isOpen_iff.1 ho.isOpen_range 0 ⟨0, hr0⟩
  have hmem : ∀ v : P₂, c • univUnitBall v ∈ range r := fun v => hball (by
    have h := mem_ball_zero_iff.1 (univUnitBall.map_source (mem_univ v))
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hc.le]
    exact mul_lt_of_lt_one_right hc h)
  refine ⟨c, fun v => he.toHomeomorph.symm ⟨_, hmem v⟩, hc, he.toHomeomorph.symm.continuous.comp
    ((continuous_const_smul c).comp
      (OpenPartialHomeomorph.contDiff_univUnitBall (n := 0)).continuous |>.subtype_mk _),
    fun v w h => ?_,
    fun v => congrArg Subtype.val (he.toHomeomorph.apply_symm_apply ⟨_, hmem v⟩)⟩
  exact univUnitBall.injOn (mem_univ v) (mem_univ w) (smul_right_injective _ hc.ne'
    (congrArg Subtype.val (he.toHomeomorph.symm.injective h)))

end FurtherProofs.CyclicFour
