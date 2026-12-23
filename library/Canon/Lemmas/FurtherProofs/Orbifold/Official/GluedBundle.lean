/-
Bifold bundles which are glued from pieces of a bifold bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Chosen
import Canon.Lemmas.FurtherProofs.Orbifold.Official.ConvexFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FunctionCharts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.IsoOver
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TurnedForms
import Canon.Lemmas.FurtherProofs.Orbifold.Partition

/-!
# Gluing bifold bundles

The pieces of a bifold bundle over the sets of an open cover are glued by automorphisms over the
overlaps which satisfy the cocycle law.  The result is a bifold bundle, since it has frames over the
convex domains of the charts.  A mean of connections is a connection on it.

## Main definition

* `FurtherProofs.Orbifold.Official.IsCocycle P O θ`: the automorphisms over the overlaps.

## Main result

* `FurtherProofs.Orbifold.Official.IsCocycle.exists_bundle`: the glued bundle.
-/

open scoped ContDiff Manifold Topology
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- The automorphisms `θ k l` of the bundle `P` over the overlaps of the sets `O k` and `O l`
satisfy the cocycle law. -/
structure IsCocycle {κ : Type*} (P : BifoldBundle A) (O : κ → Set M)
    (θ : κ → κ → FrameZeroForm A) : Prop where
  isIsoOver (k l : κ) : IsIsoOver P P (O k ∩ O l) (θ k l)
  mul_of_isFree {k l m : κ} {i : A.Index} {x : Coord n} : A.IsRegularPoint i x →
    A.chart i x ∈ O k → A.chart i x ∈ O l → A.chart i x ∈ O m → θ k l i x * θ l m i x = θ k m i x

/-- Rotations near a point. -/
private theorem eventually_mul_star {a : Coord n → End3} {U : Set (Coord n)} (hU : IsOpen U)
    (ha : ∀ x ∈ U, IsRotation (a x)) {x : Coord n} (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, a y * star (a y) = 1 := by
  filter_upwards [hU.mem_nhds hx] with y hy
    using (Marking.isRotation_iff_isRot.1 (ha y hy)).self_mul_star

variable {κ : Type*} {P : BifoldBundle A} {O : κ → Set M} {θ : κ → κ → FrameZeroForm A}
  {B : FrameOneForm A} {k l m : κ} {i : A.Index} {x : Coord n}

namespace IsCocycle

/-- The cocycle law, also at singular points. -/
theorem mul (hθ : IsCocycle P O θ) (hO : ∀ k, IsOpen (O k)) (hx : x ∈ A.domain i)
    (hk : A.chart i x ∈ O k) (hl : A.chart i x ∈ O l) (hm : A.chart i x ∈ O m) :
    θ k l i x * θ l m i x = θ k m i x := by
  have h1 {k' l' : κ} (hk : O k ∩ O l ∩ O m ⊆ O k' ∩ O l') :
      ContinuousOn (θ k' l' i) (A.domain i ∩ A.chart i ⁻¹' (O k ∩ O l ∩ O m)) :=
    ((hθ.isIsoOver k' l').contDiffOn i).continuousOn.mono fun y hy => ⟨hy.1, hk hy.2⟩
  exact eqOn_of_isFree (T := A.axes i)
    (isOpen_inter_preimage_chart A i (((hO k).inter (hO l)).inter (hO m)))
    ((h1 fun _ h => ⟨h.1.1, h.1.2⟩).mul (h1 fun _ h => ⟨h.1.2, h.2⟩)) (h1 fun _ h => ⟨h.1.1, h.2⟩)
    (fun y hy hf => hθ.mul_of_isFree ⟨hy.1, hf⟩ hy.2.1.1 hy.2.1.2 hy.2.2) ⟨hx, ⟨hk, hl⟩, hm⟩

theorem self (hθ : IsCocycle P O θ) (hO : ∀ k, IsOpen (O k)) (hx : x ∈ A.domain i)
    (hk : A.chart i x ∈ O k) : θ k k i x = 1 := by
  have h1 := hθ.mul hO hx hk hk hk
  have h2 := (hθ.isIsoOver k k).isRotation hx ⟨hk, hk⟩
  refine rotation_left_cancel h2 ?_
  rw [h1, mul_one]

open scoped Classical in
/-- **Frames of the glued bundle** over the convex domain of a chart. -/
private theorem exists_frames (hθ : IsCocycle P O θ) (hO : ∀ k, IsOpen (O k))
    (hc : ∀ p, ∃ k, p ∈ O k) (hi : Convex ℝ (A.domain i)) (k₀ : κ) : ∃ σ : κ → Coord n → End3,
      (∀ k, ContDiffOn ℝ ∞ (σ k) (A.domain i ∩ A.chart i ⁻¹' O k)) ∧
      (∀ k, ∀ x ∈ A.domain i, A.chart i x ∈ O k → IsRotation (σ k x)) ∧
      (∀ k l, ∀ x ∈ A.domain i, A.chart i x ∈ O k → A.chart i x ∈ O l →
        σ l x = σ k x * θ k l i x) ∧ (MapsTo (A.chart i) (A.domain i) (O k₀) → σ k₀ = 1) := by
  by_cases h0 : MapsTo (A.chart i) (A.domain i) (O k₀)
  · refine ⟨fun k x => if x ∈ A.domain i then θ k₀ k i x else 1, fun k => ?_, fun k x hx hk => ?_,
      fun k l x hx hk hl => ?_, fun _ => funext fun x => ?_⟩
    · exact (((hθ.isIsoOver k₀ k).contDiffOn i).mono fun x hx => ⟨hx.1, h0 hx.1, hx.2⟩).congr
        fun x hx => if_pos hx.1
    · dsimp only
      rw [if_pos hx]
      exact (hθ.isIsoOver k₀ k).isRotation hx ⟨h0 hx, hk⟩
    · dsimp only
      rw [if_pos hx, if_pos hx, hθ.mul hO hx (h0 hx) hk hl]
    · dsimp only
      split_ifs with hx
      exacts [hθ.self hO hx (h0 hx), rfl]
  choose c hc using hc
  have h1 (k l : κ) := isOpen_inter_preimage_chart A i ((hO k).inter (hO l))
  -- the frames near a point
  let T (x y : Coord n) : End3 := if y ∈ A.domain i ∩ A.chart i ⁻¹' O (c (A.chart i x)) then
    θ (c (A.chart i x)) (c (A.chart i y)) i y else 1
  have h2 (x y : Coord n) : IsRotation (T x y) := by
    dsimp only [T]
    split_ifs with h
    exacts [(hθ.isIsoOver _ _).isRotation h.1 ⟨h.2, hc _⟩, FlatModel.isRotation_one]
  have h3 (x : Coord n) (hx : x ∈ A.domain i) : ∀ᶠ y in 𝓝 x, IsSmoothChange univ y (T x) (T y) := by
    filter_upwards [(isOpen_inter_preimage_chart A i (hO (c (A.chart i x)))).mem_nhds ⟨hx, hc _⟩]
      with y hy
    refine ⟨_, θ (c (A.chart i y)) (c (A.chart i x)) i, h1 _ _, ⟨hy.1, hc _, hy.2⟩,
      (hθ.isIsoOver _ _).contDiffOn i, fun z hz => ?_⟩
    rw [show T x z = _ from if_pos ⟨hz.1.1, hz.1.2.2⟩,
      show T y z = _ from if_pos ⟨hz.1.1, hz.1.2.1⟩, hθ.mul hO hz.1.1 hz.1.2.1 hz.1.2.2 (hc _)]
  obtain ⟨V, hV, hVT⟩ := exists_isFrameOn dense_univ h2 h3 (A.isOpen_domain i) hi
  refine ⟨fun k x => V x * θ (c (A.chart i x)) k i x, fun k x hx => ?_, fun k x hx hk =>
    isRotation_mul (hV x) ((hθ.isIsoOver _ k).isRotation hx ⟨hc _, hk⟩), fun k l x hx hk hl => ?_,
    fun h => absurd h h0⟩
  · obtain ⟨U, q, hU, hxU, hq, h⟩ := hVT x hx.1
    have h4 := (h1 (c (A.chart i x)) k).mem_nhds ⟨hx.1, hc _, hx.2⟩
    refine (((hq.contDiffAt (hU.mem_nhds hxU)).clm_comp (((hθ.isIsoOver _ k).contDiffOn
      i).contDiffAt h4)).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [h4, hU.mem_nhds hxU] with y hy hyU
    rw [← h y ⟨hyU, mem_univ y⟩, show T x y = _ from if_pos ⟨hy.1, hy.2.1⟩, mul_assoc,
      hθ.mul hO hy.1 hy.2.1 (hc _) hy.2.2]
    rfl
  · dsimp only
    rw [mul_assoc, hθ.mul hO hx (hc _) hk hl]

end IsCocycle

/-- The rotations `σ k` are the frames of the glued bundle over the charts, in the frames of `P`
over the set `O k`. -/
private structure IsFraming (O : κ → Set M) (θ : κ → κ → FrameZeroForm A)
    (σ : κ → FrameZeroForm A) : Prop where
  contDiffOn (k : κ) (i : A.Index) : ContDiffOn ℝ ∞ (σ k i) (A.domain i ∩ A.chart i ⁻¹' O k)
  isRotation {k : κ} {i : A.Index} {x : Coord n} : x ∈ A.domain i → A.chart i x ∈ O k →
    IsRotation (σ k i x)
  eq_mul {k l : κ} {i : A.Index} {x : Coord n} : x ∈ A.domain i → A.chart i x ∈ O k →
    A.chart i x ∈ O l → σ l i x = σ k i x * θ k l i x

namespace IsFraming

variable {σ : κ → FrameZeroForm A} {j : A.Index} {y : Coord n}

/-- Changes of frames do not depend on the set of the cover. -/
private theorem change_eq (hσ : IsFraming O θ σ) (hθ : IsCocycle P O θ) (hx : x ∈ A.domain i)
    (hy : y ∈ A.domain j) (e : A.chart i x = A.chart j y) (hk : A.chart i x ∈ O k)
    (hl : A.chart i x ∈ O l) {p : End3} (hp : p * θ k l i x = θ k l j y * p) :
    σ l j y * p * star (σ l i x) = σ k j y * p * star (σ k i x) := by
  rw [hσ.eq_mul hx hk hl, hσ.eq_mul hy (e ▸ hk) (e ▸ hl), star_mul, mul_assoc (σ k j y), ← hp,
    ← mul_assoc, ← mul_assoc, mul_assoc (σ k j y * p) (θ k l i x),
    (Marking.isRotation_iff_isRot.1 ((hθ.isIsoOver k l).isRotation hx ⟨hk, hl⟩)).self_mul_star,
    mul_one]

/-- **The glued bundle.** -/
private theorem exists_bundle (hσ : IsFraming O θ σ) (hθ : IsCocycle P O θ)
    (hO : ∀ k, IsOpen (O k)) (hc : ∀ p, ∃ k, p ∈ O k) : ∃ Q : BifoldBundle A,
      ∀ k, IsIsoOver P Q (O k) (σ k) := by
  choose c hc using hc
  let T (i j : A.Index) (x y : Coord n) : End3 :=
    σ (c (A.chart i x)) j y * P.transition i j x y * star (σ (c (A.chart i x)) i x)
  have hT {k : κ} {i j : A.Index} {x y : Coord n} (hx : A.IsRegularPoint i x)
      (hy : A.IsRegularPoint j y) (e : A.chart i x = A.chart j y) (hk : A.chart i x ∈ O k) :
      T i j x y = σ k j y * P.transition i j x y * star (σ k i x) :=
    hσ.change_eq hθ hx.1 hy.1 e hk (hc _) ((hθ.isIsoOver _ _).transition_mul hx hy e ⟨hk, hc _⟩)
  have hr' {k : κ} {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) (hk : A.chart i x ∈ O k) :=
    Marking.isRotation_iff_isRot.1 (hσ.isRotation hx hk)
  refine ⟨{
    transition := T
    isRotation := fun i j x y hx hy e => ?_
    transition_self := fun i x hx => ?_
    transition_comp := fun i j l x y z hx hy hz e e' => ?_
    exists_extension := fun i j U ψ hl => ?_
    nontrivial_action := fun i x hx s hs hs1 hsx hst U h hU hxU hh he h1 => ?_ },
    fun k => ⟨hσ.contDiffOn k, hσ.isRotation, fun {i j x y} hx hy e hk => ?_⟩⟩
  · exact isRotation_mul (isRotation_mul (hσ.isRotation hy.1 (e ▸ hc _))
      (P.isRotation _ _ _ _ hx hy e)) (Marking.isRotation_iff_isRot.2 (hr' hx.1 (hc _)).star_isRot)
  · show σ _ i x * P.transition i i x x * star (σ _ i x) = 1
    rw [P.transition_self _ _ hx, mul_one, (hr' hx.1 (hc _)).self_mul_star]
  · obtain ⟨k, h1⟩ : ∃ k, A.chart i x ∈ O k := ⟨_, hc _⟩
    rw [hT hx hy e h1, hT hy hz e' (e ▸ h1), hT hx hz (e.trans e') h1,
      ← P.transition_comp i j l x y z hx hy hz e e']
    simp only [mul_assoc]
    rw [← mul_assoc (star (σ k j y)), (hr' hy.1 (e ▸ h1)).star_mul_self, one_mul]
  · obtain ⟨h, H⟩ := exists_isFrameChange P hl
    refine ⟨fun r => σ (c (A.chart i r)) j (ψ r) * h r * star (σ (c (A.chart i r)) i r),
      fun r hr => ?_, fun r hr hf => ?_⟩
    · obtain ⟨k, hk⟩ : ∃ k, A.chart i r ∈ O k := ⟨_, hc _⟩
      have h1 := (isOpen_inter_preimage_chart A i (hO k)).mem_nhds ⟨hl.2.1 hr, hk⟩
      have h2 := (isOpen_inter_preimage_chart A j (hO k)).mem_nhds
        ⟨hl.2.2.1 hr, show A.chart j (ψ r) ∈ O k from (hl.2.2.2.2 r hr).symm ▸ hk⟩
      refine (((((hσ.contDiffOn k j).contDiffAt h2).comp r (H.contDiffAt hr)).clm_comp
        (H.contDiffOn.contDiffAt (hl.1.mem_nhds hr))).clm_comp (contDiff_star.contDiffAt.comp r
          ((hσ.contDiffOn k i).contDiffAt h1))).congr_of_eventuallyEq ?_ |>.contDiffWithinAt
      filter_upwards [h1, hl.1.mem_nhds hr] with x hx hxU
      exact hσ.change_eq hθ hx.1 (hl.2.2.1 hxU) (hl.2.2.2.2 x hxU).symm hx.2 (hc _)
        ((hθ.isIsoOver _ _).mul_eq ((hO _).inter (hO _)) H H hxU ⟨hx.2, hc _⟩)
    · dsimp only
      rw [H.apply_eq hr hf]
  · obtain ⟨k, hk⟩ : ∃ k, A.chart i x ∈ O k := ⟨_, hc _⟩
    have h2 {r : Coord n} (hr : r ∈ A.domain i) : A.chart i (signAct s r) = A.chart i r :=
      ((A.chart_eq_iff i r hr _ (A.stable_domain i s hs hr)).2 ⟨s, hs, rfl⟩).symm
    have h3 := isOpen_inter_preimage_chart A i (hO k)
    have h4 {r : Coord n} (hr : r ∈ A.domain i ∩ A.chart i ⁻¹' O k) :
        signAct s r ∈ A.domain i ∩ A.chart i ⁻¹' O k :=
      ⟨A.stable_domain i s hs hr.1, show A.chart i (signAct s r) ∈ O k from (h2 hr.1).symm ▸ hr.2⟩
    refine P.nontrivial_action i x hx s hs hs1 hsx hst (U ∩ (A.domain i ∩ A.chart i ⁻¹' O k))
      (fun r => star (σ k i (signAct s r)) * h r * σ k i r) (hU.inter h3) ⟨hxU, hx, hk⟩ ?_
      (fun r hr hreg => ?_) ?_
    · have h5 := (hσ.contDiffOn k i).continuousOn
      exact ((contDiff_star.continuous.comp_continuousOn (h5.comp
        (contDiff_signAct s).continuous.continuousOn fun r hr => h4 hr.2)).mul
          (hh.mono inter_subset_left)).mul (h5.mono inter_subset_right)
    · have h5 : IsFree (A.axes i) (signAct s r) := by_contra fun h => (A.chart_mem_iff i r hr.2.1).1
        (h2 hr.2.1 ▸ (A.chart_mem_iff i _ (h4 hr.2).1).2 h) hreg.2
      rw [he r hr.1 hreg, hT hreg ⟨(h4 hr.2).1, h5⟩ (h2 hr.2.1).symm hr.2.2]
      simp only [mul_assoc]
      rw [(hr' hr.2.1 hr.2.2).star_mul_self, mul_one, ← mul_assoc,
        (hr' (h4 hr.2).1 (h4 hr.2).2).star_mul_self, one_mul]
    · rw [h1, hsx, mul_one, (hr' hx hk).star_mul_self]
  · show T i j x y * _ = _
    rw [hT hx hy e hk, mul_assoc, (hr' hx.1 hk).star_mul_self, mul_one]

/-- The mean connection on the glued bundle. -/
private theorem exists_connection (hσ : IsFraming O θ σ) (hO : ∀ k, IsOpen (O k))
    {ρ : PartitionOfUnity κ M univ} (hs : ρ.IsSubordinate O)
    (hρ : ∀ i m, ContDiffOn ℝ ∞ (fun x => ρ m (A.chart i x)) (A.domain i)) (hB : P.IsConnection B)
    {Q : BifoldBundle A} (hQ : ∀ k, IsIsoOver P Q (O k) (σ k)) : ∃ B', Q.IsConnection B' := by
  classical
  have h1 {m : κ} {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i)
      (hm : A.chart i x ∈ tsupport (ρ m)) : ContDiffAt ℝ ∞ (σ m i) x :=
    (hσ.contDiffOn m i).contDiffAt
      ((isOpen_inter_preimage_chart A i (hO m)).mem_nhds ⟨hx, hs m hm⟩)
  let B' : FrameOneForm A := fun i x μ =>
    if x ∈ A.domain i then meanForm ρ B i (fun m => σ m i) x (EuclideanSpace.single μ 1) else 0
  have h2 {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) :
      formPotential B' i x = meanForm ρ B i (fun m => σ m i) x :=
    ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun μ => by
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      exact (formPotential_single _ _ _ _).trans (if_pos hx))
  refine ⟨B', fun i μ => ?_, fun i x hx => funext fun μ => if_neg hx, fun i x μ => ?_,
    fun i j U ψ hl r hr hf => ?_⟩
  · refine ContDiffOn.congr (f := fun x => meanForm ρ B i (fun m => σ m i) x
      (EuclideanSpace.single μ 1)) (fun x hx => ?_) fun x hx => if_pos hx
    exact ((contDiffAt_meanForm hx hB (hρ i) fun m hm => h1 hx hm).clm_apply
      contDiffAt_const).contDiffWithinAt
  · show star (ite _ _ _) = -ite _ _ _
    split_ifs with hx
    · exact star_meanForm hB (fun m hm => ⟨(h1 hx hm).differentiableAt (by simp),
        eventually_mul_star (isOpen_inter_preimage_chart A i (hO m))
          (fun y hy => hσ.isRotation hy.1 hy.2) ⟨hx, hs m hm⟩⟩) _
    · exact (star_zero End3).trans neg_zero.symm
  · obtain ⟨h, H⟩ := exists_isFrameChange P hl
    obtain ⟨q, K⟩ := exists_isFrameChange Q hl
    have h3 : q =ᶠ[𝓝 r] fun t => Q.transition i j t (ψ t) := by
      filter_upwards [hl.1.mem_nhds hr, (isOpen_setOf_isFree (A.axes i)).mem_nhds hf] with t ht htf
        using K.apply_eq ht htf
    have hψ := (H.contDiffAt hr).differentiableAt (by simp)
    have hh := (H.contDiffOn.contDiffAt (hl.1.mem_nhds hr)).differentiableAt (by simp)
    have hq := (K.contDiffOn.contDiffAt (hl.1.mem_nhds hr)).differentiableAt (by simp)
    have h4 := Marking.isRotation_iff_isRot.1 (H.isRotation hr)
    refine (turnForm_eq_iff (h := fun t => Q.transition i j t (ψ t))
      (K.apply_eq hr hf ▸ K.isRotation hr)).1 ?_
    rw [h2 (hl.2.1 hr), h2 (hl.2.2.1 hr), ← turnForm_congr h3, meanForm, meanForm,
      turnForm_sum (ρ.sum_finsupport (mem_univ _)), hl.2.2.2.2 r hr,
      ContinuousLinearMap.finsetSum_comp]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm : A.chart i r ∈ tsupport (ρ m) := subset_tsupport _ ((ρ.mem_finsupport _).1 hm)
    have h5 := (h1 (hl.2.1 hr) hm).differentiableAt (by simp)
    have h6 : DifferentiableAt ℝ (σ m j) (ψ r) :=
      (h1 (hl.2.2.1 hr) (by rwa [hl.2.2.2.2 r hr])).differentiableAt (by simp)
    have h7 := Marking.isRotation_iff_isRot.1 (hσ.isRotation (hl.2.1 hr) (hs m hm))
    rw [← turnForm_mul h5 hq h7.self_mul_star, turnForm_congr (b := fun t => σ m j (ψ t) * h t),
      turnForm_mul (b := fun t => σ m j (ψ t)) hh (h6.comp r hψ) h4.self_mul_star,
      (turnForm_eq_iff (H.isRotation hr)).2 (H.mul_connection hB hr), turnForm_comp hψ h6]
    · rfl
    · filter_upwards [hl.1.mem_nhds hr, (isOpen_inter_preimage_chart A i (hO m)).mem_nhds
        ⟨hl.2.1 hr, hs m hm⟩] with t ht htm using (hQ m).mul_eq (hO m) H K ht htm.2

end IsFraming

variable [LindelofSpace M] [T2Space M]

/-- **Gluing bifold bundles** by automorphisms over the overlaps of an open cover.  The frames of a
chart which lies over the set `O k₀` are kept. -/
theorem IsCocycle.exists_bundle (hθ : IsCocycle P O θ) (hO : ∀ k, IsOpen (O k))
    (hc : ∀ p, ∃ k, p ∈ O k) (hA : ∀ i, Convex ℝ (A.domain i)) (hB : P.IsConnection B) (k₀ : κ) :
    ∃ (Q : BifoldBundle A) (B' : FrameOneForm A) (σ : κ → FrameZeroForm A), Q.IsConnection B' ∧
      (∀ k, IsIsoOver P Q (O k) (σ k)) ∧ (∀ k l i, ∀ x ∈ A.domain i, A.chart i x ∈ O k →
        A.chart i x ∈ O l → σ l i x = σ k i x * θ k l i x) ∧
          ∀ i, MapsTo (A.chart i) (A.domain i) (O k₀) → σ k₀ i = 1 := by
  obtain ⟨ρ, hρ, hs⟩ : ∃ ρ : PartitionOfUnity κ M univ,
      (∀ i m, ContDiffOn ℝ ∞ (fun x => ρ m (A.chart i x)) (A.domain i)) ∧ ρ.IsSubordinate O := by
    obtain ⟨ρ, hρ, hs⟩ := exists_smoothPartition (I := 𝓘(ℝ, Coord n)) (X := Bifold A)
      isClosed_univ O hO fun p _ => mem_iUnion.2 (hc p)
    exact ⟨ρ, fun i m => contDiffOn_comp_chart (hρ m) i, hs⟩
  choose σ h1 h2 h3 h4 using fun i => hθ.exists_frames hO hc (hA i) k₀
  have hσ : IsFraming O θ fun k i => σ i k :=
    ⟨fun k i => h1 i k, fun {k i x} => h2 i k x, fun {k l i x} => h3 i k l x⟩
  obtain ⟨Q, hQ⟩ := hσ.exists_bundle hθ hO hc
  obtain ⟨B', hB'⟩ := hσ.exists_connection hO hs hρ hB hQ
  exact ⟨Q, B', _, hB', hQ, fun k l i => h3 i k l, h4⟩

end FurtherProofs.Orbifold.Official
