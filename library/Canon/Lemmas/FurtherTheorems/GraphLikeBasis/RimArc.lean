/-
Arcs on the rim of a planar handlebody.
-/
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Manifold.ImmersionLift
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatCollars
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ForkDisc
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RimPush
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RimStrip

/-!
# Arcs on the rim of a planar handlebody

A planar handlebody is a thickened surface `0 ≤ ρ` with rounded edges, and its boundary surface
contains the rim `ρ = 0`.  So an arc on the rim is an arc of the boundary surface.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_rimLift`: the arc of the boundary surface.
* `FurtherTheorems.GraphLikeBasis.exists_parameter`: a banded point on an arc, in terms of the
  parameter of the arc.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_wideArc`: two banded points on an arc of
  the rim are its left and its right quarter, after a change of the parameter.
-/

open scoped Manifold ContDiff Topology
open BordismB WRT Set Function Filter Topology Skein FurtherTheory.ColouredRelExists

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- Two increasing functions on `[-1, 1]`, the first lower, are the left and the right quarter of
one increasing function with small values. -/
theorem exists_wideParameter {a₁ a₂ : ℝ → ℝ} (h₁ : ContDiff ℝ ∞ a₁) (h₂ : ContDiff ℝ ∞ a₂)
    (d₁ : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < deriv a₁ t) (d₂ : ∀ t ∈ Icc (-1 : ℝ) 1, 0 < deriv a₂ t)
    (h : a₁ 1 < a₂ (-1)) (hl : -1 ≤ a₁ (-1)) (hr : a₂ 1 ≤ 1) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ (∀ t, φ t ∈ Ioo (-2 : ℝ) 2) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, φ ((t - 2) / 4) = a₁ t) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, φ ((t + 2) / 4) = a₂ t := by
  obtain ⟨ε₁, hε₁, e₁⟩ := exists_abs_lt_of_isOpen
    (isOpen_lt continuous_const (h₁.continuous_deriv (by simp))) d₁
  obtain ⟨ε₂, hε₂, e₂⟩ := exists_abs_lt_of_isOpen
    (isOpen_lt continuous_const (h₂.continuous_deriv (by simp))) d₂
  have hd : ∀ {a : ℝ → ℝ}, ContDiff ℝ ∞ a → ∀ c u : ℝ,
      HasDerivAt (fun u => a (4 * u + c)) (deriv a (4 * u + c) * 4) u := fun {a} ha c u =>
    HasDerivAt.comp u (ha.differentiable (by simp) _).hasDerivAt
      ((((hasDerivAt_id u).const_mul 4).add_const c).congr_deriv (mul_one _))
  have hpos : ∀ {a : ℝ → ℝ} {ε : ℝ}, ContDiff ℝ ∞ a → (∀ t, |t| < 1 + ε → 0 < deriv a t) →
      ∀ c, ∀ u ∈ Ioo ((-1 - ε - c) / 4) ((1 + ε - c) / 4),
        0 < deriv (fun u => a (4 * u + c)) u := fun {a ε} ha he c u hu => by
    rw [(hd ha c u).deriv]
    refine mul_pos (he _ (abs_lt.2 ⟨?_, ?_⟩)) (by norm_num) <;> linarith [hu.1, hu.2]
  obtain ⟨ψ, hψ, hψd, hψ₁, hψ₂⟩ := Real.exists_increasing_join
    (f := fun u => a₁ (4 * u + 2)) (g := fun u => a₂ (4 * u + -2)) (p := (-1 - ε₁ - 2) / 4)
    (q := (1 + ε₁ - 2) / 4) (a₀ := -(3 / 4)) (a := -(1 / 4)) (p' := (-1 - ε₂ - -2) / 4)
    (q' := (1 + ε₂ - -2) / 4) (b := 1 / 4) (b₀ := 3 / 4)
    (h₁.comp (by fun_prop)).contDiffOn (hpos h₁ e₁ 2) (h₂.comp (by fun_prop)).contDiffOn
    (hpos h₂ e₂ (-2)) (by linarith) (by norm_num) (by linarith) (by norm_num) (by linarith)
    (by norm_num) (by linarith) (by norm_num; exact h)
  obtain ⟨κ, hκ, hκd, hκid, hκlt⟩ := Manifold.exists_contDiff_squeeze one_pos
  have hκm : StrictMono κ := strictMono_of_deriv_pos hκd
  let τ : ℝ → ℝ := fun t => 1 + κ (t - 1)
  have hτ : ContDiff ℝ ∞ τ := contDiff_const.add (hκ.comp (by fun_prop))
  have hτd : ∀ t, HasDerivAt τ (deriv κ (t - 1)) t := fun t =>
    (((hκ.differentiable (by simp) _).hasDerivAt.comp t ((hasDerivAt_id t).sub_const 1)).const_add
      1).congr_deriv (mul_one _)
  have hτid : ∀ t ≤ (1 : ℝ), τ t = t := fun t ht => by
    show 1 + κ (t - 1) = t
    rw [hκid _ (by linarith)]
    ring
  have hτlt : ∀ t, τ t < 2 := fun t => by
    have := hκlt (t - 1)
    show 1 + κ (t - 1) < 2
    linarith
  let σ : ℝ → ℝ := fun t => -τ (-τ t)
  have hσ : ContDiff ℝ ∞ σ := (hτ.comp hτ.neg).neg
  have hσd : ∀ t, HasDerivAt σ (deriv κ (-τ t - 1) * deriv κ (t - 1)) t := fun t =>
    (HasDerivAt.comp (h₂ := τ) (h := fun t => -τ t) t (hτd (-τ t)) (hτd t).neg).neg.congr_deriv
      (by ring)
  have hσid : ∀ t ∈ Icc (-1 : ℝ) 1, σ t = t := fun t ht => by
    show -τ (-τ t) = t
    rw [hτid t ht.2, hτid _ (by linarith [ht.1]), neg_neg]
  have hσI : ∀ t, σ t ∈ Ioo (-2 : ℝ) 2 := fun t => by
    refine ⟨neg_lt_neg (hτlt _), ?_⟩
    show -τ (-τ t) < 2
    rcases le_or_gt (-τ t) 1 with h | h
    · rw [hτid _ h, neg_neg]
      exact hτlt t
    · have h1 : τ 1 < τ (-τ t) := strictMono_of_deriv_pos
        (fun t => (hτd t).deriv ▸ hκd _) h
      rw [hτid 1 le_rfl] at h1
      linarith
  have hψm : StrictMono ψ := strictMono_of_deriv_pos hψd
  have e1 : ψ (-(3 / 4)) = a₁ (-1) := (hψ₁ _ ⟨le_rfl, by norm_num⟩).trans (by norm_num)
  have e2 : ψ (3 / 4) = a₂ 1 := (hψ₂ _ ⟨by norm_num, le_rfl⟩).trans (by norm_num)
  have hψI : ∀ u ∈ Icc (-(3 / 4) : ℝ) (3 / 4), σ (ψ u) = ψ u := fun u hu => hσid _
    ⟨(hl.trans_eq e1.symm).trans (hψm.monotone hu.1),
      (hψm.monotone hu.2).trans (e2.trans_le hr)⟩
  refine ⟨σ ∘ ψ, hσ.comp hψ, fun t => ?_, fun t => hσI _, fun t ht => ?_, fun t ht => ?_⟩
  · rw [((hσd (ψ t)).comp t (hψ.differentiable (by simp) t).hasDerivAt).deriv]
    exact mul_pos (mul_pos (hκd _) (hκd _)) (hψd t)
  · have h1 : (t - 2) / 4 ∈ Icc (-(3 / 4) : ℝ) (-(1 / 4)) :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [comp_apply, hψI _ ⟨h1.1, by linarith [h1.2]⟩, hψ₁ _ h1]
    congr 1
    ring
  · have h1 : (t + 2) / 4 ∈ Icc (1 / 4 : ℝ) (3 / 4) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [comp_apply, hψI _ ⟨by linarith [h1.1], h1.2⟩, hψ₂ _ h1]
    congr 1
    ring

/-- The function which describes a rounded product is determined by it where it is not negative. -/
theorem eq_of_rounded_eq {F : Type*} {ρ ρ' : F → ℝ}
    (h : {q : F × ℝ | q.2 ^ 2 ≤ ρ q.1} = {q | q.2 ^ 2 ≤ ρ' q.1}) {x : F} (hx : 0 ≤ ρ x) :
    ρ' x = ρ x := by
  have h1 : ρ x ≤ ρ' x := by
    have h2 := h.subset (show (x, √(ρ x)).2 ^ 2 ≤ ρ (x, √(ρ x)).1 from (Real.sq_sqrt hx).le)
    exact (Real.sq_sqrt hx).ge.trans h2
  refine le_antisymm ?_ h1
  have h2 := h.superset (show (x, √(ρ' x)).2 ^ 2 ≤ ρ' (x, √(ρ' x)).1 from
    (Real.sq_sqrt (hx.trans h1)).le)
  exact (Real.sq_sqrt (hx.trans h1)).ge.trans h2

/-- A monotone or antitone function on an interval, in terms of its image. -/
theorem ends_of_image {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {x y : ℝ} (hxy : x ≤ y)
    (him : a '' Icc (-1) 1 = Icc x y) :
    ((∀ t ∈ Icc (-1 : ℝ) 1, 0 < deriv a t) → a (-1) = x ∧ a 1 = y) ∧
      ((∀ t ∈ Icc (-1 : ℝ) 1, deriv a t < 0) → a (-1) = y ∧ a 1 = x) := by
  have h1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h2 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨s, hs, hsx⟩ := him.superset (left_mem_Icc.2 hxy)
  obtain ⟨t, ht, hty⟩ := him.superset (right_mem_Icc.2 hxy)
  have h3 := him.subset (mem_image_of_mem a h1)
  have h4 := him.subset (mem_image_of_mem a h2)
  constructor
  · intro hd
    have hm := (strictMonoOn_of_deriv_pos (convex_Icc (-1 : ℝ) 1) ha.continuous.continuousOn
      fun t ht => hd t (interior_subset ht)).monotoneOn
    exact ⟨((hm h1 hs hs.1).trans_eq hsx).antisymm h3.1,
      h4.2.antisymm (hty.symm.trans_le (hm ht h2 ht.2))⟩
  · intro hd
    have hm := (strictAntiOn_of_deriv_neg (convex_Icc (-1 : ℝ) 1) ha.continuous.continuousOn
      fun t ht => hd t (interior_subset ht)).antitoneOn
    exact ⟨h3.2.antisymm (hty.symm.trans_le (hm h1 ht ht.1)),
      ((hm hs h2 hs.2).trans_eq hsx).antisymm h4.1⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} {G : StripGraph F nV nE} {S E : ExtendedSurface}
  {P : BandedPoints S} {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ}
  {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ} {ρ : F → ℝ}

/-- The surface of a planar handlebody is a region of its graph. -/
theorem IsFlatPresentation.isGraphRegion (hκ : IsFlatPresentation G o point P H κ)
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) : IsGraphRegion G ρ := by
  obtain ⟨ρ', h, hr', -⟩ := hκ.exists_isGraphRegion
  have key : ∀ {x}, 0 ≤ ρ' x → ρ x = ρ' x := eq_of_rounded_eq (hr'.symm.trans hr)
  refine ⟨hρ, fun x hx => h0 x hx.le, fun x hx => (h.pos_or x hx).imp_left fun h1 => ?_,
    fun e he t ht => ?_⟩
  · rwa [key h1.le]
  · have h1 := h.eq_zero e he t ht
    rw [key h1.ge, h1]

omit [T2Space F] in
/-- The point at an end of the graph is this end. -/
theorem IsFlatPresentation.image_interval (hκ : IsFlatPresentation G o point P H κ)
    {h : Fin nE × Bool} (hh : h ∈ G.pointEnds) {i : Fin P.count}
    (hi : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i 0)) =
      (G.strip h.1 (if h.2 then 1 else 0, 0), 0)) :
    (fun t => κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i t))) '' Icc (-1) 1 =
      stripEnd G h ×ˢ {0} := by
  obtain ⟨j, -, ε, hε, hj⟩ := hκ.exists_interval_eq hh
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h1 := hj 0 h0
  rw [mul_zero, ← hi] at h1
  obtain rfl := (P.interval_injective _ _ 0 h0 0 h0 (congrArg Prod.snd
    (H.toBordismB.injective_outCollar (hκ.injective h1)))).1
  rw [image_congr hj]
  ext ⟨x, s⟩
  have hm : ∀ t ∈ Icc (-1 : ℝ) 1, ε * t ∈ Icc (-1 : ℝ) 1 := fun t ht => by
    rcases hε with rfl | rfl
    exacts [by simpa using ht, ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  have hs : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨⟨_, hm t ht, rfl⟩, rfl⟩
  · rintro ⟨⟨t, ht, rfl⟩, rfl : s = 0⟩
    exact ⟨ε * t, hm t ht, by simp only [← mul_assoc, hs, one_mul]⟩

/-- **A curve along the rim** of a planar handlebody runs in the boundary surface. -/
theorem IsFlatPresentation.exists_rimLift [IsEmpty E.surface.carrier]
    (hκ : IsFlatPresentation G o point P H κ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (hint : ∀ y, (𝓡∂ (2 + 1)).IsInteriorPoint y ↔ (κ y).2 ^ 2 < ρ (κ y).1) {c : ℝ → F}
    (hc : IsRimArc ρ c) :
    ∃ γ : ℝ → S.surface.carrier, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t ≠ 0) ∧
      ∀ t, κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, γ t)) = (c t, 0) := by
  have hex : ∀ t, ∃ y, κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, y)) = (c t, 0) :=
    fun t => by
    obtain ⟨z, hz⟩ := hr.superset (show ((c t, 0) : F × ℝ).2 ^ 2 ≤ ρ ((c t, 0) : F × ℝ).1 by
      simp [hc.eq_zero])
    have h1 : z ∈ (𝓡∂ (2 + 1)).boundary H.toBordismB.carrier := by
      refine (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).2 fun h1 => ?_
      have h2 := (hint z).1 h1
      simp [hz, hc.eq_zero] at h2
    rw [H.toBordismB.boundary_eq] at h1
    rcases h1 with ⟨q, -, -⟩ | ⟨q, hq, rfl⟩
    · exact isEmptyElim q.2
    · exact ⟨q.2, by rwa [show (Manifold.halfLineMk 0, q.2) = q from
        Prod.ext (Manifold.halfLine_ext ((Manifold.halfLineCoord_mk_of_nonneg le_rfl).trans
          hq.symm)) rfl]⟩
  choose γ hγ using hex
  have hcs : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ H.toBordismB.outCollar :=
    H.toBordismB.isLocalDiffeomorph_outCollar.contMDiff
  have hj : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (κ ∘ H.toBordismB.outCollar) :=
    hκ.contMDiff.comp hcs
  have hemb : IsEmbedding (κ ∘ H.toBordismB.outCollar) :=
    (hκ.contMDiff.continuous.isClosedEmbedding hκ.injective).isEmbedding.comp
      H.toBordismB.isOpenEmbedding_outCollar.isEmbedding
  have hΦ : Continuous fun t => ((Manifold.halfLineMk 0, γ t) : EuclideanHalfSpace 1 × _) :=
    hemb.continuous_iff.2 ((hc.contMDiff.continuous.prodMk continuous_const).congr fun t =>
      (hγ t).symm)
  have hΦs : ContMDiff 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod (𝓡 2)) ∞
      fun t => ((Manifold.halfLineMk 0, γ t) : EuclideanHalfSpace 1 × S.surface.carrier) := by
    refine Manifold.contMDiff_of_immersion_comp hj (fun q => ?_)
      (hc.contMDiff.prodMk contMDiff_const) hΦ hγ
    rw [mfderiv_comp q (hκ.contMDiff.mdifferentiableAt (by simp)) (hcs.mdifferentiableAt (by simp))]
    exact (hκ.bijective_mfderiv _).1.comp ((H.toBordismB.isLocalDiffeomorph_outCollar
      q).mfderivToContinuousLinearEquiv (by simp)).injective
  have hγs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ := contMDiff_snd.comp hΦs
  refine ⟨γ, hγs, fun t h => hc.mfderiv_ne_zero t ?_, hγ⟩
  have hg : ContMDiff (𝓡 2) (𝓡 2) ∞ fun y => shadow H κ 0 y :=
    contMDiff_fst.comp (hj.comp (contMDiff_const.prodMk contMDiff_id))
  have h1 := mfderiv_comp t (hg.mdifferentiableAt (by simp)) (hγs.mdifferentiableAt (by simp))
  rw [h] at h1
  rw [show c = (fun y => shadow H κ 0 y) ∘ γ from funext fun t => (congrArg Prod.fst (hγ t)).symm]
  exact h1.trans (ContinuousLinearMap.comp_zero _)

/-- A banded point on a smooth arc of the surface, in terms of the parameter of the arc. -/
theorem exists_parameter (i : Fin P.count) {γ : ℝ → S.surface.carrier}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ) (hγd : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t ≠ 0)
    (hγi : InjOn γ (Icc (-1) 1)) (hi : ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i t ∈ γ '' Icc (-1) 1) :
    ∃ a : ℝ → ℝ, ContDiff ℝ ∞ a ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, a t ∈ Icc (-1 : ℝ) 1 ∧ P.interval i t = γ (a t)) ∧
      ((∀ t ∈ Icc (-1 : ℝ) 1, deriv a t < 0) ∨ ∀ t ∈ Icc (-1 : ℝ) 1, 0 < deriv a t) := by
  have hu : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc (-1 : ℝ) 1) :=
    (uniqueDiffOn_Icc (by norm_num)).uniqueMDiffOn
  obtain ⟨ℓ, hℓ, hℓt⟩ := StatementNotions.exists_arc_parameter hγ.contMDiffOn (fun t ht => by
    rw [mfderivWithin_eq_mfderiv (hu t ht) (hγ.mdifferentiableAt (by simp))]
    exact hγd t) hγi
  obtain ⟨X, hX, -, -, -, hXt⟩ := FurtherNotions.PointAction.exists_intervalCharts P
  let a : ℝ → ℝ := fun t => ℓ (X i !₂[t, 0])
  have ha : ContDiff ℝ ∞ a := by
    refine (hℓ.comp ((hX i).contMDiff.comp (ContDiff.contMDiff ?_))).contDiff
    refine contDiff_euclidean.2 fun j => ?_
    fin_cases j
    exacts [contDiff_id, contDiff_const]
  have hat : ∀ t ∈ Icc (-1 : ℝ) 1, a t ∈ Icc (-1 : ℝ) 1 ∧ P.interval i t = γ (a t) := fun t ht => by
    obtain ⟨u, hu, he⟩ := hi t ht
    have h1 : a t = u := by
      show ℓ (X i !₂[t, 0]) = u
      rw [hXt i t ht, ← he, hℓt u hu]
    exact ⟨h1 ▸ hu, by rw [h1, he]⟩
  refine ⟨a, ha, hat, hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc _ _)
    (fun t _ => (ha.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt) fun t ht h => ?_⟩
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ a) (Icc (-1) 1) t = 0 := by
    rw [mfderivWithin_eq_mfderiv (hu t ht) ((hγ.comp ha.contMDiff).mdifferentiableAt (by simp)),
      mfderiv_comp t (hγ.mdifferentiableAt (by simp)) (ha.contMDiff.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, show fderiv ℝ a t = 0 from ContinuousLinearMap.ext_ring (by simpa using h)]
    exact ContinuousLinearMap.comp_zero _
  exact P.mfderivWithin_interval_ne_zero i t ht ((mfderivWithin_congr (f := γ ∘ a)
    (fun u hu => (hat u hu).2) (hat t ht).2).trans h1)

omit [T2Space F] in
/-- A rectangle which runs into a region, with the direction of its end changed by the function `a`,
is positive for `o'`.  So the function increases exactly if the rectangle is negative. -/
theorem RunsInto.deriv_pos_iff {L : ℝ × ℝ → F} (hL : RunsInto ρ L)
    {o' : Manifold.Orientation (𝓡 2) F} {a : ℝ → ℝ} (ha : DifferentiableAt ℝ a 0)
    (h0 : a 0 ∈ Ioo (-1 : ℝ) 1) (hne : deriv a 0 ≠ 0)
    (h : stdPlane.PreservesAt o' (fun p => L (p.1, a (-p.2))) (1 / 2, 0)) :
    0 < deriv a 0 ↔ stdPlane.PreservesAt (-o') L (1 / 2, 0) := by
  let ψ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, a (-p.2))
  have hψ : HasFDerivAt ψ ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((-deriv a 0) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (1 / 2, 0) := by
    have h1 : HasDerivAt (fun t => a (-t)) (-deriv a 0) 0 := by
      have h2 := HasDerivAt.comp (h₂ := a) (h := fun t => -t) 0
        (by rw [neg_zero]; exact ha.hasDerivAt) (hasDerivAt_neg 0)
      exact h2.congr_deriv (mul_neg_one _)
    exact hasFDerivAt_fst.prodMk
      (HasDerivAt.comp_hasFDerivAt (h₂ := fun t => a (-t)) (f := Prod.snd) ((1 / 2, 0) : ℝ × ℝ) h1
        hasFDerivAt_snd)
  have harea : area (fderiv ℝ ψ (1 / 2, 0)) = -deriv a 0 := by
    rw [hψ.fderiv]
    simp [area]
  have hψq : ψ (1 / 2, 0) = (1 / 2, a 0) := by simp [ψ]
  have hm : ψ (1 / 2, 0) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
    rw [hψq]
    exact ⟨by norm_num, h0⟩
  have hm' : ((1 / 2, 0) : ℝ × ℝ) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by norm_num
  have hLd := (hL.contMDiffAt hm).mdifferentiableAt (by simp)
  have hψd := hψ.differentiableAt.mdifferentiableAt
  constructor
  · intro hpos
    refine hL.preservesAt hm ?_ hm'
    refine (Manifold.Orientation.preservesAt_or_neg stdPlane o'
      (hL.bijective_mfderiv hm)).resolve_left fun h1 => h.not_neg ?_
    exact Manifold.Orientation.PreservesAt.comp (Manifold.Orientation.preservesAt_neg_neg_iff.2 h1)
      (preservesAt_plane_neg (by rw [harea]; exact neg_neg_of_pos hpos)) hLd hψd
  · intro h1
    refine lt_of_le_of_ne (not_lt.1 fun hneg => h.not_neg ?_) hne.symm
    exact Manifold.Orientation.PreservesAt.comp (hL.preservesAt hm' h1 hm)
      (preservesAt_plane_iff.2 (by rw [harea]; exact neg_pos.2 hneg)) hLd hψd

omit [T2Space F] in
/-- The collar over an arc of the boundary, where it is at level zero, runs into the surface. -/
theorem IsFlatPresentation.runsInto_productEnd (hκ : IsFlatPresentation G o point P H κ)
    (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (hint : ∀ y, (𝓡∂ (2 + 1)).IsInteriorPoint y ↔ (κ y).2 ^ 2 < ρ (κ y).1)
    {γ : ℝ → S.surface.carrier} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ (Icc (-1) 1))
    (hγd : ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡 2) γ (Icc (-1) 1) t ≠ 0)
    (hγi : InjOn γ (Icc (-1) 1)) {l : ℝ} (hl : 0 < l)
    (h0 : ∀ q ∈ bandRect, (κ (productEnd H.toBordismB.outCollar γ l q)).2 = 0) :
    RunsInto ρ fun q => (κ (productEnd H.toBordismB.outCollar γ l q)).1 := by
  have hc := H.toBordismB.isCollarMap_outCollar
  refine hκ.runsInto_shadow hr hint (hc.contMDiffOn_productEnd hγ hl.le)
    (fun q hq => hc.injective_mfderivWithin_productEnd hγ hγd hl hq) (hc.injOn_productEnd hγi hl) h0
    (fun t ht => (hc.productEnd_mem_boundary_iff _ hl ⟨by simp, ht⟩).2 rfl) fun q hq => ?_
  rw [hc.productEnd_mem_boundary_iff _ hl
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hq)]
  exact hq.1.1.ne'

/-- **Two banded points on an arc of the rim** are the left and the right quarter of an arc of the
boundary surface, in the one order or the other. -/
theorem IsFlatPresentation.exists_wideArc [IsEmpty E.surface.carrier]
    (hκ : IsFlatPresentation G o point P H κ) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1}) (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0)
    {d : ℝ} (hd : 0 < d)
    (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, Manifold.halfLineCoord q.1 < d →
      ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ)) {c : ℝ → F}
    (hc : IsRimArc ρ c) {i₁ i₂ : Fin P.count} {x₁ y₁ x₂ y₂ : ℝ} (hx : -1 ≤ x₁) (h₁ : x₁ ≤ y₁)
    (h : y₁ < x₂) (h₂ : x₂ ≤ y₂) (hy : y₂ ≤ 1)
    (hi₁ : (fun t => κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₁ t))) ''
      Icc (-1) 1 = (c '' Icc x₁ y₁) ×ˢ {0})
    (hi₂ : (fun t => κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₂ t))) ''
      Icc (-1) 1 = (c '' Icc x₂ y₂) ×ˢ {0}) :
    ∃ (γ : ℝ → S.surface.carrier) (φ : ℝ → ℝ), ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ γ ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) γ t ≠ 0) ∧ InjOn γ (Icc (-1) 1) ∧ ContDiff ℝ ∞ φ ∧
      (∀ t, 0 < deriv φ t) ∧ (∀ t, φ t ∈ Ioo (-2 : ℝ) 2) ∧
      (φ (-(3 / 4)) = x₁ ∧ φ (3 / 4) = y₂ ∧
          (∀ t, κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, γ t)) = (c (φ t), 0)) ∧
          (∀ t ∈ Icc (-1 : ℝ) 1,
            P.interval i₁ t = γ ((t - 2) / 4) ∧ P.interval i₂ t = γ ((t + 2) / 4)) ∨
        φ (-(3 / 4)) = -y₂ ∧ φ (3 / 4) = -x₁ ∧
          (∀ t, κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, γ t)) = (c (-φ t), 0)) ∧
          ∀ t ∈ Icc (-1 : ℝ) 1,
            P.interval i₂ t = γ ((t - 2) / 4) ∧ P.interval i₁ t = γ ((t + 2) / 4)) := by
  have hint := isInteriorPoint_iff_sq_lt hκ.contMDiff hκ.injective hκ.bijective_mfderiv hρ hr h0
  have hR := hκ.isGraphRegion hρ hr h0
  obtain ⟨γ, hγ, hγd, hγc⟩ := hκ.exists_rimLift hr hint hc
  have hinj : ∀ {x y : S.surface.carrier}, κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, x)) =
      κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, y)) → x = y := fun h =>
    congrArg Prod.snd (H.toBordismB.injective_outCollar (hκ.injective h))
  have hγi : InjOn γ (Icc (-2) 2) := fun t ht t' ht' h => hc.injOn ht ht' (congrArg Prod.fst
    ((hγc t).symm.trans ((congrArg _ (congrArg _ (congrArg _ h))).trans (hγc t'))))
  have hsub : Icc (-1 : ℝ) 1 ⊆ Icc (-2) 2 := Icc_subset_Icc (by norm_num) (by norm_num)
  -- the two points in terms of the arc
  have him : ∀ {i : Fin P.count} {x y : ℝ},
      (fun t => κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i t))) '' Icc (-1) 1 =
        (c '' Icc x y) ×ˢ {0} → P.interval i '' Icc (-1) 1 = γ '' Icc x y := fun {i x y} h1 => by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨⟨u, hu, hu'⟩, h2⟩ := h1.subset (mem_image_of_mem _ ht)
      exact ⟨u, hu, hinj ((hγc u).trans (Prod.ext hu' (mem_singleton_iff.1 h2).symm))⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨t, ht, h2⟩ := h1.superset (show (c u, (0 : ℝ)) ∈ _ from ⟨⟨u, hu, rfl⟩, rfl⟩)
      exact ⟨t, ht, hinj (h2.trans (hγc u).symm)⟩
  have hsub₁ : Icc x₁ y₁ ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc hx (h.le.trans (h₂.trans hy))
  have hsub₂ : Icc x₂ y₂ ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (hx.trans (h₁.trans h.le)) hy
  obtain ⟨a₁, ha₁, e₁, s₁⟩ := exists_parameter i₁ hγ hγd (hγi.mono hsub) fun t ht =>
    image_mono hsub₁ ((him hi₁).subset (mem_image_of_mem _ ht))
  obtain ⟨a₂, ha₂, e₂, s₂⟩ := exists_parameter i₂ hγ hγd (hγi.mono hsub) fun t ht =>
    image_mono hsub₂ ((him hi₂).subset (mem_image_of_mem _ ht))
  have himage : ∀ {i : Fin P.count} {a : ℝ → ℝ} {x y : ℝ},
      (∀ t ∈ Icc (-1 : ℝ) 1, a t ∈ Icc (-1 : ℝ) 1 ∧ P.interval i t = γ (a t)) →
      P.interval i '' Icc (-1) 1 = γ '' Icc x y → Icc x y ⊆ Icc (-1) 1 →
      a '' Icc (-1) 1 = Icc x y := fun {i a x y} he hi hxy => by
    refine ((hγi.mono hsub).image_eq_image_iff (image_subset_iff.2 fun t ht => (he t ht).1)
      hxy).1 ?_
    rw [← hi, image_image]
    exact (image_congr fun t ht => (he t ht).2).symm
  have end₁ := ends_of_image ha₁ h₁ (himage e₁ (him hi₁) hsub₁)
  have end₂ := ends_of_image ha₂ h₂ (himage e₂ (him hi₂) hsub₂)
  -- both points run alike
  have hflat : ∀ {ξ : ℝ → S.surface.carrier}, (∀ t ∈ Icc (-1 : ℝ) 1, ξ t ∈ levelZero H κ) →
      ∀ q ∈ bandRect, (κ (productEnd H.toBordismB.outCollar ξ (d / 2) q)).2 = 0 :=
    fun {ξ} hξ q hq => (hlev (Manifold.halfLineMk (d / 2 * q.1), ξ q.2) (by
      rw [Manifold.halfLineCoord_mk_of_nonneg (mul_nonneg (half_pos hd).le hq.1.1)]
      exact (mul_le_of_le_one_right (half_pos hd).le hq.1.2).trans_lt (half_lt_self hd))).2
        (hξ _ hq.2)
  have hL := hκ.runsInto_productEnd hr hint hγ.contMDiffOn (fun t ht => by
    rw [mfderivWithin_eq_mfderiv ((uniqueDiffOn_Icc (by norm_num)).uniqueMDiffOn t ht)
      (hγ.mdifferentiableAt (by simp))]
    exact hγd t) (hγi.mono hsub) (half_pos hd) (hflat fun t _ => congrArg Prod.snd (hγc t))
  obtain ⟨o', ho'⟩ := hκ.exists_orientation hR hr hint (fun i => hκ.runsInto_productEnd hr hint
    (P.contMDiffOn_interval i) (P.mfderivWithin_interval_ne_zero i)
    (fun t ht t' ht' h => (P.interval_injective i i t ht t' ht' h).2) (half_pos hd)
    (hflat fun t ht => by
      obtain ⟨h, -, -, ε, -, he⟩ := hκ.ends i
      exact congrArg Prod.snd (he t ht))) fun i t _ => by rw [productEnd_zero]
  have hz : ((1 / 2 : ℝ), (0 : ℝ)) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by norm_num
  have hsign : ∀ {i : Fin P.count} {a' : ℝ → ℝ}, ContDiff ℝ ∞ a' →
      (∀ t ∈ Icc (-1 : ℝ) 1, a' t ∈ Icc (-1 : ℝ) 1 ∧ P.interval i t = γ (a' t)) →
      a' 0 ∈ Ioo (-1 : ℝ) 1 → deriv a' 0 ≠ 0 →
      (0 < deriv a' 0 ↔ stdPlane.PreservesAt (-o') (fun q =>
        (κ (productEnd H.toBordismB.outCollar γ (d / 2) q)).1) (1 / 2, 0)) :=
    fun {i a'} ha' he h0 hne => by
      refine hL.deriv_pos_iff (ha'.differentiable (by simp) 0) h0 hne
        ((ho' i _ hz).congr_of_eventuallyEq ?_)
      filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hz] with q hq
      have h1 : -q.2 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
      simp only [productEnd, (he _ h1).2]
  have hmid : ∀ {a' : ℝ → ℝ}, ContDiff ℝ ∞ a' → (∀ t ∈ Icc (-1 : ℝ) 1, a' t ∈ Icc (-1 : ℝ) 1) →
      (∀ t ∈ Icc (-1 : ℝ) 1, deriv a' t < 0) ∨ (∀ t ∈ Icc (-1 : ℝ) 1, 0 < deriv a' t) →
      a' 0 ∈ Ioo (-1 : ℝ) 1 ∧ deriv a' 0 ≠ 0 := fun {a'} ha' hm hd => by
    have h1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have h2 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    have h3 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
    rcases hd with hd | hd
    · have h4 := strictAntiOn_of_deriv_neg (convex_Icc (-1 : ℝ) 1) ha'.continuous.continuousOn
        fun t ht => hd t (interior_subset ht)
      exact ⟨⟨(hm 1 h3).1.trans_lt (h4 h2 h3 one_pos), (h4 h1 h2 neg_one_lt_zero).trans_le
        (hm _ h1).2⟩, (hd 0 h2).ne⟩
    · have h4 := strictMonoOn_of_deriv_pos (convex_Icc (-1 : ℝ) 1) ha'.continuous.continuousOn
        fun t ht => hd t (interior_subset ht)
      exact ⟨⟨(hm _ h1).1.trans_lt (h4 h1 h2 neg_one_lt_zero), (h4 h2 h3 one_pos).trans_le
        (hm _ h3).2⟩, (hd 0 h2).ne'⟩
  have m₁ := hmid ha₁ (fun t ht => (e₁ t ht).1) s₁
  have m₂ := hmid ha₂ (fun t ht => (e₂ t ht).1) s₂
  have hsame := (hsign ha₁ e₁ m₁.1 m₁.2).trans (hsign ha₂ e₂ m₂.1 m₂.2).symm
  have key : ∀ {φ : ℝ → ℝ}, ContDiff ℝ ∞ φ → (∀ t, deriv φ t ≠ 0) → Injective φ →
      (∀ t, φ t ∈ Ioo (-2 : ℝ) 2) → ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (γ ∘ φ) ∧
        (∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ ∘ φ) t ≠ 0) ∧ InjOn (γ ∘ φ) (Icc (-1) 1) :=
    fun {φ} hφ hφd hφi hφI => ⟨hγ.comp hφ.contMDiff, fun t =>
      mfderiv_comp_ne_zero_of_hasDerivAt (hγ.mdifferentiableAt (by simp))
        (hφ.differentiable (by simp) t).hasDerivAt (hφd t) (hγd _), fun t _ t' _ he =>
      hφi (hγi (Ioo_subset_Icc_self (hφI t)) (Ioo_subset_Icc_self (hφI t')) he)⟩
  rcases s₁ with s₁ | s₁ <;> rcases s₂ with s₂ | s₂
  · obtain ⟨φ, hφ, hφd, hφI, hφ₁, hφ₂⟩ := exists_wideParameter ha₂.neg ha₁.neg
      (fun t ht => by rw [deriv.fun_neg]; exact neg_pos.2 (s₂ t ht))
      (fun t ht => by rw [deriv.fun_neg]; exact neg_pos.2 (s₁ t ht))
      (by rwa [(end₁.2 s₁).1, (end₂.2 s₂).2, neg_lt_neg_iff])
      (by rwa [(end₂.2 s₂).1, neg_le_neg_iff]) (by rw [(end₁.2 s₁).2]; linarith)
    obtain ⟨k₁, k₂, k₃⟩ := key hφ.neg
      (fun t => by rw [deriv.fun_neg]; exact (neg_neg_of_pos (hφd t)).ne)
      (neg_injective.comp (strictMono_of_deriv_pos hφd).injective)
      fun t => ⟨by linarith [(hφI t).2], by linarith [(hφI t).1]⟩
    refine ⟨_, φ, k₁, k₂, k₃, hφ, hφd, hφI, Or.inr ⟨?_, ?_, fun t => hγc _, fun t ht => ⟨?_, ?_⟩⟩⟩
    · rw [← (end₂.2 s₂).1, ← hφ₁ (-1) (by norm_num)]
      norm_num
    · rw [← (end₁.2 s₁).2, ← hφ₂ 1 (by norm_num)]
      norm_num
    · rw [(e₂ t ht).2, comp_apply, hφ₁ t ht, neg_neg]
    · rw [(e₁ t ht).2, comp_apply, hφ₂ t ht, neg_neg]
  · exact absurd (hsame.2 (s₂ 0 (by norm_num))) (s₁ 0 (by norm_num)).not_gt
  · exact absurd (hsame.1 (s₁ 0 (by norm_num))) (s₂ 0 (by norm_num)).not_gt
  · obtain ⟨φ, hφ, hφd, hφI, hφ₁, hφ₂⟩ := exists_wideParameter ha₁ ha₂ s₁ s₂
      (by rwa [(end₁.1 s₁).2, (end₂.1 s₂).1]) (by rwa [(end₁.1 s₁).1]) (by rwa [(end₂.1 s₂).2])
    obtain ⟨k₁, k₂, k₃⟩ := key hφ (fun t => (hφd t).ne') (strictMono_of_deriv_pos hφd).injective hφI
    refine ⟨_, φ, k₁, k₂, k₃, hφ, hφd, hφI, Or.inl ⟨?_, ?_, fun t => hγc _, fun t ht => ⟨?_, ?_⟩⟩⟩
    · rw [← (end₁.1 s₁).1, ← hφ₁ (-1) (by norm_num)]
      norm_num
    · rw [← (end₂.1 s₂).2, ← hφ₂ 1 (by norm_num)]
      norm_num
    · rw [(e₁ t ht).2, comp_apply, hφ₁ t ht]
    · rw [(e₂ t ht).2, comp_apply, hφ₂ t ht]

end FurtherTheorems.GraphLikeBasis
