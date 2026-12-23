/-
Twist-equivalent crossings by closed curves in the plane.
-/
import Canon.Diagram.TwistReduced
import Canon.Lemmas.Checks.Diagram.NugatoryRegions
import Canon.Lemmas.FurtherNotions.PrimeDiagram.CutCurve
import Canon.Lemmas.FurtherNotions.TwistCurve.Halves

/-!
# Twist-equivalent crossings and closed curves in the plane

Two crossings of the code of a connected plane diagram are twist equivalent exactly when a smooth
simple closed curve in the plane meets the diagram in these two crossings only, transversally to
both strands.

So the diagram is twist reduced exactly when the crossings on such curves are those of one twist
region.

## Main results

* `FurtherNotions.TwistCurve.isTwistEquivalent_iff_exists_curve`
* `FurtherNotions.TwistCurve.isTwistReduced_iff_forall_curve`
-/

open Set Filter Topology ComplexCurve Diagram Diagram.RawPD.ComplexDrawing
open FurtherNotions.PrimeDiagram FurtherTheory
open scoped ContDiff

noncomputable section

namespace FurtherNotions.TwistCurve

variable {n : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram n} {comp : P.Dart → Fin n}
  {par : P.Dart → ℝ}

/-- The crossings of a connected diagram with a crossing are joined by arcs, and every component
passes a crossing. -/
theorem isPieceMap_of_isConnected (h : P.IsMarking o D comp par) (hP : P.IsConnected)
    (c : P.Crossing) : (P.toRaw.IsPieceMap fun _ => ()) ∧ ∀ i, ∃ d, comp d = i := by
  obtain ⟨h0, -⟩ | ⟨h0, hconn⟩ := hP
  · exact (h0 ▸ c : Fin 0).elim0
  refine ⟨⟨fun _ => rfl, fun a b _ => Relation.ReflTransGen.mono (fun x y hxy => ?_) _ _
    ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (hconn a b))⟩, fun i => ?_⟩
  · rcases hxy.2 with h | ⟨i, rfl⟩
    · exact h
    · exact ⟨(P.edge (y, i)).2, by
        change (P.edge (P.edge (y, i))).1 = y
        rw [P.edge_edge]⟩
  · by_contra! hi
    have h1 := h.2.2.2.2.2.2.symm.trans h0
    refine (Finite.card_eq_zero_iff.1 h1).false ⟨i, fun θ hθ => ?_⟩
    obtain ⟨x, -, hx⟩ := h.2.2.2.2.1.surjOn hθ
    rcases D.sameParam_or_sameParam (h.2.1 x).1 hx.symm (h.2.1 x).2 with h1 | h1
    exacts [hi _ h1.1.symm, hi _ h1.1.symm]

/-- **A closed curve through two twist-equivalent crossings.** -/
theorem exists_curve_of_isTwistEquivalent (hm : P.IsMarking o D comp par) (hP : P.IsConnected)
    {c c' : P.Crossing} (hc : c ≠ c') (h : IsTwistEquivalent P c c') :
    ∃ C : PlaneDiagram 1, C.crossings = ∅ ∧
      (⋃ i, range (D i)) ∩ range (C 0) =
        {D (comp (c, 0)) (par (c, 0)), D (comp (c', 0)) (par (c', 0))} ∧
      ∀ i s t, D i s = C 0 t → LinearIndependent ℝ ![deriv (D i) s, deriv (C 0) t] := by
  obtain ⟨hP, hA⟩ := isPieceMap_of_isConnected hm hP c
  obtain ⟨A, hcurve, hvel, rfl, rfl⟩ := hm.toRaw.exists_complexDrawing
  obtain ⟨i, j, h1, h2⟩ := h
  obtain ⟨γ, hγ, hinj, hγr, hmeet, f, hf, hf0, hfd⟩ :=
    exists_curve_of_sameCycle (A := A) hP hA hc h1 h2
  obtain ⟨b, hb, hper, hbd, hbinj, hbr⟩ := exists_regular_param hγ hinj hγr
  have hbγ : ∀ s, b s ∈ range γ := fun s => hbr ▸ mem_range_self s
  set φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm with hφdef
  have hφ : ∀ v, planeToComplex v = φ v := fun v => by
    simp [hφdef, planeToComplex, ← OrthonormalBasis.sum_repr_symm, Fin.sum_univ_two]
  have hpt : ∀ x, A.point (x, 0) = φ (D (A.comp (x, 0)) (A.par (x, 0))) := fun x =>
    (hcurve _ _).trans (hφ _)
  have hC : ∀ t, HasDerivAt (fun t => φ.symm (b t)) (φ.symm (deriv b t)) t := fun t =>
    φ.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt t
      (hb.differentiable (by simp) t).hasDerivAt
  let C := simpleClosed (fun t => φ.symm (b t)) (φ.symm.contDiff.comp hb)
    (fun t => congrArg φ.symm (hper t))
    (fun t => by rw [(hC t).deriv]; exact (map_ne_zero_iff _ φ.symm.injective).2 (hbd t))
    fun s t h => hbinj s t (φ.symm.injective h)
  have hrange : ∀ x, x ∈ range (C 0) ↔ φ x ∈ range γ := fun x => by
    rw [← hbr]
    exact exists_congr fun t => φ.symm_apply_eq
  have hsupp : ∀ x, x ∈ ⋃ i, range (D i) ↔ φ x ∈ A.support := fun x => by
    rw [mem_iUnion]
    exact exists_congr fun i => exists_congr fun t => by rw [hcurve, hφ, φ.injective.eq_iff]
  refine ⟨C, crossings_simpleClosed .., ?_, fun i s t h => ?_⟩
  · have h3 := hmeet.trans (congrArg₂ (fun a b => ({a, b} : Set ℂ)) (hpt c) (hpt c'))
    ext x
    rw [mem_inter_iff, hsupp, hrange, ← mem_inter_iff, h3, mem_insert_iff, mem_singleton_iff,
      φ.injective.eq_iff, φ.injective.eq_iff]
    rfl
  · have h0 : φ (D i s) = b t := by
      rw [h]
      exact φ.apply_symm_apply _
    have h1 : fderiv ℝ f (b t) (φ (deriv (D i) s)) ≠ 0 := by
      have h3 : b t ∈ A.support ∩ range γ :=
        ⟨⟨i, s, (hcurve i s).trans ((hφ _).trans h0)⟩, hbγ t⟩
      have key : ∀ x : P.Crossing, b t = A.point (x, 0) →
          (∀ r, fderiv ℝ f (A.point (x, 0)) (A.dir (x, r)) ≠ 0) →
          fderiv ℝ f (b t) (φ (deriv (D i) s)) ≠ 0 := by
        intro x hx hd
        have h4 : ∀ r : ZMod 4, SameParam i (A.comp (x, r)) s (A.par (x, r)) →
            fderiv ℝ f (b t) (φ (deriv (D i) s)) ≠ 0 := by
          intro r hr h5
          refine hd r ?_
          rw [← hx, dir, ← A.velocity_eq_of_sameParam hr, hvel, hφ,
            ← Complex.real_smul, map_smul, h5, smul_zero]
        rcases A.sameParam_of_curve_eq (x, 0) i s
          ((hcurve i s).trans ((hφ _).trans (h0.trans hx))) with h5 | h5
        exacts [h4 0 h5, h4 1 h5]
      rw [hmeet] at h3
      rcases h3 with h3 | h3
      exacts [key c h3 fun r => (hfd r).1, key c' h3 fun r => (hfd r).2]
    have h2 : fderiv ℝ f (b t) (deriv b t) = 0 := by
      have h3 := (hf.differentiable (by simp) (b t)).hasFDerivAt.comp_hasDerivAt t
        (hb.differentiable (by simp) t).hasDerivAt
      rw [show f ∘ b = fun _ => 0 from funext fun s => hf0 _ (hbγ s)] at h3
      exact h3.unique (hasDerivAt_const t 0)
    rw [show deriv (C 0) t = φ.symm (deriv b t) from (hC t).deriv, LinearIndependent.pair_iff]
    intro x y hxy
    have h3 := congrArg φ hxy
    simp only [map_add, map_smul, LinearIsometryEquiv.apply_symm_apply, map_zero] at h3
    have h4 := congrArg (fderiv ℝ f (b t)) h3
    simp only [map_add, map_smul, h2, smul_zero, add_zero, map_zero, smul_eq_zero, h1,
      or_false] at h4
    refine ⟨h4, ?_⟩
    simpa [h4, hbd t] using h3

/-- Two darts with one region on their right are on one face, when the drawing is connected. -/
theorem sameCycle_of_isRightOf {P : RawPD} {o : P.Orientation} {A : P.ComplexDrawing o n}
    (hP : P.IsPieceMap fun _ => ()) {q : ℂ} {d d' : P.Dart}
    (h : A.IsRightOf (connectedComponentIn A.supportᶜ q) d)
    (h' : A.IsRightOf (connectedComponentIn A.supportᶜ q) d') :
    (P.rotPerm * P.edgePerm).SameCycle d d' := by
  refine sameCycle_of_rightWinding_eq (A := A) hP rfl (funext fun z => ?_)
  have key : ∀ {d : P.Dart}, A.IsRightOf (connectedComponentIn A.supportᶜ q) d →
      ∃ x ∈ connectedComponentIn A.supportᶜ q,
        A.pieceWinding (fun _ => ()) () x z = A.rightWinding (fun _ => ()) d z := fun {d} h => by
    obtain ⟨θ, hθ, w, hw⟩ := FurtherProofs.HaydenSundberg.exists_cross_neg (A := A) d
    obtain ⟨ε, h1, h2⟩ := ((h _ hθ _ hw).and
      (eventually_pieceWinding_eq_rightWinding (π := fun _ => ()) hθ hw z)).exists
    exact ⟨_, h1, h2⟩
  obtain ⟨x, hx, hxz⟩ := key h
  obtain ⟨y, hy, hyz⟩ := key h'
  rw [← hxz, ← hyz]
  refine congrFun (pieceWinding_eq_of_isPreconnected _ _ isPreconnected_connectedComponentIn
    (disjoint_left.2 fun y hy hp => connectedComponentIn_subset A.supportᶜ q hy ?_) _ hx _ hy) z
  obtain ⟨d, -, t, -, rfl⟩ := mem_iUnion₂.1 hp
  exact A.curve_mem_support _ _

/-- A direction that is transversal to both strands of a crossing lies between two neighbouring
darts. -/
theorem exists_sector {P : RawPD} {o : P.Orientation} (A : P.ComplexDrawing o n) (c : P.Crossing)
    {w : ℂ} (h0 : cross (A.dir (c, 0)) w ≠ 0) (h1 : cross (A.dir (c, 1)) w ≠ 0) :
    ∃ (i : ZMod 4) (a b : ℝ), 0 < a ∧ 0 < b ∧ w = a * A.dir (c, i) + b * A.dir (c, i + 1) := by
  have hΔ : 0 < cross (A.dir (c, 0)) (A.dir (c, 1)) := A.cross_dir_pos (c, 0)
  have h2 : A.dir (c, 2) = -A.dir (c, 0) := A.dir_opp (c, 0)
  have h3 : A.dir (c, 3) = -A.dir (c, 1) := A.dir_opp (c, 1)
  set u := A.dir (c, 0)
  set v := A.dir (c, 1)
  obtain ⟨x, y, hx, hy, hw⟩ : ∃ x y : ℝ, x ≠ 0 ∧ y ≠ 0 ∧ w = x * u + y * v := by
    refine ⟨-cross v w / cross u v, cross u w / cross u v, div_ne_zero (neg_ne_zero.2 h1) hΔ.ne',
      div_ne_zero h0 hΔ.ne', ?_⟩
    have h4 := cross_smul_eq u v w
    rw [cross_swap v w] at h4
    have h5 : (cross u v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hΔ.ne'
    push_cast at h4 ⊢
    field_simp
    linear_combination h4
  rcases hx.lt_or_gt with hx | hx <;> rcases hy.lt_or_gt with hy | hy
  · refine ⟨2, -x, -y, neg_pos.2 hx, neg_pos.2 hy, ?_⟩
    rw [h2, show (2 : ZMod 4) + 1 = 3 from rfl, h3, hw]
    push_cast
    ring
  · refine ⟨1, y, -x, hy, neg_pos.2 hx, ?_⟩
    rw [show (1 : ZMod 4) + 1 = 2 from rfl, h2, hw]
    push_cast
    ring
  · refine ⟨3, -y, x, neg_pos.2 hy, hx, ?_⟩
    rw [show (3 : ZMod 4) + 1 = 0 from rfl, h3, hw]
    push_cast
    ring
  · exact ⟨0, x, y, hx, hy, hw⟩

/-- **The two crossings on a closed curve that meets the diagram nowhere else are twist
equivalent.** -/
theorem isTwistEquivalent_of_curve (hm : P.IsMarking o D comp par) (hP : P.IsConnected)
    {c c' : P.Crossing} (hc : c ≠ c') {C : PlaneDiagram 1} (hC : C.crossings = ∅)
    (hmeet : (⋃ i, range (D i)) ∩ range (C 0) =
      {D (comp (c, 0)) (par (c, 0)), D (comp (c', 0)) (par (c', 0))})
    (hli : ∀ i s t, D i s = C 0 t → LinearIndependent ℝ ![deriv (D i) s, deriv (C 0) t]) :
    IsTwistEquivalent P c c' := by
  obtain ⟨hP, -⟩ := isPieceMap_of_isConnected hm hP c
  have hne : D (comp (c, 0)) (par (c, 0)) ≠ D (comp (c', 0)) (par (c', 0)) := fun e =>
    hc (hm.2.2.2.2.1.injOn (mem_univ _) (mem_univ _) e)
  obtain ⟨A, hcurve, hvel, rfl, rfl⟩ := hm.toRaw.exists_complexDrawing
  -- the two parameters of the curve
  obtain ⟨t₀, h0⟩ := (hmeet.superset (.inl rfl)).2
  obtain ⟨t₁, ht₁, h1⟩ : ∃ t₁ ∈ Ioo t₀ (t₀ + 2 * Real.pi),
      C 0 t₁ = D (A.comp (c', 0)) (A.par (c', 0)) := by
    obtain ⟨t, ht⟩ := (hmeet.superset (.inr rfl)).2
    obtain ⟨t₁, h2, h3⟩ := (C.periodic 0).exists_mem_Ioc Real.two_pi_pos t t₀
    refine ⟨t₁, ⟨h2.1, h2.2.lt_of_ne fun e => hne ?_⟩, h3.symm.trans ht⟩
    rw [← h0, ← ht, h3, e, C.periodic 0]
  let b : ℝ → ℂ := fun t => planeToComplex (C 0 t)
  have hb : ∀ t, HasDerivAt b (planeToComplex (deriv (C 0) t)) t := fun t =>
    planeToComplex.hasFDerivAt.comp_hasDerivAt t
      ((C.contDiff 0).differentiable (by simp) t).hasDerivAt
  have hbc : Continuous b := continuous_iff_continuousAt.2 fun t => (hb t).continuousAt
  have hoff : ∀ t ∈ Ioo t₀ (t₀ + 2 * Real.pi), t ≠ t₁ → b t ∉ A.support := by
    rintro t ht hne₁ ⟨i, s, his⟩
    have h2 : D i s = C 0 t := planeToComplex_injective ((hcurve i s).symm.trans his)
    have h3 : ∀ {s}, C 0 t = C 0 s → |t - s| < 2 * Real.pi → t = s := fun {s} h hs => by
      obtain ⟨k, hk⟩ : ∃ k : ℤ, t - s = k * (2 * Real.pi) := by
        by_contra hne
        exact (hC ▸ ⟨0, 0, t, s, rfl, h.symm, fun h => hne h.2⟩ : C 0 t ∈ (∅ : Set _)).elim
      rw [hk, abs_mul, abs_of_pos Real.two_pi_pos,
        mul_lt_iff_lt_one_left Real.two_pi_pos] at hs
      have h4 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hs)
      rw [h4, Int.cast_zero, zero_mul, sub_eq_zero] at hk
      exact hk
    rcases hmeet.subset ⟨mem_iUnion.2 ⟨i, s, h2⟩, mem_range_self t⟩ with h4 | h4
    · refine ht.1.ne' (h3 (h4.trans h0.symm) ?_)
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    · refine hne₁ (h3 (h4.trans h1.symm) ?_)
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2, ht₁.1, ht₁.2]
  -- the corners through which the curve passes
  have hcorner : ∀ (x : P.toRaw.Crossing) (t : ℝ), C 0 t = D (A.comp (x, 0)) (A.par (x, 0)) →
      ∃ i : ZMod 4,
        (∀ q, A.IsRightOf (connectedComponentIn A.supportᶜ q) (x, i) →
          ∀ᶠ τ in 𝓝[>] 0, b (t + τ) ∈ connectedComponentIn A.supportᶜ q) ∧
        ∀ q, A.IsRightOf (connectedComponentIn A.supportᶜ q) (x, i + 2) →
          ∀ᶠ τ in 𝓝[>] 0, b (t - τ) ∈ connectedComponentIn A.supportᶜ q := by
    intro x t hx
    have hpt : ∀ i, b t = A.point (x, i) := fun i => by
      rw [A.point_eq x i]
      exact (congrArg planeToComplex hx).trans (hcurve _ _).symm
    have hcr : ∀ r, cross (A.dir (x, r)) (planeToComplex (deriv (C 0) t)) ≠ 0 := fun r => by
      have h2 := planeDet_ne_zero_of_linearIndependent (hli (A.comp (x, r)) (A.par (x, r)) t
        (planeToComplex_injective ((hcurve _ _).symm.trans (hpt r).symm)))
      rw [dir, cross_real_mul_left, hvel, cross_planeToComplex]
      refine mul_ne_zero (fun h3 => ?_) h2
      rcases o.toRaw.sgn_eq_or (x, r) with h4 | h4 <;> rw [h4] at h3 <;> norm_num at h3
    obtain ⟨i, y, z, hy, hz, hw⟩ := exists_sector A x (hcr 0) (hcr 1)
    refine ⟨i + 1, fun q hq => ?_, fun q hq => ?_⟩
    · refine eventually_mem_of_hasDerivAt (e := (x, i)) hq hy hz ?_ ?_ (β := fun τ => b (t + τ))
      · rw [add_zero]
        exact hpt i
      · have h2 : HasDerivAt b (y * A.dir (x, i) + z * A.dir (x, i + 1)) (t + 0) := by
          rw [add_zero, ← hw]
          exact hb t
        exact h2.comp_const_add t 0
    · have h4 : P.toRaw.rot (x, i + 2) = (x, i + 1 + 2) :=
        Prod.ext rfl (by change i + 2 + 1 = i + 1 + 2; ring)
      refine eventually_mem_of_hasDerivAt (e := (x, i + 2)) (by rwa [h4]) hy hz ?_ ?_
        (β := fun τ => b (t - τ))
      · rw [sub_zero]
        exact hpt (i + 2)
      · have h2 : HasDerivAt b (y * A.dir (x, i) + z * A.dir (x, i + 1)) (t - 0) := by
          rw [sub_zero, ← hw]
          exact hb t
        have h3 := h2.comp_const_sub t 0
        rw [h4, show A.dir (x, i + 2) = -A.dir (x, i) from A.dir_opp (x, i),
          show A.dir (x, i + 1 + 2) = -A.dir (x, i + 1) from A.dir_opp (x, i + 1), mul_neg, mul_neg,
          ← neg_add]
        exact h3
  have hface : ∀ {s t : ℝ}, s < t → (∀ r ∈ Ioo s t, b r ∉ A.support) → ∀ d d' : P.Dart,
      (∀ q, A.IsRightOf (connectedComponentIn A.supportᶜ q) d →
        ∀ᶠ τ in 𝓝[>] 0, b (s + τ) ∈ connectedComponentIn A.supportᶜ q) →
      (∀ q, A.IsRightOf (connectedComponentIn A.supportᶜ q) d' →
        ∀ᶠ τ in 𝓝[>] 0, b (t - τ) ∈ connectedComponentIn A.supportᶜ q) →
      P.nextCorner.SameCycle d d' := by
    intro s t hst hr d d' hd hd'
    obtain ⟨q, hq⟩ := A.exists_isRightOf d
    obtain ⟨q', hq'⟩ := A.exists_isRightOf d'
    obtain ⟨τ, h2, h3⟩ := ((hd q hq).and (Ioo_mem_nhdsGT (sub_pos.2 hst))).exists
    obtain ⟨τ', h2', h3'⟩ := ((hd' q' hq').and (Ioo_mem_nhdsGT (sub_pos.2 hst))).exists
    have h4 := A.subset_component_of_mem (isPreconnected_Ioo.image b hbc.continuousOn)
      (image_subset_iff.2 hr) ⟨s + τ, ⟨by linarith [h3.1], by linarith [h3.2]⟩, rfl⟩ h2
      ⟨t - τ', ⟨by linarith [h3'.2], by linarith [h3'.1]⟩, rfl⟩
    refine sameCycle_of_isRightOf hP hq ?_
    rwa [connectedComponentIn_eq h4, ← connectedComponentIn_eq h2']
  obtain ⟨i, hi, hi'⟩ := hcorner c t₀ h0
  obtain ⟨j, hj, hj'⟩ := hcorner c' t₁ h1
  refine ⟨i, j + 2, hface ht₁.1 (fun r hr => hoff r ⟨hr.1, hr.2.trans ht₁.2⟩ hr.2.ne) _ _ hi hj',
    (hface ht₁.2 (fun r hr => hoff r ⟨ht₁.1.trans hr.1, hr.2⟩ hr.1.ne') _ _ ?_ fun q hq => ?_).symm⟩
  · have h2 : j + 2 + 2 = j := by
      clear * -
      revert j
      decide
    rwa [h2]
  · refine (hi' q hq).mono fun τ h2 => ?_
    have h3 : b (t₀ + 2 * Real.pi - τ) = b (t₀ - τ) := congrArg planeToComplex (by
      rw [add_sub_right_comm, C.periodic 0])
    rwa [h3]

/-- **Twist-equivalent crossings and closed curves.**  Two crossings of a connected plane diagram
are twist equivalent exactly when a smooth simple closed curve in the plane meets the diagram in
these two crossings only, transversally to both strands. -/
theorem isTwistEquivalent_iff_exists_curve (hm : P.IsMarking o D comp par) (hP : P.IsConnected)
    {c c' : P.Crossing} (hc : c ≠ c') :
    IsTwistEquivalent P c c' ↔ ∃ C : PlaneDiagram 1, C.crossings = ∅ ∧
      (⋃ i, range (D i)) ∩ range (C 0) =
        {D (comp (c, 0)) (par (c, 0)), D (comp (c', 0)) (par (c', 0))} ∧
      ∀ i s t, D i s = C 0 t → LinearIndependent ℝ ![deriv (D i) s, deriv (C 0) t] :=
  ⟨exists_curve_of_isTwistEquivalent hm hP hc,
    fun ⟨_, hC, hmeet, hli⟩ => isTwistEquivalent_of_curve hm hP hc hC hmeet hli⟩

/-- **Twist-reduced diagrams and closed curves.**  A connected plane diagram is twist reduced
exactly when two crossings lie in one twist region just in case a smooth simple closed curve in the
plane meets the diagram in these two crossings only, transversally to both strands. -/
theorem isTwistReduced_iff_forall_curve (hm : P.IsMarking o D comp par) (hP : P.IsConnected) :
    IsTwistReduced P ↔ ∀ c c', c ≠ c' → ((∃ C : PlaneDiagram 1, C.crossings = ∅ ∧
      (⋃ i, range (D i)) ∩ range (C 0) =
        {D (comp (c, 0)) (par (c, 0)), D (comp (c', 0)) (par (c', 0))} ∧
      ∀ i s t, D i s = C 0 t → LinearIndependent ℝ ![deriv (D i) s, deriv (C 0) t]) ↔
      P.SameTwistRegion c c') := by
  refine forall₂_congr fun c c' => ?_
  by_cases hc : c = c'
  · subst hc
    exact iff_of_true (iff_of_true ⟨0, 0, .rfl, .rfl⟩ (.refl c)) fun h => absurd rfl h
  · rw [isTwistEquivalent_iff_exists_curve hm hP hc]
    exact ⟨fun h _ => h, fun h => h hc⟩

end FurtherNotions.TwistCurve
