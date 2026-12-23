/-
Curves in a slab: finitely many oriented arcs and circles, by the flow of a tangent field.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Bordism.Higher.TangentField
import Canon.Lemmas.Topology.OrbitPieces
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Curves in a slab consist of finitely many oriented arcs and circles

Let `S` be a closed one-dimensional submanifold of a finite-dimensional inner product space, `h` a
linear function, proper on `S` and regular on `S` outside the open slab `a < h < b`, and `v` a
continuous nowhere vanishing tangent field.  The part of `S` in the closed slab is the disjoint
union of finitely many smooth arcs, each with its ends on the two faces and its other points
inside, and of finitely many smooth closed curves inside, all running forward along `v`.

This is the passage from a cut family of embedded curves to a parametrised tangle.  The curves are
the orbits of a smooth field tangent to `S` that points forward along `v`.

## Main definitions

* `HigherFusion.Ribbon.SlabCurves`: such parametrisations.

## Main results

* `HigherFusion.Ribbon.nonempty_slabCurves`: the parametrisations exist.
-/

open Set Filter Topology Function Module
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace HigherFusion.Ribbon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S : Set E} {h : E →L[ℝ] ℝ} {a b : ℝ} {v : E → E}

/-- The arcs `arc` and the closed curves `circle` parametrise the part of `S` in the slab
`a ≤ h ≤ b`, without overlaps, and run forward along `v`. -/
structure IsSlabParam (S : Set E) (h : E →L[ℝ] ℝ) (a b : ℝ) (v : E → E) {m n : ℕ}
    (arc : Fin m → ℝ → E) (circle : Fin n → ℝ → E) : Prop where
  arc_contDiff : ∀ i, ContDiff ℝ ∞ (arc i)
  circle_contDiff : ∀ j, ContDiff ℝ ∞ (circle j)
  circle_periodic : ∀ j, Periodic (circle j) 1
  arc_forward : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < ⟪deriv (arc i) t, v (arc i t)⟫
  circle_forward : ∀ j t, 0 < ⟪deriv (circle j) t, v (circle j t)⟫
  arc_injective : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    arc i t = arc i' t' → i = i' ∧ t = t'
  circle_injective : ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
    circle j t = circle j' t' → j = j' ∧ t = t'
  arc_ne_circle : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t', arc i t ≠ circle j t'
  arc_inside : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, h (arc i t) ∈ Ioo a b
  arc_zero : ∀ i, h (arc i 0) = a ∨ h (arc i 0) = b
  arc_one : ∀ i, h (arc i 1) = a ∨ h (arc i 1) = b
  arc_mem : ∀ i t, arc i t ∈ S
  circle_inside : ∀ j t, h (circle j t) ∈ Ioo a b
  union_eq : (⋃ i, arc i '' Icc (0 : ℝ) 1) ∪ (⋃ j, range (circle j)) = S ∩ h ⁻¹' Icc a b

/-- A parametrisation of the part of `S` in the slab `a ≤ h ≤ b` by arcs and closed curves that
run forward along `v`. -/
structure SlabCurves (S : Set E) (h : E →L[ℝ] ℝ) (a b : ℝ) (v : E → E) where
  /-- The number of arcs. -/
  numArcs : ℕ
  /-- The number of closed curves. -/
  numCircles : ℕ
  /-- The arcs, of which the restriction to `[0, 1]` matters. -/
  arc : Fin numArcs → ℝ → E
  /-- The closed curves, of period one. -/
  circle : Fin numCircles → ℝ → E
  /-- They parametrise the slab part of `S`. -/
  isParam : IsSlabParam S h a b v arc circle

/-- The arcs and the closed curves of a parametrisation. -/
abbrev SlabCurves.curve (P : SlabCurves S h a b v) : Fin P.numArcs ⊕ Fin P.numCircles → ℝ → E :=
  Sum.elim P.arc P.circle

/-- A field `v` is tangent to `S`, continuous and without zeros. -/
def IsTangentField (S : Set E) (v : E → E) : Prop :=
  ContinuousOn v S ∧ ∀ x ∈ S, v x ≠ 0 ∧
    ∃ (c : ℕ) (F : E → Fin c → ℝ), c + 1 = finrank ℝ E ∧
      HigherBord.IsLocalEquation S x F ∧ fderiv ℝ F x (v x) = 0

variable [FiniteDimensional ℝ E]

/-- Two vectors killed by a surjective linear map with kernel of dimension one are multiples of
each other. -/
theorem exists_smul_eq_of_finrank_eq {c : ℕ} {A : E →L[ℝ] Fin c → ℝ} (hc : c + 1 = finrank ℝ E)
    (hA : Surjective A) {u w : E} (hu0 : u ≠ 0) (hu : A u = 0) (hw : A w = 0) :
    ∃ r : ℝ, r • u = w := by
  have hK : finrank ℝ (LinearMap.ker A.toLinearMap) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker A.toLinearMap
    rw [LinearMap.range_eq_top.2 hA, finrank_top, finrank_fin_fun] at h1
    omega
  obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one hK
    (x := (⟨u, hu⟩ : LinearMap.ker A.toLinearMap)) (fun h => hu0 (congrArg Subtype.val h)) ⟨w, hw⟩
  exact ⟨r, congrArg Subtype.val hr⟩

/-- There is a smooth field of compact support that is tangent to `S` and points forward along `v`
at the points of a compact set. -/
theorem exists_forward_field (hcl : IsClosed S) (hv : IsTangentField S v) {K : Set E}
    (hK : IsCompact K) : ∃ W : E → E, ContDiff ℝ ∞ W ∧ HasCompactSupport W ∧
      (∀ x ∈ S, HigherBord.IsTangent S x (W x)) ∧ ∀ x ∈ S, x ∈ K → 0 < ⟪W x, v x⟫ := by
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) 𝓘(ℝ, E)
    (M := E) (F := E)
    (t := fun x => {w | x ∈ S → HigherBord.IsTangent S x w ∧ 0 < ⟪w, v x⟫})
    (fun x w hw w' hw' r s hr hs hrs hx => by
      refine ⟨fun c F hF => ?_, ?_⟩
      · rw [map_add, map_smul, map_smul, (hw hx).1 c F hF, (hw' hx).1 c F hF]
        simp
      · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        have h1 := (hw hx).2
        have h2 := (hw' hx).2
        rcases hr.lt_or_eq with h | rfl
        · positivity
        · have : s = 1 := by linarith
          simpa [this] using h2)
    fun x => by
      by_cases hx : x ∈ S
      · obtain ⟨hv0, c, F, hc, hF, hFv⟩ := hv.2 x hx
        have hn : ‖v x‖ ^ 2 ≠ 0 := by simpa using hv0
        obtain ⟨L, U, hU, hxU, hL, hLU⟩ := HigherBord.IsSubmersiveOnAt.exists_tangent_lift
          (d := 1) (M := S) (S := ℝ) (P := innerSL ℝ (v x)) (T := ⊤) (x₀ := x)
          (W := fun _ => ContinuousLinearMap.id ℝ ℝ)
          ⟨hx, c, F, hc, hF, fun _ _ => trivial, fun t _ => ⟨(t / ‖v x‖ ^ 2) • v x,
            by rw [map_smul, hFv, smul_zero], by
              simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, real_inner_smul_right,
                real_inner_self_eq_norm_sq]
              field_simp⟩⟩
          (fun _ _ _ _ => trivial) (.of_forall fun _ => contDiffAt_const) fun _ _ => trivial
        have hpos : ∀ᶠ y in 𝓝 x, y ∈ S → 0 < ⟪v x, v y⟫ := by
          refine eventually_nhdsWithin_iff.1 ?_
          have h1 : ContinuousWithinAt (fun y => ⟪v x, v y⟫) S x :=
            continuousWithinAt_const.inner (hv.1 x hx)
          exact h1.eventually (lt_mem_nhds (real_inner_self_pos.2 hv0))
        obtain ⟨O, hO, hOo, hxO⟩ := _root_.eventually_nhds_iff.1 hpos
        refine ⟨U ∩ O, (hU.inter hOo).mem_nhds ⟨hxU, hxO⟩, fun y => L y 1, ?_, fun y hy hyS => ?_⟩
        · exact ((hL.mono inter_subset_left).clm_apply contDiffOn_const).contMDiffOn
        · obtain ⟨ht, hP⟩ := hLU y hy.1 hyS 1
          refine ⟨ht, ?_⟩
          obtain ⟨hvy, c', F', hc', hF', hFv'⟩ := hv.2 y hyS
          obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq hc' hF'.2.1 hvy hFv' (ht c' F' hF')
          have h1 : r * ⟪v x, v y⟫ = 1 := by
            rw [← real_inner_smul_right, hr]
            exact hP
          have hr0 : 0 < r := by
            by_contra hle
            nlinarith [hO y hy.2 hyS]
          show 0 < ⟪L y 1, v y⟫
          rw [← hr, real_inner_smul_left]
          exact mul_pos hr0 (real_inner_self_pos.2 hvy)
      · exact ⟨Sᶜ, hcl.isOpen_compl.mem_nhds hx, fun _ => 0, contMDiffOn_const,
          fun y hy hyS => absurd hyS hy⟩
  obtain ⟨R, hR0, hR⟩ := hK.isBounded.subset_closedBall_lt 0 0
  let ψ : ContDiffBump (0 : E) := ⟨R, R + 1, hR0, by linarith⟩
  refine ⟨fun x => ψ x • g x, ψ.contDiff.smul g.contMDiff.contDiff,
    ψ.hasCompactSupport.smul_right, fun x hx c F hF => ?_, fun x hx hxK => ?_⟩
  · rw [map_smul, (hg x hx).1 c F hF, smul_zero]
  · simpa [ψ.one_of_mem_closedBall (hR hxK)] using (hg x hx).2

/-- Near a point of a curve a linear function that is injective on the tangent line is injective
on the curve. -/
theorem exists_isOpen_injOn {x : E} {c : ℕ} {F : E → Fin c → ℝ} (hc : c + 1 = finrank ℝ E)
    (hF : HigherBord.IsLocalEquation S x F) {P : E →L[ℝ] ℝ}
    (hP : ∀ e, fderiv ℝ F x e = 0 → P e = 0 → e = 0) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ InjOn P (S ∩ U) := by
  obtain ⟨hFs, -, U, hU, hxU, hSU⟩ := hF
  let A : E →L[ℝ] (Fin c → ℝ) × ℝ := (fderiv ℝ F x).prod P
  have hinj : Injective A := (injective_iff_map_eq_zero _).2 fun e he =>
    hP e (congrArg Prod.fst he) (congrArg Prod.snd he)
  let e₀ : E ≃L[ℝ] (Fin c → ℝ) × ℝ :=
    (LinearEquiv.ofInjectiveOfFinrankEq A.toLinearMap hinj (by simp [hc])).toContinuousLinearEquiv
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hG : HasStrictFDerivAt (fun y => (F y, P y)) (e₀ : E →L[ℝ] (Fin c → ℝ) × ℝ) x :=
    (hFs.contDiffAt.hasStrictFDerivAt (by simp)).prodMk P.hasStrictFDerivAt
  let G := hG.toOpenPartialHomeomorph _
  refine ⟨G.source ∩ U, G.open_source.inter hU, ⟨hG.mem_toOpenPartialHomeomorph_source, hxU⟩,
    fun y hy z hz hyz => G.injOn hy.2.1 hz.2.1 (Prod.ext ?_ hyz)⟩
  exact ((Set.ext_iff.1 hSU y).1 ⟨hy.1, hy.2.2⟩).1.trans
    ((Set.ext_iff.1 hSU z).1 ⟨hz.1, hz.2.2⟩).1.symm

/-- Near a point of a curve where a tangent field does not vanish the curve is the orbit of the
point for short times. -/
theorem exists_isOpen_inter_eq_image {W : E → E} (hW : Continuous W) {γ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (W (γ t)) t) (hγS : ∀ t, γ t ∈ S) (hS : HigherBord.IsSubmanifold 1 S)
    (ht : HigherBord.IsTangent S (γ 0) (W (γ 0))) (h0 : W (γ 0) ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε ∈ Ioo 0 δ, ∃ U, IsOpen U ∧ γ 0 ∈ U ∧ S ∩ U = γ '' Ioo (-ε) ε ∧ InjOn γ (Ioo (-ε) ε) := by
  obtain ⟨c, F, hc, hF⟩ := hS _ (hγS 0)
  let P : E →L[ℝ] ℝ := innerSL ℝ (W (γ 0))
  obtain ⟨U, hU, hxU, hinj⟩ := exists_isOpen_injOn hc hF (P := P) fun e he hPe => by
    obtain ⟨r, rfl⟩ := exists_smul_eq_of_finrank_eq hc hF.2.1 h0 (ht c F hF) he
    have h1 : r * ‖W (γ 0)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_smul_right]
      exact hPe
    rcases mul_eq_zero.1 h1 with rfl | h2
    · exact zero_smul _ _
    · exact absurd (by simpa using h2) h0
  have hγc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hfd : ∀ t, HasDerivAt (fun t => P (γ t)) (P (W (γ t))) t := fun t =>
    P.hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < P (W (γ t)) ∧ γ t ∈ U :=
    ((P.continuous.comp (hW.comp hγc)).continuousAt.eventually
      (lt_mem_nhds (real_inner_self_pos.2 h0))).and (hγc.continuousAt (hU.mem_nhds hxU))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpos
  obtain ⟨ε, hε0, hε⟩ := exists_between (lt_min hη hδ)
  have hmem : ∀ t ∈ Icc (-ε) ε, 0 < P (W (γ t)) ∧ γ t ∈ U := fun t ht => hball t <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.2 ht).trans_lt (hε.trans_le (min_le_left _ _))
  have hmono : StrictMonoOn (fun t => P (γ t)) (Icc (-ε) ε) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hfd t).continuousAt.continuousWithinAt) fun t ht => by
        rw [(hfd t).deriv]
        exact (hmem t (interior_subset ht)).1
  have hl : -ε ∈ Icc (-ε) ε := ⟨le_rfl, by linarith⟩
  have hr : ε ∈ Icc (-ε) ε := ⟨by linarith, le_rfl⟩
  refine ⟨ε, ⟨hε0, hε.trans_le (min_le_right _ _)⟩, U ∩ P ⁻¹' Ioo (P (γ (-ε))) (P (γ ε)),
    hU.inter (isOpen_Ioo.preimage P.continuous), ⟨hxU, ?_, ?_⟩, ?_, fun s hs t ht e =>
      hmono.injOn (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) (congrArg P e)⟩
  · exact hmono hl ⟨by linarith, hε0.le⟩ (by linarith)
  · exact hmono ⟨by linarith, hε0.le⟩ hr hε0
  · ext y
    constructor
    · rintro ⟨hyS, hyU, hyP⟩
      obtain ⟨t, ht, hty⟩ := intermediate_value_Ioo (by linarith : -ε ≤ ε)
        (fun t _ => (hfd t).continuousAt.continuousWithinAt) hyP
      exact ⟨t, ht, hinj ⟨hγS t, (hmem t (Ioo_subset_Icc_self ht)).2⟩ ⟨hyS, hyU⟩ hty⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨hγS t, (hmem t (Ioo_subset_Icc_self ht)).2,
        hmono hl (Ioo_subset_Icc_self ht) ht.1, hmono (Ioo_subset_Icc_self ht) hr ht.2⟩

/-- The orbits of a field tangent to a closed submanifold stay in it. -/
theorem mem_of_hasDerivAt (hcl : IsClosed S) (hS : HigherBord.IsSubmanifold 1 S) {W : E → E}
    (hW : ContDiff ℝ ∞ W) (ht : ∀ x ∈ S, HigherBord.IsTangent S x (W x)) {γ : ℝ → E}
    (hγ : ∀ t, HasDerivAt γ (W (γ t)) t) (h0 : γ 0 ∈ S) (t : ℝ) : γ t ∈ S := by
  have hd : ∀ s, HasDerivAt (fun s => γ (s * t)) (t • W (γ (s * t))) s := fun s => by
    simpa [Function.comp_def] using
      HasDerivAt.scomp s (hγ (s * t)) ((hasDerivAt_id s).mul_const t)
  have hc : Continuous fun s => γ (s * t) := continuous_iff_continuousAt.2 fun s =>
    (hd s).continuousAt
  have key : Icc (0 : ℝ) 1 ⊆ (fun s => γ (s * t)) ⁻¹' S := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ((hcl.preimage hc).inter isClosed_Icc)
      (by simpa using h0) fun s hs => ?_
    obtain ⟨c, F, -, hF⟩ := hS _ hs.1
    have h1 := hF.eventually_mem_of_hasDerivAt (γ := fun s => γ (s * t)) hs.1
      (X := fun y => t • W y)
      ((hW.const_smul t).of_le (by simp)).contDiffAt
      (.of_forall fun y hy c G hG => by rw [map_smul, ht y hy c G hG, smul_zero]) (.of_forall hd)
    exact nhdsWithin_mono _ Ioi_subset_Ici_self h1
  simpa using key (right_mem_Icc.2 zero_le_one)

/-- A function with a zero and a derivative that is not zero is nonnegative on one side. -/
theorem exists_sign_of_hasDerivAt {g : ℝ → ℝ} {m : ℝ} (hg : HasDerivAt g m 0) (h0 : g 0 = 0)
    (hm : m ≠ 0) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ t in 𝓝 0, 0 ≤ g (σ * t) ↔ 0 ≤ t := by
  have key : ∀ {f : ℝ → ℝ} {l : ℝ}, HasDerivAt f l 0 → f 0 = 0 → 0 < l →
      ∀ᶠ t in 𝓝 0, 0 ≤ f t ↔ 0 ≤ t := fun {f l} hf hf0 hl => by
    filter_upwards [eventually_nhdsWithin_sign_eq_of_deriv_pos (hf.deriv.symm ▸ hl) hf0] with t ht
    rw [← sign_nonneg_iff, ht, sign_nonneg_iff, sub_zero]
  rcases hm.lt_or_gt with hneg | hpos
  · refine ⟨-1, .inr rfl, key (l := -m) ?_ (by simpa using h0) (by linarith)⟩
    have h1 : HasDerivAt (fun t : ℝ => -1 * t) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-1)
    have h2 : HasDerivAt g m (-1 * 0) := by simpa using hg
    simpa [Function.comp_def] using h2.comp 0 h1
  · exact ⟨1, .inl rfl, by simpa using key hg h0 hpos⟩

/-- The part of `S` in the slab is locally an orbit of the field, with its end points on the
faces. -/
theorem isLocallyOrbit (ϕ : Flow ℝ E) {W : E → E} (hS : HigherBord.IsSubmanifold 1 S) (hab : a < b)
    (hpr : IsCompact (S ∩ h ⁻¹' Icc a b))
    (htr : ∀ x ∈ S, h x ∉ Ioo a b → HigherBord.IsSubmersiveOnAt 1 S h.toLinearMap ⊤ x)
    (hW : Continuous W) (ht : ∀ x ∈ S, HigherBord.IsTangent S x (W x))
    (h0 : ∀ x ∈ S, h x ∈ Icc a b → W x ≠ 0) (hϕ : ∀ x t, HasDerivAt (fun t => ϕ t x) (W (ϕ t x)) t)
    (hϕS : ∀ x ∈ S, ∀ t, ϕ t x ∈ S) :
    ϕ.IsLocallyOrbit (S ∩ h ⁻¹' Icc a b) {x ∈ S | h x = a ∨ h x = b} := by
  have hbox : ∀ x ∈ S, h x ∈ Icc a b → ∀ δ > 0, ∃ ε ∈ Ioo 0 δ, ∃ U, IsOpen U ∧ x ∈ U ∧
      S ∩ U = (fun t => ϕ t x) '' Ioo (-ε) ε ∧ InjOn (fun t => ϕ t x) (Ioo (-ε) ε) :=
    fun x hx hxh δ hδ => by
      simpa using exists_isOpen_inter_eq_image hW (hϕ x) (hϕS x hx) hS (by simpa using ht x hx)
        (by simpa using h0 x hx hxh) hδ
  have hhd : ∀ x, HasDerivAt (fun t => h (ϕ t x)) (h (W x)) 0 := fun x => by
    simpa [Function.comp_def] using h.hasFDerivAt.comp_hasDerivAt 0 (hϕ x 0)
  refine ⟨hpr, fun x hx => ?_, fun x ⟨hxS, hxab⟩ => ?_⟩
  · have hin : h x ∈ Ioo a b := ⟨hx.1.2.1.lt_of_ne fun e => hx.2 ⟨hx.1.1, .inl e.symm⟩,
      hx.1.2.2.lt_of_ne fun e => hx.2 ⟨hx.1.1, .inr e⟩⟩
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), h (ϕ t x) ∈ Ioo a b :=
      (hhd x).continuousAt.eventually (isOpen_Ioo.mem_nhds (by simpa using hin))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    obtain ⟨ε, hε, U, hU, hxU, hSU, hinj⟩ := hbox x hx.1.1 hx.1.2 δ hδ
    refine ⟨ε, hε.1, U, hU, hxU, ?_, hinj⟩
    rw [← hSU]
    refine Subset.antisymm (fun y hy => ⟨hy.1.1, hy.2⟩) fun y hy => ⟨⟨hy.1, ?_⟩, hy.2⟩
    rw [hSU] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    refine Ioo_subset_Icc_self (hball t ?_)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_lt.2 ht).trans hε.2
  · have hxh : h x ∈ Icc a b := by
      rcases hxab with e | e <;> rw [e]
      exacts [left_mem_Icc.2 hab.le, right_mem_Icc.2 hab.le]
    have hne : h (W x) ≠ 0 := by
      obtain ⟨-, c, F, hc, hF, -, honto⟩ := htr x hxS fun hh =>
        hxab.elim (fun e => hh.1.ne' e) fun e => hh.2.ne e
      obtain ⟨w, hw, hw1⟩ := honto 1 trivial
      obtain ⟨r, rfl⟩ := exists_smul_eq_of_finrank_eq hc hF.2.1 (h0 x hxS hxh)
        (ht x hxS c F hF) hw
      intro h1
      simp [h1] at hw1
    -- near the face the slab is a half space
    obtain ⟨θ, hθ, hslab⟩ : ∃ θ : ℝ, θ ≠ 0 ∧ ∀ᶠ z in 𝓝 (h x), z ∈ Icc a b ↔ 0 ≤ θ * (z - h x) := by
      rcases hxab with e | e
      · refine ⟨1, one_ne_zero, ?_⟩
        filter_upwards [Iio_mem_nhds (e.trans_lt hab)] with z hz
        simp [e, (show z < b from hz).le]
      · refine ⟨-1, by norm_num, ?_⟩
        filter_upwards [Ioi_mem_nhds (hab.trans_eq e.symm)] with z hz
        simp [e, (show a < z from hz).le]
    obtain ⟨σ, hσ, hsign⟩ := exists_sign_of_hasDerivAt (g := fun t => θ * (h (ϕ t x) - h x))
      (((hhd x).sub_const _).const_mul θ) (by simp) (mul_ne_zero hθ hne)
    have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hcont : Continuous fun t => h (ϕ (σ * t) x) :=
      h.continuous.comp (ϕ.continuous (continuous_const.mul continuous_id) continuous_const)
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), h (ϕ (σ * t) x) ∈ Icc a b ↔ 0 ≤ t := by
      have h1 := (hcont.tendsto' 0 (h x) (by simp)).eventually hslab
      filter_upwards [h1, hsign] with t h1 h2
      exact h1.trans h2
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    obtain ⟨ε, hε, U, hU, hxU, hSU, hinj⟩ := hbox x hxS hxh δ hδ
    have habs : ∀ t, t ∈ Ioo (-ε) ε → σ * t ∈ Ioo (-ε) ε := fun t ht => by
      rcases hσ with rfl | rfl
      · simpa using ht
      · constructor <;> linarith [ht.1, ht.2]
    have hmem : ∀ t ∈ Ioo (-ε) ε, h (ϕ (σ * t) x) ∈ Icc a b ↔ 0 ≤ t := fun t ht => hball t <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact (abs_lt.2 ht).trans hε.2
    refine ⟨σ, hσ, ε, hε.1, U, hU, hxU, ?_, hinj⟩
    ext y
    constructor
    · rintro ⟨⟨hyS, hyh⟩, hyU⟩
      obtain ⟨t, ht, rfl⟩ := hSU.subset ⟨hyS, hyU⟩
      have hst : σ * (σ * t) = t := by rw [← mul_assoc, hσ2, one_mul]
      refine ⟨σ * t, ⟨(hmem _ (habs t ht)).1 (by rw [hst]; exact hyh), (habs t ht).2⟩, ?_⟩
      simp only [hst]
    · rintro ⟨t, ht, rfl⟩
      have ht' : t ∈ Ioo (-ε) ε := ⟨by linarith [ht.1, hε.1], ht.2⟩
      have h1 := hSU.symm.subset ⟨σ * t, habs t ht', rfl⟩
      exact ⟨⟨h1.1, (hmem t ht').2 ht.1⟩, h1.2⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- The component of an end point is an arc that runs forward along the flow. -/
theorem exists_forward_arc {ϕ : Flow ℝ E} {Γ B : Set E} (hΓ : ϕ.IsLocallyOrbit Γ B) {q : E}
    (hq : q ∈ B) : ∃ p ∈ B, ∃ T > 0, ϕ T p ∈ B ∧ InjOn (fun t => ϕ t p) (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, ϕ t p ∉ B) ∧
      (fun t => ϕ t p) '' Icc 0 T = connectedComponentIn Γ q := by
  obtain ⟨σ, hσ | hσ, T, hT, hTB, hinj, hB, himage⟩ := hΓ.exists_arc hq
  · subst hσ
    simp only [one_mul] at hTB hinj hB himage
    exact ⟨q, hq, T, hT, hTB, hinj, hB, himage⟩
  · subst hσ
    have h1 : ∀ t, ϕ t (ϕ (-1 * T) q) = ϕ (-1 * (T - t)) q := fun t => by
      rw [← ϕ.map_add]
      ring_nf
    refine ⟨_, hTB, T, hT, by rwa [h1, sub_self, mul_zero, ϕ.map_zero_apply],
      fun s hs t ht e => ?_, fun t ht => ?_, ?_⟩
    · simp only [h1] at e
      linarith [hinj ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩
        ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩ e]
    · rw [h1]
      exact hB _ ⟨sub_pos.2 ht.2, by linarith [ht.1]⟩
    · rw [← himage]
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨T - t, ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩, (h1 t).symm⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨T - t, ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩,
          (h1 _).trans (by rw [sub_sub_cancel])⟩

/-- **Curves in a slab are finitely many oriented arcs and circles.** -/
theorem nonempty_slabCurves (hS : HigherBord.IsSubmanifold 1 S) (hcl : IsClosed S) (hab : a < b)
    (hpr : IsCompact (S ∩ h ⁻¹' Icc a b))
    (htr : ∀ x ∈ S, h x ∉ Ioo a b → HigherBord.IsSubmersiveOnAt 1 S h.toLinearMap ⊤ x)
    (hv : IsTangentField S v) : Nonempty (SlabCurves S h a b v) := by
  classical
  obtain ⟨W, hW, hWc, hWt, hWv⟩ := exists_forward_field hcl hv hpr
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘa, -⟩ := SmoothFlow.exists_contDiff_flow hW hWc
  let ϕ : Flow ℝ E := ⟨Θ, hΘ.continuous, hΘa, hΘ0⟩
  have hϕd : ∀ x t, HasDerivAt (fun t => ϕ t x) (W (ϕ t x)) t := fun x t => hΘd t x
  have hϕS : ∀ x ∈ S, ∀ t, ϕ t x ∈ S := fun x hx t =>
    mem_of_hasDerivAt hcl hS hW hWt (hϕd x) (by simpa using hx) t
  set K := S ∩ h ⁻¹' Icc a b
  set B : Set E := {x ∈ S | h x = a ∨ h x = b}
  have hΓ : ϕ.IsLocallyOrbit K B := isLocallyOrbit ϕ hS hab hpr htr hW.continuous hWt
    (fun x hx hxh h0 => by simpa [h0] using hWv x hx ⟨hx, hxh⟩) hϕd hϕS
  have hin : ∀ x ∈ K, x ∉ B → h x ∈ Ioo a b := fun x hx hxB =>
    ⟨hx.2.1.lt_of_ne fun e => hxB ⟨hx.1, .inl e.symm⟩, hx.2.2.lt_of_ne fun e => hxB ⟨hx.1, .inr e⟩⟩
  -- there are finitely many components
  let R : Set (Set E) := connectedComponentIn K '' K
  have hR : R.Finite := by
    choose! U hU hxU hUs using fun x (hx : x ∈ K) => hΓ.exists_isOpen_inter_subset_orbitPiece hx
    obtain ⟨F, hFK, hF⟩ := hpr.elim_nhds_subcover U fun x hx => (hU x hx).mem_nhds (hxU x hx)
    refine (F.finite_toSet.image (connectedComponentIn K)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hF hx)
    refine ⟨y, hy, connectedComponentIn_eq ?_⟩
    rw [← hΓ.orbitPiece_eq_connectedComponentIn (hFK y hy)]
    exact hUs y (hFK y hy) ⟨hx, hxy⟩
  have hdisj : ∀ C ∈ R, ∀ C' ∈ R, ∀ x ∈ C, x ∈ C' → C = C' := by
    rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ z hz hz'
    exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm
  have hRK : ∀ C ∈ R, C ⊆ K := by
    rintro _ ⟨x, -, rfl⟩
    exact connectedComponentIn_subset _ _
  -- those that meet the faces are arcs, the others are closed curves
  let A := {C : Set E // C ∈ R ∧ (C ∩ B).Nonempty}
  let Z := {C : Set E // C ∈ R ∧ Disjoint C B}
  have : Finite A := (hR.subset fun C hC => hC.1).to_subtype
  have : Finite Z := (hR.subset fun C hC => hC.1).to_subtype
  let eA := (Finite.equivFin A).symm
  let eZ := (Finite.equivFin Z).symm
  have harc : ∀ C : A, ∃ p ∈ B, ∃ T > 0, ϕ T p ∈ B ∧ InjOn (fun t => ϕ t p) (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, ϕ t p ∉ B) ∧ (fun t => ϕ t p) '' Icc 0 T = C.1 := by
    rintro ⟨_, ⟨x, hx, rfl⟩, q, hq, hqB⟩
    simp only [connectedComponentIn_eq hq]
    exact exists_forward_arc hΓ hqB
  have hcirc : ∀ C : Z, ∃ q ∈ K, ∃ T > 0, ϕ T q = q ∧
      (∀ s t : ℝ, ϕ s q = ϕ t q → ∃ m : ℤ, s - t = m * T) ∧ range (fun t => ϕ t q) = C.1 := by
    rintro ⟨_, ⟨x, hx, rfl⟩, hd⟩
    exact ⟨x, hx, hΓ.exists_period hx hd⟩
  choose p hpB T hT hpT hpi hpo hpC using harc
  choose q hqK P hP hqP hqi hqC using hcirc
  let arc : Fin (Nat.card A) → ℝ → E := fun i t => ϕ (T (eA i) * t) (p (eA i))
  let circle : Fin (Nat.card Z) → ℝ → E := fun j t => ϕ (P (eZ j) * t) (q (eZ j))
  have hTt : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T (eA i) * t ∈ Icc 0 (T (eA i)) := fun i t ht =>
    ⟨mul_nonneg (hT _).le ht.1, mul_le_of_le_one_right (hT _).le ht.2⟩
  have harcC : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, arc i t ∈ (eA i).1 := fun i t ht =>
    hpC (eA i) ▸ mem_image_of_mem _ (hTt i t ht)
  have hcircC : ∀ j t, circle j t ∈ (eZ j).1 := fun j t => hqC (eZ j) ▸ mem_range_self _
  have hsm : ∀ c x, ContDiff ℝ ∞ fun t => ϕ (c * t) x := fun c x =>
    hΘ.comp ((contDiff_const.mul contDiff_id).prodMk contDiff_const)
  have hfw : ∀ c x t, 0 < c → ϕ (c * t) x ∈ K →
      0 < ⟪deriv (fun t => ϕ (c * t) x) t, v (ϕ (c * t) x)⟫ := fun c x t hc hx => by
    have hd : HasDerivAt (fun t => ϕ (c * t) x) (c • W (ϕ (c * t) x)) t := by
      simpa [Function.comp_def] using
        HasDerivAt.scomp t (hϕd x (c * t)) ((hasDerivAt_id t).const_mul c)
    rw [hd.deriv, real_inner_smul_left]
    exact mul_pos hc (hWv _ hx.1 hx)
  refine ⟨{
    numArcs := Nat.card A
    numCircles := Nat.card Z
    arc := arc
    circle := circle
    isParam := {
    arc_contDiff := fun i => hsm _ _
    circle_contDiff := fun j => hsm _ _
    circle_periodic := fun j t => by
      show ϕ (P (eZ j) * (t + 1)) (q (eZ j)) = ϕ (P (eZ j) * t) (q (eZ j))
      rw [mul_add, mul_one, ϕ.map_add, hqP]
    arc_forward := fun i t ht => hfw _ _ _ (hT _) (hRK _ (eA i).2.1 (harcC i t ht))
    circle_forward := fun j t => hfw _ _ _ (hP _) (hRK _ (eZ j).2.1 (hcircC j t))
    arc_injective := fun i i' t ht t' ht' e => by
      obtain rfl : i = i' := eA.injective (Subtype.ext (hdisj _ (eA i).2.1 _ (eA i').2.1 _
        (harcC i t ht) (e ▸ harcC i' t' ht')))
      exact ⟨rfl, mul_left_cancel₀ (hT _).ne' (hpi _ (hTt i t ht) (hTt i t' ht') e)⟩
    circle_injective := fun j j' t ht t' ht' e => by
      obtain rfl : j = j' := eZ.injective (Subtype.ext (hdisj _ (eZ j).2.1 _ (eZ j').2.1 _
        (hcircC j t) (e ▸ hcircC j' t')))
      obtain ⟨m, hm⟩ := hqi _ _ _ e
      have h1 : t - t' = m := mul_left_cancel₀ (hP (eZ j)).ne' (by rw [mul_sub, hm, mul_comm])
      have h2 : (m : ℝ) < 1 := by linarith [ht.2, ht'.1]
      have h3 : (-1 : ℝ) < m := by linarith [ht.1, ht'.2]
      have h4 : m = 0 := by
        have h5 : m < 1 := by exact_mod_cast h2
        have h6 : -1 < m := by exact_mod_cast h3
        omega
      exact ⟨rfl, by rw [h4, Int.cast_zero] at h1; linarith⟩
    arc_ne_circle := fun i j t ht t' e => by
      obtain ⟨x, hx, hxB⟩ := (eA i).2.2
      rw [hdisj _ (eA i).2.1 _ (eZ j).2.1 _ (harcC i t ht) (e ▸ hcircC j t')] at hx
      exact disjoint_left.1 (eZ j).2.2 hx hxB
    arc_inside := fun i t ht => hin _ (hRK _ (eA i).2.1 (harcC i t (Ioo_subset_Icc_self ht)))
      (hpo _ _ ⟨mul_pos (hT _) ht.1, mul_lt_of_lt_one_right (hT _) ht.2⟩)
    arc_zero := fun i => by simpa [arc] using (hpB (eA i)).2
    arc_one := fun i => by simpa [arc] using (hpT (eA i)).2
    arc_mem := fun i t => hϕS _ (hpB _).1 _
    circle_inside := fun j t => hin _ (hRK _ (eZ j).2.1 (hcircC j t))
      (disjoint_left.1 (eZ j).2.2 (hcircC j t))
    union_eq := ?_ } }⟩
  refine Subset.antisymm (union_subset (iUnion_subset fun i => image_subset_iff.2 fun t ht =>
    hRK _ (eA i).2.1 (harcC i t ht)) (iUnion_subset fun j => range_subset_iff.2 fun t =>
      hRK _ (eZ j).2.1 (hcircC j t))) fun x hx => ?_
  have hC : connectedComponentIn K x ∈ R := mem_image_of_mem _ hx
  have hxC : x ∈ connectedComponentIn K x := mem_connectedComponentIn hx
  by_cases hB : (connectedComponentIn K x ∩ B).Nonempty
  · obtain ⟨i, hi⟩ := eA.surjective ⟨_, hC, hB⟩
    have h1 : x ∈ (fun t => ϕ t (p (eA i))) '' Icc 0 (T (eA i)) := by
      rw [hpC, hi]
      exact hxC
    obtain ⟨t, ht, rfl⟩ := h1
    refine .inl (mem_iUnion.2 ⟨i, t / T (eA i), ⟨div_nonneg ht.1 (hT _).le,
      (div_le_one (hT _)).2 ht.2⟩, ?_⟩)
    simp only [arc]
    rw [mul_div_cancel₀ _ (hT _).ne']
  · obtain ⟨j, hj⟩ := eZ.surjective ⟨_, hC, disjoint_iff_inter_eq_empty.2
      (not_nonempty_iff_eq_empty.1 hB)⟩
    have h1 : x ∈ range fun t => ϕ t (q (eZ j)) := by
      rw [hqC, hj]
      exact hxC
    obtain ⟨t, rfl⟩ := h1
    refine .inr (mem_iUnion.2 ⟨j, t / P (eZ j), ?_⟩)
    simp only [circle]
    rw [mul_div_cancel₀ _ (hP _).ne']

end HigherFusion.Ribbon
