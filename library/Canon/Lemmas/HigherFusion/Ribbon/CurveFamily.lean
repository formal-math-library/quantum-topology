import Canon.Lemmas.HigherFusion.Ribbon.CurveSlabOpen
import Canon.Lemmas.HigherFusion.Ribbon.LevelTransport

/-!
# Parametrisations carried along a family of curves

The fibres of a family of curves are submanifolds of dimension one, and the level-keeping
transport carries a parametrisation of one fibre in the slab to parametrisations of all the others
that depend smoothly on the parameter, with every end on its face.  So a family joins the
parametrised tangles of its fibres by a smooth family of parametrised tangles.

## Main results

* `HigherFusion.Ribbon.IsCurveFamily.exists_slice_localEquation`: the fibres are curves.
* `HigherFusion.Ribbon.IsCurveFamily.nonempty_slice_slabCurves`: every fibre is parametrised.
* `HigherFusion.Ribbon.IsCurveFamily.exists_param_family`: smooth families of parametrisations.
-/

open Set Filter Topology Function Module
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace HigherFusion.Ribbon

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Set (E × ℝ)} {h : E →L[ℝ] ℝ} {a b c d : ℝ} {v : E × ℝ → E}

/-- A continuous field without zeros that is tangent to the fibres of a family. -/
def IsFibreField (M : Set (E × ℝ)) (v : E × ℝ → E) : Prop :=
  ContinuousOn v M ∧ ∀ y ∈ M, v y ≠ 0 ∧ HigherBord.IsTangent M y (v y, 0)

namespace IsCurveFamily

variable (hM : IsCurveFamily M h a b c d)
include hM

omit [FiniteDimensional ℝ E] in
/-- A local equation of the family restricts to one of a fibre. -/
theorem exists_slice_localEquation {x : E} {s : ℝ} (hx : (x, s) ∈ M) :
    ∃ (k : ℕ) (F : E × ℝ → Fin k → ℝ), k + 2 = finrank ℝ (E × ℝ) ∧
      HigherBord.IsLocalEquation M (x, s) F ∧
      HigherBord.IsLocalEquation (slice M s) x (fun u => F (u, s)) ∧
      ∀ u, fderiv ℝ (fun u => F (u, s)) x u = fderiv ℝ F (x, s) (u, 0) := by
  obtain ⟨-, k, F, hk, hF, -, honto⟩ := hM.submersion _ hx
  have hd : ∀ u, fderiv ℝ (fun u => F (u, s)) x u = fderiv ℝ F (x, s) (u, 0) := fun u => by
    have h1 : HasFDerivAt (fun u : E => (u, s)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const s x)
    have h2 := (hF.1.differentiable (by simp) (x, s)).hasFDerivAt.comp x h1
    exact congrArg (fun L => L u) h2.fderiv
  refine ⟨k, F, hk, hF, ?_, hd⟩
  obtain ⟨hFs, hsurj, U, hU, hxU, hMU⟩ := hF
  refine ⟨hFs.comp (contDiff_prodMk_left s), fun α => ?_, (fun u : E => (u, s)) ⁻¹' U,
    hU.preimage (continuous_id.prodMk continuous_const), hxU, ?_⟩
  · obtain ⟨w, hw⟩ := hsurj α
    obtain ⟨e, he, he2⟩ := honto w.2 trivial
    refine ⟨w.1 - e.1, ?_⟩
    rw [hd, show ((w.1 - e.1, (0 : ℝ)) : E × ℝ) = w - e from
      Prod.ext rfl (by simp [show e.2 = w.2 from he2]), map_sub, hw, he, sub_zero]
  · show (fun u : E => (u, s)) ⁻¹' M ∩ _ = _
    rw [← preimage_inter, hMU, preimage_inter]
    rfl

/-- A fibre is a submanifold of dimension one. -/
theorem isSubmanifold_slice (s : ℝ) : HigherBord.IsSubmanifold 1 (slice M s) := fun x hx => by
  obtain ⟨k, F, hk, -, hF, -⟩ := hM.exists_slice_localEquation (x := x) (s := s) hx
  refine ⟨k, _, ?_, hF⟩
  rw [finrank_prod, finrank_self] at hk
  omega

/-- A fibre crosses the levels outside the open slab transversally. -/
theorem slice_regular {x : E} {s : ℝ} (hx : x ∈ slice M s) (hab : h x ∉ Ioo a b) :
    HigherBord.IsSubmersiveOnAt 1 (slice M s) h.toLinearMap ⊤ x := by
  obtain ⟨k, F, hk, hF, hF', hd⟩ := hM.exists_slice_localEquation (x := x) (s := s) hx
  obtain ⟨-, k', G, -, hG, -, honto⟩ := hM.regular (x, s) hx hab
  rw [finrank_prod, finrank_self] at hk
  refine ⟨hx, k, _, by omega, hF', fun _ _ => trivial, fun t _ => ?_⟩
  obtain ⟨⟨u, r⟩, he, he2⟩ := honto (t, 0) trivial
  have hr : r = 0 := congrArg Prod.snd he2
  subst hr
  exact ⟨u, (hd u).trans ((hG.isTangent hx he) k F hF),
    show h u = t from congrArg Prod.fst he2⟩

/-- A fibre field is tangent to each fibre. -/
theorem isTangentField_slice (hv : IsFibreField M v) (s : ℝ) :
    IsTangentField (slice M s) fun x => v (x, s) := by
  refine ⟨hv.1.comp (continuous_id.prodMk continuous_const).continuousOn fun _ h => h,
    fun x hx => ?_⟩
  obtain ⟨k, F, hk, hF, hF', hd⟩ := hM.exists_slice_localEquation (x := x) (s := s) hx
  rw [finrank_prod, finrank_self] at hk
  exact ⟨(hv.2 _ hx).1, k, _, by omega, hF', (hd _).trans ((hv.2 _ hx).2 k F hF)⟩

/-- **Every fibre is parametrised in the slab.** -/
theorem nonempty_slice_slabCurves (hv : IsFibreField M v) {w : E} (hw : h w = 1) (s : ℝ) :
    Nonempty (SlabCurves (slice M s) h a b fun x => v (x, s)) := by
  refine nonempty_slabCurves_of_subset_range (hM.isSubmanifold_slice s)
    (fun x hx => hM.mem_range (x, s) hx) hM.lt_left hM.lt hM.lt_right (fun c' d' hc hd => ?_)
    (fun x hx => hM.slice_regular hx) hw (hM.isTangentField_slice hv s)
  have hK := (hM.proper c' d' s s hc hd).image continuous_fst
  convert hK using 1
  ext x
  constructor
  · exact fun ⟨hx, hh⟩ => ⟨(x, s), ⟨hx, hh, le_rfl, le_rfl⟩, rfl⟩
  · rintro ⟨⟨y, r⟩, ⟨hy, hh, hr⟩, rfl⟩
    obtain rfl : r = s := le_antisymm hr.2 hr.1
    exact ⟨hy, hh⟩

/-- **Families of parametrisations.**  A parametrisation of the fibre over `s₀` in the slab
extends to parametrisations of all fibres, smooth in the parameter, whose ends keep their
faces. -/
theorem exists_param_family (hv : IsFibreField M v) (s₀ : ℝ)
    (P : SlabCurves (slice M s₀) h a b fun x => v (x, s₀)) :
    ∃ (A : Fin P.numArcs → ℝ × ℝ → E) (C : Fin P.numCircles → ℝ × ℝ → E),
      (∀ i, ContDiff ℝ ∞ (A i)) ∧ (∀ j, ContDiff ℝ ∞ (C j)) ∧
      (∀ i t, A i (s₀, t) = P.arc i t) ∧ (∀ j t, C j (s₀, t) = P.circle j t) ∧
      (∀ s, IsSlabParam (slice M s) h a b (fun x => v (x, s)) (fun i t => A i (s, t))
        fun j t => C j (s, t)) ∧
      ∀ i s, h (A i (s, 0)) = h (P.arc i 0) ∧ h (A i (s, 1)) = h (P.arc i 1) := by
  obtain ⟨Φ, hΦ⟩ := hM.exists_transport
  let go : ℝ × ℝ → (ℝ → E) → E := fun q γ => Φ ((γ q.2, s₀), q.1 - s₀)
  let back : ℝ → E → E := fun s y => Φ ((y, s), s₀ - s)
  have hmem : ∀ {γ : ℝ → E}, (∀ t, γ t ∈ slice M s₀) → ∀ s t, go (s, t) γ ∈ slice M s ∧
      back s (go (s, t) γ) = γ t := fun {γ} hγ s t => by
    obtain ⟨h1, -, -, h4, -, -⟩ := hΦ (γ t) s₀ (hγ t) (s - s₀)
    rw [show s₀ + (s - s₀) = s by ring] at h1 h4
    rw [show -(s - s₀) = s₀ - s by ring] at h4
    exact ⟨h1, h4⟩
  have hsm : ∀ {γ : ℝ → E}, ContDiff ℝ ∞ γ → (∀ t, γ t ∈ slice M s₀) →
      ContDiff ℝ ∞ fun q : ℝ × ℝ => go q γ := fun {γ} hγ hγm => by
    refine contDiff_iff_contDiffAt.2 fun q => ?_
    exact (hΦ (γ q.2) s₀ (hγm q.2) (q.1 - s₀)).2.1.comp q
      (((hγ.comp contDiff_snd).prodMk contDiff_const).prodMk
        (contDiff_fst.sub contDiff_const)).contDiffAt
  have hfwd : ∀ {γ : ℝ → E}, ContDiff ℝ ∞ γ → (∀ t, γ t ∈ slice M s₀) → ∀ t,
      0 < ⟪deriv γ t, v (γ t, s₀)⟫ → ∀ s,
      0 < ⟪deriv (fun u => go (s, u) γ) t, v (go (s, t) γ, s)⟫ := by
    intro γ hγ hγm t hpos
    set G : ℝ × ℝ → E := fun q => go q γ
    have hG : ContDiff ℝ ∞ G := hsm hγ hγm
    have hder : ∀ s, HasDerivAt (fun u => G (s, u)) (fderiv ℝ G (s, t) (0, 1)) t := fun s =>
      (hG.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
    have hne : ∀ s, ⟪fderiv ℝ G (s, t) (0, 1), v (G (s, t), s)⟫ ≠ 0 := fun s hzero => by
      obtain ⟨hv0, k, F, hk, hF, hFv⟩ :=
        (hM.isTangentField_slice hv s).2 _ (hmem hγm s t).1
      obtain ⟨hFc, hsurj, U, hU, hyU, hSU⟩ := hF
      have hkill : fderiv ℝ F (G (s, t)) (fderiv ℝ G (s, t) (0, 1)) = 0 := by
        refine ((hFc.differentiable (by simp) (G (s, t))).hasFDerivAt.comp_hasDerivAt t
          (hder s)).unique ((hasDerivAt_const t (0 : Fin k → ℝ)).congr_of_eventuallyEq ?_)
        filter_upwards [(hder s).continuousAt (hU.mem_nhds hyU)] with u huU
        exact ((Set.ext_iff.1 hSU _).1 ⟨(hmem hγm s u).1, huU⟩).1
      have hdim : finrank ℝ (LinearMap.ker (fderiv ℝ F (G (s, t))).toLinearMap) = 1 := by
        have h1 := LinearMap.finrank_range_add_finrank_ker (fderiv ℝ F (G (s, t))).toLinearMap
        rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_fin_fun] at h1
        omega
      obtain ⟨r, hr⟩ := exists_smul_eq_of_finrank_eq_one hdim
        (x := (⟨v (G (s, t), s), hFv⟩ : LinearMap.ker (fderiv ℝ F (G (s, t))).toLinearMap))
        (fun h => hv0 (congrArg Subtype.val h)) ⟨fderiv ℝ G (s, t) (0, 1), hkill⟩
      have hr' : r • v (G (s, t), s) = fderiv ℝ G (s, t) (0, 1) := congrArg Subtype.val hr
      -- the velocity does not vanish, since transport back undoes transport
      have hvel : fderiv ℝ G (s, t) (0, 1) ≠ 0 := fun h0 => by
        have hb : DifferentiableAt ℝ (back s) (G (s, t)) :=
          DifferentiableAt.comp (G (s, t)) (g := Φ) (f := fun y : E => ((y, s), s₀ - s))
            ((hΦ _ s (hmem hγm s t).1 (s₀ - s)).2.1.differentiableAt (by simp))
            ((differentiableAt_id.prodMk (differentiableAt_const s)).prodMk
              (differentiableAt_const _))
        have h1 := hb.hasFDerivAt.comp_hasDerivAt t (hder s)
        rw [h0, map_zero] at h1
        have h2 : HasDerivAt γ 0 t :=
          h1.congr_of_eventuallyEq (Eventually.of_forall fun u => ((hmem hγm s u).2).symm)
        rw [h2.deriv] at hpos
        simp at hpos
      rw [← hr', real_inner_smul_left, mul_eq_zero, inner_self_eq_zero] at hzero
      rcases hzero with h0 | h0
      · exact hvel (by rw [← hr', h0, zero_smul])
      · exact hv0 h0
    have hcont : Continuous fun s => ⟪fderiv ℝ G (s, t) (0, 1), v (G (s, t), s)⟫ :=
      (((hG.continuous_fderiv (by simp)).comp (continuous_id.prodMk continuous_const)).clm_apply
        continuous_const).inner (hv.1.comp_continuous
          ((hG.continuous.comp (continuous_id.prodMk continuous_const)).prodMk continuous_id)
          fun s => (hmem hγm s t).1)
    have h0 : 0 < ⟪fderiv ℝ G (s₀, t) (0, 1), v (G (s₀, t), s₀)⟫ := by
      have hG0 : ∀ u, G (s₀, u) = γ u := fun u => by
        show Φ ((γ u, s₀), s₀ - s₀) = γ u
        rw [sub_self]
        exact (hΦ _ _ (hγm u) 0).2.2.1
      rw [hG0, ← (hder s₀).deriv, show (fun u => G (s₀, u)) = γ from funext hG0]
      exact hpos
    intro s
    rw [(hder s).deriv]
    by_contra hle
    obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value₂ (mem_univ s) (mem_univ s₀)
      hcont.continuousOn continuous_const.continuousOn (not_lt.1 hle) h0.le
    exact hne u hu
  have hcirc : ∀ j t, P.circle j t ∈ slice M s₀ := fun j t =>
    ((Set.ext_iff.1 P.isParam.union_eq _).1 (.inr (mem_iUnion.2 ⟨j, mem_range_self t⟩))).1
  have harc : ∀ i t, P.arc i t ∈ slice M s₀ := P.isParam.arc_mem
  have hend : ∀ i t s, h (P.arc i t) = a ∨ h (P.arc i t) = b →
      h (go (s, t) (P.arc i)) = h (P.arc i t) := fun i t s he =>
    (hΦ _ _ (harc i t) (s - s₀)).2.2.2.2.1 fun hh => by
      rcases he with e | e
      · exact hh.1.ne' e
      · exact hh.2.ne e
  refine ⟨fun i q => go q (P.arc i), fun j q => go q (P.circle j),
    fun i => hsm (P.isParam.arc_contDiff i) (harc i),
    fun j => hsm (P.isParam.circle_contDiff j) (hcirc j), fun i t => ?_, fun j t => ?_,
    fun s => ?_, fun i s => ⟨hend i 0 s (P.isParam.arc_zero i),
      hend i 1 s (P.isParam.arc_one i)⟩⟩
  · show Φ ((P.arc i t, s₀), s₀ - s₀) = _
    rw [sub_self]
    exact (hΦ _ _ (harc i t) 0).2.2.1
  · show Φ ((P.circle j t, s₀), s₀ - s₀) = _
    rw [sub_self]
    exact (hΦ _ _ (hcirc j t) 0).2.2.1
  have hba : ∀ i t, back s (go (s, t) (P.arc i)) = P.arc i t := fun i t => (hmem (harc i) s t).2
  have hbc : ∀ j t, back s (go (s, t) (P.circle j)) = P.circle j t := fun j t =>
    (hmem (hcirc j) s t).2
  refine
    { arc_contDiff := fun i => (hsm (P.isParam.arc_contDiff i) (harc i)).comp
        (contDiff_prodMk_right s)
      circle_contDiff := fun j => (hsm (P.isParam.circle_contDiff j) (hcirc j)).comp
        (contDiff_prodMk_right s)
      circle_periodic := fun j t => by
        show Φ ((P.circle j (t + 1), s₀), s - s₀) = Φ ((P.circle j t, s₀), s - s₀)
        rw [P.isParam.circle_periodic j t]
      arc_forward := fun i t ht =>
        hfwd (P.isParam.arc_contDiff i) (harc i) t (P.isParam.arc_forward i t ht) s
      circle_forward := fun j t =>
        hfwd (P.isParam.circle_contDiff j) (hcirc j) t (P.isParam.circle_forward j t) s
      arc_injective := fun i i' t ht t' ht' e => P.isParam.arc_injective i i' t ht t' ht' ?_
      circle_injective := fun j j' t ht t' ht' e =>
        P.isParam.circle_injective j j' t ht t' ht' ?_
      arc_ne_circle := fun i j t ht t' e => P.isParam.arc_ne_circle i j t ht t' ?_
      arc_inside := fun i t ht =>
        (hΦ _ _ (harc i t) (s - s₀)).2.2.2.2.2 (P.isParam.arc_inside i t ht)
      arc_zero := fun i => by rw [hend i 0 s (P.isParam.arc_zero i)]; exact P.isParam.arc_zero i
      arc_one := fun i => by rw [hend i 1 s (P.isParam.arc_one i)]; exact P.isParam.arc_one i
      arc_mem := fun i t => (hmem (harc i) s t).1
      circle_inside := fun j t =>
        (hΦ _ _ (hcirc j t) (s - s₀)).2.2.2.2.2 (P.isParam.circle_inside j t)
      union_eq := ?_ }
  · exact (hba i t).symm.trans ((congrArg (back s) e).trans (hba i' t'))
  · exact (hbc j t).symm.trans ((congrArg (back s) e).trans (hbc j' t'))
  · exact (hba i t).symm.trans ((congrArg (back s) e).trans (hbc j t'))
  refine Subset.antisymm (union_subset (iUnion_subset fun i => image_subset_iff.2 fun t ht => ?_)
    (iUnion_subset fun j => range_subset_iff.2 fun t => ?_)) fun x hx => ?_
  · refine ⟨(hmem (harc i) s t).1, ?_⟩
    show h (go (s, t) (P.arc i)) ∈ Icc a b
    have h0 : h (P.arc i t) ∈ Icc a b :=
      ((Set.ext_iff.1 P.isParam.union_eq _).1 (.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩))).2
    by_cases hio : h (P.arc i t) ∈ Ioo a b
    · exact Ioo_subset_Icc_self ((hΦ _ _ (harc i t) (s - s₀)).2.2.2.2.2 hio)
    · rw [(hΦ _ _ (harc i t) (s - s₀)).2.2.2.2.1 hio]
      exact h0
  · exact ⟨(hmem (hcirc j) s t).1, Ioo_subset_Icc_self
      ((hΦ _ _ (hcirc j t) (s - s₀)).2.2.2.2.2 (P.isParam.circle_inside j t))⟩
  · obtain ⟨h1, -, -, h4, h5, h6⟩ := hΦ x s hx.1 (s₀ - s)
    rw [show s + (s₀ - s) = s₀ by ring] at h1 h4
    rw [show -(s₀ - s) = s - s₀ by ring] at h4
    have hy : back s x ∈ slice M s₀ ∩ h ⁻¹' Icc a b := by
      refine ⟨h1, ?_⟩
      by_cases hio : h x ∈ Ioo a b
      · exact Ioo_subset_Icc_self (h6 hio)
      · exact mem_preimage.2 (by show h (Φ ((x, s), s₀ - s)) ∈ Icc a b; rw [h5 hio]; exact hx.2)
    rw [← P.isParam.union_eq] at hy
    rcases hy with hy | hy
    · obtain ⟨i, t, ht, e⟩ := mem_iUnion.1 hy
      refine .inl (mem_iUnion.2 ⟨i, t, ht, ?_⟩)
      show Φ ((P.arc i t, s₀), s - s₀) = x
      rw [e]
      exact h4
    · obtain ⟨j, t, e⟩ := mem_iUnion.1 hy
      refine .inr (mem_iUnion.2 ⟨j, t, ?_⟩)
      show Φ ((P.circle j t, s₀), s - s₀) = x
      rw [e]
      exact h4

end IsCurveFamily

end HigherFusion.Ribbon
