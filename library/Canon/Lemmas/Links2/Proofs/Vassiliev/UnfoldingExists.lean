/-
Every singular link with arcs in a 3-manifold has an official unfolding.
-/
import Canon.Lemmas.Links2.Proofs.Vassiliev.UnfoldingResolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Every singular link has an unfolding

The branches of a singular link in a 3-manifold are pushed apart independently at the double
points, by amounts that depend on the coordinates of `ℝ^k`.

## Main result

* `Published2.Links.Vassiliev.exists_isUnfolding`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function Module Canon
open Clasper (CurveParam branchParam)
open Clasper.Link.vassilievFiltration (IsUnfolding)

namespace Published2.Links.Vassiliev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {c a k : ℕ}

/-- The branches of a singular link in a three-manifold can be pushed apart independently at the
double points without moving the arcs near their ends. -/
theorem exists_separation_still (S : SingularProperLink J M c a) (o : ManifoldOrientation J M)
    (hdim : S.doublePoints.Nonempty → finrank ℝ E = 3) :
    ∃ P G, S.IsSeparation o P G ∧ ∀ b ∈ P, ∀ i, ∀ t ∈ ({0, 1} : Set ℝ), ∀ᶠ s in 𝓝 t,
      G (Sum.inr i) (b, s) = S.arc i s := by
  classical
  rcases S.doublePoints.eq_empty_or_nonempty with h0 | h0
  · have hno : IsEmpty S.doublePoints := ⟨fun x => by simpa [h0] using x.2⟩
    refine ⟨univ, fun k z => Sum.elim S.circle S.arc k z.2, ⟨univ_mem, convex_univ, fun k => ?_,
      fun p _ => rfl, fun b _ i t _ => rfl, fun b _ => S.isProperImmersionFamily,
      fun b _ p q hp hq h => Or.inl ?_, fun b _ x => hno.elim x, fun b x => hno.elim x⟩,
      fun b _ i t _ => Eventually.of_forall fun s => rfl⟩
    · exact (S.contMDiffOn_component k).comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2
    · by_contra hne
      exact hno.elim ⟨_, (Set.Finite.mem_toFinset _).2 ⟨p, q, hp, hq, hne, rfl, h.symm⟩⟩
  have hdim := hdim h0
  have hS := S.isProperImmersionFamily
  obtain ⟨p, q, Q, β, h⟩ := S.exists_windows
  choose w hw using fun x : S.doublePoints => exists_isPositiveFrame_third (o.orient x) hdim
    (S.transverse _ _ (h.branches x).1 (h.branches x).2.1
      ((h.branches x).2.2.2.1.trans (h.branches x).2.2.2.2.symm) (h.branches x).2.2.1)
  obtain ⟨δ₀, hδ₀, hdef⟩ := h.exists_isDeformation w
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.1 (h.eventually_windowMove w hdim hw hdef)
  have hP : Metric.closedBall (0 : S.doublePoints → ℝ) (min δ₀ (δ / 2)) ⊆
      Metric.closedBall 0 δ₀ := Metric.closedBall_subset_closedBall (min_le_left _ _)
  have hP' : ∀ b ∈ Metric.closedBall (0 : S.doublePoints → ℝ) (min δ₀ (δ / 2)),
      b ∈ Metric.ball 0 δ ∩ Metric.closedBall 0 δ₀ := fun b hb =>
    ⟨lt_of_le_of_lt ((Metric.mem_closedBall.1 hb).trans (min_le_right _ _)) (half_lt_self hδ),
      hP hb⟩
  refine ⟨_, SingularProperLink.windowMove Q β w,
    ⟨Metric.closedBall_mem_nhds _ (lt_min hδ₀ (half_pos hδ)), convex_closedBall _ _,
    fun k => (hdef.smooth k).mono fun z hz =>
      ⟨hdef.subset k z.1 (hP hz.1) z.2 hz.2, mem_univ _, hz.2⟩,
    hdef.centre, fun b hb => hdef.ends b (hP hb), fun b hb => (hδ' (hP' b hb)).1,
    fun b hb => (hδ' (hP' b hb)).2, fun b hb x s hbx hs hsx =>
      ⟨h.windowMove_doublePoint w b hbx hs hsx, ?_⟩,
    fun b x v hb hbd hv s s' hs hs' esx esx' hne =>
      ⟨hdim, h.isPositiveFrame_windowMove w hdim hw b x v hb hbd hv s s' hs hs' esx esx' hne⟩⟩,
    fun b _ i t ht => ?_⟩
  · have ht := ComponentParam.isValid_iff.1 hs
    have hev : ∀ᶠ t in 𝓝[componentDomain s.1] s.2, ∀ y, t ∈ Q y s.1 → y = x :=
      eventually_all.2 fun y => by
        by_cases hy : s.2 ∈ Q y s.1
        · exact Eventually.of_forall fun _ _ =>
            ((h.window y s.1 s.2 ht hy).2.2 x (Or.inr hsx)).symm
        · filter_upwards [nhdsWithin_le_nhds ((h.isClosed y s.1).isOpen_compl.mem_nhds hy)]
            with t ht' h'
          exact absurd h' ht'
    filter_upwards [hev, self_mem_nhdsWithin] with t ht' htd
    exact h.windowMove_still w b htd fun y hy => by rw [ht' y hy, hbx, zero_mul]
  · have hI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    have hev : ∀ᶠ s in 𝓝 t, ∀ y, s ∉ Q y (Sum.inr i) := eventually_all.2 fun y =>
      (h.isClosed y (Sum.inr i)).isOpen_compl.mem_nhds fun hy =>
        (J.isInteriorPoint_iff_not_isBoundaryPoint _).1 (h.window y (Sum.inr i) t hI hy).1
          ((hS.arc_boundary i t hI).2 ht)
    filter_upwards [hev] with s hs
    exact SingularProperLink.IsWindows.windowMove_of_forall_notMem w b hs

omit [FiniteDimensional ℝ E] [IsManifold J ∞ M] [T2Space M] in
/-- The velocity at a parameter depends on the points nearby. -/
theorem velocity_congr_of_eventuallyEq {C C' : Fin c → ℝ → M} {A A' : Fin a → ℝ → M}
    {p : ComponentParam c a} (hp : p.IsValid)
    (h : p.curve C A =ᶠ[𝓝[componentDomain p.1] p.2] p.curve C' A') :
    p.velocity J C A = p.velocity J C' A' := by
  rw [ComponentParam.velocity_eq_mfderivWithin, ComponentParam.velocity_eq_mfderivWithin]
  show (mfderivWithin 𝓘(ℝ) J (p.curve C A) (componentDomain p.1) p.2 (1 : ℝ) : E) =
    (mfderivWithin 𝓘(ℝ) J (p.curve C' A') (componentDomain p.1) p.2 (1 : ℝ) : E)
  rw [h.mfderivWithin_eq (h.eq_of_nhdsWithin (ComponentParam.isValid_iff.1 hp))]
  rfl

/-- The members of a family of components, as curve systems over `ℝ^k`. -/
def pushed {D : Type*} (G : Fin c ⊕ Fin a → (D → ℝ) × ℝ → M) (σ : (Fin k → ℝ) → D → ℝ)
    (u : Fin k → ℝ) : CurveParam a c → M :=
  Sum.elim (fun x => G (Sum.inr x.1) (σ u, x.2))
    fun x => G (Sum.inl x.1) (σ u, (2 * Real.pi)⁻¹ * x.2)

omit [TopologicalSpace M] in
/-- The point of a member at a parameter. -/
theorem pushed_curveParam {D : Type*} (G : Fin c ⊕ Fin a → (D → ℝ) × ℝ → M)
    (σ : (Fin k → ℝ) → D → ℝ) (u : Fin k → ℝ) {p : ComponentParam c a} (hp : p.IsValid) :
    pushed G σ u (curveParam p) = G p.1 (σ u, p.2) := by
  obtain ⟨j | i, t⟩ := p
  · simp only [pushed, curveParam, Sum.elim_inr]
    rw [inv_mul_cancel_left₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0)]
  · have ht : t ∈ Icc (0 : ℝ) 1 := hp
    simp [pushed, curveParam, projIcc_of_mem _ ht]

/-- The amounts by which the branches are pushed apart at the double points: small, smooth in the
coordinates and zero exactly where these are. -/
def amount {D : Type*} (e : Fin k ≃ D) (κ : ℝ) (u : Fin k → ℝ) (x : D) : ℝ :=
  κ * Real.arctan (u (e.symm x))

omit [T2Space M] in
/-- The branches of a separated singular link make an unfolding. -/
theorem isUnfolding_pushed {S : SingularProperLink J M c a} {o : Manifold.Orientation J M}
    {P : Set (S.doublePoints → ℝ)} {G : Fin c ⊕ Fin a → (S.doublePoints → ℝ) × ℝ → M}
    (hG : S.IsSeparation o.toOther P G)
    (hstill : ∀ b ∈ P, ∀ i, ∀ t ∈ ({0, 1} : Set ℝ), ∀ᶠ s in 𝓝 t,
      G (Sum.inr i) (b, s) = S.arc i s)
    (hf : ∀ i, ∀ t : Icc (0 : ℝ) 1, ((t : ℝ) = 0 ∨ (t : ℝ) = 1) → ∃ f : M → ℝ,
      ContMDiff J 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x ∈ J.boundary M, f x = 0) ∧
        mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s : Icc (0 : ℝ) 1 => f (S.arc i s)) t ≠ 0)
    (e : Fin k ≃ S.doublePoints) {κ : ℝ} (hκ : 0 < κ) (hP : ∀ u, amount e κ u ∈ P)
    (p q : Fin k → ComponentParam c a)
    (hpq : ∀ l, (p l).IsValid ∧ (q l).IsValid ∧ ¬(p l).IsSame (q l) ∧
      (p l).point S.circle S.arc = e l ∧ (q l).point S.circle S.arc = e l) :
    IsUnfolding o (pushed G (amount e κ)) (fun l => curveParam (p l))
      fun l => curveParam (q l) := by
  have hσ : ContDiff ℝ ∞ (amount e κ) := contDiff_pi.2 fun x =>
    contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_apply ℝ ℝ (e.symm x)))
  have hσ0 : ∀ u l, amount e κ u (e l) = 0 ↔ u l = 0 := fun u l => by
    simp [amount, hκ.ne', Real.arctan_eq_zero_iff]
  have harc : ∀ i : Fin a, ContMDiff (𝓘(ℝ, Fin k → ℝ).prod (𝓡∂ 1)) J ∞
      fun z : (Fin k → ℝ) × Icc (0 : ℝ) 1 => pushed G (amount e κ) z.1 (Sum.inl (i, z.2)) :=
    fun i => (hG.smooth (Sum.inr i)).comp_contMDiff
      ((hσ.contMDiff.comp contMDiff_fst).prodMk_space (contMDiff_subtypeVal_Icc.comp contMDiff_snd))
      fun z => ⟨hP z.1, z.2.2⟩
  have hcirc : ∀ j : Fin c, ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) J ∞
      fun z : (Fin k → ℝ) × ℝ => pushed G (amount e κ) z.1 (Sum.inr (j, z.2)) :=
    fun j => (hG.smooth (Sum.inl j)).comp_contMDiff
      ((hσ.contMDiff.comp contMDiff_fst).prodMk_space
        ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_snd))
      fun z => ⟨hP z.1, mem_univ _⟩
  have hcurve : ∀ u, ∀ r : ComponentParam c a,
      r.curve (circleOf (pushed G (amount e κ) u)) (arcOf (pushed G (amount e κ) u))
        =ᶠ[𝓝[componentDomain r.1] r.2] fun t => G r.1 (amount e κ u, t) := fun u r => by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h1 := pushed_curveParam G (amount e κ) u (p := (r.1, t)) (ComponentParam.isValid_iff.2 ht)
    rw [← point_circleOf_arcOf (pushed G (amount e κ) u)] at h1
    exact h1
  have hvel : ∀ u, ∀ r : ComponentParam c a, r.IsValid →
      speed r • Clasper.velocity J (pushed G (amount e κ) u) (curveParam r) =
        r.velocity J (fun j t => G (Sum.inl j) (amount e κ u, t))
          fun i t => G (Sum.inr i) (amount e κ u, t) := fun u r hr => by
    rw [← velocity_circleOf_arcOf
      (fun j => (hcirc j).comp (contMDiff_const.prodMk contMDiff_id)) hr]
    refine velocity_congr_of_eventuallyEq hr ((hcurve u r).trans (Eventually.of_forall fun t => ?_))
    rw [componentParam_curve_split]
  -- the parameters of a double point
  have hcls : ∀ l (r : ComponentParam c a), r.IsValid → r.point S.circle S.arc = e l →
      r.IsSame (p l) ∨ r.IsSame (q l) := fun l r hr erx => by
    obtain ⟨hp, hq, hne, hpx, hqx⟩ := hpq l
    rcases S.eq_or_eq (p l) (q l) r hp hq hr (hpx.trans hqx.symm) (hpx.trans erx.symm)
      with h | h | h
    · exact absurd h hne
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  have hdouble : ∀ u l, u l = 0 → ∀ r : ComponentParam c a, r.IsValid →
      r.point S.circle S.arc = e l → G r.1 (amount e κ u, r.2) = e l := fun u l hl r hr erx =>
    (hG.eventuallyEq _ (hP u) (e l) r ((hσ0 u l).2 hl) hr erx).1
  refine ⟨harc, hcirc, fun u => ⟨fun x => ?_, ⟨fun i t => ?_, fun i t ht => ?_, fun j s => ?_⟩,
    fun i => ⟨?_, ?_⟩, fun x y => ?_, fun l hl => ?_⟩⟩
  · obtain ⟨r, hr, rfl⟩ := exists_curveParam_eq x
    intro h0
    have h1 := hvel u r hr
    rw [h0, smul_zero] at h1
    obtain ⟨j | i, t⟩ := r
    · exact (hG.immersion _ (hP u)).circle_velocity j t h1.symm
    · exact (hG.immersion _ (hP u)).arc_velocity i t hr h1.symm
  · exact (hG.immersion _ (hP u)).arc_boundary i t t.2
  · obtain ⟨f, hfs, hf0, hne⟩ := hf i t ht
    refine ⟨f, hfs, hf0, ?_⟩
    have h1 : (fun s : Icc (0 : ℝ) 1 => f (pushed G (amount e κ) u (Sum.inl (i, s)))) =ᶠ[𝓝 t]
        fun s => f (S.arc i s) :=
      (continuous_subtype_val.continuousAt.eventually (hstill _ (hP u) i t ht)).mono
        fun s hs => congrArg f hs
    exact fun h0 => hne (h1.symm.mfderiv_eq.trans h0)
  · exact (hG.immersion _ (hP u)).circle_interior j _
  · exact (hG.ends _ (hP u) i 0 (by simp)).trans (hG.ends _ (hP 0) i 0 (by simp)).symm
  · exact (hG.ends _ (hP u) i 1 (by simp)).trans (hG.ends _ (hP 0) i 1 (by simp)).symm
  · obtain ⟨r, hr, rfl⟩ := exists_curveParam_eq x
    obtain ⟨r', hr', rfl⟩ := exists_curveParam_eq y
    rw [pushed_curveParam _ _ _ hr, pushed_curveParam _ _ _ hr', sameParam_curveParam_iff hr hr']
    have hiff : ∀ l, (Clasper.SameParam (curveParam r) (curveParam (p l)) ↔ r.IsSame (p l)) ∧
        (Clasper.SameParam (curveParam r) (curveParam (q l)) ↔ r.IsSame (q l)) ∧
        (Clasper.SameParam (curveParam r') (curveParam (p l)) ↔ r'.IsSame (p l)) ∧
        (Clasper.SameParam (curveParam r') (curveParam (q l)) ↔ r'.IsSame (q l)) := fun l =>
      ⟨sameParam_curveParam_iff hr (hpq l).1, sameParam_curveParam_iff hr (hpq l).2.1,
        sameParam_curveParam_iff hr' (hpq l).1, sameParam_curveParam_iff hr' (hpq l).2.1⟩
    simp only [hiff]
    constructor
    · intro h
      rcases hG.coincide _ (hP u) r r' hr hr' h with h | ⟨x, hx, hrx, hrx'⟩
      · exact Or.inl h
      obtain ⟨l, rfl⟩ := e.surjective x
      rcases hcls l r hr hrx with h1 | h1 <;> rcases hcls l r' hr' hrx' with h2 | h2
      · exact Or.inl (h1.trans h2.symm)
      · exact Or.inr ⟨l, (hσ0 u l).1 hx, Or.inl ⟨h1, h2⟩⟩
      · exact Or.inr ⟨l, (hσ0 u l).1 hx, Or.inr ⟨h1, h2⟩⟩
      · exact Or.inl (h1.trans h2.symm)
    · have hpt : ∀ {r r' : ComponentParam c a}, r.IsSame r' →
          r.point S.circle S.arc = r'.point S.circle S.arc := fun h =>
        h.point_eq S.isProperImmersionFamily.circle_periodic
      rintro (h | ⟨l, hl, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩)
      · have := h.point_eq (arc := fun i t => G (Sum.inr i) (amount e κ u, t))
          (hG.immersion _ (hP u)).circle_periodic
        simpa only [ComponentParam.point, componentParam_curve_split] using this
      · exact (hdouble u l hl r hr ((hpt h1).trans (hpq l).2.2.2.1)).trans
          (hdouble u l hl r' hr' ((hpt h2).trans (hpq l).2.2.2.2)).symm
      · exact (hdouble u l hl r hr ((hpt h1).trans (hpq l).2.2.2.2)).trans
          (hdouble u l hl r' hr' ((hpt h2).trans (hpq l).2.2.2.1)).symm
  · obtain ⟨hp, hq, hne, hpx, hqx⟩ := hpq l
    -- the velocities are those of the singular link
    have hv : ∀ r : ComponentParam c a, r.IsValid → r.point S.circle S.arc = e l →
        Clasper.velocity J (pushed G (amount e κ) u) (curveParam r) =
          (speed r)⁻¹ • r.velocity J S.circle S.arc := fun r hr hrx => by
      rw [eq_inv_smul_iff₀ (speed_pos r).ne', hvel u r hr]
      refine velocity_congr_of_eventuallyEq hr (EventuallyEq.trans
        (Eventually.of_forall fun t => ?_)
        (hG.eventuallyEq _ (hP u) (e l) r ((hσ0 u l).2 hl) hr hrx).2)
      rw [componentParam_curve_split]
    -- the drift is the rate at which the branches are pushed
    have hd : ∀ r : ComponentParam c a, r.IsValid →
        Clasper.drift J (pushed G (amount e κ)) u l (curveParam r) =
          velocityWithin J (fun s => G r.1 (amount e κ (Function.update u l s), r.2)) univ 0 :=
      fun r hr => by
        have h1 : (fun s => pushed G (amount e κ) (Function.update u l s) (curveParam r)) =
            fun s => G r.1 (amount e κ (Function.update u l s), r.2) :=
          funext fun s => pushed_curveParam _ _ _ hr
        rw [velocityWithin_univ, Clasper.drift, h1, hl]
        rfl
    have hu : Function.update u l 0 = u := by rw [← hl, Function.update_eq_self]
    obtain ⟨h3, hpos⟩ := hG.positive (fun s => amount e κ (Function.update u l s)) (e l) κ
      ((hσ0 _ l).2 (by simp)) (by
        have h1 : HasDerivAt (fun s : ℝ => κ * Real.arctan s) κ 0 := by
          simpa using (Real.hasDerivAt_arctan 0).const_mul κ
        simpa [amount] using h1) hκ.ne' (p l) (q l) hp hq hpx hqx hne
    rw [if_pos hκ] at hpos
    refine isPositiveFrame_iff.2 ⟨h3, ?_⟩
    rw [pushed_curveParam _ _ _ hp, hdouble u l hl _ hp hpx, hv _ hp hpx, hv _ hq hqx, hd _ hp,
      hd _ hq]
    exact isPositiveFrame_smul_smul (inv_pos.2 (speed_pos _)) (inv_pos.2 (speed_pos _)) hpos

/-- **Every singular link is the centre of an official unfolding**, provided that its links are
official links and, if it has double points, that the manifold has dimension three. -/
theorem exists_isUnfolding (S : SingularProperLink J M c a) (o : Manifold.Orientation J M)
    (hdim : S.doublePoints.Nonempty → finrank ℝ E = 3)
    (hJ : ∀ L : ProperLink J M c a, ∃ (P : Fin a × Bool → M) (γ : Clasper.Link J M P c),
      Links.ProperLink.IsSame γ L) :
    ∃ (F : (Fin S.doublePoints.card → ℝ) → CurveParam a c → M)
      (A B : Fin S.doublePoints.card → CurveParam a c), IsUnfolding o F A B ∧
        (∀ j t, circleOf (F 0) j t = S.circle j t) ∧
        ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, arcOf (F 0) i t = S.arc i t := by
  classical
  obtain ⟨P, G, hG, hstill⟩ := exists_separation_still S o.toOther hdim
  obtain ⟨δ, hδ, hδP⟩ := Metric.mem_nhds_iff.1 hG.mem_nhds
  set e : Fin S.doublePoints.card ≃ S.doublePoints := S.doublePoints.equivFin.symm
  have hκ : 0 < δ / 2 := half_pos hδ
  have hP : ∀ u, amount e (δ / 2) u ∈ P := fun u => hδP (by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro x
    have h1 : |Real.arctan (u (e.symm x))| < 2 := by
      rw [abs_lt]
      have := Real.pi_lt_four
      constructor <;> linarith [Real.neg_pi_div_two_lt_arctan (u (e.symm x)),
        Real.arctan_lt_pi_div_two (u (e.symm x))]
    rw [Real.dist_eq, Pi.zero_apply, sub_zero, amount, abs_mul, abs_of_pos hκ]
    nlinarith)
  -- a member that is a link gives functions that change along the arcs at their ends
  have hf : ∀ i, ∀ t : Icc (0 : ℝ) 1, ((t : ℝ) = 0 ∨ (t : ℝ) = 1) → ∃ f : M → ℝ,
      ContMDiff J 𝓘(ℝ, ℝ) ∞ f ∧ (∀ x ∈ J.boundary M, f x = 0) ∧
        mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun s : Icc (0 : ℝ) 1 => f (S.arc i s)) t ≠ 0 := by
    set b := amount e (δ / 2) fun _ => 1
    have hb : ∀ x, b x ≠ 0 := fun x => by
      simp only [b, amount]
      exact mul_ne_zero hκ.ne' (by simp)
    have hL : IsProperLinkFamily J (fun j t => G (Sum.inl j) (b, t))
        fun i t => G (Sum.inr i) (b, t) :=
      isProperLinkFamily_of_forall_isSame (hG.immersion b (hP _)) fun p q hp hq h => by
        simp only [ComponentParam.point, componentParam_curve_split] at h
        rcases hG.coincide b (hP _) p q hp hq h with h | ⟨x, hx, -⟩
        · exact h
        · exact absurd hx (hb x)
    obtain ⟨P', γ, hγ⟩ := hJ ⟨_, _, hL⟩
    intro i t ht
    obtain ⟨f, hfs, hf0, hne⟩ := γ.arc_transverse' i t ht
    refine ⟨f, hfs, hf0, fun h0 => hne ?_⟩
    have h1 : (fun s : Icc (0 : ℝ) 1 => f (γ.arc i s)) =ᶠ[𝓝 t] fun s => f (S.arc i s) :=
      (continuous_subtype_val.continuousAt.eventually (hstill b (hP _) i t ht)).mono
        fun s hs => congrArg f ((hγ.arc i s).symm.trans hs)
    exact h1.mfderiv_eq.trans h0
  choose p q hp hq hne hpx hqx using S.exists_branches
  refine ⟨_, _, _, isUnfolding_pushed hG hstill hf e hκ hP (fun l => p (e l)) (fun l => q (e l))
    fun l => ⟨hp _, hq _, hne _, hpx _, hqx _⟩, fun j t => ?_, fun i t ht => ?_⟩
  all_goals
    have h0 : amount e (δ / 2) 0 = 0 := funext fun x => by simp [amount]
  · have h1 := pushed_curveParam G (amount e (δ / 2)) 0 (p := (Sum.inl j, t)) trivial
    rw [h0] at h1
    exact h1.trans (hG.centre (Sum.inl j, t) trivial)
  · have h1 := pushed_curveParam G (amount e (δ / 2)) 0 (p := (Sum.inr i, t)) ht
    rw [h0] at h1
    exact h1.trans (hG.centre (Sum.inr i, t) ht)

end Published2.Links.Vassiliev
