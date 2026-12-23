import Canon.Lemmas.FloerTheory.GradingAgreement.DualSpan
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Triple
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.TwistTransvection.Twist
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Translates

/-!
# Twisted dual systems

Let each circle of a system `d` meet only its partner in the system `a`, once and transversally.
A power of the Dehn twist in a collar beside a circle of `a` fixes every circle of `a` pointwise
and moves only the partner of that circle.  So it gives again a system of attaching circles dual
to `a`, and the winding of the moved circle changes by any chosen multiple of that of the circle
of `a`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.exists_twistPower`: the powers of the twist
  of an embedded annulus on maps to the circle.
* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.exists_twisted_system`: the twisted system.
  -/

open scoped Manifold ContDiff Topology Real

open Set Function Filter Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery Surface FurtherProofs.DInvariant.Surface

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.GradingAgreement

open _root_.FloerTheory.GradingAgreement

open FurtherProofs.DInvariant

open FloerAnalysis.Isotopy (IsBand)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The height in a band of the level `t` of its annulus: the core of the band is the level
`7 / 24`. -/
def bandHeight (t : ℝ) : ℝ := (t - 7 / 24) * (6 / 5)

theorem abs_bandHeight_lt (t : Icc (0 : ℝ) 1) : |bandHeight t| < 1 :=
  abs_lt.2 ⟨by rw [bandHeight]; linarith [t.2.1], by rw [bandHeight]; linarith [t.2.2]⟩

/-- The annulus in a band, the levels of which are the circles of the band. -/
def bandAnnulus (G : ℝ × ℝ → S) (p : Circle × Icc (0 : ℝ) 1) : S :=
  Manifold.circleDescent (fun s => G (s, bandHeight p.2)) p.1

section Band

variable {G : ℝ × ℝ → S} (hG : IsBand G)

include hG

omit [RiemannSurface S] in
/-- The annulus in band coordinates. -/
theorem bandAnnulus_exp (s : ℝ) (t : Icc (0 : ℝ) 1) :
    bandAnnulus G (Circle.exp s, t) = G (s, bandHeight t) :=
  Manifold.circleDescent_exp (fun u => hG.periodic u _) s

omit [RiemannSurface S] in
/-- Near a point the annulus is the band after a section of the angle. -/
theorem bandAnnulus_eq (z : Circle) :
    bandAnnulus G = fun p => G (Manifold.circleSection z p.1, bandHeight p.2) :=
  funext fun p => congrFun
    (Manifold.circleDescent_eq_comp_circleSection (fun u => hG.periodic u _) z) p.1

omit [RiemannSurface S] in
/-- The annulus is smooth. -/
theorem contMDiff_bandAnnulus :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ (bandAnnulus G) := fun p => by
  rw [bandAnnulus_eq hG p.1]
  have hh : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      fun q : Circle × Icc (0 : ℝ) 1 => bandHeight q.2 :=
    ((contDiff_id.sub contDiff_const).mul contDiff_const).contMDiff.comp
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  exact (hG.contMDiff _).comp p
    (((Manifold.contMDiffAt_circleSection p.1).comp p contMDiffAt_fst).prodMk_space (hh p))

omit [RiemannSurface S] in
/-- The annulus is injective. -/
theorem injective_bandAnnulus : Injective (bandAnnulus G) := by
  rintro ⟨z, t⟩ ⟨z', t'⟩ h
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  obtain ⟨s', rfl⟩ := Circle.exp_surjective z'
  rw [bandAnnulus_exp hG, bandAnnulus_exp hG] at h
  obtain ⟨h2, k, hk⟩ := hG.injective _ _ (abs_bandHeight_lt t) (abs_bandHeight_lt t') h
  simp only [bandHeight] at h2
  exact Prod.ext (Circle.exp_eq_exp.2 ⟨k, by simp only at hk; linarith⟩)
    (Subtype.ext (by linarith))

omit [RiemannSurface S] in
/-- The annulus has invertible differential. -/
theorem bijective_mfderiv_bandAnnulus (p : Circle × Icc (0 : ℝ) 1) :
    Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) (bandAnnulus G) p) := by
  set sec := Manifold.circleSection p.1
  set hgt : Icc (0 : ℝ) 1 → ℝ := fun t => bandHeight t
  have hsec : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) sec p.1 :=
    (Manifold.contMDiffAt_circleSection (n := 1) p.1).mdifferentiableAt one_ne_zero
  have hsi : Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) sec p.1) := by
    have h := mfderiv_comp p.1 ((contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero) hsec
    rw [show Circle.exp ∘ sec = id from funext (Manifold.circleExp_circleSection p.1),
      mfderiv_id] at h
    exact fun v w hvw => (DFunLike.congr_fun h v).trans
      ((congrArg _ hvw).trans (DFunLike.congr_fun h w).symm)
  have hd : HasDerivAt bandHeight (1 * (6 / 5)) (p.2 : ℝ) :=
    ((hasDerivAt_id (p.2 : ℝ)).sub_const (7 / 24)).mul_const (6 / 5)
  have hv : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p.2 :=
    (contMDiff_subtypeVal_Icc (n := 1) p.2).mdifferentiableAt one_ne_zero
  have hh : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) hgt p.2 :=
    hd.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp p.2 hv
  have hhi : Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) hgt p.2) := by
    rw [show hgt = bandHeight ∘ Subtype.val from rfl,
      mfderiv_comp p.2 hd.hasFDerivAt.hasMFDerivAt.mdifferentiableAt hv,
      hd.hasFDerivAt.hasMFDerivAt.mfderiv]
    exact fun v w hvw => Manifold.injective_mfderiv_subtypeVal_Icc p.2
      (smul_left_injective ℝ (show (1 * (6 / 5) : ℝ) ≠ 0 by norm_num) hvw)
  set ψ : Circle × Icc (0 : ℝ) 1 → ℝ × ℝ := fun q => (sec q.1, hgt q.2)
  have hψ₁ := hsec.hasMFDerivAt.comp p (hasMFDerivAt_fst (I := 𝓡 1) (I' := 𝓡∂ 1) p)
  have hψ₂ := hh.hasMFDerivAt.comp p (hasMFDerivAt_snd (I := 𝓡 1) (I' := 𝓡∂ 1) p)
  have hψ : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) ψ p :=
    hψ₁.mdifferentiableAt.prodMk_space hψ₂.mdifferentiableAt
  have hψi : Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℝ) ψ p) := fun v w hvw => by
    have e₁ := hasMFDerivAt_unique
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasMFDerivAt.comp p hψ.hasMFDerivAt) hψ₁
    have e₂ := hasMFDerivAt_unique
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasMFDerivAt.comp p hψ.hasMFDerivAt) hψ₂
    refine Prod.ext (hsi ?_) (hhi ?_)
    · exact (DFunLike.congr_fun e₁ v).symm.trans
        ((congrArg Prod.fst hvw).trans (DFunLike.congr_fun e₁ w))
    · exact (DFunLike.congr_fun e₂ v).symm.trans
        ((congrArg Prod.snd hvw).trans (DFunLike.congr_fun e₂ w))
  have hinj : Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) (bandAnnulus G) p) := by
    rw [show bandAnnulus G = G ∘ ψ from bandAnnulus_eq hG p.1,
      mfderiv_comp p (hG.contMDiff.mdifferentiableAt (by simp)) hψ]
    exact (hG.bandDeriv_injective (abs_bandHeight_lt p.2)).comp hψi
  refine ⟨hinj, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (show EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ from
      mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) (bandAnnulus G) p).toLinearMap)
    (by simp [Complex.finrank_real_complex])).1 hinj

end Band

/-- **Powers of the twist of an embedded annulus.**  They are diffeomorphisms, the identity off
the middle third, and add the multiples of the class of the dual map by the degree on the
core. -/
theorem exists_twistPower {e : C(Circle × Icc (0 : ℝ) 1, S)}
    (he : Topology.IsEmbedding e) (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ e)
    (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) e p)) {D : C(S, Circle)}
    (hD : ∀ p, D (e p) = Circle.exp (2 * π * AnnulusTwist.profile p.2))
    (hDo : ∀ x, x ∉ range e → D x = 1) (k : ℤ) :
    ∃ F : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ x, x ∉ e '' {p | 1 / 3 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 / 3} → F x = x) ∧
        ∀ u : C(S, Circle), cls (u.comp ⟨F, F.continuous⟩) =
          cls u + (k * degree (core e) (cls u)) • cls D := by
  set K := {p : Circle × Icc (0 : ℝ) 1 | 1 / 3 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 / 3}
  have hval : Continuous fun p : Circle × Icc (0 : ℝ) 1 => (p.2 : ℝ) := by fun_prop
  have hKc : IsCompact K :=
    ((isClosed_le continuous_const hval).inter (isClosed_le hval continuous_const)).isCompact
  have hint : ∀ p ∈ K, ((𝓡 1).prod (𝓡∂ 1)).IsInteriorPoint p := fun p hp =>
    AnnulusExtension.isInteriorPoint_annulus (lt_of_lt_of_le (by norm_num) hp.1)
        (hp.2.trans_lt (by norm_num))
  have hid : ∀ (l : ℤ) p, p ∉ K → AnnulusTwist.twist (l : ℝ) p = p := fun l p hp => by
    rw [AnnulusTwist.twist_apply]
    refine Prod.ext ?_ rfl
    rcases le_or_gt (1 / 3) (p.2 : ℝ) with h | h
    · rw [AnnulusTwist.profile_of_ge (le_of_not_ge fun h' => hp ⟨h, h'⟩), mul_one,
        show 2 * π * (l : ℝ) = l * (2 * π) from mul_comm _ _, Circle.exp_int_mul_two_pi, mul_one]
    · rw [AnnulusTwist.profile_of_le h.le, mul_zero, Circle.exp_zero, mul_one]
  have hcm : ∀ l : ℤ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (AnnulusExtension.extend e (AnnulusTwist.twist (l : ℝ))) := fun l =>
    (AnnulusExtension.contMDiff_extend_joint he.injective hsm hKc hint (fun p _ => hbij p)
      (Φ := fun _ => AnnulusTwist.twist (l : ℝ))
      ((AnnulusTwist.contMDiff_twist _).comp contMDiff_snd) fun _ => hid l).comp
        ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
  let T : ℤ → C(S, S) := fun l => ⟨_, (hcm l).continuous⟩
  have hT : ∀ l p, T l (e p) = e (AnnulusTwist.twist (l : ℝ) p) := fun l p =>
    AnnulusExtension.extend_apply he.injective _ p
  have hTo : ∀ l x, x ∉ range e → T l x = x := fun l x hx =>
    AnnulusExtension.extend_of_notMem _ hx
  have hadd : ∀ l l' x, T (l + l') x = T l (T l' x) := fun l l' x => by
    by_cases hx : x ∈ range e
    · obtain ⟨p, rfl⟩ := hx
      rw [hT, hT, hT, Int.cast_add, AnnulusTwist.twist_add, Homeomorph.mul_apply]
    · rw [hTo _ _ hx, hTo _ _ hx, hTo _ _ hx]
  have hzero : ∀ x, T 0 x = x := fun x => by
    by_cases hx : x ∈ range e
    · obtain ⟨p, rfl⟩ := hx
      rw [hT, Int.cast_zero, AnnulusTwist.twist_zero, Homeomorph.one_apply]
    · exact hTo _ _ hx
  let F : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S :=
    { toFun := T k
      invFun := T (-k)
      left_inv := fun x => by rw [← hadd, neg_add_cancel, hzero]
      right_inv := fun x => by rw [← hadd, add_neg_cancel, hzero]
      contMDiff_toFun := hcm k
      contMDiff_invFun := hcm (-k) }
  refine ⟨F, fun x hx => AnnulusExtension.extend_of_notMem_image he.injective (hid k) hx,
    fun u => ?_⟩
  set m := degree (core e)
  have hm : m (cls D) = 0 := by
    rw [degree_cls, show D.comp (core e) =
      ContinuousMap.const Circle (Circle.exp (2 * π * AnnulusTwist.profile (1 / 2))) from
        ContinuousMap.ext fun z => hD _, Circle.degree_const]
  have h1 : ∀ v : C(S, Circle), cls (v.comp (T 1)) = cls v + m (cls v) • cls D := fun v =>
    cls_comp_twist he hsm hbij (fun p => by rw [hT, Int.cast_one]) (hTo 1) hD hDo v
  have hstep : ∀ (v : C(S, Circle)) (l l' : ℤ),
      v.comp (T (l + l')) = (v.comp (T l)).comp (T l') := fun v l l' =>
    ContinuousMap.ext fun x => congrArg v (hadd l l' x)
  change cls (u.comp (T k)) = _
  induction k using Int.induction_on generalizing u with
  | zero =>
    rw [show u.comp (T 0) = u from ContinuousMap.ext fun x => congrArg u (hzero x)]
    simp
  | succ l ih =>
    rw [add_comm, hstep, ih, h1, map_add, map_zsmul, hm, smul_zero, add_zero]
    module
  | pred l ih =>
    have hw : cls (u.comp (T (-1))) + m (cls (u.comp (T (-1)))) • cls D = cls u := by
      rw [← h1, ← hstep, show u.comp (T (-1 + 1)) = u from
        ContinuousMap.ext fun x => congrArg u (by rw [neg_add_cancel, hzero])]
    have hmw : m (cls (u.comp (T (-1)))) = m (cls u) := by
      conv_rhs => rw [← hw, map_add, map_zsmul, hm, smul_zero, add_zero]
    rw [show -(l : ℤ) - 1 = -1 + -l by ring, hstep, ih, hmw]
    rw [eq_sub_of_add_eq hw, hmw]
    module

omit [RiemannSurface S] in
/-- A diffeomorphism that is the identity near the first of two dual systems carries the second
to a dual system. -/
theorem IsDualPair.map_right {g : ℕ} {a d : Fin g → Circle → S} (h : IsDualPair a d)
    (hd : ∀ j, Continuous (d j)) (F : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) {W : Set S} (hW : IsOpen W)
    (ha : ∀ i, range (a i) ⊆ W) (hF : ∀ x ∈ W, F x = x) :
    IsDualPair a fun j => F ∘ d j := by
  have key : ∀ i j s t, a i s = F (d j t) → a i s = d j t := fun i j s t e => by
    rw [← hF _ (ha i (mem_range_self s))] at e
    exact F.injective e
  refine ⟨fun i j hij => disjoint_left.2 ?_, fun i => ?_, fun i j s t e => ?_⟩
  · rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    exact disjoint_left.1 (h.disjoint i j hij) (mem_range_self s)
      ⟨t, (key i j s t ht.symm).symm⟩
  · obtain ⟨p, hp⟩ := h.meet_once i
    refine ⟨p, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨⟨s, rfl⟩, t, ht⟩
      exact hp.subset ⟨mem_range_self s, t, (key i i s t ht.symm).symm⟩
    · rintro x (rfl : x = p)
      obtain ⟨⟨s, hs⟩, t, ht⟩ := hp.superset rfl
      refine ⟨⟨s, hs⟩, t, ?_⟩
      show F (d i t) = _
      rw [ht]
      exact hF _ (hs ▸ ha i (mem_range_self s))
  · have e' := key i j s t e
    have hev : ∀ᶠ u in 𝓝 t, F (d j u) = d j u :=
      mem_of_superset ((hd j).continuousAt.preimage_mem_nhds
        (hW.mem_nhds (e' ▸ ha i (mem_range_self s)))) fun u hu => hF _ hu
    have hv : velocity (F ∘ d j) t = velocity (d j) t := by
      unfold velocity
      refine EventuallyEq.deriv_eq ?_
      have hc : Tendsto (fun θ : ℝ => t * Circle.exp θ) (𝓝 0) (𝓝 t) :=
        (continuous_const.mul Circle.exp.continuous).tendsto' 0 t (by simp)
      filter_upwards [hc.eventually hev] with θ hθ
      simp only [comp_apply, hev.self_of_nhds, hθ]
    show crossingSign (a i) (F ∘ d j) s t ≠ 0
    have h0 := h.transverse i j s t e'
    rwa [crossingSign, hv, ← crossingSign]

/-- A diffeomorphism that fixes the basepoint carries attaching families to attaching
families. -/
theorem isAttachingFamily_diffeomorph_comp {g : ℕ} {d : Fin g → Circle → S} {z : S}
    (hd : IsAttachingFamily d z) (F : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (hz : F z = z) :
    IsAttachingFamily (fun j => F ∘ d j) z := by
  have e : Manifold3.circleSet (fun j => F ∘ d j) = F '' Manifold3.circleSet d := by
    simp only [Manifold3.circleSet, image_iUnion, range_comp]
  refine ⟨fun j => (hd.1 j).diffeomorph_comp F, fun i j hij => ?_, ?_, ?_⟩
  · show Disjoint (range (F ∘ d i)) (range (F ∘ d j))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective F.injective (hd.2.1 hij)
  · rw [e]
    convert hd.2.2.1.image F F.continuous.continuousOn using 1
    exact (image_compl_eq F.toEquiv.bijective).symm
  · rw [e, ← hz]
    exact fun ⟨y, hy, hy'⟩ => hd.2.2.2 (F.injective hy' ▸ hy)

variable [CompactSpace S] {g : ℕ} {a d : Fin g → Circle → S} {z : S}

/-- **One twist.**  The circle with number `i` can be twisted any number of times along its
partner, the others staying as they are. -/
theorem exists_twisted_circle (ha : IsAttachingFamily a z) (hd : IsAttachingFamily d z)
    (h : IsDualPair a d) (i : Fin g) (M : ℤ) :
    ∃ d', IsAttachingFamily d' z ∧ IsDualPair a d' ∧ (∀ j, j ≠ i → d' j = d j) ∧
      ∀ (γ δ α : C(Circle, S)), ⇑γ = d' i → ⇑δ = d i → ⇑α = a i → ∀ u : C(S, Circle),
        Circle.degree (u.comp γ) =
          Circle.degree (u.comp δ) + M * Circle.degree (u.comp α) := by
  have haf := ha.isCurveFamily
  have hdf := hd.isCurveFamily
  set K : Set S := {z} ∪ ((⋃ j ∈ {j | j ≠ i}, range (a j)) ∪ ⋃ j ∈ {j | j ≠ i}, range (d j))
  have hK : IsClosed K := isClosed_singleton.union
    (((Set.toFinite _).isClosed_biUnion fun j _ =>
      (isCompact_range (haf.continuous j)).isClosed).union
      ((Set.toFinite _).isClosed_biUnion fun j _ =>
        (isCompact_range (hdf.continuous j)).isClosed))
  set γ : ℝ → S := fun θ => a i (Circle.exp θ) with hγ
  have hdis : Disjoint (range γ) K := by
    rw [show range γ = range (a i) from Circle.exp_surjective.range_comp (a i)]
    simp only [K, disjoint_union_right, disjoint_iUnion_right, disjoint_singleton_right]
    exact ⟨fun hz => ha.2.2.2 (mem_iUnion.2 ⟨i, hz⟩), fun j hj => haf.disjoint (Ne.symm hj),
      fun j hj => h.disjoint i j (Ne.symm hj)⟩
  obtain ⟨G, hG, hG0, hGK, -⟩ := Isotopy.exists_isBand (n := Unit) (γ := fun _ => γ)
    (fun _ => (ha.1 i).contMDiff.comp contMDiff_circleExp)
    (fun _ θ => by simp only [hγ, Circle.periodic_exp θ])
    (fun _ s => by
      rw [RegionIndex.curveVelocity_comp_exp (haf.contMDiff i)]
      exact haf.velocity_ne_zero i _)
    (fun _ s t e => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (haf.injective i e)
      exact ⟨m, sub_eq_iff_eq_add'.2 hm⟩)
    (fun x y e => absurd (Subsingleton.elim x y) e) hK (fun _ => hdis)
  replace hG := hG ()
  replace hGK := hGK ()
  have hsm := contMDiff_bandAnnulus hG
  have hbij := bijective_mfderiv_bandAnnulus hG
  let e : C(Circle × Icc (0 : ℝ) 1, S) := ⟨_, hsm.continuous⟩
  have he : Topology.IsEmbedding e :=
    (hsm.continuous.isClosedEmbedding (injective_bandAnnulus hG)).isEmbedding
  have heK : ∀ p, e p ∉ K := fun p => by
    obtain ⟨s, hs⟩ := Circle.exp_surjective p.1
    have := bandAnnulus_exp hG s p.2
    rw [hs] at this
    show bandAnnulus (G ()) p ∉ K
    rw [this]
    exact hGK _ (abs_bandHeight_lt p.2)
  obtain ⟨D, hD, hDo⟩ := exists_dualMap he hsm hbij
  let αc : C(Circle, S) := ⟨a i, haf.continuous i⟩
  let δc : C(Circle, S) := ⟨d i, hdf.continuous i⟩
  -- the dual map winds once along the partner
  let φ : ℝ → ℝ := fun t =>
    2 * π * (AnnulusTwist.profile t - min 1 (max 0 (2 * bandHeight t)))
  have hnull : cls D + cls (collarMap hG) = 0 := by
    classical
    rw [← cls_mul, cls_eq_zero_iff]
    let H : S → ℝ := fun x => if hx : x ∈ range e then φ hx.choose.2 else 0
    have hH : ∀ p, H (e p) = φ p.2 := fun p => by
      simp only [H, dif_pos (mem_range_self p), he.injective (mem_range_self p).choose_spec]
    have hHc : Continuous H := by
      refine continuous_of_annulus he hsm hbij (z₀ := 0) ?_ fun x hx => ?_
      · simp only [hH, φ, bandHeight]
        have := AnnulusTwist.contDiff_profile.continuous
        fun_prop
      · by_cases hxr : x ∈ range e
        · obtain ⟨p, rfl⟩ := hxr
          rw [hH]
          rcases le_or_gt (p.2 : ℝ) (1 / 4) with hp | hp
          · simp only [φ, AnnulusTwist.profile_of_le (hp.trans (by norm_num)), bandHeight]
            rw [max_eq_left (by linarith), min_eq_right zero_le_one, sub_self, mul_zero]
          · have hp' : 3 / 4 ≤ (p.2 : ℝ) := le_of_not_gt fun hp' => hx ⟨p, ⟨hp, hp'⟩, rfl⟩
            simp only [φ, AnnulusTwist.profile_of_ge (le_trans (by norm_num) hp'), bandHeight]
            rw [max_eq_right (by linarith), min_eq_left (by linarith), sub_self, mul_zero]
        · exact dif_neg hxr
    refine ⟨⟨H, hHc⟩, fun x => ?_⟩
    show D x * Circle.exp (2 * π * collarStep (G ()) x) = Circle.exp (H x)
    by_cases hxr : x ∈ range e
    · obtain ⟨⟨w, t⟩, rfl⟩ := hxr
      obtain ⟨s, rfl⟩ := Circle.exp_surjective w
      rw [hH, hD, show e (Circle.exp s, t) = G () (s, bandHeight t) from bandAnnulus_exp hG s t,
        collarStep_apply hG (abs_bandHeight_lt t), ← Circle.exp_add]
      simp only [φ]
      split_ifs with ht
      · rw [max_eq_right (mul_pos two_pos ht).le]
        rcases le_total (2 * bandHeight t) 1 with h1 | h1
        · rw [min_eq_right h1, max_eq_right (sub_nonneg.2 h1), eq_comm, ← Circle.exp_add_two_pi]
          congr 1
          ring
        · rw [min_eq_left h1, max_eq_left (sub_nonpos.2 h1), eq_comm, ← Circle.exp_add_two_pi]
          congr 1
          ring
      · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos zero_le_two (not_lt.1 ht)), min_eq_right
          zero_le_one]
        congr 1
        ring
    · rw [hDo x hxr, one_mul, show H x = 0 from dif_neg hxr,
        collarStep_eq_zero fun p h1 h2 hp => hxr ?_, mul_zero]
      refine ⟨(Circle.exp p.1, ⟨p.2 * (5 / 6) + 7 / 24, by linarith, by linarith⟩), ?_⟩
      show bandAnnulus (G ()) _ = x
      rw [bandAnnulus_exp hG, ← hp]
      simp only [bandHeight]
      ring_nf
  have hone : (Circle.degree (D.comp δc)).natAbs = 1 := by
    obtain ⟨p, hp⟩ := h.meet_once i
    obtain ⟨hpa, u₀, hu₀⟩ : p ∈ range (a i) ∩ range (d i) := hp ▸ rfl
    obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective u₀
    have h1 := natAbs_degree_collarMap hG (a := αc) (c := δc) (hG0 ())
      (hdf.contMDiff i) (fun θ s e => h.transverse.crosses i i _ _ e) (θ₀ := θ₀)
      (show d i _ ∈ range (a i) from hu₀ ▸ hpa)
      fun u hu => hdf.injective i (show d i u = d i (Circle.exp θ₀) by
        have : d i u ∈ ({p} : Set S) := hp ▸ ⟨hu, mem_range_self u⟩
        rw [hu₀]; exact this)
    have h2 := congrArg (degree δc) hnull
    rw [map_add, map_zero, degree_cls, degree_cls] at h2
    omega
  obtain ⟨F, hFid, hFcls⟩ :=
    exists_twistPower he hsm hbij hD hDo (Circle.degree (D.comp δc) * M)
  set W : Set S := (e '' {p | 1 / 3 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 / 3})ᶜ
  have hWo : IsOpen W := by
    refine (IsCompact.image ?_ e.continuous).isClosed.isOpen_compl
    have hval : Continuous fun p : Circle × Icc (0 : ℝ) 1 => (p.2 : ℝ) := by fun_prop
    exact ((isClosed_le continuous_const hval).inter
      (isClosed_le hval continuous_const)).isCompact
  have hKW : ∀ x ∈ K, x ∈ W := fun x hx hx' => by
    obtain ⟨p, -, rfl⟩ := hx'
    exact heK p hx
  have haW : ∀ j, range (a j) ⊆ W := by
    intro j x hx
    by_cases hj : j = i
    · subst hj
      obtain ⟨u, rfl⟩ := hx
      rintro ⟨⟨w, t⟩, ⟨ht, -⟩, hpe⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective w
      obtain ⟨r, rfl⟩ := Circle.exp_surjective u
      rw [show e (Circle.exp s, t) = G () (s, bandHeight t) from bandAnnulus_exp hG s t,
        show a j (Circle.exp r) = G () (r, 0) from (hG0 () r).symm] at hpe
      have := (hG.injective _ _ (abs_bandHeight_lt t) (by simp) hpe).1
      simp only [bandHeight] at this ht
      linarith
    · exact hKW x (Or.inr (Or.inl (mem_biUnion hj hx)))
  have hzF : F z = z := hFid z (hKW z (Or.inl rfl))
  refine ⟨fun j => F ∘ d j, isAttachingFamily_diffeomorph_comp hd F hzF,
    h.map_right hdf.continuous F hWo haW fun x hx => hFid x hx, fun j hj => ?_, ?_⟩
  · funext u
    exact hFid _ (hKW _ (Or.inr (Or.inr (mem_biUnion hj (mem_range_self u)))))
  · intro γ' δ α hγ' hδ hα u
    obtain rfl : δ = δc := DFunLike.coe_injective hδ
    obtain rfl : α = αc := DFunLike.coe_injective hα
    rw [show u.comp γ' = (u.comp ⟨F, F.continuous⟩).comp δc from
      ContinuousMap.ext fun x => congrArg u (congrFun hγ' x), ← degree_cls, hFcls, map_add,
      map_zsmul, degree_cls, degree_cls, degree_cls, smul_eq_mul]
    have hcore : Circle.degree (u.comp (core e)) = Circle.degree (u.comp αc) := by
      refine Circle.degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl u).comp
        ⟨⟨⟨fun q : unitInterval × Circle => e (q.2, ⟨1 / 2 - 5 / 24 * q.1,
          by linarith [q.1.2.1, q.1.2.2], by linarith [q.1.2.1, q.1.2.2]⟩), by fun_prop⟩,
          fun w => by simp [core], fun w => ?_⟩⟩)
      obtain ⟨s, rfl⟩ := Circle.exp_surjective w
      show bandAnnulus (G ()) _ = a i (Circle.exp s)
      rw [bandAnnulus_exp hG, show a i (Circle.exp s) = G () (s, 0) from (hG0 () s).symm]
      norm_num [bandHeight]
    have hsq : Circle.degree (D.comp δc) * Circle.degree (D.comp δc) = 1 := by
      rcases Int.natAbs_eq (Circle.degree (D.comp δc)) with e | e <;> rw [e, hone] <;> rfl
    rw [hcore]
    linear_combination M * Circle.degree (u.comp αc) * hsq

/-- **Twisted systems.**  A system dual to `a` can be twisted along the circles of `a` so that the
winding of each of its circles grows by any chosen multiple of that of its partner. -/
theorem exists_twisted_system (ha : IsAttachingFamily a z) (hd : IsAttachingFamily d z)
    (h : IsDualPair a d) (M : Fin g → ℤ) :
    ∃ (d' : Fin g → Circle → S) (hd' : IsAttachingFamily d' z), IsDualPair a d' ∧
      ∀ i (u : C(S, Circle)),
        Circle.degree (u.comp ⟨d' i, (hd'.1 i).isEmbedding.continuous⟩) =
          Circle.degree (u.comp ⟨d i, (hd.1 i).isEmbedding.continuous⟩) +
            M i * Circle.degree (u.comp ⟨a i, (ha.1 i).isEmbedding.continuous⟩) := by
  classical
  suffices ∀ T : Finset (Fin g), ∃ (d' : Fin g → Circle → S) (hd' : IsAttachingFamily d' z),
      IsDualPair a d' ∧ (∀ i, i ∉ T → d' i = d i) ∧ ∀ i ∈ T, ∀ u : C(S, Circle),
        Circle.degree (u.comp ⟨d' i, (hd'.1 i).isEmbedding.continuous⟩) =
          Circle.degree (u.comp ⟨d i, (hd.1 i).isEmbedding.continuous⟩) +
            M i * Circle.degree (u.comp ⟨a i, (ha.1 i).isEmbedding.continuous⟩) by
    obtain ⟨d', hd', hdual, -, hdeg⟩ := this Finset.univ
    exact ⟨d', hd', hdual, fun i u => hdeg i (Finset.mem_univ i) u⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨d, hd, h, fun i _ => rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert k T hk ih =>
    obtain ⟨d₁, hd₁, hdual₁, hout₁, hdeg₁⟩ := ih
    obtain ⟨d₂, hd₂, hdual₂, hkeep, htw⟩ := exists_twisted_circle ha hd₁ hdual₁ k (M k)
    refine ⟨d₂, hd₂, hdual₂, fun i hi => ?_, fun i hi u => ?_⟩
    · rw [Finset.mem_insert, not_or] at hi
      rw [hkeep i hi.1, hout₁ i hi.2]
    · rcases Finset.mem_insert.1 hi with rfl | hi'
      · exact htw _ _ _ rfl (hout₁ i hk).symm rfl u
      · have e : (⟨d₂ i, (hd₂.1 i).isEmbedding.continuous⟩ : C(Circle, S)) =
            ⟨d₁ i, (hd₁.1 i).isEmbedding.continuous⟩ :=
          ContinuousMap.ext fun x => congrFun (hkeep i fun e => hk (e ▸ hi')) x
        rw [e]
        exact hdeg₁ i hi' u

end FurtherProofs.DInvariant.FloerTheory.GradingAgreement

end
