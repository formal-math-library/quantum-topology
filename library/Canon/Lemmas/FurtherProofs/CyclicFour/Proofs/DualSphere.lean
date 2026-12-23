/-
A sphere dual to a Whitney disc, in a covering.
-/
import Canon.Lemmas.Covering.EquivariantSupport
import Canon.Lemmas.FurtherProofs.CyclicFour.Proofs.Caps
import Canon.Lemmas.FurtherProofs.CyclicFour.Proofs.LiftedSystem
import Canon.Lemmas.FurtherProofs.CyclicFour.Proofs.SheetSphere
import Canon.Lemmas.FurtherProofs.CyclicFour.Proofs.TorusLift
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Clifford

/-!
# A dual sphere in a covering

Let a path connected open set of a closed four-manifold lie in a spin one and meet a generic
immersed Whitney disc off the two sheets, the small circles of the disc being contractible there.
In a quotient covering of the set the disc lifts, and so does the Clifford torus at a corner with
its cap.  Folded, the torus is a framed sphere which meets one translate of the disc once, and the
other translates and its own translates with number zero.

## Main results

* `FurtherProofs.CyclicFour.exists_circle_lift`: contractible circles lift.
* `FurtherProofs.CyclicFour.exists_dualSphere`: the sphere.
-/

open Set Function Filter Topology Metric Module Manifold
open Canon HandleCalculus.Wall SimplyConnectedFour
open scoped Manifold ContDiff Real
open private isCompact_preimage_modelDisc twist twist_mem_cappedTorus twist_one
  IsCliffordSystem.comp_twist intersectionSign_twist from
  Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Clifford

noncomputable section

namespace FurtherProofs.CyclicFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- **Contractible circles lift** through every point over their base point. -/
theorem exists_circle_lift {E B Γ : Type*} [TopologicalSpace E] [TopologicalSpace B] [Group Γ]
    [MulAction Γ E] {q : E → B} (hq : IsQuotientCoveringMap q Γ) {c : C(Circle, B)}
    (hc : c.Nullhomotopic) {e : E} (he : q e = c 1) :
    ∃ cl : C(Circle, E), (∀ θ, q (cl θ) = c θ) ∧ cl 1 = e := by
  obtain ⟨y, ⟨H⟩⟩ := hc
  obtain ⟨e₁, rfl⟩ := hq.surjective y
  have := hq.toContinuousConstSMul
  have h0 : ∀ θ, H.symm.toContinuousMap (0, θ) = q (ContinuousMap.const Circle e₁ θ) := fun θ =>
    H.symm.apply_zero θ
  let L := hq.isCoveringMap.liftHomotopy H.symm.toContinuousMap (ContinuousMap.const Circle e₁) h0
  have hL : ∀ p, q (L p) = H.symm.toContinuousMap p :=
    congrFun (hq.isCoveringMap.liftHomotopy_lifts _ _ h0)
  have h1 : ∀ θ, q (L (1, θ)) = c θ := fun θ => (hL _).trans (H.symm.apply_one θ)
  obtain ⟨x, hx⟩ := hq.apply_eq_iff_mem_orbit.1 (he.trans (h1 1).symm)
  exact ⟨⟨fun θ => x • L (1, θ), by fun_prop⟩, fun θ => (hq.map_smul x).trans (h1 θ), hx⟩

/-- But for one point the circle which is not capped is in the half about `(1, 1)`. -/
private theorem exists_eastBranch_eq {θ : Circle} (hθ : θ ≠ -1) :
    ∃ w, eastBranch w 0 = ((θ : ℂ), (1 : ℂ)) := by
  set s : ℝ := Complex.arg θ / π with hs
  have hlt : Complex.arg θ < π := lt_of_le_of_ne (Complex.arg_le_pi _) fun h => hθ <| by
    refine Circle.ext ?_
    have h' := Complex.norm_mul_exp_arg_mul_I (θ : ℂ)
    rw [h, Circle.norm_coe, Complex.exp_pi_mul_I] at h'
    simpa using h'.symm
  have hs1 : s ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, hs, abs_div, abs_of_pos Real.pi_pos, div_lt_one Real.pi_pos]
    exact abs_lt.2 ⟨Complex.neg_pi_lt_arg _, hlt⟩
  have hpos : 0 < 1 - s ^ 2 := by linarith
  refine ⟨⟨0, s / √(1 - s ^ 2)⟩, Prod.ext ?_ ?_⟩
  · have hn : √(1 + Complex.normSq ⟨0, s / √(1 - s ^ 2)⟩) = (√(1 - s ^ 2))⁻¹ := by
      rw [Complex.normSq_mk, ← Real.sqrt_inv]
      congr 1
      have h2 := Real.mul_self_sqrt hpos.le
      field_simp
      nlinarith
    have h3 : √(1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    simp only [eastBranch, hn]
    rw [div_inv_eq_mul, div_mul_cancel₀ _ h3]
    have h4 : π * (1 - 0 ^ 2) * s = Complex.arg θ := by
      rw [hs]
      field_simp
      ring
    rw [h4]
    have h' := Complex.norm_mul_exp_arg_mul_I (θ : ℂ)
    rwa [Circle.norm_coe, Complex.ofReal_one, one_mul] at h'
  · simp [eastBranch, Complex.ext_iff]

/-- Continuous maps of the circle which agree off a point are equal. -/
private theorem eq_of_forall_ne {Y : Type*} [TopologicalSpace Y] [T2Space Y] {f g : Circle → Y}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ θ ≠ -1, f θ = g θ) : f = g := by
  have hd : EqOn (f ∘ Circle.exp) (g ∘ Circle.exp) (closure (Ioo (-π) π)) :=
    EqOn.closure (fun t ht => h _ fun he => ?_) (hf.comp Circle.exp.continuous)
      (hg.comp Circle.exp.continuous)
  · funext θ
    have h1 := hd (x := Complex.arg θ) (by
      rw [closure_Ioo (by linarith [Real.pi_pos])]
      exact ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩)
    simpa using h1
  · have h2 := Circle.arg_exp ht.1 ht.2.le
    rw [he] at h2
    exact ht.2.ne (h2.symm.trans (by simp))

variable {X : ClosedFour} {S O : Set X.carrier} {F G : SphereModel → X.carrier}
  {Φ : ℂ × ℂ → X.carrier} {U N : Set (ℂ × ℂ)}

/-- **A dual sphere in a covering.** -/
theorem exists_dualSphere (hS : IsOpen S) [PathConnectedSpace ↥S] (hSO : S ⊆ O)
    {u : singularHomology 1 ↥(framesOn X.orientation O) →+ ZMod 2} (hu : IsTurnOdd u)
    (hΦ : IsGenericModel S F G Φ U N) (hUO : MapsTo Φ U O) (hnull : IsContracted S Φ U)
    {E Γ : Type*} [TopologicalSpace E] [T2Space E] [ChartedSpace (EuclideanHalfSpace 4) E]
    [IsManifold (𝓡∂ 4) ∞ E] [Group Γ] [DecidableEq Γ] [MulAction Γ E] {q : E → ↥S}
    (hq : IsQuotientCoveringMap q Γ)
    (hP : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ fun e => (q e : X.carrier))
    (o : Manifold.Orientation (𝓡∂ 4) E) :
    ∃ (fl : EuclideanSpace ℝ (Fin 2) → E) (g : FramedImmersedSphere E) (C : Set X.carrier),
      IsCompact C ∧ C ⊆ S ∧ Continuous fl ∧ (∀ a, (q (fl a) : X.carrier) = modelDisc Φ a) ∧
      (∀ p, (q (g.toFun p) : X.carrier) ∈ C) ∧
      HasTransverseDoublePointsOn (𝓡 2) (fun x => (q (g.core x) : X.carrier)) univ ∧
      (∀ᶠ v in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)), ∀ x : Γ,
        Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (fun a => x • fl a) (g.pushoff v) ∧
        intersectionNumber (Manifold.Orientation.euclidean 2) (sphereOrientation 2) o
          (fun a => x • fl a) (g.pushoff v) = if x = 1 then 1 else 0) ∧
      (∀ᶠ v in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)), ∀ x : Γ,
        Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (fun a => x • g.core a) (g.pushoff v) ∧
        intersectionNumber (sphereOrientation 2) (sphereOrientation 2) o
          (fun a => x • g.core a) (g.pushoff v) = 0) ∧
      ∑ᶠ p ∈ {p : S2 × S2 | p.1 ≠ p.2}, intersectionSign (sphereOrientation 2)
        (sphereOrientation 2) o g.core g.core p.1 p.2 = 0 := by
  have := hq.toContinuousConstSMul
  have hΦ' := hΦ.toIsFullModel
  -- the capped torus in general position
  obtain ⟨Γ₀, ρ, -, hρ, hsys, hΓS, huniq, -, hcirc⟩ := exists_cappedTori hS hSO hu
    (fun _ : Unit => hΦ') (fun i j h => (h (Subsingleton.elim i j)).elim) (fun _ => hUO)
    fun _ => hnull
  obtain ⟨v₀, hv₀, huniq⟩ := huniq ()
  obtain ⟨c, hc, hcΓ⟩ := hcirc ()
  have hK : IsCompact (Γ₀ () '' cappedTorus) := isCompact_cappedTorus.image_of_continuousOn
    fun w hw => (hsys.isLocalDiffeomorphAt () w hw).contMDiffAt.continuousAt.continuousWithinAt
  obtain ⟨C₀, hC₀, hKC, hC₀S⟩ := exists_compact_between hK hS (hΓS ()).image_subset
  obtain ⟨Γ₁', hsys₁, hΓC, hfix⟩ := hsys.exists_generic hρ (C := C₀)
    fun _ w hw => hKC (mem_image_of_mem _ hw)
  obtain ⟨Γ₁, rfl⟩ : ∃ Γ₁ : ℂ × ℂ → X.carrier, (fun _ => Γ₁) = Γ₁' := ⟨Γ₁' (), rfl⟩
  have hΓ₁S : MapsTo Γ₁ cappedTorus S := fun w hw => hC₀S (interior_subset (hΓC () hw))
  -- its circle which is not capped
  have hcont : ∀ w ∈ cappedTorus, ContinuousAt Γ₁ w := fun w hw =>
    (hsys₁.isLocalDiffeomorphAt () w hw).contMDiffAt.continuousAt
  have hmemT : ∀ θ : Circle, ((θ : ℂ), (1 : ℂ)) ∈ cappedTorus := fun θ =>
    Or.inl ⟨mem_sphere_zero_iff_norm.2 θ.norm_coe, mem_sphere_zero_iff_norm.2 norm_one⟩
  have hc₁ : (fun θ => (c θ : X.carrier)) = fun θ : Circle => Γ₁ (θ, 1) := by
    refine eq_of_forall_ne (continuous_subtype_val.comp c.continuous)
      (continuous_iff_continuousAt.2 fun θ => ContinuousAt.comp (f := fun θ : Circle =>
        ((θ : ℂ), (1 : ℂ))) (hcont _ (hmemT θ)) (by fun_prop)) fun θ hθ => ?_
    obtain ⟨w, hw⟩ := exists_eastBranch_eq hθ
    rw [hcΓ, ← hw]
    exact (congrFun (hfix ()).1 w).symm
  -- lifts of the disc and of the torus which meet over `(1, 1)`
  have hdisc : Continuous (modelDisc Φ) := (hsys₁.smooth_disc ()).continuous
  have hdiscS : ∀ a, modelDisc Φ a ∈ S := fun a =>
    (hΦ'.mem_iff _ (hΦ'.disc_subset ⟨whitneyInterior_subset (discPoint_mem _), mem_singleton _⟩)).2
      (notMem_sheets (discPoint_mem _))
  obtain ⟨e₀, he₀⟩ := hq.surjective ⟨modelDisc Φ v₀, hdiscS v₀⟩
  obtain ⟨fl, ⟨hfl₀, hfl⟩, -⟩ := hq.isCoveringMap.existsUnique_continuousMap_lifts
    (⟨fun a => ⟨modelDisc Φ a, hdiscS a⟩, hdisc.subtype_mk _⟩ : C(EuclideanSpace ℝ (Fin 2), ↥S))
    v₀ e₀ he₀
  replace hfl : ∀ a, (q (fl a) : X.carrier) = modelDisc Φ a := fun a =>
    congrArg Subtype.val (congrFun hfl a)
  have hΓ₁1 : Γ₁ (1, 1) = modelDisc Φ v₀ := (hfix ()).2.trans hv₀.symm
  obtain ⟨cl, hcl, hcl₁⟩ := exists_circle_lift hq hc (e := e₀) (Subtype.ext (by
    rw [he₀, congrFun hc₁ 1]
    exact hΓ₁1.symm))
  set W := interior {w | ContinuousAt Γ₁ w ∧ Γ₁ w ∈ S}
  have hTW : cappedTorus ⊆ W := fun w hw => mem_interior_iff_mem_nhds.2 <| by
    filter_upwards [hsys₁.eventually_smooth () w hw,
      (hcont w hw).preimage_mem_nhds (hS.mem_nhds (hΓ₁S hw))] with v hv hvS
    exact ⟨hv.continuousAt, hvS⟩
  classical
  let ΓS : ℂ × ℂ → ↥S := fun w => if h : Γ₁ w ∈ S then ⟨Γ₁ w, h⟩ else q e₀
  have hΓS : ∀ w ∈ W, (ΓS w : X.carrier) = Γ₁ w := fun w hw => by
    simp only [ΓS, dif_pos (interior_subset hw).2]
  have hΓSc : ContinuousOn ΓS W := Topology.IsInducing.subtypeVal.continuousOn_iff.2 <|
    ContinuousOn.congr (fun w hw => (interior_subset hw).1.continuousWithinAt) hΓS
  obtain ⟨V, Γl, hV, hTV, hΓl, hqΓl, hcΓl⟩ := exists_lift_cappedTorus hq.isCoveringMap
    isOpen_interior hΓSc hTW cl fun θ => Subtype.ext (by
      rw [hcl, hΓS _ (hTW (hmemT θ))]
      exact congrFun hc₁ θ)
  -- the translates of the lifts
  have hqΓ₁ : ∀ w ∈ V ∩ W, (q (Γl w) : X.carrier) = Γ₁ w := fun w hw =>
    (congrArg Subtype.val (hqΓl w hw.1)).trans (hΓS w hw.2)
  have hsysE := isCliffordSystem_lift (G := Γ) hP (fun x e => congrArg Subtype.val (hq.map_smul x))
    (fun x y e h => hq.isCancelSMul.right_cancel' x y e h) hsys₁ fl.continuous hfl
    (hV.inter isOpen_interior) (subset_inter hTV hTW) (hΓl.mono inter_subset_left) hqΓ₁
  obtain ⟨oT₀, hoT₀⟩ := exists_preserves_eastPoint
  set o₂ := Manifold.Orientation.euclidean 2 with ho₂
  have h0 : eastBranch 0 0 = ((1 : ℂ), (1 : ℂ)) := by simp [eastBranch, Complex.ext_iff]
  have hΓl1 : Γl (1, 1) = fl v₀ := by simpa [hcl₁, hfl₀] using hcΓl 1
  obtain ⟨b, hb⟩ : ∃ b : Bool, intersectionSign o₂ oT₀ o (fun a => (1 : Γ) • fl a)
      (eastMap ((fun w => (1 : Γ) • Γl w) ∘ twist b)) v₀ 0 = 1 := by
    have hm : (1 : Γ) • fl v₀ = eastMap (fun w => (1 : Γ) • Γl w) 0 := by
      rw [eastMap, h0, hΓl1]
    have hne := intersectionSign_ne_zero_iff (oA := o₂) (oB := oT₀) (oN := o)
      (f := fun a => (1 : Γ) • fl a) |>.2 ⟨hm,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [Complex.finrank_real_complex])).2 (hsysE.transverse_east 1 1 v₀ hm),
      hsysE.transverse_east 1 1 v₀ hm⟩
    rcases intersectionSign_mem o₂ oT₀ o (fun a => (1 : Γ) • fl a)
      (eastMap fun w => (1 : Γ) • Γl w) v₀ 0 with h | h | h
    · exact ⟨false, by rw [intersectionSign_twist hsysE 1 1 false oT₀ o v₀, h]; rfl⟩
    · exact ⟨true, by rw [intersectionSign_twist hsysE 1 1 true oT₀ o v₀, h]; rfl⟩
    · exact absurd h hne
  have hsysT := IsCliffordSystem.comp_twist hsysE fun _ => b
  have hcount : ∀ oT : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ,
      oT.Preserves (sphereOrientation 2) eastPoint → ∀ x : Γ,
      ∑ᶠ p ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ eastDomain,
        intersectionSign o₂ oT o (fun a => x • fl a) (eastMap (Γl ∘ twist b)) p.1 p.2 =
          if x = 1 then 1 else 0 := fun oT hoT x => by
    obtain rfl : oT = oT₀ :=
      (Manifold.Orientation.eq_comap_of_preserves (contMDiff_eastPoint.of_le (by simp))
        bijective_mfderiv_eastPoint hoT).trans
        (Manifold.Orientation.eq_comap_of_preserves (contMDiff_eastPoint.of_le (by simp))
          bijective_mfderiv_eastPoint hoT₀).symm
    have honly : ∀ p ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ eastDomain,
        intersectionSign o₂ oT o (fun a => x • fl a) (eastMap (Γl ∘ twist b)) p.1 p.2 ≠ 0 →
          x = 1 ∧ p = (v₀, 0) := fun p hp hne => by
      have he : x • fl p.1 = Γl (twist b (eastBranch p.2 0)) :=
        (intersectionSign_ne_zero_iff.1 hne).1
      have hT := eastBranch_zero_mem p.2
      rcases hsysT.disc_meeting 1 x p.1 _ (Or.inl hT) (he.trans (one_smul Γ _).symm) with h1 | h1
      · rw [h1, twist_one, hΓl1] at he
        have hp1 : p.1 = v₀ := huniq p.1 <| by
          show modelDisc Φ p.1 = _
          rw [← hfl, ← hq.map_smul x, he, hfl, hv₀]
        rw [hp1] at he
        exact ⟨hq.isCancelSMul.right_cancel' x 1 _ (he.trans (one_smul Γ _).symm),
          Prod.ext hp1 (eq_zero_of_eastBranch_eq hp.2 h1)⟩
      · exact absurd h1.2 (by rw [mem_sphere_zero_iff_norm.1 hT.2]; exact lt_irrefl 1)
    by_cases hx : x = 1
    · subst hx
      rw [if_pos rfl, finsum_mem_def, finsum_eq_single _ (v₀, 0) fun p hp =>
        indicator_apply_eq_zero.2 fun hmem => by_contra fun hne => hp (honly p hmem hne).2,
        indicator_of_mem (show (v₀, (0 : ℂ)) ∈
          (univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ eastDomain from
            ⟨trivial, by simp [eastDomain]⟩)]
      simpa only [one_smul] using hb
    · rw [if_neg hx]
      exact finsum_mem_eq_zero_of_forall_eq_zero fun p hp =>
        by_contra fun hne => hx (honly p hp hne).1
  -- a compact part of the covering about the lifted torus
  have := Manifold.locallyCompact_of_finiteDimensional (M := E) (𝓡∂ 4)
  have hTb : ∀ w ∈ cappedTorus, twist b w ∈ cappedTorus := fun w hw => twist_mem_cappedTorus b hw
  obtain ⟨C, hC, hTC⟩ := exists_compact_superset (isCompact_cappedTorus.image_of_continuousOn
    (hΓl.mono hTV))
  have hCS : (fun e => (q e : X.carrier)) '' C ⊆ S := image_subset_iff.2 fun e _ => (q e).2
  have hCX : IsCompact ((fun e => (q e : X.carrier)) '' C) :=
    hC.image (continuous_subtype_val.comp hq.continuous)
  set D := modelDisc Φ ⁻¹' ((fun e => (q e : X.carrier)) '' C)
  have hD : IsCompact D := isCompact_preimage_modelDisc hΦ' hCX hCS
  have hDC : ∀ (x : Γ) a, x • fl a ∈ C → a ∈ D := fun x a h =>
    ⟨_, h, (congrArg Subtype.val (hq.map_smul x)).trans (hfl a)⟩
  have hfin : {x : Γ | (∃ a, x • fl a ∈ C) ∨ ∃ e ∈ C, x • e ∈ C}.Finite := by
    refine ((hq.locallyFinite_smul_of_isCompact ((hD.image fl.continuous).union
      hC)).finite_nonempty_inter_compact hC).subset ?_
    rintro x (⟨a, ha⟩ | ⟨e, he, hxe⟩)
    · exact ⟨_, mem_image_of_mem _ (Or.inl (mem_image_of_mem _ (hDC x a ha))), ha⟩
    · exact ⟨_, mem_image_of_mem _ (Or.inr he), hxe⟩
  have hint : ∀ m : E, (𝓡∂ 4).IsInteriorPoint m := fun m =>
    ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint m).2 fun h =>
      ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 BoundarylessManifold.isInteriorPoint
        ((DiscEmbedding.mem_boundary_lift_iff hP).1 h)
  have hsm : ∀ x : Γ, ContMDiff (𝓡∂ 4) (𝓡∂ 4) 1 fun e : E => x • e := fun x =>
    ((hP.contMDiff_comp_iff_left (continuous_const_smul x)).1 (hP.contMDiff.congr fun e =>
      congrArg Subtype.val (hq.map_smul x))).of_le (by simp)
  have hQ : ∀ᶠ s in 𝓝[>] (0 : ℝ), (∀ x, twist b (foldCore (s ^ 2) x) ∈ V ∩ W) ∧
      HasTransverseDoublePointsOn (𝓡 2) (fun x => Γ₁ (twist b (foldCore (s ^ 2) x))) univ := by
    have hsys₂ := IsCliffordSystem.comp_twist hsys₁ fun _ => b
    obtain ⟨E₀, hE₀, hE⟩ := hsys₂.exists_capMeetings_self ()
    have hsq : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨((continuous_pow 2).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s (hs : 0 < s) => pow_pos hs 2⟩
    filter_upwards [eventually_foldCore_meetings hE X.orientation,
      hsq.eventually (hsys₂.eventually_encard_le ()), hsq.eventually (eventually_foldCore_mem
        ((hV.inter isOpen_interior).preimage (twist b).continuous)
        fun w hw => subset_inter hTV hTW (hTb w hw))] with s h1 h2 h3
    exact ⟨h3, h2, fun x _ y _ hne he => h1.2.1 (x, y) (fun _ => hne) he⟩
  obtain ⟨g, ⟨s, ⟨hsV, hs⟩, hgs⟩, hgC, h1, h2, h3⟩ := exists_sheetSphere hsysT hint o hsm
    (fun w hw => hTC (mem_image_of_mem _ (hTb w hw))) hD hDC hfin hcount hQ
  refine ⟨fl, g, _, hCX, hCS, fl.continuous, hfl, fun p => mem_image_of_mem _ (hgC p), ?_, h1, h2,
    h3⟩
  rw [hgs]
  exact (funext fun x => hqΓ₁ _ (hsV x) : _ = fun x => Γ₁ (twist b (foldCore (s ^ 2) x))) ▸ hs

end FurtherProofs.CyclicFour
