/-
Isotopies off the spheres of a cut deform the picture of a framed link.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Cut
import Canon.Lemmas.FurtherNotions.KirbyValue.LocalMotion
import Canon.Lemmas.FurtherNotions.KirbyValue.PictureMap
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Carry

/-!
# Pictures and isotopies off the spheres of a cut

A family of bands in the front boundary is moved by an isotopy with compact support off the spheres
of a cut.  Then its picture is moved by an isotopy of the cube, and the ribbon graph of the picture
is deformed.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsDrawn.exists_of_isotopy`.
-/

open Set Function Metric Topology TopologicalSpace Skein RibbonGraphB CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

variable {s t : ℕ} (V : OneHandlebody s t) (ρ : AttachingMap → Bool → ℝ) (x₀ : V.region.Front)

/-- The map `θ` of space, which is the identity off a closed subset of the region of the cut `ρ`,
reads as the map `h` of the front boundary. -/
structure IsMoveOff (h : V.region.Front → V.region.Front) (θ : Space → Space) : Prop where
  contDiff : ContDiff ℝ ∞ θ
  exists_eq_self : ∃ C ⊆ (V.cut ρ : Set Space), IsClosed C ∧ ∀ p ∉ C, θ p = p
  exists_eq_self' : ∃ K ⊆ V.region.point x₀ '' V.cut ρ, IsClosed K ∧ ∀ x ∉ K, h x = x
  apply_mem : ∀ p ∈ V.cut ρ, θ p ∈ V.cut ρ
  point_apply : ∀ p ∈ V.cut ρ, V.region.point x₀ (θ p) = h (V.region.point x₀ p)

variable {V ρ x₀} {h : V.region.Front → V.region.Front} {θ : Space → Space} {n : ℕ}
  {g : Fin n → ℝ × ℝ → V.region.Front} {p v τ ν : Space}

namespace IsMoveOff

/-- Off the region the map of space is the identity near every point. -/
theorem eventuallyEq_id (hθ : V.IsMoveOff ρ x₀ h θ) (hp : p ∉ V.cut ρ) : θ =ᶠ[𝓝 p] id := by
  obtain ⟨C, hC, hC', hid⟩ := hθ.exists_eq_self
  exact Filter.mem_of_superset (hC'.isOpen_compl.mem_nhds fun h => hp (hC h)) hid

/-- Where a core crosses a sphere of the cut, it is not moved. -/
theorem isFrame_of_norm_eq (hθ : V.IsMoveOff ρ x₀ h θ)
    (hρ : V.IsCut ρ) (hg : ∀ i, Continuous (g i))
    {φ : AttachingMap} (hφ : φ ∈ V.region.feet) {e : Bool} (hv : ‖v‖ = ρ φ e)
    (hf : V.region.IsFrame id g (φ e v) τ ν) :
    V.region.IsFrame id (fun i q => h (g i q)) (φ e v) τ ν := by
  obtain ⟨i, s, k, hk, hev, hkv, hτ, hν⟩ := hf
  refine ⟨i, s, k, hk, ?_, hkv, hτ, hν⟩
  obtain ⟨K, hK, hK', hid⟩ := hθ.exists_eq_self'
  obtain ⟨h1, h2⟩ := hev.self_of_nhds
  have hn : g i (s, 0) ∉ K := fun hgK => by
    rw [← mem_singleton_iff.1 h2] at hgK
    exact norm_ne_of_mem_image_cut hρ (hK hgK) hφ hkv.symm hv
  filter_upwards [hev, (hg i).continuousAt.preimage_mem_nhds (hK'.isOpen_compl.mem_nhds hn)]
    with q hq hq'
  rwa [hid _ hq']

/-- The points of the cores in the region are moved. -/
theorem isFrame_of_mem_cut (hθ : V.IsMoveOff ρ x₀ h θ)
    (hρ : V.IsCut ρ) (hp : p ∈ V.cut ρ)
    (hv : V.region.IsFrame id g p τ ν) :
    V.region.IsFrame id (fun i q => h (g i q)) (θ p) (fderiv ℝ θ p τ) (fderiv ℝ θ p ν) := by
  obtain ⟨i, s, k, hk, hev, rfl, rfl, rfl⟩ := hv
  have hd : fderiv ℝ (θ ∘ k) (s, 0) = (fderiv ℝ θ (k (s, 0))).comp (fderiv ℝ k (s, 0)) :=
    fderiv_comp _ (hθ.contDiff.differentiable (by simp) _) (hk.differentiableAt (by simp))
  refine ⟨i, s, θ ∘ k, hθ.contDiff.contDiffAt.comp _ hk, ?_, rfl, by rw [hd]; rfl, by rw [hd]; rfl⟩
  filter_upwards [hev, hk.continuousAt.preimage_mem_nhds ((V.cut ρ).isOpen.mem_nhds hp)]
    with q h1 h2
  have h3 := hθ.apply_mem _ h2
  rw [id, comp_apply, Region.mem_trace_iff_point (x₀ := x₀) (cut_le_outside hρ h3),
    hθ.point_apply _ h2]
  rw [id, Region.mem_trace_iff_point (x₀ := x₀) (cut_le_outside hρ h2)] at h1
  exact congrArg h h1

/-- The points of the picture are moved by the map of space. -/
theorem isPicturePoint (hθ : V.IsMoveOff ρ x₀ h θ) (hρ : V.IsCut ρ)
    (hg : ∀ i, Continuous (g i)) (hp : V.IsPicturePoint ρ g p τ ν) :
    V.IsPicturePoint ρ (fun i q => h (g i q)) (θ p) (fderiv ℝ θ p τ) (fderiv ℝ θ p ν) := by
  have key : ∀ {p τ ν}, p ∉ V.cut ρ → V.IsPicturePoint ρ (fun i q => h (g i q)) p τ ν →
      V.IsPicturePoint ρ (fun i q => h (g i q)) (θ p) (fderiv ℝ θ p τ) (fderiv ℝ θ p ν) :=
    fun {p τ ν} hp h => by
      have e := hθ.eventuallyEq_id hp
      rwa [e.eq_of_nhds, e.fderiv_eq, fderiv_id]
  induction hp with
  | @outside p τ ν hv hp =>
    by_cases hpc : p ∈ V.cut ρ
    · refine .outside (hθ.isFrame_of_mem_cut hρ hpc hv) fun φ hφ e hw => ?_
      obtain ⟨w, hw, e'⟩ := hw
      exact ((mem_cut.1 (hθ.apply_mem _ hpc)).2 φ hφ e w e').not_gt (mem_ball_zero_iff.1 hw)
    · have h' : ∃ φ ∈ V.region.feet, ∃ e w, φ e w = p ∧ ‖w‖ ≤ ρ φ e := by
        by_contra! h'
        obtain ⟨i, s, k, -, hev, rfl, -⟩ := hv
        exact hpc (mem_cut.2 ⟨hev.self_of_nhds.1.1, h'⟩)
      obtain ⟨φ, hφ, e, w, rfl, hw⟩ := h'
      have hw' : ‖w‖ = ρ φ e := hw.antisymm <| not_lt.1 fun h' =>
        hp φ hφ e (mem_image_of_mem _ (mem_ball_zero_iff.2 h'))
      exact key hpc (.outside (hθ.isFrame_of_norm_eq hρ hg hφ hw' hv) hp)
  | @floor i hi e z hz hz' =>
    refine key (fun h' => ?_) (.floor hi hz hz')
    have := (V.mem_region_carrier.1 (mem_cut.1 h').1).1
    have hr := hρ.mem _ (Or.inl (Or.inl ⟨i, hi, rfl⟩)) e
    rw [raise_apply_two, standardFoot_zero_two] at this
    linarith [hr.1]
  | @ceiling i hi e z hz hz' =>
    refine key (fun h' => ?_) (.ceiling hi hz hz')
    have := (V.mem_region_carrier.1 (mem_cut.1 h').1).2
    have hr := hρ.mem _ (Or.inr ⟨i, hi, rfl⟩) e
    rw [raise_apply_two, standardFoot_zero_two] at this
    linarith [hr.1]

end IsMoveOff

/-- The coupons of the picture are not in the region of the cut. -/
theorem apply_couponSquare_notMem_cut (hρ : V.IsCut ρ)
    {φ : AttachingMap} (hφ : φ ∈ V.region.feet) (e : Bool) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    φ e (couponSquare (ρ φ e) e q) ∉ V.cut ρ := fun h =>
  ((mem_cut.1 h).2 φ hφ e _ rfl).not_ge
    (norm_couponSquare_le (by linarith [(hρ.mem φ hφ e).1]) e hq)

/-- **The picture of a moved family of bands** is the moved picture. -/
theorem picture_eq_map {C : Type*} [Category C] (X : C) (u : AttachingMap → Bool → Arrow C)
    (hρ : V.IsCut ρ) (hg : ∀ i, Continuous (g i))
    {h' : V.region.Front → V.region.Front} {θ' : Space → Space} (hθ : V.IsMoveOff ρ x₀ h θ)
    (hθ' : V.IsMoveOff ρ x₀ h' θ') (hh : LeftInverse h' h) (hρ' : Continuous h)
    (hθθ' : LeftInverse θ θ') :
    V.picture ρ (fun i q => h (g i q)) X u =
      (V.picture ρ g X u).map (inCube V.height V.height θ) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine Prod.ext (picture_fst_eq_map X u u hθ.contDiff (hθ.isPicturePoint hρ hg)
    fun {p τ ν} hp => ?_) ?_
  · have h1 := hθ'.isPicturePoint (g := fun i q => h (g i q)) hρ (fun i => hρ'.comp (hg i)) hp
    rw [show (fun i q => h' (h (g i q))) = g from funext fun i => funext fun q => hh _] at h1
    have h2 : ∀ w, fderiv ℝ θ (θ' p) (fderiv ℝ θ' p w) = w := fun w => by
      have h3 := fderiv_comp p (hθ.contDiff.differentiable hn (θ' p))
        (hθ'.contDiff.differentiable hn p)
      rw [hθθ'.comp_eq_id, fderiv_id] at h3
      exact (DFunLike.congr_fun h3 w).symm
    exact ⟨_, _, _, h1, hθθ' p, h2 τ, h2 ν⟩
  · refine (image_congr (g := id) ?_ |>.trans (image_id _)).symm
    rintro _ ⟨φ, hφ, e, rfl⟩
    refine Prod.ext (funext fun q => ?_) rfl
    show inCube V.height V.height θ (toCube V.height _) = toCube V.height _
    rw [inCube_toCube V.height_pos,
      (hθ.eventuallyEq_id (apply_couponSquare_notMem_cut hρ hφ e q.2)).eq_of_nhds]
    rfl

/-- Where the map of space is the identity, the map of the cube is the identity. -/
theorem inCube_eventuallyEq_id (hθ : θ =ᶠ[𝓝 p] id) :
    inCube V.height V.height θ =ᶠ[𝓝 (toCube V.height p)] id := by
  have hcont := (contDiffOn_fromCube V.height).continuousOn.continuousAt
    (isOpen_column.mem_nhds (toCube_mem_column V.height p))
  rw [ContinuousAt, fromCube_toCube V.height_pos] at hcont
  filter_upwards [hcont hθ, isOpen_column.mem_nhds (toCube_mem_column V.height p)] with q hq hq'
  rw [inCube, show θ (fromCube V.height q) = fromCube V.height q from hq,
    toCube_fromCube V.height_pos hq', id]

/-- **Isotopies off the spheres of a cut deform the picture.**  A family of bands is moved by an
isotopy of the front boundary with compact support off the spheres of a cut.  Then a ribbon graph
that is its picture is deformed into one that is the picture of the moved family. -/
theorem IsDrawn.exists_of_isotopy {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {X : C} {u : AttachingMap → Bool → Arrow C}
    {D : Diagram (footBoundary X s) (footBoundary X t)}
    (hD : V.IsDrawn ρ g X u D) (hρ : V.IsCut ρ)
    (hg : ∀ i, Continuous (g i))
    {Φ : (ℝ × V.region.Front) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × V.region.Front)}
    (h1 : ∀ q, (Φ q).1 = q.1) (h0 : ∀ x, Φ (0, x) = (0, x)) {K : Set V.region.Front}
    (hK : IsCompact K) (hKc : K ⊆ V.region.point x₀ '' V.cut ρ)
    (hKΦ : ∀ t, ∀ x ∉ K, Φ (t, x) = (t, x)) :
    ∃ D' : Diagram (footBoundary X s) (footBoundary X t),
      V.IsDrawn ρ (fun i q => (Φ (1, g i q)).2) X u D' ∧ D.IsDeformableTo D' := by
  obtain ⟨Θ, hΘ, hΦ⟩ := exists_isSupportedFamily_cut hρ h1 h0 hK hKc hKΦ
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨-, -, -, Z, hZ, hZc, hid⟩ := id hΘ
  obtain ⟨-, -, -, Z', hZ', hZc', hid'⟩ := id hΘ'
  have hmove : V.IsMoveOff ρ x₀ (fun x => (Φ (1, x)).2) (Θ 1) :=
    { contDiff := hΘ.contDiff 1
      exists_eq_self := ⟨Z, hZc, hZ.isClosed, hid 1⟩
      exists_eq_self' := ⟨K, hKc, hK.isClosed, fun x hx => congrArg Prod.snd (hKΦ 1 x hx)⟩
      apply_mem := hΘ.mapsTo 1
      point_apply := hΦ 1 }
  have hsymm : ∀ x, (Φ.symm (1, (Φ (1, x)).2)).2 = x := fun x => by
    rw [show ((1 : ℝ), (Φ (1, x)).2) = Φ (1, x) from Prod.ext (h1 (1, x)).symm rfl,
      Φ.symm_apply_apply]
  have hmove' : V.IsMoveOff ρ x₀ (fun x => (Φ.symm (1, x)).2) (Θ' 1) :=
    { contDiff := hΘ'.contDiff 1
      exists_eq_self := ⟨Z', hZc', hZ'.isClosed, hid' 1⟩
      exists_eq_self' := ⟨K, hKc, hK.isClosed, fun x hx => by
        rw [← hKΦ 1 x hx, Φ.symm_apply_apply]⟩
      apply_mem := hΘ'.mapsTo 1
      point_apply := fun p hp => by
        have h2 := hΦ 1 _ (hΘ'.mapsTo 1 hp)
        rw [(hinv 1 p).2] at h2
        rw [h2, hsymm] }
  have hcont : Continuous fun x => (Φ (1, x)).2 :=
    continuous_snd.comp (Φ.continuous.comp (continuous_const.prodMk continuous_id))
  have hfig := picture_eq_map X u hρ hg hmove hmove' hsymm hcont fun p => (hinv 1 p).2
  have hsupp : D.support ⊆ column := fun q hq =>
    (D.mem_openSquare_and_mem_Icc_of_mem_support hq).1
  have hcomp : IsCompact (toCube V.height '' Z) := hZ.image (contDiff_toCube _).continuous
  have hex : ∃ D' : Diagram (footBoundary X s) (footBoundary X t), D.IsDeformableTo D' ∧
      D'.figure = D.figure.map (inCube V.height V.height (Θ 1)) := by
    refine KirbyValue.exists_isDeformableTo_of_localMotion D
      (f := fun r => inCube V.height V.height (Θ r)) isOpen_column hsupp
      ((contDiff_toCube _).comp_contDiffOn (hΘ.1.comp_contDiffOn
        (contDiff_fst.contDiffOn.prodMk ((contDiffOn_fromCube _).comp contDiff_snd.contDiffOn
          fun _ hx => hx.2)))) (fun q hq => ?_) hcomp.isClosed.isOpen_compl (fun r q hq => ?_)
      (fun r _ => (injOn_inCube V.height_pos V.height_pos (hΘ.bijective r).1).mono hsupp)
      (fun r _ q hq => injective_fderiv_inCube V.height_pos V.height_pos (hΘ.contDiff r)
        (hΘ'.contDiff r) (fun p => (hinv r p).1) (hsupp hq)) (fun r _ q hq => ?_) fun i q hq => ?_
    · rw [inCube, hΘ.2.1, toCube_fromCube V.height_pos hq]
    · rw [inCube, hid r _ fun h => hq.1 ⟨_, h, toCube_fromCube V.height_pos hq.2⟩,
        toCube_fromCube V.height_pos hq.2]
    · by_cases hqZ : q ∈ toCube V.height '' Z
      · obtain ⟨p, hp, rfl⟩ := hqZ
        refine Or.inl ?_
        have h2 := V.mem_region_carrier.1 (mem_cut.1 (hΘ.mapsTo r (hZc hp))).1
        rw [inCube_toCube V.height_pos, toCube_mem_openCube_iff V.height_pos]
        exact ⟨by linarith, by linarith⟩
      · exact Or.inr hqZ
    · have hi : (unitSquare.domRestrict (D.plaque i), Arrow.mk (D.colouring.coupon i)) ∈
          (V.picture ρ g X u).2 := hD ▸ mem_range_self i
      obtain ⟨φ, hφ, e, he⟩ := hi
      have hq' : D.plaque i q = toCube V.height (φ e (couponSquare (ρ φ e) e q)) :=
        congrFun (congrArg Prod.fst he) ⟨q, hq⟩
      have h2 := inCube_eventuallyEq_id (V := V) (hmove.eventuallyEq_id
        (apply_couponSquare_notMem_cut hρ hφ e hq))
      rw [← hq'] at h2
      rw [h2.fderiv_eq, fderiv_id]
      exact D.plaque_upward i q hq
  obtain ⟨D', hD', hfig'⟩ := hex
  exact ⟨D', hfig'.trans ((congrArg _ hD).trans hfig.symm), hD'⟩

end FurtherNotions.RelativeHandlebody.OneHandlebody

end
