/-
Smooth principal bundles are the free actions of Lie groups whose orbits are the fibres of a
submersion.
-/
import Canon.Lemmas.Gauge.BundleBase
import Canon.Lemmas.LieGroup.ExponentialMap
import Canon.Lemmas.Manifold.DenseComplImage
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.Manifold.SubmersionSection
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle

/-!
# Smooth principal bundles as free actions

Let a Lie group `G` act smoothly on the right of a manifold `Q`, and let `π : Q → M` be a smooth
map.  Then `π` is a smooth principal bundle with group `G` exactly when it is a submersion onto `M`
whose fibres are free orbits.  For a local section `s` of `π` the map `(x, g) ↦ s x · g` has an
injective differential, because a free action has immersed orbits.  It is onto the open set over
the domain of `s`, so by the count of dimensions it is a diffeomorphism onto it, and its inverse is
a local trivialisation.

## Main results

* `PrincipalBundle.injective_mfderiv_orbit`: the free orbits of a smooth action are immersed.
* `PrincipalBundle.exists_isSmooth_iff`: smooth principal bundles as free actions.
-/

open Bundle MulOpposite Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace PrincipalBundle

/-- A map whose fibres are free orbits is invariant. -/
private theorem apply_smul {G Q M : Type*} [Group G] [MulAction Gᵐᵒᵖ Q] {f : Q → M}
    (horb : ∀ p q, f p = f q ↔ ∃! g : G, op g • p = q) (g : G) (p : Q) :
    f (op g • p) = f p := by
  refine ((horb _ _).2 ⟨g, rfl, fun a ha => ?_⟩).symm
  refine mul_inv_eq_one.1 (((horb p p).1 rfl).unique ?_ (one_smul _ p))
  rw [op_mul, mul_smul, ha, ← mul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]

/-- The fibres of a principal bundle are the orbits of the group, and they are free. -/
theorem proj_eq_iff_existsUnique {G B : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace B]
    (P : PrincipalBundle.{u} G B) {p q : P.E} :
    P.proj p = P.proj q ↔ ∃! g : G, op g • p = q := by
  refine P.proj_eq_iff.trans ⟨fun ⟨g, hg⟩ => ⟨g, hg, fun a ha => ?_⟩, fun h => h.exists⟩
  refine mul_inv_eq_one.1 (P.eq_one_of_smul_eq (p := p) ?_)
  rw [op_mul, mul_smul, ha, ← hg, ← mul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [T2Space G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ]
  {HQ : Type*} [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q]
  [MulAction Gᵐᵒᵖ Q]

/-- The orbit of a point with trivial stabiliser is immersed at the point. -/
private theorem eq_zero_of_mfderiv_orbit_eq_zero
    (hs : ContMDiff (IQ.prod I) IQ ∞ fun x : Q × G => op x.2 • x.1) {p : Q}
    (hp : ∀ g : G, op g • p = p → g = 1) {X : E}
    (hX : (mfderiv I IQ (fun a : G => op a • p) 1 X : EQ) = 0) : X = 0 := by
  obtain ⟨e, -, he0, he⟩ := LieGroup.exists_exponentialMap I G
  have ho (q : Q) : ContMDiff I IQ ∞ fun a : G => op a • q :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  have ha (g : G) : ContMDiff IQ IQ ∞ fun q : Q => op g • q :=
    hs.comp (contMDiff_id.prodMk contMDiff_const)
  have hR (g x : G) : MDifferentiableAt I I (fun k : G => k * g) x :=
    LieGroup.mdifferentiableAt_mul_right g x
  let c : ℝ → Q := fun t => op (e (t • X)) • p
  have hc (t : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) IQ c t 0 := by
    have h1 := mfderiv_comp_apply_of_eq (I := I) (I' := I) (I'' := IQ)
      (g := fun a : G => op a • p) (f := fun k : G => k * e (t • X)) (1 : G)
      ((ho p).mdifferentiableAt (by simp)) (hR _ 1) (one_mul _) X
    have h2 := mfderiv_comp_apply_of_eq (I := I) (I' := IQ) (I'' := IQ)
      (g := fun q : Q => op (e (t • X)) • q) (f := fun a : G => op a • p) (1 : G)
      ((ha _).mdifferentiableAt (by simp)) ((ho p).mdifferentiableAt (by simp)) rfl X
    rw [show (fun a : G => op a • p) ∘ (fun k : G => k * e (t • X)) =
      (fun q : Q => op (e (t • X)) • q) ∘ fun a : G => op a • p from
      funext fun k => by simp only [comp_apply, op_mul, mul_smul]] at h1
    refine ((((ho p).mdifferentiableAt (by simp)).hasMFDerivAt).comp t (he X t)).congr_mfderiv
      (ContinuousLinearMap.ext_ring ?_)
    let L : E →L[ℝ] EQ := mfderiv I IQ (fun a : G => op a • p) (e (t • X))
    let A : EQ →L[ℝ] EQ := mfderiv IQ IQ (fun q : Q => op (e (t • X)) • q) (op (1 : G) • p)
    show L ((1 : ℝ) • @id E (LieGroup.rightTranslate I (e (t • X)) X)) = 0
    rw [one_smul]
    exact (h1.symm.trans h2).trans ((congrArg A hX).trans (map_zero A))
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun t => (hc t).continuousAt
  have hloc : IsLocallyConstant c := (IsLocallyConstant.iff_eventually_eq c).2 fun t => by
    have hU : IsOpen (c ⁻¹' (chartAt HQ (c t)).source) :=
      (chartAt HQ (c t)).open_source.preimage hcc
    have ht : t ∈ c ⁻¹' (chartAt HQ (c t)).source := mem_chart_source HQ (c t)
    have hd (u : ℝ) (hu : u ∈ c ⁻¹' (chartAt HQ (c t)).source) :
        HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EQ) (extChartAt IQ (c t) ∘ c) u 0 :=
      ((mdifferentiableAt_extChartAt hu).hasMFDerivAt.comp u (hc u)).congr_mfderiv
        (ContinuousLinearMap.comp_zero _)
    filter_upwards [hU.mem_nhds ht, Manifold.eventually_eq_of_mfderiv_eq_zero hU
      (fun u hu => (hd u hu).mdifferentiableAt) (fun u hu => (hd u hu).mfderiv) ht] with u hu h
    exact (extChartAt IQ (c t)).injOn (by rwa [extChartAt_source]) (mem_extChartAt_source _) h
  have h1 (t : ℝ) : e (t • X) = 1 := hp _ <| by
    refine (hloc.apply_eq_of_preconnectedSpace t 0).trans ?_
    simp [c, he0]
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t : ℝ => e (t • X)) 0 0 :=
    (hasMFDerivAt_const (1 : G) (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall h1)
  have h3 := congrArg (fun L : ℝ →L[ℝ] E => L 1) (hasMFDerivAt_unique (he X 0) h2)
  have h4 : (1 : ℝ) • @id E (LieGroup.rightTranslate I (e ((0 : ℝ) • X)) X) = 0 := h3
  rwa [one_smul, h1, LieGroup.rightTranslate, show (fun k : G => k * 1) = id from funext mul_one,
    mfderiv_id] at h4

/-- The free orbits of a smooth action of a Lie group are immersed. -/
theorem injective_mfderiv_orbit
    (hs : ContMDiff (IQ.prod I) IQ ∞ fun x : Q × G => op x.2 • x.1) {p : Q}
    (hp : ∀ g : G, op g • p = p → g = 1) (g : G) :
    Injective (mfderiv I IQ (fun a : G => op a • p) g) := by
  refine (injective_iff_map_eq_zero _).2 fun Y hY => ?_
  have ho (q : Q) : ContMDiff I IQ ∞ fun a : G => op a • q :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  have hL (a x : G) : MDifferentiableAt I I (fun k : G => a * k) x :=
    (contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_apply_of_eq (I := I) (I' := I) (I'' := IQ)
    (g := fun a : G => op a • op g • p) (f := fun k : G => g⁻¹ * k) g
    ((ho _).mdifferentiableAt (by simp)) (hL _ g) (inv_mul_cancel g) Y
  rw [show (fun a : G => op a • op g • p) ∘ (fun k : G => g⁻¹ * k) = fun a => op a • p from
    funext fun k => by simp [← mul_smul, ← op_mul]] at h1
  have h2 := eq_zero_of_mfderiv_orbit_eq_zero hs (p := op g • p) (fun a ha => ?_)
    (h1.symm.trans hY)
  · have h3 := mfderiv_comp_apply_of_eq (I := I) (I' := I) (I'' := I)
      (g := fun k : G => g * k) (f := fun k : G => g⁻¹ * k) g (hL _ _) (hL _ g)
      (inv_mul_cancel g) Y
    rw [show (fun k : G => g * k) ∘ (fun k : G => g⁻¹ * k) = id from
      funext fun k => mul_inv_cancel_left g k, mfderiv_id] at h3
    let L : E →L[ℝ] E := mfderiv I I (fun k : G => g * k) 1
    exact h3.trans ((congrArg L h2).trans (map_zero L))
  · have h := hp (g * a * g⁻¹) <| by
      rw [op_mul, mul_smul, op_mul, mul_smul, ha, ← mul_smul, ← op_mul, mul_inv_cancel, op_one,
        one_smul]
    exact (mul_eq_left (a := g)).1 (mul_inv_eq_one.1 h)

variable [FiniteDimensional ℝ EQ] [IQ.Boundaryless] [SecondCountableTopology G]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  [BoundarylessManifold IM M] [SecondCountableTopology M] {f : Q → M}

/-- The translates of a local section are local coordinates of the total space. -/
private theorem isLocalDiffeomorphAt_smul_section
    (hs : ContMDiff (IQ.prod I) IQ ∞ fun x : Q × G => op x.2 • x.1) (hf : ContMDiff IQ IM ∞ f)
    (horb : ∀ p q, f p = f q ↔ ∃! g : G, op g • p = q) {U : Set M} (hU : IsOpen U) {s : M → Q}
    (hsU : ContMDiffOn IM IQ ∞ s U) (hsf : ∀ x ∈ U, f (s x) = x) {z : M × G} (hz : z.1 ∈ U) :
    IsLocalDiffeomorphAt (IM.prod I) IQ ∞ (fun z : M × G => op z.2 • s z.1) z := by
  have := LieGroup.boundarylessManifold I G
  have : CompleteSpace EQ := FiniteDimensional.complete ℝ EQ
  have : CompleteSpace (EM × E) := FiniteDimensional.complete ℝ _
  set Φ : M × G → Q := fun z => op z.2 • s z.1
  have hfΦ {w : M × G} (hw : w.1 ∈ U) : f (Φ w) = w.1 :=
    (apply_smul horb _ _).trans (hsf _ hw)
  have hUo : IsOpen (U ×ˢ (univ : Set G)) := hU.prod isOpen_univ
  have hΦ : ContMDiffOn (IM.prod I) IQ ∞ Φ (U ×ˢ univ) :=
    hs.comp_contMDiffOn ((hsU.comp contMDiffOn_fst fun w hw => hw.1).prodMk contMDiffOn_snd)
  have hΦz {w : M × G} (hw : w.1 ∈ U) : ContMDiffAt (IM.prod I) IQ ∞ Φ w :=
    hΦ.contMDiffAt (hUo.mem_nhds ⟨hw, mem_univ _⟩)
  let L : EM × E →L[ℝ] EQ := mfderiv (IM.prod I) IQ Φ z
  have hL : Injective L := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 : v.1 = 0 := by
      have h := mfderiv_comp_apply (I' := IQ) (I'' := IM) (g := f) (f := Φ) z
        (hf.mdifferentiableAt (by simp)) ((hΦz hz).mdifferentiableAt (by simp)) v
      have he : f ∘ Φ =ᶠ[𝓝 z] Prod.fst := by
        filter_upwards [hUo.mem_nhds ⟨hz, mem_univ _⟩] with w hw using hfΦ hw.1
      rw [he.mfderiv_eq, mfderiv_fst] at h
      let A : EQ →L[ℝ] EM := mfderiv IQ IM f (Φ z)
      exact h.trans ((congrArg A hv).trans (map_zero A))
    have h2 : v.2 = 0 := by
      have h := mfderiv_comp_apply (I := I) (I' := IM.prod I) (I'' := IQ) (g := Φ)
        (f := fun a : G => (z.1, a)) z.2 ((hΦz hz).mdifferentiableAt (by simp))
        ((contMDiff_const.prodMk contMDiff_id).mdifferentiableAt (n := ∞) (by simp)) v.2
      rw [mfderiv_prod_right] at h
      refine (injective_iff_map_eq_zero _).1 (injective_mfderiv_orbit hs (p := s z.1) (fun g h =>
        ((horb _ _).1 rfl).unique h (one_smul _ _)) z.2) v.2
        (h.trans (Eq.trans (congrArg L ?_) hv))
      exact Prod.ext h1.symm rfl
    exact Prod.ext h1 h2
  have hle : finrank ℝ EQ ≤ finrank ℝ (EM × E) := by
    by_contra hlt
    let φ := extChartAt IQ (Φ z)
    have hS : IsOpen ((U ×ˢ univ) ∩ Φ ⁻¹' φ.source) :=
      hΦ.continuousOn.isOpen_inter_preimage hUo (isOpen_extChartAt_source _)
    have hd := Manifold.dense_compl_image_of_contMDiffOn (I := IM.prod I) hS
      ((contMDiffOn_extChartAt (I := IQ) (x := Φ z) (n := 1)).comp ((hΦ.of_le (by simp)).mono
        inter_subset_left) fun w hw => by simpa [φ] using hw.2) (not_le.1 hlt)
    have hV : IsOpen (φ.target ∩ φ.symm ⁻¹' (f ⁻¹' U)) :=
      (continuousOn_extChartAt_symm _).isOpen_inter_preimage (isOpen_extChartAt_target _)
        (hU.preimage hf.continuous)
    obtain ⟨y, hy, hy'⟩ := hd.inter_open_nonempty _ hV ⟨φ (Φ z), mem_extChartAt_target _, by
      simpa [φ, hfΦ hz] using hz⟩
    obtain ⟨g, hg, -⟩ := (horb (s (f (φ.symm y))) (φ.symm y)).1 (hsf _ hy.2)
    exact hy' ⟨(f (φ.symm y), g), ⟨⟨hy.2, mem_univ _⟩, by
      simpa [Φ, hg] using φ.map_target hy.1⟩, (congrArg φ hg).trans (φ.right_inv hy.1)⟩
  have hbij : Bijective L := ⟨hL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (le_antisymm (LinearMap.finrank_le_finrank_of_injective hL) hle)).1 hL⟩
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (by filter_upwards [hUo.mem_nhds ⟨hz, mem_univ _⟩] with w hw using hΦz hw.1) hbij

/-- A submersion whose fibres are free orbits is trivial over small open sets. -/
private theorem exists_smoothTrivialization
    (hs : ContMDiff (IQ.prod I) IQ ∞ fun x : Q × G => op x.2 • x.1) (hf : ContMDiff IQ IM ∞ f)
    (hsurj : Surjective f) (hsub : ∀ q, Surjective (mfderiv IQ IM f q))
    (horb : ∀ p q, f p = f q ↔ ∃! g : G, op g • p = q) (b : M) :
    ∃ e : Trivialization G f, b ∈ e.baseSet ∧
      (∀ q ∈ e.source, ∀ g : G, (e (op g • q)).2 = (e q).2 * g) ∧
      ContMDiffOn IQ (IM.prod I) ∞ e e.source ∧
      ContMDiffOn (IM.prod I) IQ ∞ e.toOpenPartialHomeomorph.symm e.target := by
  obtain ⟨p, rfl⟩ := hsurj b
  obtain ⟨s, -, h1, h2⟩ := Manifold.exists_contMDiffAt_section_of_finiteDimensional hf (hsub p)
  obtain ⟨U, hUs, hU, hpU⟩ := eventually_nhds_iff.1 (h1.and h2)
  have hsU : ContMDiffOn IM IQ ∞ s U := fun x hx => (hUs x hx).1.contMDiffWithinAt
  have hsf : ∀ x ∈ U, f (s x) = x := fun x hx => (hUs x hx).2
  choose! τ hτ using fun (q : Q) (hq : f q ∈ U) => ((horb (s (f q)) q).1 (hsf _ hq)).exists
  have huniq {q : Q} {a b : G} (h : op a • q = op b • q) : a = b :=
    ((horb q (op b • q)).1 (apply_smul horb b q).symm).unique h rfl
  let Φ : M × G → Q := fun z => op z.2 • s z.1
  let Ψ : Q → M × G := fun q => (f q, τ q)
  have hUo : IsOpen (U ×ˢ (univ : Set G)) := hU.prod isOpen_univ
  have hΦ : ContMDiffOn (IM.prod I) IQ ∞ Φ (U ×ˢ univ) :=
    hs.comp_contMDiffOn ((hsU.comp contMDiffOn_fst fun w hw => hw.1).prodMk contMDiffOn_snd)
  have hfΦ {w : M × G} (hw : w.1 ∈ U) : f (Φ w) = w.1 :=
    (apply_smul horb _ _).trans (hsf _ hw)
  have hΨΦ {w : M × G} (hw : w.1 ∈ U) : Ψ (Φ w) = w := by
    refine Prod.ext (hfΦ hw) (huniq (q := s w.1) ?_)
    have h := hτ (Φ w) (by rwa [hfΦ hw])
    rwa [hfΦ hw] at h
  have hΦΨ {q : Q} (hq : f q ∈ U) : Φ (Ψ q) = q := hτ q hq
  have hΨ : ContMDiffOn IQ (IM.prod I) ∞ Ψ (f ⁻¹' U) := fun q hq => by
    have hl := isLocalDiffeomorphAt_smul_section hs hf horb hU hsU hsf (z := Ψ q) hq
    have hq' : op (Ψ q).2 • s (Ψ q).1 = q := hτ q hq
    have hj : ContMDiffAt IQ (IM.prod I) ∞ hl.localInverse q := by
      have h := hl.localInverse_contMDiffAt
      rwa [hq'] at h
    have hr : ∀ᶠ y in 𝓝 q, Φ (hl.localInverse y) = y := by
      have h := hl.localInverse_eventuallyEq_right
      rwa [hq'] at h
    have hjq : hl.localInverse q = Ψ q := by
      have h := hl.localInverse_left_inv hl.localInverse_mem_target
      rwa [hq'] at h
    refine (hj.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hr, hj.continuousAt.preimage_mem_nhds
      (hUo.mem_nhds (by rw [hjq]; exact ⟨hq, mem_univ _⟩))] with y hy hy'
    exact (congrArg Ψ hy).symm.trans (hΨΦ hy'.1)
  refine ⟨{ toFun := Ψ, invFun := Φ, source := f ⁻¹' U, target := U ×ˢ univ, baseSet := U
            map_source' := fun q hq => ⟨hq, mem_univ _⟩
            map_target' := fun w hw => mem_preimage.2 (hfΦ hw.1 ▸ hw.1)
            left_inv' := fun q hq => hΦΨ hq
            right_inv' := fun w hw => hΨΦ hw.1
            open_source := hU.preimage hf.continuous
            open_target := hUo
            continuousOn_toFun := hΨ.continuousOn
            continuousOn_invFun := hΦ.continuousOn
            open_baseSet := hU
            source_eq := rfl
            target_eq := rfl
            proj_toFun := fun _ _ => rfl }, hpU, fun q hq g => huniq (q := s (f q)) ?_, hΨ, hΦ⟩
  have h := hτ (op g • q) (by rwa [apply_smul horb])
  rw [apply_smul horb] at h
  show op (τ (op g • q)) • s (f q) = op (τ q * g) • s (f q)
  rw [h, op_mul, mul_smul, hτ q hq]

/-- **Smooth principal bundles are free actions.** Let a Lie group act smoothly on the right of a
manifold `Q`. A map from `Q` to a manifold `M` is a smooth principal bundle exactly when it is a
submersion onto `M` whose fibres are free orbits. -/
theorem exists_isSmooth_iff [ContinuousSMul Gᵐᵒᵖ Q]
    (hs : ContMDiff (IQ.prod I) IQ ∞ fun x : Q × G => op x.2 • x.1) :
    (∃ h h', IsSmooth IM I IQ (PrincipalBundle.mk (G := G) Q f h h')) ↔
      ContMDiff IQ IM ∞ f ∧ Surjective f ∧ (∀ q, Surjective (mfderiv IQ IM f q)) ∧
        ∀ p q, f p = f q ↔ ∃! g : G, op g • p = q := by
  refine ⟨fun ⟨h, h', hP⟩ => ?_, fun ⟨hf, hsurj, hsub, horb⟩ => ?_⟩
  · let P : PrincipalBundle G M := PrincipalBundle.mk Q f h h'
    exact ⟨hP.contMDiff_proj, P.surjective_proj, hP.surjective_mfderiv_proj,
      fun p q => P.proj_eq_iff_existsUnique⟩
  · have ht := exists_smoothTrivialization hs hf hsurj hsub horb
    exact ⟨fun g p => apply_smul horb g.unop p, fun b => (ht b).imp fun e he => ⟨he.1, he.2.1⟩,
      hf, ht, hs⟩

end PrincipalBundle
