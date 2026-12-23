/-
Hitchin's connection over the moduli space in a local section of the circle bundle.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Families
import Canon.Lemmas.FurtherTheory.Faithful.Flatness.Model
import Canon.Lemmas.FurtherTheory.Faithful.Flatness.Sections
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Existence

/-!
# Hitchin's connection in a local section of the circle bundle

The germs of the families of sections over the coordinate space of Teichmüller space, near every
point of the circle bundle, for the operators of Hitchin's connection.

## Main results

* `FurtherTheory.Faithful.isFirstOrder_coordCurvature`: the curvature has order at most one.
-/

open Filter FlatConnection Module QuantumRep.SUn Disproofs
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

open smoothGerm

variable {g n N : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}

/-- The weight of a section of a power of the line bundle. -/
theorem mem_smoothSections_iff_exp {k : ℕ+} {s : IrrTotal Q → ℂ} : s ∈ Q.smoothSections k ↔
    ContMDiff (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ s ∧ ∀ τ p,
      s (rotation Q.toPrequantumModuli τ p) * Complex.exp ((k : ℕ) * τ * Complex.I) = s p := by
  refine and_congr_right fun _ => ⟨fun h τ p => ?_, fun h c p q hpq => ?_⟩
  · have h1 := h (Circle.exp τ) p (rotation Q.toPrequantumModuli τ p) rfl
    rwa [Circle.coe_exp, ← Complex.exp_nat_mul, ← mul_assoc] at h1
  · obtain ⟨τ, rfl⟩ := Circle.exp_surjective c
    obtain rfl : rotation Q.toPrequantumModuli τ p = q := Subtype.ext hpq
    rw [Circle.coe_exp, ← Complex.exp_nat_mul, ← mul_assoc]
    exact h τ p

/-- Holomorphy of a section does not depend on the point of the fibre. -/
theorem isHolomorphicAt_iff_of_projIrr_eq {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {k : ℕ+} {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k)
    {p q : IrrTotal Q} (hpq : Q.projIrr p = Q.projIrr q) :
    Q.IsHolomorphicAt h hh k s p ↔ Q.IsHolomorphicAt h hh k s q := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  obtain ⟨e, he, hev⟩ := exists_frame Q h hh k (Q.projIrr p)
  obtain ⟨φ, hφ, hφs⟩ := exists_coefficient hπ Q.surjective_mfderiv_proj (surjective_projIrr Q)
    hs.1 he.1 (fun p q hpq => by
      obtain ⟨c, hc⟩ := (Q.proj_eq_iff p.1 q.1).1 (congrArg Subtype.val hpq)
      rw [← hs.2 c p q hc, ← he.2 c p q hc]
      ring) (hev.mono fun p hp => hp.1)
  have h1 : ∀ r, Q.projIrr r = Q.projIrr p → (Q.IsHolomorphicAt h hh k s r ↔
      IsHolomorphicFunctionAt (𝓡 (moduliDim g n)) (Q.complexStructure h hh) φ (Q.projIrr p)) :=
    fun r hr => by
      have h2 : Tendsto Q.projIrr (𝓝 r) (𝓝 (Q.projIrr p)) := hr ▸ hπ.continuous.continuousAt
      have h3 := (eventually_comap.1 hev).self_of_nhds r hr
      rw [← hr]
      exact (isHolomorphicSectionAt_congr ((h2.eventually (eventually_comap.1 hφs)).mono
        fun q hq => hq q rfl)).trans (isHolomorphicSectionAt_mul_iff Q.θ k
          ((hπ r).mdifferentiableAt (by simp)) (Q.surjective_mfderiv_proj r) (hφ _)
          ((he.1 r).mdifferentiableAt (by simp)) h3.1 h3.2)
  exact (h1 p rfl).trans (h1 q hpq.symm).symm

variable (Q C) in
/-- The complex structures of the points of the coordinate space. -/
def coordStructure (y : EuclideanSpace ℝ (Fin N)) (m : irreducibleModuli g n d) :
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) :=
  (Q.complexStructureData (C.lift y) (C.isTeichmullerPoint_lift y) m).1

variable (Q C) in
/-- A local section of the circle bundle and holomorphic coordinates of the moduli space near a
point, for the points of the coordinate space near `y₀`. -/
structure LocalCoordinates (y₀ : EuclideanSpace ℝ (Fin N)) (p₀ : IrrTotal Q) where
  /-- The number of coordinates. -/
  dim : ℕ
  /-- The coordinates. -/
  coord : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → Fin dim → ℂ
  /-- The local section. -/
  lift : EuclideanSpace ℝ (Fin (moduliDim g n)) → IrrTotal Q
  /-- The real basis. -/
  basis : Module.Basis (Fin dim ⊕ Fin dim) ℝ (EuclideanSpace ℝ (Fin (moduliDim g n)))
  contMDiffAt_coord : letI := Q.charted
    ∀ᶠ x in 𝓝 (y₀, Q.projIrr p₀), ContMDiffAt (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod
      (𝓡 (moduliDim g n))) 𝓘(ℝ, Fin dim → ℂ) ∞
        (fun x : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => coord x.1 x.2) x
  bijective_coord : letI := Q.charted
    Function.Bijective (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin dim → ℂ) (coord y₀) (Q.projIrr p₀))
  holomorphic_coord : letI := Q.charted
    ∀ᶠ x in 𝓝 (y₀, Q.projIrr p₀), ∀ v,
      rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin dim → ℂ) (coord x.1) x.2
          (coordStructure Q C x.1 x.2 v) =
        Complex.I • rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin dim → ℂ) (coord x.1) x.2 v
  lift_apply : letI := Q.charted
    lift (chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀) (Q.projIrr p₀)) = p₀
  isLocalSection : letI := Q.charted
    IsLocalSection (EuclideanSpace ℝ (Fin (moduliDim g n + 1))) Q.projIrr
      (chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀)) lift
        (chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀) (Q.projIrr p₀))

/-- There are local coordinates near every point. -/
theorem nonempty_localCoordinates (H : letI := Q.charted; HasHolomorphicFamilies g n d)
    (y₀ : EuclideanSpace ℝ (Fin N)) (p₀ : IrrTotal Q) : Nonempty (LocalCoordinates Q C y₀ p₀) := by
  let := Q.charted
  have := Q.isManifold
  obtain ⟨r, ζ, hζ, hb, hζJ⟩ := H.exists_coordinates C.isTeichmullerPoint_lift C.contDiff_lift
    (J := coordStructure Q C) (fun t m => (Q.complexStructureData (C.lift t) _ m).2) y₀
      (Q.projIrr p₀)
  obtain ⟨σ, hσp, hσ⟩ := exists_isLocalSection Q.contMDiff_proj (Q.surjective_mfderiv_proj p₀)
  have hr : Module.finrank ℝ (EuclideanSpace ℝ (Fin (moduliDim g n))) =
      Fintype.card (Fin r ⊕ Fin r) := by
    have h1 := (LinearEquiv.ofBijective
      (rawDeriv (𝓡 (moduliDim g n)) 𝓘(ℝ, Fin r → ℂ) (ζ y₀) (Q.projIrr p₀)).toLinearMap
        hb).finrank_eq
    rw [h1, Module.finrank_pi_fintype]
    simp [mul_two]
  exact ⟨⟨r, ζ, σ, (Module.finBasis ℝ _).reindex (finCongr hr |>.trans (Fintype.equivFin _).symm),
    hζ, hb, hζJ, hσp, hσ⟩⟩

namespace LocalCoordinates

variable {y₀ : EuclideanSpace ℝ (Fin N)} {p₀ : IrrTotal Q} (L : LocalCoordinates Q C y₀ p₀)

/-- In the local coordinates the moduli space is a family of Kähler manifolds. -/
theorem isKaehlerFamilyAt : letI := Q.charted
    IsKaehlerFamilyAt (pullForm Q.θ L.lift)
      (chartFamily (chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀))
        (coordStructure Q C))
      (fun z => L.coord z.1
        ((chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀)).symm z.2))
      (y₀, chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀) (Q.projIrr p₀)) := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  have h1 : (chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀)).symm
      (chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀) (Q.projIrr p₀)) =
        Q.projIrr p₀ := (chartAt _ _).left_inv (mem_chart_source _ _)
  exact L.isLocalSection.isKaehlerFamilyAt (isCircleConnection Q.toPrequantumModuli)
    (Ω₀ := Q.symplecticForm) (Ω := curvatureMap Q) Q.curvature (fun _ _ _ => rfl)
    (eq_zero_of_curvatureMap Q) (by rw [h1]; exact L.contMDiffAt_coord)
    (by rw [h1]; exact L.bijective_coord) (by rw [h1]; exact L.holomorphic_coord)
    (.of_forall fun z v w => congrArg (2 * Real.pi * ·)
      (form_complexStructure Q (C.lift z.1) (C.isTeichmullerPoint_lift z.1) z.2 v w))

/-- The chart from the parameters and the points of the vector space. -/
theorem tendsto_chart_symm : letI := Q.charted
    Tendsto (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (moduliDim g n)) =>
      (z.1, (chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀)).symm z.2))
      (𝓝 (y₀, chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀) (Q.projIrr p₀)))
      (𝓝 (y₀, Q.projIrr p₀)) := by
  let := Q.charted
  set c := chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀)
  have h1 : c.symm (c (Q.projIrr p₀)) = Q.projIrr p₀ := c.left_inv (mem_chart_source _ _)
  have h2 := (c.continuousAt_symm (c.map_source (mem_chart_source _ (Q.projIrr p₀)))).tendsto
  rw [h1] at h2
  exact continuousAt_fst.tendsto.prodMk_nhds (h2.comp continuousAt_snd.tendsto)

include L in
/-- The holomorphic coordinates are smooth near the point. -/
theorem eventually_contDiffAt_coord : letI := Q.charted
    ∀ᶠ z in 𝓝 (y₀, chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀) (Q.projIrr p₀)),
      ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (moduliDim g n)) =>
        L.coord z.1 ((chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀)).symm z.2))
          z := by
  let := Q.charted
  have := Q.isManifold
  set c := chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀)
  have hci : ContMDiffOn (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) ∞ c.symm c.target :=
    contMDiffOn_chart_symm
  filter_upwards [tendsto_chart_symm.eventually L.contMDiffAt_coord,
    continuousAt_snd.eventually (c.open_target.mem_nhds (c.map_source (mem_chart_source _ _)))]
      with z hz hzt
  exact (fderiv_comp_chart (ζ := L.coord) hci hzt hz).1

/-- Every germ is that of a family of sections. -/
theorem exists_isSectionFamily (k : ℕ+) : letI := Q.charted
    ∀ F ∈ smoothNear (y₀, chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀)
        (Q.projIrr p₀)),
      ∃ S, IsSectionFamily Q k S ∧ IsGermOf F fun z => S z.1 (L.lift z.2) := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  intro F hF
  obtain ⟨e, he, hev⟩ := exists_frame Q (C.lift y₀) (C.isTeichmullerPoint_lift y₀) k (Q.projIrr p₀)
  have he' := mem_smoothSections_iff_exp.1 he
  obtain ⟨S, hS, hSr, hFS⟩ := L.isLocalSection.exists_family
    (isCircleConnection Q.toPrequantumModuli) he'.1 he'.2 (by
      rw [L.lift_apply]
      exact ((eventually_comap.1 hev).self_of_nhds p₀ rfl).1) hF
  exact ⟨S, ⟨hS, fun y => mem_smoothSections_iff_exp.2
    ⟨hS.comp (contMDiff_const.prodMk contMDiff_id), hSr y⟩⟩, hFS⟩

/-- There is a family of holomorphic sections without zeros near the point. -/
theorem exists_isUnit (k : ℕ+) : letI := Q.charted
    ∀ Φ : smoothGerm (y₀, chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀)
        (Q.projIrr p₀)),
      ∃ F ∈ smoothNear _, IsUnit F ∧
        (L.isKaehlerFamilyAt.hitchinFrame L.basis ((k : ℕ) * Complex.I) Φ).IsHolomorphic F := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  intro Φ
  obtain ⟨V, U, f, hV, hyV, hU, hpU, hf, hfr, hfJ⟩ :=
    (isCircleConnection Q.toPrequantumModuli).exists_frame (by simp) (Ω := Q.symplecticForm)
      Q.curvature (t₀ := y₀) (p₀ := p₀) (J := fun y m => coordStructure Q C y m) (ζ := L.coord)
      L.contMDiffAt_coord L.bijective_coord L.holomorphic_coord
      (.of_forall fun z v w =>
        form_complexStructure Q (C.lift z.1) (C.isTeichmullerPoint_lift z.1) z.2 v w)
  have hU₀ : ∀ᶠ x in 𝓝 (chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀)
      (Q.projIrr p₀)), L.lift x ∈ U :=
    L.isLocalSection.contMDiffAt.self_of_nhds.continuousAt.eventually
      (hU.mem_nhds (by rwa [L.lift_apply]))
  have hU' : ∀ᶠ z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (moduliDim g n)) in
      𝓝 (y₀, chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀) (Q.projIrr p₀)),
        z.1 ∈ V ∧ L.lift z.2 ∈ U := by
    filter_upwards [continuousAt_fst.eventually (hV.mem_nhds hyV), continuousAt_snd.eventually hU₀]
      with z h1 h2 using ⟨h1, h2⟩
  exact L.isLocalSection.exists_isUnit (isCircleConnection Q.toPrequantumModuli) rfl
    L.isKaehlerFamilyAt L.basis (f := f)
    (hU'.mono fun z hz => hf.contMDiffAt ((hV.prod hU).mem_nhds hz))
    (hU'.mono fun z hz τ => (hfr τ _ hz.2).2 z.1) (by
      rw [L.lift_apply]
      exact (hfJ y₀ hyV p₀ hpU).1)
    (hU'.mono fun z hz => (hfJ z.1 hz.1 _ hz.2).2)

/-- A holomorphic function extends to a family of holomorphic functions. -/
theorem exists_function (k : ℕ+) {f : irreducibleModuli g n d → ℂ}
    (hf : ∀ᶠ m in 𝓝 (Q.projIrr p₀),
      IsHolomorphicModuliFunctionAt Q (C.lift y₀) (C.isTeichmullerPoint_lift y₀) f m) :
    letI := Q.charted
    ∀ Φ : smoothGerm (y₀, chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀)
        (Q.projIrr p₀)), ∃ F ∈ smoothNear _,
      (∀ a, (L.isKaehlerFamilyAt.hitchinFrame L.basis ((k : ℕ) * Complex.I) Φ).del
        (Sum.inr a) F = 0) ∧ ∃ φ, IsGermOf F φ ∧
          ∀ᶠ x in 𝓝 (chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀)
            (Q.projIrr p₀)), φ (y₀, x) = f (Q.projIrr (L.lift x)) := by
  let := Q.charted
  have := Q.isManifold
  intro Φ
  set c := chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀)
  have hci : ContMDiffOn (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) ∞ c.symm c.target :=
    contMDiffOn_chart_symm
  have hct : ∀ᶠ x in 𝓝 (c (Q.projIrr p₀)), x ∈ c.target :=
    c.open_target.mem_nhds L.isLocalSection.mem_target
  have hcs : Tendsto c.symm (𝓝 (c (Q.projIrr p₀))) (𝓝 (Q.projIrr p₀)) :=
    c.tendsto_symm (mem_chart_source _ _)
  obtain ⟨φ, hφ, hφf, hφJ⟩ := L.isKaehlerFamilyAt.exists_extension L.eventually_contDiffAt_coord
    (f := fun x => f (c.symm x)) (by
      filter_upwards [hcs.eventually hf, hct] with x hx hxt
      exact (hx.1.comp x (hci.contMDiffAt (c.open_target.mem_nhds hxt))).contDiffAt) (by
      filter_upwards [hcs.eventually hf, hct] with x hx hxt v
      have hd := hx.1.mdifferentiableAt (by simp)
      rw [fderiv_comp_symm_apply hci hd hxt, fderiv_comp_symm_apply hci hd hxt,
        rawDeriv_chartFamily (z := (y₀, x)) hxt]
      exact hx.2 _)
  refine ⟨smoothGerm.mk φ hφ.self_of_nhds, ⟨φ, hφ, isGermOf_mk _⟩,
    L.isKaehlerFamilyAt.del_eq_zero L.basis (isGermOf_mk _) hφJ, φ, isGermOf_mk _, ?_⟩
  filter_upwards [hφf, L.isLocalSection.proj] with x hx hxπ
  rw [hx, hxπ]

/-- A holomorphic section extends to a family of holomorphic sections. -/
theorem exists_section {k : ℕ+} {s : IrrTotal Q → ℂ} (hs : s ∈ Q.smoothSections k)
    (hsJ : ∀ᶠ p in 𝓝 p₀,
      Q.IsHolomorphicAt (C.lift y₀) (C.isTeichmullerPoint_lift y₀) k s p) :
    letI := Q.charted
    ∀ Φ : smoothGerm (y₀, chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀)
        (Q.projIrr p₀)), ∃ F ∈ smoothNear _,
      (L.isKaehlerFamilyAt.hitchinFrame L.basis ((k : ℕ) * Complex.I) Φ).IsHolomorphic F ∧
        ∃ f, IsGermOf F f ∧
          ∀ᶠ x in 𝓝 (chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀)
            (Q.projIrr p₀)), f (y₀, x) = s (L.lift x) := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  intro Φ
  obtain ⟨F₀, h₀, hu₀, hF₀⟩ := L.exists_isUnit k Φ
  have hσ := L.isLocalSection.contMDiffAt.self_of_nhds.continuousAt.tendsto
  rw [L.lift_apply] at hσ
  have hx : Tendsto (fun x : EuclideanSpace ℝ (Fin (moduliDim g n)) => (y₀, x))
      (𝓝 (chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀) (Q.projIrr p₀)))
      (𝓝 (y₀, chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀) (Q.projIrr p₀))) :=
    (continuous_const.prodMk continuous_id).tendsto _
  have h1 := L.isLocalSection.isComplexLinearOver_iff (isCircleConnection Q.toPrequantumModuli) rfl
    (t₀ := y₀) (k := k) (S := fun _ => s) (J := coordStructure Q C)
    (.of_forall fun z => (hs.1.comp contMDiff_snd) _)
    (.of_forall fun z τ => (mem_smoothSections_iff_exp.1 hs).2 τ _)
  refine L.isKaehlerFamilyAt.exists_isHolomorphic L.basis L.eventually_contDiffAt_coord h₀ hu₀ hF₀
    (u := fun x => s (L.lift x)) ?_ ?_
  · exact L.isLocalSection.contMDiffAt.mono fun x hx => (hs.1.contMDiffAt.comp x hx).contDiffAt
  · filter_upwards [hx.eventually h1, hσ.eventually hsJ] with x hx hxJ
    exact hx.1 hxJ

section Family

variable {k : ℕ+} {S : EuclideanSpace ℝ (Fin N) → IrrTotal Q → ℂ} (hS : IsSectionFamily Q k S)
include hS

/-- The germ of a family of sections is smooth near the point. -/
theorem mem_smoothNear_of_isSectionFamily : letI := Q.charted
    ∀ {F : smoothGerm (y₀, chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀)
        (Q.projIrr p₀))}, IsGermOf F (fun z => S z.1 (L.lift z.2)) → F ∈ smoothNear _ := by
  let := Q.charted
  have := Q.isManifold
  intro F hF
  exact ⟨_, L.isLocalSection.eventually_contDiffAt hS.contMDiff y₀, hF⟩

/-- The covariant derivative of a family of sections in the local section. -/
theorem eventually_familyCov_eq
    (U : EuclideanSpace ℝ (Fin N) → Fin N → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ) (i : Fin N) :
    letI := Q.charted
    ∀ᶠ z in 𝓝 (y₀, chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀) (Q.projIrr p₀)),
      familyCov U i S z.1 (L.lift z.2) = fderiv ℝ (fun z => S z.1 (L.lift z.2)) z
        (EuclideanSpace.single i 1, 0) - U z.1 i (S z.1) (L.lift z.2) := by
  let := Q.charted
  have := Q.isManifold
  filter_upwards [L.isLocalSection.eventually_contDiffAt hS.contMDiff y₀] with z hz
  rw [familyCov, ← (hz.differentiableAt (by simp)).lineDeriv_eq_fderiv, lineDeriv]
  simp

/-- Families of holomorphic sections in terms of germs. -/
theorem isHolomorphic_iff : letI := Q.charted
    ∀ {F Φ : smoothGerm (y₀, chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀)
        (Q.projIrr p₀))}, IsGermOf F (fun z => S z.1 (L.lift z.2)) →
      ((L.isKaehlerFamilyAt.hitchinFrame L.basis ((k : ℕ) * Complex.I) Φ).IsHolomorphic F ↔
        ∀ᶠ z in 𝓝 (y₀, chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀)
          (Q.projIrr p₀)),
          Q.IsHolomorphicAt (C.lift z.1) (C.isTeichmullerPoint_lift z.1) k (S z.1)
            (L.lift z.2)) := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  intro F Φ hF
  exact L.isLocalSection.isHolomorphic_iff (isCircleConnection Q.toPrequantumModuli) rfl
    (.of_forall fun z => hS.contMDiff _)
    (.of_forall fun z τ => (mem_smoothSections_iff_exp.1 (hS.mem z.1)).2 τ _) L.isKaehlerFamilyAt
    L.basis hF

/-- A family of sections that is holomorphic along the local section is holomorphic near it. -/
theorem eventually_isHolomorphicAt : letI := Q.charted
    (∀ᶠ z in 𝓝 (y₀, chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀) (Q.projIrr p₀)),
      Q.IsHolomorphicAt (C.lift z.1) (C.isTeichmullerPoint_lift z.1) k (S z.1) (L.lift z.2)) →
    ∀ᶠ z in 𝓝 (y₀, chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀) (Q.projIrr p₀)),
      ∀ᶠ q in 𝓝 (L.lift z.2),
        Q.IsHolomorphicAt (C.lift z.1) (C.isTeichmullerPoint_lift z.1) k (S z.1) q := by
  let := Q.charted
  have := Q.isManifold
  intro h
  set c := chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀)
  have hct : ∀ᶠ x in 𝓝 (c (Q.projIrr p₀)), x ∈ c.target :=
    c.open_target.mem_nhds L.isLocalSection.mem_target
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  filter_upwards [h.eventually_nhds, continuousAt_snd.eventually hct,
    continuousAt_snd.eventually L.isLocalSection.proj.eventually_nhds] with z hz hzt hzπ
  have h1 : Tendsto (fun q => (z.1, c (Q.projIrr q))) (𝓝 (L.lift z.2)) (𝓝 z) := by
    have h2 : Q.projIrr (L.lift z.2) ∈ c.source := hzπ.self_of_nhds ▸ c.map_target hzt
    have h3 := (c.continuousAt h2).comp (f := Q.projIrr) hπ.continuous.continuousAt
    have h4 : c (Q.projIrr (L.lift z.2)) = z.2 := by rw [hzπ.self_of_nhds, c.right_inv hzt]
    have h5 := (continuousAt_const (y := z.1)).prodMk h3
    simpa only [ContinuousAt, Function.comp_apply, h4] using h5
  have h6 : ∀ᶠ q in 𝓝 (L.lift z.2), Q.projIrr q ∈ c.source :=
    hπ.continuous.continuousAt.eventually (c.open_source.mem_nhds
      (hzπ.self_of_nhds ▸ c.map_target hzt))
  have h7 : Tendsto (fun q => c (Q.projIrr q)) (𝓝 (L.lift z.2)) (𝓝 z.2) :=
    continuousAt_snd.tendsto.comp h1
  filter_upwards [h1.eventually hz, h7.eventually hzπ, h6] with q hq hqπ hqs
  refine (isHolomorphicAt_iff_of_projIrr_eq (C.isTeichmullerPoint_lift z.1) (hS.mem z.1) ?_).1 hq
  rw [hqπ, c.left_inv hqs]

end Family

section Operator

variable {ι : Type*} [Fintype ι] {H : ι → irreducibleModuli g n d → ℝ}
  {X Y : ι → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : ι → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
  (hF : letI := Q.charted; letI := Q.isManifold;
    IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H X Y W)
  (hJ : letI := Q.charted; ∀ i j,
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => Q.dFunction (H j) q.2
        (Q.complexStructure (C.lift q.1) (C.isTeichmullerPoint_lift q.1) q.2 (Y i q.2)))
  {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}
  (hφ : letI := Q.charted;
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => φ q.1 q.2)
  {ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ} {k : ℕ+}
  {S : EuclideanSpace ℝ (Fin N) → IrrTotal Q → ℂ} (hS : IsSectionFamily Q k S)

include hF hJ hφ hS

/-- **Hitchin's connection on germs.** -/
theorem isGermOf_connection (i : Fin N) : letI := Q.charted
    ∀ {F Φ μ : smoothGerm (y₀, chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀)
        (Q.projIrr p₀))}, IsGermOf F (fun z => S z.1 (L.lift z.2)) →
      IsGermOf Φ (fun z => (φ z.1 ((chartAt (EuclideanSpace ℝ (Fin (moduliDim g n)))
        (Q.projIrr p₀)).symm z.2) : ℂ)) →
      IsGermOf μ (fun z => k * ψ z.1 i ((chartAt (EuclideanSpace ℝ (Fin (moduliDim g n)))
        (Q.projIrr p₀)).symm z.2) / (4 * (k + Nat.gcd n d.val))) →
      IsGermOf ((L.isKaehlerFamilyAt.hitchinFrame L.basis ((k : ℕ) * Complex.I) Φ).connection
        (4 * (k + Nat.gcd n d.val) : ℂ)⁻¹ (smoothGerm.deriv (EuclideanSpace.single i 1, 0)) μ F)
        fun z => familyCov (moduliOperator Q C X Y W φ ψ k) i S z.1 (L.lift z.2) := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  intro F Φ μ hFS hΦ hμ
  have hD := differentiable_complexStructure hF hJ
  let J' : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d →
      EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) :=
    fun y m => (isLinearMap_coordVariation hD y i m).mk'.toContinuousLinearMap
  have hA := hF.contMDiff_hitchinCoeff (T := EuclideanSpace ℝ (Fin N))
    (J := fun y => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y))
    (J' := fun y => coordVariation Q C y i) (contMDiff_curvatureMap_dual hF) hJ
    (contMDiff_coordVariation hF hJ i)
  have key := L.isLocalSection.isGermOf_hitchin (J := coordStructure Q C) (J' := J')
    (v := EuclideanSpace.single i 1) hF (isCircleConnection Q.toPrequantumModuli) rfl
    (eq_zero_of_curvatureMap Q) (k := k) (fun y m v => hasDerivAt_coordVariation hD y i m v)
    (fun y m v => (Q.complexStructureData (C.lift y) _ m).2.1 v)
    (fun y m v w => congrArg (2 * Real.pi * ·)
      (form_complexStructure Q (C.lift y) (C.isTeichmullerPoint_lift y) m v w))
    (Ω₀ := Q.symplecticForm) Q.curvature (fun _ _ _ => rfl) hA hS.contMDiff
    (fun y => (mem_smoothSections_iff_exp.1 (hS.mem y)).2) hφ L.isKaehlerFamilyAt L.basis hFS hΦ
  rw [HitchinFrame.connection_apply (fun j f => smoothGerm.deriv_comm _ _ _)
    (L.isKaehlerFamilyAt.deriv_pot L.basis _)]
  refine (((hFS.deriv _).add (hμ.mul hFS)).add (key.smul _)).congr ?_
  filter_upwards [L.eventually_familyCov_eq hS (moduliOperator Q C X Y W φ ψ k) i,
    continuousAt_snd.eventually L.isLocalSection.proj] with z hz hπ
  have h2 : ∀ a b c s e : ℂ, a + c / e * s + e⁻¹ * (b + 0 * s) = a - -(b + c * s) / e := by
    intros
    ring
  rw [hz, moduliOperator, hitchinOperator, secondOrderOperator, secondOrderOperator, hπ]
  exact h2 _ _ _ _ _

variable (hψ : letI := Q.charted; ∀ a,
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ, ℂ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => ψ q.1 a q.2)
include hψ

omit L in
/-- Hitchin's operators, applied to a smooth family of sections. -/
theorem contMDiff_moduliOperator_family (i : Fin N) :
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun q : EuclideanSpace ℝ (Fin N) × IrrTotal Q =>
        moduliOperator Q C X Y W φ ψ k q.1 i (S q.1) q.2 := by
  let := Q.charted
  have := Q.isManifold
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  have h := hF.contMDiff_hitchinOperator (T := EuclideanSpace ℝ (Fin N))
    (J := fun y => Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y))
    (J' := fun y => coordVariation Q C y i) (contMDiff_curvatureMap_dual hF) hJ
    (contMDiff_coordVariation hF hJ i) hπ hφ (ψ := fun y => ψ y i) (hψ i) k (Nat.gcd n d.val)
    hS.contMDiff
  have h1 : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n + 1)))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n + 1))) ∞
      fun q : EuclideanSpace ℝ (Fin N) × IrrTotal Q => ((q.1, q.1), q.2) :=
    ((contDiff_id.prodMk contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h2 := h.comp h1
  exact h2

omit hS in
/-- Hitchin's connection on germs keeps the families of holomorphic sections. -/
theorem isConnection (hU : IsCoordinateFamily Q C k (moduliOperator Q C X Y W φ ψ k)) (i : Fin N) :
    letI := Q.charted
    ∀ {Φ μ : smoothGerm (y₀, chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀)
        (Q.projIrr p₀))},
      IsGermOf Φ (fun z => (φ z.1 ((chartAt (EuclideanSpace ℝ (Fin (moduliDim g n)))
        (Q.projIrr p₀)).symm z.2) : ℂ)) →
      IsGermOf μ (fun z => k * ψ z.1 i ((chartAt (EuclideanSpace ℝ (Fin (moduliDim g n)))
        (Q.projIrr p₀)).symm z.2) / (4 * (k + Nat.gcd n d.val))) →
      (L.isKaehlerFamilyAt.hitchinFrame L.basis ((k : ℕ) * Complex.I) Φ).IsConnection
        (smoothNear _) (4 * (k + Nat.gcd n d.val) : ℂ)⁻¹
        (smoothGerm.deriv (EuclideanSpace.single i 1, 0)) μ
        ((L.isKaehlerFamilyAt.hitchinFrame L.basis ((k : ℕ) * Complex.I) Φ).connection
          (4 * (k + Nat.gcd n d.val) : ℂ)⁻¹
          (smoothGerm.deriv (EuclideanSpace.single i 1, 0)) μ) := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  intro Φ μ hΦ hμ
  refine ⟨fun j f => smoothGerm.deriv_comm _ _ _, L.isKaehlerFamilyAt.deriv_pot L.basis _,
    HitchinFrame.connection_apply (fun j f => smoothGerm.deriv_comm _ _ _)
      (L.isKaehlerFamilyAt.deriv_pot L.basis _) _ _, fun F hFB hFh => ?_⟩
  obtain ⟨S, hS, hFS⟩ := L.exists_isSectionFamily k F hFB
  have hu : IsSectionFamily Q k fun y => moduliOperator Q C X Y W φ ψ k y i (S y) :=
    ⟨contMDiff_moduliOperator_family hF hJ hφ hS hψ i,
      fun y => hU.mem_smoothSections y i _ (hS.mem y)⟩
  have hG := isGermOf_mk (L.isLocalSection.eventually_contDiffAt hu.contMDiff y₀).self_of_nhds
  rw [(L.isGermOf_connection hF hJ hφ hS i hFS hΦ hμ).ext ((hFS.deriv _).sub hG)
    (L.eventually_familyCov_eq hS _ i)]
  have hD := differentiable_complexStructure hF hJ
  let J' : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d →
      EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) :=
    fun y m => (isLinearMap_coordVariation hD y i m).mk'.toContinuousLinearMap
  refine L.isLocalSection.isHolomorphic_deriv_sub (isCircleConnection Q.toPrequantumModuli) rfl
    (.of_forall fun z => hS.contMDiff _)
    (.of_forall fun z τ => (mem_smoothSections_iff_exp.1 (hS.mem z.1)).2 τ _) L.isKaehlerFamilyAt
    L.basis hFS (J' := J') (u := fun y => moduliOperator Q C X Y W φ ψ k y i (S y))
    (fun y m v => hasDerivAt_coordVariation hD y i m v)
    (.of_forall fun z => hu.contMDiff _)
    (.of_forall fun z τ => (mem_smoothSections_iff_exp.1 (hu.mem z.1)).2 τ _) hG hFh ?_
  filter_upwards [L.eventually_isHolomorphicAt hS ((L.isHolomorphic_iff hS hFS).1 hFh)] with z hz
  obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.1 hz
  exact hU.solves_locally z.1 i (S z.1) (hS.mem z.1) V hVo hV _ hzV

omit hS in
include L in
/-- The germs of the families of sections for Hitchin's operators. -/
theorem nonempty_sectionGerms
    (hU : IsCoordinateFamily Q C k (moduliOperator Q C X Y W φ ψ k)) :
    Nonempty (SectionGerms Q C k (moduliOperator Q C X Y W φ ψ k) y₀ p₀) := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  set c := chartAt (EuclideanSpace ℝ (Fin (moduliDim g n))) (Q.projIrr p₀) with hcdef
  have hcs : Q.projIrr p₀ ∈ c.source := mem_chart_source _ _
  have hci : ContMDiffAt (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) ∞ c.symm (c (Q.projIrr p₀)) :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds (c.map_source hcs))
  have hc : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin (moduliDim g n)))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) ∞
        (fun z => (z.1, c.symm z.2)) (y₀, c (Q.projIrr p₀)) :=
    contDiffAt_fst.contMDiffAt.prodMk (ContMDiffAt.comp (g := c.symm) (y₀, c (Q.projIrr p₀)) hci
      contDiffAt_snd.contMDiffAt)
  have hΦ := isGermOf_mk (x := (y₀, c (Q.projIrr p₀)))
    (f := fun z => (φ z.1 (c.symm z.2) : ℂ))
    (Complex.ofRealCLM.contDiff.contDiffAt.comp _ ((hφ _).comp _ hc).contDiffAt)
  have hμ := fun i => isGermOf_mk (x := (y₀, c (Q.projIrr p₀)))
    (f := fun z => k * ψ z.1 i (c.symm z.2) / (4 * (k + Nat.gcd n d.val)))
    ((contDiffAt_const.mul ((hψ i _).comp _ hc).contDiffAt).div_const _)
  have h4 : (4 * (k + Nat.gcd n d.val) : ℂ) ≠ 0 := by
    have h5 : 4 * ((k : ℕ) + Nat.gcd n d.val) ≠ 0 := by
      have := k.pos
      positivity
    exact_mod_cast h5
  exact ⟨{
    dim := L.dim
    coord := c
    lift := L.lift
    lift_coord := L.lift_apply
    continuousAt_coord := c.continuousAt hcs
    proj_lift := by
      filter_upwards [(c.continuousAt hcs).eventually L.isLocalSection.proj,
        c.open_source.mem_nhds hcs] with m hm hms
      rw [hm, c.left_inv hms]
    frame := L.isKaehlerFamilyAt.hitchinFrame L.basis ((k : ℕ) * Complex.I) (smoothGerm.mk _ _)
    z_mem := fun a => ⟨_, L.eventually_contDiffAt_coord.mono fun z hz => contDiffAt_pi.1 hz a,
      isGermOf_mk (L.isKaehlerFamilyAt.contDiffAt_coord_apply a)⟩
    cov := _
    factor := _
    factor_ne_zero := inv_ne_zero h4
    potential := _
    isConnection := fun i => L.isConnection hF hJ hφ hψ hU i hΦ (hμ i)
    isGermOf_cov := fun i S F hS hFS => L.isGermOf_connection hF hJ hφ hS i hFS hΦ (hμ i)
    exists_family := L.exists_isSectionFamily k
    mem_smoothNear := fun S F hS hFS => L.mem_smoothNear_of_isSectionFamily hS hFS
    isHolomorphic_iff := fun S F hS hFS => L.isHolomorphic_iff hS hFS
    exists_isUnit := L.exists_isUnit k _
    exists_function := fun f hf => L.exists_function k hf _
    exists_section := fun s hs hsJ => L.exists_section hs hsJ _ }⟩

end Operator

end LocalCoordinates

/-- **The curvature of Hitchin's connection** has order at most one on holomorphic sections. -/
theorem isFirstOrder_coordCurvature {ι : Type*} [Fintype ι] {H : ι → irreducibleModuli g n d → ℝ}
    {X Y : ι → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
    {W : ι → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}
    (hF : letI := Q.charted; letI := Q.isManifold;
      IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H X Y W)
    {φ : EuclideanSpace ℝ (Fin N) → irreducibleModuli g n d → ℝ}
    (hφ : letI := Q.charted;
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ) ∞
        fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => φ q.1 q.2)
    {ψ : EuclideanSpace ℝ (Fin N) → Fin N → irreducibleModuli g n d → ℂ}
    (hψ : letI := Q.charted; ∀ a,
      ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin N)).prod (𝓡 (moduliDim g n))) 𝓘(ℝ, ℂ) ∞
        fun q : EuclideanSpace ℝ (Fin N) × irreducibleModuli g n d => ψ q.1 a q.2) {k : ℕ+}
    (hU : IsCoordinateFamily Q C k (moduliOperator Q C X Y W φ ψ k))
    (y : EuclideanSpace ℝ (Fin N)) (i j : Fin N) : letI := Q.charted
    (moduliLine Q (C.lift y) (C.isTeichmullerPoint_lift y) k).IsFirstOrder
      (coordCurvature (moduliOperator Q C X Y W φ ψ k) y i j) := by
  have hJ := contMDiff_complexStructure_dual (C := C) hF
  exact isFirstOrder_of_sectionGerms hU
    (fun i S hS => LocalCoordinates.contMDiff_moduliOperator_family hF hJ hφ hS hψ i) (fun y p => by
      obtain ⟨L⟩ := nonempty_localCoordinates (C := C)
        (hasHolomorphicFamilies_charted Q.toPrequantumModuli) y p
      exact L.nonempty_sectionGerms hF hJ hφ hψ hU) y i j

end FurtherTheory.Faithful

end
