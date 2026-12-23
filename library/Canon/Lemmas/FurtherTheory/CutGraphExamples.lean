/-
Cut systems of one cut on the torus and on the one-holed torus.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Action
import Canon.Lemmas.Surface.CrossOnce
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.EvenParity
import Canon.Lemmas.Surface.GenusTwoCrossings
import Canon.Lemmas.Surface.IntersectionTorus
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.PlanarPieces
import Canon.Lemmas.Surface.TorusCrossOnce
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.FundamentalGroup.TorusFreeLoop
import Canon.Lemmas.Surface.TorusSeparation
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Topology.CircleMissesPoint
import Canon.Surface.ESurfaceCutSystem

/-!
# Cut systems of one cut

Facts for the graph of minimal cut systems.

* `Canon.CutGraphExamples.exists_eq_singleton_of_mk_eq`: a family in the class of one cut is one
  cut isotopic to it.
* On the torus a curve that does not separate is a cut system, no cuts are none, curves that cross
  once have intersection number one, and slopes of determinant one or minus one cross once.
* `Canon.CutGraphExamples.torus`, `Canon.CutGraphExamples.slopeVertex`: the torus as an e-surface
  and the minimal cut systems of one slope.
* On the one-holed torus, a surface with boundary, the curve and the seam are cut systems that
  cross once and are not isotopic, and no cuts are none.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Canon.CutGraphExamples

open Surface

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}

/-- A family of cuts that is isotopic to one cut is one cut, isotopic to that cut. -/
theorem exists_eq_singleton_of_mk_eq {D : Set (Set S)} {a : Set S} {hD : X.IsCutSystem D}
    {ha : X.IsCutSystem {a}} (h : ESurface.CutSystem.mk D hD = ESurface.CutSystem.mk {a} ha) :
    ∃ d, D = {d} ∧ IsotopicWithCompactSupport d a := by
  have hi : IsotopicWithCompactSupport (⋃₀ D) (⋃₀ {a}) := Quotient.exact h
  rw [sUnion_singleton] at hi
  obtain ⟨k, -, -, -, hk⟩ := id hi
  have hsa := ha.isSimpleClosedCurve a rfl
  have hsd : IsSimpleClosedCurve ((k 1).symm '' a) := hsa.image (k 1).symm.isEmbedding
  have hU : ⋃₀ D = (k 1).symm '' a := by rw [← hk, image_image]; simp
  have hmem : ∀ d ∈ D, d = (k 1).symm '' a := fun d hd =>
    Annulus.eq_of_subset hsd (hD.isSimpleClosedCurve d hd) (hU ▸ subset_sUnion_of_mem hd)
  obtain ⟨η, -, hη⟩ := hsd
  obtain ⟨d, hd, -⟩ : η 1 ∈ ⋃₀ D := hU.symm ▸ hη ▸ mem_range_self 1
  refine ⟨d, eq_singleton_iff_unique_mem.2 ⟨hd, fun e he => (hmem e he).trans (hmem d hd).symm⟩,
    ?_⟩
  rwa [hmem d hd, ← hU]

/-- Where no cuts are no cut system, a cut system of one cut is minimal. -/
theorem isMinimal_singleton {a : Set S} (ha : X.IsCutSystem {a}) (h0 : ¬ X.IsCutSystem ∅) :
    (ESurface.CutSystem.mk {a} ha).IsMinimal :=
  ⟨{a}, ha, rfl, fun c ⟨hc, hrest⟩ => h0 (by rwa [mem_singleton_iff.1 hc, sdiff_self] at hrest)⟩

end General

/-! ### The torus -/

section Torus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H (Circle × Circle)]
  [IsManifold I ∞ (Circle × Circle)] [BoundarylessManifold I (Circle × Circle)]

/-- On the torus a curve whose complement is connected is a cut system. -/
theorem torus_isCutSystem (X : ESurface I (Circle × Circle)) {a : Set (Circle × Circle)}
    (ha : IsSimpleClosedCurve a) (hconn : IsConnected aᶜ) : X.IsCutSystem {a} := by
  obtain ⟨e, he⟩ := ha.exists_homeomorph_image_torus fun hb =>
    ha.boundsDisk_torus_iff_not_isConnected_compl.1 hb hconn
  refine ⟨finite_singleton _, by simpa using ha,
    by simp [ModelWithCorners.Boundaryless.boundary_eq_empty], pairwise_singleton _ _,
    fun x hx => exists_isEmbedding_sphere_mono (connectedComponentIn_subset _ _) ?_⟩
  obtain ⟨f, hf⟩ := exists_isEmbedding_compl_meridian
  have himg : e '' {p | p.2 = 1}ᶜ = (⋃₀ {a})ᶜ := by rw [sUnion_singleton, e.image_compl, he]
  exact ⟨_, hf.comp (((Homeomorph.setCongr himg.symm).trans (e.image _).symm).isEmbedding)⟩

/-- The torus without cuts is no cut system. -/
theorem torus_not_isCutSystem_empty (X : ESurface I (Circle × Circle)) : ¬ X.IsCutSystem ∅ := by
  intro h
  have := X.t2Space
  obtain ⟨f, hf⟩ := h.planar (1, 1) (by simp)
  have hu : connectedComponentIn (⋃₀ (∅ : Set (Set (Circle × Circle))))ᶜ (1, 1) = univ := by
    rw [sUnion_empty, compl_empty, connectedComponentIn_univ]
    exact PreconnectedSpace.connectedComponent_eq_univ _
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ X.finrank_eq_two
  have hC : IsSimpleClosedCurve {p : Circle × Circle | p.2 = 1} :=
    ⟨fun z => (z, 1), isEmbedding_prodMkLeft 1, by ext ⟨z, w⟩; simp [eq_comm]⟩
  refine not_isEmbedding_sphere_of_isPreconnected_diff (fun x =>
      (isPlanarAt_iff_isInteriorPoint I X.finrank_eq_two).2
        BoundarylessManifold.isInteriorPoint) isOpen_univ hC (subset_univ _) ?_ _
    (hf.comp (Homeomorph.setCongr hu.symm).isEmbedding)
  rw [← compl_eq_univ_sdiff]
  exact isConnected_compl_torus_meridian.isPreconnected

/-- A meridian and itself have intersection number zero. -/
theorem geometricIntersection_meridian_self :
    geometricIntersection {p : Circle × Circle | p.2 = 1} {p | p.2 = 1} = 0 := by
  have h : {p : Circle × Circle | p.2 = 1} =
      range fun z : Circle => (z ^ (1 : ℤ), z ^ (0 : ℤ)) := by
    ext ⟨z, w⟩
    simp [eq_comm]
  rw [h, geometricIntersection_torus_slope_eq_zero isCoprime_one_left (by ring)]

/-- On the torus a curve crossed once by another has intersection number zero with itself and one
with that other. -/
theorem torus_crossOnce {a b : Set (Circle × Circle)} (ha : IsSimpleClosedCurve a)
    (hb : IsSimpleClosedCurve b) (h : CrossOnce a b) :
    geometricIntersection a a = 0 ∧ geometricIntersection a b = 1 := by
  obtain ⟨γ, hγ, rfl⟩ := id ha
  obtain ⟨δ, hδ, rfl⟩ := id hb
  have hess := Torus.not_nullhomotopic_of_crossOnce (γ := ⟨γ, hγ.continuous⟩)
    (δ := ⟨δ, hδ.continuous⟩) hγ.injective hδ.injective h
  obtain ⟨e, he⟩ := ha.exists_homeomorph_image_torus fun hd => by
    obtain ⟨η, hη, hr, hn⟩ := boundsDisk_torus_iff.1 hd
    exact hess (Circle.nullhomotopic_of_range_eq hη hγ hr hn)
  refine ⟨by rw [← he, geometricIntersection_image, geometricIntersection_meridian_self],
    GenusTwo.geometricIntersection_eq_one h ?_⟩
  let η : C(Circle, Circle × Circle) := ⟨fun z => e.symm (δ z),
      e.symm.continuous.comp hδ.continuous⟩
  have hm : {p : Circle × Circle | p.2 = 1} = range Torus.loopFst := by
    ext ⟨z, w⟩
    simp [Torus.loopFst, eq_comm]
  have hrange : range η = e.symm '' range δ := range_comp e.symm δ
  have hc : CrossOnce (range Torus.loopFst) (range η) := by
    have := (crossOnce_image_homeomorph e.symm).2 h
    rw [← he, image_image, ← hrange] at this
    simpa only [e.symm_apply_apply, image_id', hm] using this
  have hdeg : Circle.degree (ContinuousMap.snd.comp η) ≠ 0 := by
    rw [← Torus.loopClass_one]
    rcases Torus.loopClass_one_eq_one_or_neg_one_of_crossOnce
      (e.symm.injective.comp hδ.injective) hc with h' | h' <;> simp [h']
  have hlow : 1 ≤ geometricIntersection (range η) {p : Circle × Circle | p.2 = 1} := by
    refine one_le_geometricIntersection_of_ne_neg_one
      (ContinuousMap.comp ⟨fun w : Circle => -w, continuous_neg⟩ ContinuousMap.snd) η
      (fun x hx hn => hx ?_) fun hn => hdeg ?_
    · exact neg_inj.1 (hn : -x.2 = -1)
    · refine Circle.degree_eq_zero_iff_nullhomotopic.2 ?_
      obtain ⟨c, hc⟩ := hn
      refine ⟨-c, ?_⟩
      have := (ContinuousMap.Homotopic.refl
        (⟨fun w : Circle => -w, continuous_neg⟩ : C(Circle, Circle))).comp hc
      convert this using 1 <;> ext z <;> simp
  rw [← he, geometricIntersection_comm]
  have h2 := geometricIntersection_image e (range η) {p : Circle × Circle | p.2 = 1}
  rw [hrange, image_image] at h2
  simp only [Homeomorph.apply_symm_apply, image_id'] at h2
  rw [h2, ← hrange]
  exact hlow

/-- Two slopes of determinant one or minus one cross once. -/
theorem crossOnce_slope {p q r s : ℤ} (h : (p * s - q * r).natAbs = 1) :
    CrossOnce (range fun z : Circle => (z ^ p, z ^ q))
        (range fun z : Circle => (z ^ r, z ^ s)) := by
  set D := p * s - q * r with hD
  have hDD : D * D = 1 := by rw [← Int.natAbs_mul_self, h]; norm_num
  let e : Circle × Circle ≃ₜ Circle × Circle :=
    { toFun := fun x => (x.1 ^ p * x.2 ^ r, x.1 ^ q * x.2 ^ s)
      invFun := fun u => (u.1 ^ (s * D) * u.2 ^ (-(r * D)), u.1 ^ (-(q * D)) * u.2 ^ (p * D))
      left_inv := fun x => by
        ext1 <;> simp only [mul_zpow, ← zpow_mul]
        · rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add,
            show p * (s * D) + q * -(r * D) = 1 by linear_combination hDD + D * hD,
            show r * (s * D) + s * -(r * D) = 0 by ring]
          simp
        · rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add,
            show p * -(q * D) + q * (p * D) = 0 by ring,
            show r * -(q * D) + s * (p * D) = 1 by linear_combination hDD + D * hD]
          simp
      right_inv := fun u => by
        ext1 <;> simp only [mul_zpow, ← zpow_mul]
        · rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add,
            show s * D * p + -(q * D) * r = 1 by linear_combination hDD + D * hD,
            show -(r * D) * p + p * D * r = 0 by ring]
          simp
        · rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add,
            show s * D * q + -(q * D) * s = 0 by ring,
            show -(r * D) * q + p * D * s = 1 by linear_combination hDD + D * hD]
          simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let φ : ℝ × ℝ → Circle × Circle := Prod.map circleArc circleArc
  have hφ : IsOpenEmbedding φ := isOpenEmbedding_circleArc.prodMap isOpenEmbedding_circleArc
  have hax : CrossOnce (range fun z : Circle => (z, (1 : Circle)))
      (range fun z : Circle => ((1 : Circle), z)) := by
    refine ⟨φ, hφ, ?_, ?_, ?_⟩
    · ext ⟨a, b⟩
      simp [φ, circleArc_zero]
      tauto
    · ext ⟨x, y⟩
      simp [φ, circleArc_eq_one, @eq_comm _ (1 : Circle)]
    · ext ⟨x, y⟩
      simp [φ, circleArc_eq_one, @eq_comm _ (1 : Circle)]
  have := (crossOnce_image_homeomorph e).2 hax
  rw [← range_comp, ← range_comp] at this
  convert this using 2 <;> funext z <;> simp [e]

end Torus

section Slopes

/-- The torus as an e-surface, without marked points. -/
def torus : ESurface ((𝓡 1).prod (𝓡 1)) (Circle × Circle) where
  orientation := torusOrientation
  finrank_eq_two := by simp
  t2Space := inferInstance
  compactSpace := inferInstance
  markedPoints := ∅
  markedPoints_subset := empty_subset _
  existsUnique_markedPoint x hx := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim

/-- The circle of slope `(p, q)`. -/
def slopeSet (p q : ℤ) : Set (Circle × Circle) := range fun z : Circle => (z ^ p, z ^ q)

/-- A circle of coprime slope is a simple closed curve. -/
theorem isSimpleClosedCurve_slope {p q : ℤ} (h : IsCoprime p q) :
    IsSimpleClosedCurve (slopeSet p q) :=
  ⟨_, Torus.isEmbedding_slopeMap h, rfl⟩

/-- A circle of coprime slope does not separate the torus. -/
theorem isConnected_compl_slope {p q : ℤ} (h : IsCoprime p q) : IsConnected (slopeSet p q)ᶜ := by
  by_contra hn
  have h0 := (isContractibleCurve_range_torus_iff_loopClass_eq_zero
    (γ := ⟨_, Torus.continuous_slopeMap p q⟩) (Torus.isEmbedding_slopeMap h)).1
    ((isSimpleClosedCurve_slope h).isContractibleCurve_torus_iff_not_isConnected_compl.2 hn)
  rw [Torus.loopClass_slopeMap] at h0
  obtain rfl : p = 0 := by simpa using congrFun h0 0
  obtain rfl : q = 0 := by simpa using congrFun h0 1
  exact not_isCoprime_zero_zero h

/-- The minimal cut system of one slope. -/
def slopeVertex {p q : ℤ} (h : IsCoprime p q) : {s : torus.CutSystem // s.IsMinimal} :=
  ⟨_, isMinimal_singleton (torus_isCutSystem torus (isSimpleClosedCurve_slope h)
    (isConnected_compl_slope h)) (torus_not_isCutSystem_empty torus)⟩

end Slopes

/-! ### The one-holed torus -/

section OneHole

open BordismPresentation.OneHoledTorus

/-- The torus off a circle `w = c` embeds in the sphere. -/
theorem exists_isEmbedding_compl_snd (c : Circle) :
    ∃ f : ↥({p : Circle × Circle | p.2 = c}ᶜ) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      IsEmbedding f := by
  obtain ⟨f, hf⟩ := exists_isEmbedding_compl_meridian
  let e : Circle × Circle ≃ₜ Circle × Circle :=
    (Homeomorph.refl Circle).prodCongr (Homeomorph.mulLeft c⁻¹)
  have himg : e '' {p | p.2 = c}ᶜ = {p : Circle × Circle | p.2 = 1}ᶜ := by
    rw [e.image_compl]
    congr 1
    ext ⟨a, b⟩
    simp [e, inv_mul_eq_iff_eq_mul]
  exact ⟨_, hf.comp ((e.image _).trans (Homeomorph.setCongr himg)).isEmbedding⟩

/-- A piece of the one-holed torus planar in the torus is planar. -/
theorem planar_of_toTorus {K : Set Body} {L : Set (Circle × Circle)} (h : MapsTo toTorus K L)
    (hL : ∃ f : L → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f) :
    ∃ f : K → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsEmbedding f := by
  obtain ⟨f, hf⟩ := hL
  have hi : IsEmbedding fun x : K => (⟨toTorus x, h x.2⟩ : L) :=
    (isEmbedding_toTorus.comp IsEmbedding.subtypeVal).codRestrict _ _
  exact ⟨_, hf.comp hi⟩

/-- The seam is a simple closed curve. -/
theorem isSimpleClosedCurve_seam : IsSimpleClosedCurve seam :=
  ⟨seamLoop, isEmbedding_seamLoop, range_seamLoop⟩

/-- Seam and curve lie where the defining function is positive. -/
theorem level_pos_seam {x : Body} (hx : x ∈ seam) : 0 < level (x : ℂ × ℂ) := by
  have h := abs_circle_re_le (toTorus x).1
  rw [coe_toTorus_fst] at h
  have e : (x : ℂ × ℂ).2.re = 0 := by rw [show (x : ℂ × ℂ).2 = Complex.I from hx]; simp
  unfold level
  rw [e]
  linarith [(abs_le.1 h).2]

/-- The curve is a cut system of the one-holed torus. -/
theorem isCutSystem_curve : eSurface.IsCutSystem {curve} := by
  refine ⟨finite_singleton _, by simpa using isSimpleClosedCurve_curve,
      by simpa using disjoint_curve,
    pairwise_singleton _ _,
    fun x hx => exists_isEmbedding_sphere_mono (connectedComponentIn_subset _ _) ?_⟩
  refine planar_of_toTorus (L := Prod.swap '' {p : Circle × Circle | p.2 = negOne}ᶜ) ?_ ?_
  · intro y hy
    refine ⟨(toTorus y).swap, fun he => hy ⟨curve, rfl, ?_⟩, rfl⟩
    exact congrArg (fun c : Circle => (c : ℂ)) he
  · obtain ⟨f, hf⟩ := exists_isEmbedding_compl_snd negOne
    exact ⟨_, hf.comp ((Homeomorph.prodComm Circle Circle).image _).symm.isEmbedding⟩

/-- The seam is a cut system of the one-holed torus. -/
theorem isCutSystem_seam : eSurface.IsCutSystem {seam} := by
  refine ⟨finite_singleton _, by simpa using isSimpleClosedCurve_seam, ?_, pairwise_singleton _ _,
    fun x hx => exists_isEmbedding_sphere_mono (connectedComponentIn_subset _ _) ?_⟩
  · rintro c rfl
    rw [boundary_eq]
    exact disjoint_left.2 fun x hx hb => (level_pos_seam hx).ne' hb
  · refine planar_of_toTorus (L := {p | p.2 = Circle.exp (Real.pi / 2)}ᶜ) ?_
      (exists_isEmbedding_compl_snd _)
    exact fun y hy he => hy ⟨seam, rfl,
      (congrArg (fun c : Circle => (c : ℂ)) he).trans coe_exp_pi_div_two⟩

/-- The curve and the seam cross once. -/
theorem crossOnce_curve_seam : CrossOnce curve seam := by
  have hU : IsOpen {p : Circle × Circle | 0 < level (coords p)} :=
    isOpen_lt continuous_const (continuous_level.comp continuous_coords)
  let ι : {p : Circle × Circle | 0 < level (coords p)} → Body := fun p => ofTorus p.1
  have hι : ∀ p, toTorus (ι p) = p.1 := fun p => toTorus_ofTorus p.2.le
  have hrange : range ι = {x : Body | 0 < level (x : ℂ × ℂ)} := by
    ext x
    refine ⟨fun ⟨p, hp⟩ => ?_, fun hx => ⟨⟨toTorus x, hx⟩, ofTorus_toTorus x⟩⟩
    show 0 < level (x : ℂ × ℂ)
    rw [← coords_toTorus, ← hp, hι]
    exact p.2
  have hιo : IsOpenEmbedding ι := by
    refine ⟨(IsEmbedding.of_comp_iff isEmbedding_toTorus).1 ?_, hrange ▸ ?_⟩
    · rw [show toTorus ∘ ι = Subtype.val from funext hι]
      exact IsEmbedding.subtypeVal
    · exact isOpen_lt continuous_const (continuous_level.comp continuous_subtype_val)
  let φ : ℝ × ℝ → Circle × Circle := fun v =>
    (negOne * circleArc v.1, Circle.exp (Real.pi / 2) * circleArc v.2)
  have hφ : IsOpenEmbedding φ :=
    ((Homeomorph.mulLeft negOne).isOpenEmbedding.prodMap
      (Homeomorph.mulLeft (Circle.exp (Real.pi / 2))).isOpenEmbedding).comp
      (isOpenEmbedding_circleArc.prodMap isOpenEmbedding_circleArc)
  have hax : CrossOnce {p : Circle × Circle | p.2 = Circle.exp (Real.pi / 2)}
      {p : Circle × Circle | p.1 = negOne} := by
    refine ⟨φ, hφ, ?_, ?_, ?_⟩
    · ext ⟨a, b⟩
      simp [φ, circleArc_zero]
      tauto
    · ext ⟨x, y⟩
      simp [φ, circleArc_eq_one]
    · ext ⟨x, y⟩
      simp [φ, circleArc_eq_one]
  have hcross := CrossOnce.of_image (a := Subtype.val ⁻¹' _) (b := Subtype.val ⁻¹' _)
    hU.isOpenEmbedding_subtypeVal (?_ : CrossOnce
      (Subtype.val '' (Subtype.val ⁻¹' {p : Circle × Circle | p.2 = Circle.exp (Real.pi / 2)} :
        Set {p : Circle × Circle | 0 < level (coords p)}))
      (Subtype.val '' (Subtype.val ⁻¹' {p : Circle × Circle | p.1 = negOne})))
  · have hS : ι '' (Subtype.val ⁻¹' {p : Circle × Circle | p.2 = Circle.exp (Real.pi / 2)}) =
        seam := by
      ext x
      refine ⟨fun ⟨p, hp, hpx⟩ => ?_, fun hx => ⟨⟨toTorus x, level_pos_seam hx⟩,
        Subtype.ext (hx.trans coe_exp_pi_div_two.symm), ofTorus_toTorus x⟩⟩
      show ((toTorus x).2 : ℂ) = Complex.I
      rw [← hpx, hι, show p.1.2 = _ from hp, coe_exp_pi_div_two]
    have hC : ι '' (Subtype.val ⁻¹' {p : Circle × Circle | p.1 = negOne}) = curve := by
      ext x
      refine ⟨fun ⟨p, hp, hpx⟩ => ?_, fun hx => ⟨⟨toTorus x, level_pos_curve hx⟩,
        Subtype.ext hx, ofTorus_toTorus x⟩⟩
      show ((toTorus x).1 : ℂ) = -1
      rw [← hpx, hι, show p.1.1 = _ from hp]
      rfl
    exact (hS ▸ hC ▸ hcross.image hιo).symm
  · have hsub : ({p : Circle × Circle | p.2 = Circle.exp (Real.pi / 2)} ∩
        {p | p.1 = negOne}) ⊆ {p | 0 < level (coords p)} := by
      rintro ⟨a, b⟩ ⟨-, rfl : a = negOne⟩
      show 0 < 39 - 13 * (-1 : ℂ).re - 38 * (b : ℂ).re
      simp
      linarith [(abs_le.1 (abs_circle_re_le b)).2]
    simpa only [Subtype.image_preimage_coe, inter_comm] using
      (crossOnce_inter_open_iff hU hsub).2 hax

/-- The curve and the seam are not isotopic. -/
theorem not_isotopic_curve_seam : ¬ IsotopicWithCompactSupport curve seam := by
  rintro ⟨k, hk, hk0, -, hk1⟩
  let f : C(Body, Circle) := ⟨fun x => (toTorus x).2,
    continuous_snd.comp isEmbedding_toTorus.continuous⟩
  let γ : C(Circle, Body) := ⟨curveLoop, isEmbedding_curveLoop.continuous⟩
  have hdeg := degree_comp_eq_of_isotopy f γ k hk hk0
  rw [show f.comp γ = ContinuousMap.id Circle from
    ContinuousMap.ext fun w => congrArg Prod.snd (toTorus_curveLoop w), Circle.degree_id] at hdeg
  have hmiss : ∀ z, (f.comp (((k 1 : Body ≃ₜ Body) : C(Body, Body)).comp γ)) z ≠ 1 := fun z hz => by
    have hmem : k 1 (curveLoop z) ∈ seam :=
      hk1 ▸ mem_image_of_mem _ (range_curveLoop ▸ mem_range_self z)
    have h1 : ((toTorus (k 1 (curveLoop z))).2 : ℂ) = 1 := congrArg (fun c : Circle => (c : ℂ)) hz
    rw [coe_toTorus_snd, show (k 1 (curveLoop z) : ℂ × ℂ).2 = Complex.I from hmem] at h1
    simpa using congrArg Complex.re h1
  rw [Circle.degree_eq_zero_iff_nullhomotopic.2 (Circle.nullhomotopic_of_forall_ne _ 1 hmiss)]
    at hdeg
  exact one_ne_zero hdeg

/-- The one-holed torus without cuts is no cut system: the curve does not separate it. -/
theorem oneHoled_not_isCutSystem_empty : ¬ eSurface.IsCutSystem ∅ := by
  intro h
  obtain ⟨f, hf⟩ := h.planar basePoint (by simp)
  set U : Set Body := ((𝓡∂ 2).boundary Body)ᶜ with hU
  have hUo : IsOpen U := by
    rw [hU, boundary_eq]
    exact (isClosed_eq (continuous_level.comp continuous_subtype_val) continuous_const).isOpen_compl
  set W : Set Body := ((𝓡∂ 2).boundary Body ∪ ⋃₀ {curve})ᶜ
  have hW : IsPreconnected W := by
    have := isPreconnected_image_chart_open
    rwa [image_chart_open] at this
  have hWU : W ⊆ U := compl_subset_compl.2 subset_union_left
  have hCU : curve ⊆ U := subset_compl_iff_disjoint_right.2 disjoint_curve
  have hSU : seam ⊆ U := fun x hx hb => by
    rw [boundary_eq] at hb
    exact (level_pos_seam hx).ne' hb
  have hbase : basePoint ∈ seam := rfl
  have hone : seamLoop 1 ∈ seam ∩ W := by
    refine ⟨range_seamLoop ▸ mem_range_self 1, ?_⟩
    have hm : seamLoop 1 ∈ seam := range_seamLoop ▸ mem_range_self 1
    rintro (hb | ⟨c, rfl, hc⟩)
    · exact hSU hm hb
    · have h1 : ((toTorus (seamLoop 1)).1 : ℂ) = -1 := hc
      rw [toTorus_seamLoop] at h1
      norm_num at h1
  have hconn : IsPreconnected U := by
    have hU' : U = (curve ∪ seam) ∪ W := by
      refine subset_antisymm (fun x hx => ?_) (union_subset (union_subset hCU hSU) hWU)
      by_cases hc : x ∈ curve
      · exact Or.inl (Or.inl hc)
      · exact Or.inr fun h => h.elim hx fun ⟨c, e, hxc⟩ => hc (e ▸ hxc)
    rw [hU']
    exact ((range_curveLoop ▸ isPreconnected_range isEmbedding_curveLoop.continuous).union
      basePoint mem_curve_basePoint hbase
      (range_seamLoop ▸ isPreconnected_range isEmbedding_seamLoop.continuous)).union
      (seamLoop 1) (Or.inr hone.1) hone.2 hW
  have hsub : U ⊆ connectedComponentIn (⋃₀ (∅ : Set (Set Body)))ᶜ basePoint :=
    hconn.subset_connectedComponentIn (hCU mem_curve_basePoint) (by simp)
  have hplanar : ∀ x : U, IsPlanarAt x := fun x => (isPlanarAt_subtype_iff hUo).1 <|
    (isPlanarAt_iff_isInteriorPoint (S := Body) (x := (x : Body)) (𝓡∂ 2)
      finrank_euclideanSpace_fin).2 <| by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      exact x.2
  have hC : IsSimpleClosedCurve (Subtype.val ⁻¹' curve : Set U) := by
    have hin : ∀ w, curveLoop w ∈ U := fun w => hCU (range_curveLoop ▸ mem_range_self w)
    refine ⟨codRestrict curveLoop U hin, isEmbedding_curveLoop.codRestrict _ _, ?_⟩
    ext x
    rw [mem_preimage, ← range_curveLoop]
    exact ⟨fun ⟨w, hw⟩ => ⟨w, congrArg Subtype.val hw⟩, fun ⟨w, hw⟩ => ⟨w, Subtype.ext hw⟩⟩
  have hdiff : IsPreconnected ((univ : Set U) \ Subtype.val ⁻¹' curve) := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    convert hW using 1
    ext x
    simp [W, U]
    tauto
  refine not_isEmbedding_sphere_of_isPreconnected_diff hplanar isOpen_univ hC (subset_univ _)
    hdiff _ (hf.comp ((IsEmbedding.inclusion hsub).comp (Homeomorph.Set.univ U).isEmbedding))

end OneHole

end Canon.CutGraphExamples
