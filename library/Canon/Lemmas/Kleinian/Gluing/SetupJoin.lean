/-
The short curves of one step of the gluing map are joined to curves one step up.
-/
import Canon.Lemmas.Kleinian.Gluing.CarriedLoxodromic
import Canon.Lemmas.Kleinian.Gluing.SetupLifts
import Canon.Lemmas.Kleinian.Gluing.SetupMarking
import Canon.Lemmas.Kleinian.Gluing.SetupShort
import Canon.Lemmas.Kleinian.Gluing.StepJoin

/-!
# Joined curves in a setting

At a point of the product of the spaces a disc at the image is seen in a plane domain beside its
partner.  There the translates of the discs of the piece of the partner are subdomains, the
elements of the piece move them through their deformed matrices, and those of the stabiliser of the
partner move the chart of the disc as the carried elements move the disc above.  So at all but
little of the mass the statement about short translations joins each short curve near the point
below to one above that is no longer and no farther.

## Main definitions

* `Kleinian.Gluing.Setup.IsLiftFamily.joinPlane`: the picture of one step at a disc.

## Main results

* `Kleinian.Gluing.Setup.IsNormalisation.isValid_joinPlane`: it is valid for the curve model.
* `Kleinian.Gluing.Setup.IsNormalisation.exists_join_setup`: the joined curves.
-/

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open Kleinian.Deformation Kleinian.PoincareSeries Kleinian.Teichmueller Kleinian.Skinning
  Kleinian.SubgroupTranslates
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Gluing.Setup

attribute [local instance] Deformation.countable_deformedGroup

variable {I J : Type*} {S : Setup I J} {n : I → SL(2, ℂ)} {𝒢 : GluingData I J}
  {Ψ : J → OnePoint ℂ ≃ₜ OnePoint ℂ} (hS : S.IsValid)
  (hQ : ∀ j, Nonempty (QuasidiscChart (S.disc j)))
  (hdisc : ∀ i, DiscreteTopology (S.frame i).group)
  {K : I → Subgroup SL(2, ℂ)} (hK : S.IsLiftFamily K)

/-- The picture of one step of gluing at the disc `j`: the chart `h` above, the translates moved by
`c`, and the matrices of the elements which lift. -/
def IsLiftFamily.joinPlane (n : I → SL(2, ℂ)) (𝒢 : GluingData I J)
    (w : ∀ i, Space (S.frame i)) (j : J) (c : SL(2, ℂ)) (h : ℂ → ℂ) :
    Gluing.StepPlane 𝒢 j where
  top := h
  below k g₀ v := moebiusMap c (planeMap (deformedElement n (w (S.piece (S.τ j))).rep g₀)
    ((discChart hS hQ k (w (S.piece k)).rep).toFun v))
  move g v := moebiusMap (c * (deformedElement n (w (S.piece (S.τ j))).rep g).out * c⁻¹) v
  part := liftPart n 𝒢.G K (S.piece (S.τ j))
  matrix := (MulAut.conj c).toMonoidHom.comp
    ((hK.deformedLift _ (w (S.piece (S.τ j))).rep).comp (hK.partLift n 𝒢.G _))

namespace IsNormalisation

variable (hN : S.IsNormalisation 𝒢 n Ψ) (hop : ∀ i, 𝒢.G i ≤ orientationPreserving)
  (hv : 𝒢.IsValid)

/-- A point of a deformed disc in its chart and its images under the stabiliser. -/
theorem exists_marking_chart {i : I} {k : J} (hk : S.piece k = i) (w : ∀ i, Space (S.frame i))
    (v : ℍ) :
    ∃ u ∈ 𝒢.U k,
      marking n (w i).rep u = ((discChart hS hQ k (w (S.piece k)).rep).toFun v : ℂ) ∧
      ∀ y (hy : y ∈ 𝒢.stab k), marking n (w i).rep (sphereMap y u) =
        ((discChart hS hQ k (w (S.piece k)).rep).toFun
          (discAct hS hQ (w (S.piece k)).rep (stabHom hS hN hop k ⟨y, hy⟩) v : ℍ) : ℂ) := by
  subst hk
  have hmem := (discChart hS hQ k (w (S.piece k)).rep).mapsTo v.im_pos
  obtain ⟨u, hu, he⟩ := (hN.mem_discImage_iff_marking rfl _).1 hmem
  refine ⟨u, hu, he, fun y hy => ?_⟩
  obtain ⟨b, -, hseen, hconj⟩ :=
    hN.exists_discGroup_isSeenAs hS hop rfl (w (S.piece k)).rep ⟨y, hy⟩
  rw [toFun_discAct hS hQ _ hconj, coe_planeMap_deformedGroup b (discImage_subset hS rfl hmem),
    hseen, he]

include hN in
/-- The pieces of a translate below the disc `j`. -/
theorem piece_of_isBelow {j k : J}
    {g₀ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} (hb : 𝒢.IsBelow j k g₀) :
    S.piece k = S.piece (S.τ j) ∧ g₀ ∈ 𝒢.G (S.piece (S.τ j)) ∧
      sphereMap g₀ '' 𝒢.U k ≠ 𝒢.U (S.τ j) := by
  simpa only [GluingData.IsBelow, hN.piece_eq, hN.τ_eq] using hb

variable [Fintype I] [Fintype J] [∀ i, Countable (S.frame i).group] {w : ∀ i, Space (S.frame i)}
  {φ : Differentials hS hQ hdisc (gluingMap hS w)} {j : J} {A : ℝ≥0∞} {η : ℝ} {c : SL(2, ℂ)}
  {V D : Set ℂ} {h : ℂ → ℂ}
  {T : S.discGroup (S.τ j) (w (S.piece (S.τ j))).rep → ℂ → ℂ} {ψ ν : ℂ → ℂ}
  (hP : StepPlane hS hQ hdisc w φ j A η c V D h T ψ ν)

omit [Fintype I] [∀ i, Countable (S.frame i).group] in
include hN hop hv hP in
/-- **A translate below** lies in the plane domain. -/
theorem below_mem {k : J} {g₀ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hb : 𝒢.IsBelow j k g₀) (v : ℍ) :
    planeMap (deformedElement n (w (S.piece (S.τ j))).rep g₀)
        ((discChart hS hQ k (w (S.piece k)).rep).toFun v) ∈
      (w (S.piece (S.τ j))).rep.domain \ S.discImage (S.τ j) (w (S.piece (S.τ j))).rep ∧
    (hK.joinPlane hS hQ n 𝒢 w j c h).below k g₀ v ∈ V := by
  obtain ⟨hk, hg, hne⟩ := hN.piece_of_isBelow hb
  obtain ⟨u, hu, he, -⟩ := hN.exists_marking_chart hS hQ hop hk w v
  have hm := (hN.marking_translate hS hop hv hk rfl _ hg hne hu he).1
  exact ⟨hm, (hP.mapsTo _ hm).2⟩

omit [Fintype I] [∀ i, Countable (S.frame i).group] in
include hN hop hv hP in
/-- A matrix seen as a conjugate element moves a translate as the element moves its disc. -/
theorem moebiusMap_conj_below {k : J}
    {g₀ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} (hb : 𝒢.IsBelow j k g₀)
    {y : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} (hy : y ∈ 𝒢.stab k) {m : SL(2, ℂ)}
    (hm : IsSeenAs (marking n (w (S.piece (S.τ j))).rep) (g₀ * y * g₀⁻¹)
      (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) (v : ℍ) :
    (c * m * c⁻¹) 1 0 * (hK.joinPlane hS hQ n 𝒢 w j c h).below k g₀ v + (c * m * c⁻¹) 1 1 ≠ 0 ∧
      moebiusMap (c * m * c⁻¹) ((hK.joinPlane hS hQ n 𝒢 w j c h).below k g₀ v) =
        (hK.joinPlane hS hQ n 𝒢 w j c h).below k g₀
          (discAct hS hQ (w (S.piece k)).rep (stabHom hS hN hop k ⟨y, hy⟩) v : ℍ) := by
  obtain ⟨hk, hg, hne⟩ := hN.piece_of_isBelow hb
  obtain ⟨u, hu, he, hact⟩ := hN.exists_marking_chart hS hQ hop hk w v
  obtain ⟨hp, hpe⟩ := hN.marking_translate hS hop hv hk rfl _ hg hne hu he
  obtain ⟨hq, hqe⟩ := hN.marking_translate hS hop hv hk rfl _ hg hne
    ((mem_setStabiliser.1 hy.2).subset (mem_image_of_mem _ hu)) (hact y hy)
  refine moebiusMap_conj_of_eq (hP.mapsTo _ hp).1 (hP.mapsTo _ hq).1 ?_
  rw [← hpe, ← hm, ← hqe, sphereMap_mul, sphereMap_inv_apply, sphereMap_mul]

omit [Fintype I] [∀ i, Countable (S.frame i).group] in
/-- The points over the part of the domain beside the partner are dense in the chart above. -/
theorem dense_chart_preimage :
    Dense {τ : ℍ | ∃ u ∈ (pointTransfer hS w j).target,
      (pointTransfer hS w j).map u =
        (discChart hS hQ j (gluingMap hS w (S.piece j)).rep).toFun τ} := by
  refine dense_iff_inter_open.2 fun O hO ⟨τ₀, hτ₀⟩ => ?_
  set χ := discChart hS hQ j (gluingMap hS w (S.piece j)).rep
  have hO' : IsOpen (χ.toFun '' ((↑) '' O)) := Port.isOpen_image_of_continuousOn_injOn
    (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap O hO)
    (χ.differentiableOn_toFun.continuousOn.mono (by rintro _ ⟨τ, -, rfl⟩; exact τ.im_pos))
    (χ.injOn_toFun.mono (by rintro _ ⟨τ, -, rfl⟩; exact τ.im_pos))
  by_contra hn
  refine (hO'.measure_pos volume ⟨_, _, ⟨τ₀, hτ₀, rfl⟩, rfl⟩).ne'
    (measure_mono_null ?_ (pointTransfer hS w j).conull)
  rintro _ ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
  refine ⟨χ.mapsTo τ.im_pos, ?_⟩
  rintro ⟨u, hu, hue⟩
  exact hn ⟨τ, hτ, u, hu, hue⟩

omit [Fintype I] [∀ i, Countable (S.frame i).group] in
include hN hop hv hP in
/-- The stabiliser of the partner moves the chart above as the carried elements move the disc. -/
theorem moebiusMap_conj_top
    (hequiv : ∀ j h h', h ∈ 𝒢.stab j → h' ∈ 𝒢.stab (𝒢.τ j) → 𝒢.Carries j h h' →
      ∀ x, Ψ j (sphereMap h x) = sphereMap h' (Ψ j x))
    {y y' : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} (hy : y ∈ 𝒢.stab (𝒢.τ j))
    (hy' : y' ∈ 𝒢.stab j) (hc : 𝒢.Carries (𝒢.τ j) y y') {m : SL(2, ℂ)}
    (hm : IsSeenAs (marking n (w (S.piece (S.τ j))).rep) y
      (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) (τ : ℍ) :
    moebiusMap (c * m * c⁻¹) (h τ) =
      h (discAct hS hQ (gluingMap hS w (S.piece j)).rep (stabHom hS hN hop j ⟨y', hy'⟩) τ : ℍ) := by
  set x := (w (S.piece (S.τ j))).rep
  set z := (gluingMap hS w (S.piece j)).rep
  set χ := discChart hS hQ j z
  have hy₂ : y ∈ 𝒢.stab (S.τ j) := by rwa [hN.τ_eq]
  obtain ⟨b, hb, hyb, -⟩ := hN.exists_discGroup_isSeenAs hS hop rfl x ⟨y, hy₂⟩
  have hmb : (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := hm.unique (marking n x).surjective hyb
  have hV : ∀ τ : ℍ, h τ ∈ V := fun τ => hP.image_chart.subset (mem_image_of_mem h τ.im_pos)
  refine congrFun (Continuous.ext_on
    (f := fun τ : ℍ => moebiusMap (c * m * c⁻¹) (h τ))
    (g := fun τ : ℍ => h (discAct hS hQ z (stabHom hS hN hop j ⟨y', hy'⟩) τ : ℍ))
    (dense_chart_preimage hS hQ (w := w) (j := j)) ?_ ?_ ?_) τ
  · exact continuous_iff_continuousAt.2 fun τ => ContinuousAt.comp (g := moebiusMap (c * m * c⁻¹))
      (differentiableAt_moebiusMap (hP.apply_eq ⟨b, hb⟩ m hmb _ (hV τ)).1).continuousAt
      (f := fun τ : ℍ => h τ) (continuous_chart hP.differentiableOn_chart).continuousAt
  · exact (continuous_chart hP.differentiableOn_chart).comp (isometry_discAct hS hQ _).continuous
  rintro τ ⟨u, hu, hmap⟩
  show moebiusMap (c * m * c⁻¹) (h τ) =
    h (discAct hS hQ z (stabHom hS hN hop j ⟨y', hy'⟩) τ : ℍ)
  have hu' : u ∈ x.domain \ S.discImage (S.τ j) x := hu
  obtain ⟨b', -, hyb', hconj⟩ := hN.exists_discGroup_isSeenAs hS hop rfl z ⟨y', hy'⟩
  -- the same element at the glued deformation
  have hglued := Teichmueller.Deformation.conjugates_congr (y := gluedRep hS w (S.piece j))
    (Space.mk_eq_mk.1 (Space.mk_rep (gluingMap hS w (S.piece j))))
    (discStab_le hS j (stabHom hS hN hop j ⟨y', hy'⟩).2) hconj
  have hzg := isSeenAs_marking (n := n) (isSeenAs_stabHom hS hN hop rfl (⟨y', hy'⟩ : 𝒢.stab j))
    hglued
  have hv' : planeMap (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) u ∈
      x.domain \ S.discImage (S.τ j) x :=
    ⟨mem_domain_planeMap b hu'.1, fun h => hu'.2 ((mem_discImage_iff hS hb hu'.1).1 h)⟩
  obtain ⟨v, hve⟩ := (marking n x).surjective (u : OnePoint ℂ)
  have hcarry : ∀ v, (Ψ j).symm (sphereMap y v) = sphereMap y' ((Ψ j).symm v) := fun v => by
    rw [Homeomorph.symm_apply_eq,
      hequiv j y' y hy' hy (hv.carries_symm hy.2 hc) ((Ψ j).symm v), Homeomorph.apply_symm_apply]
  have hstep : (pointTransfer hS w j).map (planeMap b u) = χ.toFun
      (discAct hS hQ z (stabHom hS hN hop j ⟨y', hy'⟩) τ : ℍ) := by
    rw [toFun_discAct hS hQ _ hconj, ← hmap]
    refine OnePoint.coe_injective ?_
    have hsrc : (pointTransfer hS w j).map u ∈ S.discImage j z :=
      (pointTransfer hS w j).mapsTo_map hu
    rw [coe_planeMap_deformedGroup b' (discImage_subset hS rfl hsrc)]
    show ((S.backMap j x (gluedRep hS w (S.piece j)) (planeMap b u) : ℂ) : OnePoint ℂ) =
      sphereMoebius _ ((S.backMap j x (gluedRep hS w (S.piece j)) u : ℂ) : OnePoint ℂ)
    rw [(glueSphere_mem hS j hv').1, (glueSphere_mem hS j hu').1,
      coe_planeMap_deformedGroup b hu'.1, ← hve, ← hyb, hN.glueSphere_marking,
      hN.glueSphere_marking, hcarry, hzg]
  rw [← hP.chart_eq u hu' τ hmap, ← hP.chart_eq _ hv' _ hstep]
  refine (moebiusMap_conj_of_eq (hP.mapsTo _ hu').1 (hP.mapsTo _ hv').1 ?_).2
  rw [hmb, coe_planeMap_deformedGroup b hu'.1]

omit [Fintype I] [∀ i, Countable (S.frame i).group] in
include hN hop hv hP in
/-- **The picture of one step is valid** for the curve model. -/
theorem isValid_joinPlane
    (hequiv : ∀ j h h', h ∈ 𝒢.stab j → h' ∈ 𝒢.stab (𝒢.τ j) → 𝒢.Carries j h h' →
      ∀ x, Ψ j (sphereMap h x) = sphereMap h' (Ψ j x))
    {M : ℕ} (hM : ∀ i, ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp
      (K i).subtype).range.relIndex (S.frame i).group ≤ M) :
    (hK.joinPlane hS hQ n 𝒢 w j c h).IsValid (curveModel hS hN hop hQ hK) w (gluingMap hS w) M := by
  set x := (w (S.piece (S.τ j))).rep
  have hi : S.piece (S.τ j) = 𝒢.piece (𝒢.τ j) := by rw [hN.piece_eq, hN.τ_eq]
  have hinjC : ∀ k g₀, 𝒢.IsBelow j k g₀ →
      InjOn ((hK.joinPlane hS hQ n 𝒢 w j c h).below k g₀) {v : ℂ | 0 < v.im} := by
    intro k g₀ hb v hv₁ v' hv₁' e
    obtain ⟨hk, hg, -⟩ := hN.piece_of_isBelow hb
    have hp := (hN.below_mem hS hQ hdisc hK hop hv hP hb ⟨v, hv₁⟩).1
    have hq := (hN.below_mem hS hQ hdisc hK hop hv hP hb ⟨v', hv₁'⟩).1
    have e' := moebiusMap_injOn c (hP.mapsTo _ hp).1 (hP.mapsTo _ hq).1 e
    obtain ⟨u, hu, he, -⟩ := hN.exists_marking_chart hS hQ hop hk w ⟨v, hv₁⟩
    obtain ⟨u', hu', he', -⟩ := hN.exists_marking_chart hS hQ hop hk w ⟨v', hv₁'⟩
    obtain ⟨hne, hb'⟩ := hN.deformedElement_mem hop x hg
    have h1 := coe_planeMap_deformedGroup (z := x) ⟨_, hne⟩ (w := (discChart hS hQ k
      (w (S.piece k)).rep).toFun v)
    have hdom : ∀ {t : ℍ} {u}, u ∈ 𝒢.U k → marking n x u = ((discChart hS hQ k
        (w (S.piece k)).rep).toFun t : ℂ) →
        (discChart hS hQ k (w (S.piece k)).rep).toFun t ∈ x.domain := fun hu he =>
      discImage_subset hS hk ((hN.mem_discImage_iff_marking hk x).2 ⟨_, hu, he⟩)
    refine (discChart hS hQ k (w (S.piece k)).rep).injOn_toFun hv₁ hv₁' (OnePoint.coe_injective ?_)
    refine (sphereMoebius (deformedElement n x g₀)).injective ?_
    rw [← h1 (hdom (t := ⟨v, hv₁⟩) hu he),
      ← coe_planeMap_deformedGroup (z := x) ⟨_, hne⟩ (hdom (t := ⟨v', hv₁'⟩) hu' he')]
    exact congrArg _ e'
  refine
    { differentiableOn_top := hP.differentiableOn_chart
      injOn_top := hP.injOn_chart
      differentiableOn_below := fun k g₀ hb v hv₁ => ?_
      injOn_below := hinjC
      below_subset := fun k g₀ hb => ?_
      move_below := fun k g₀ hb y hy v => ?_
      move_top := fun y hy y' hy' hc τ => ?_
      part_le := hi ▸ liftPart_le
      good := fun g hg => ⟨hop _ hg.1, fun hfin => ?_⟩
      exists_pow_mem := fun g hg => ?_
      matrix_injective := ((MulAut.conj c).injective.comp
        ((hK.deformedLift_spec _ x).1.comp hK.injective_partLift))
      moebiusMap_matrix := fun k g₀ hb g hcond v => ?_ }
  · obtain ⟨hk, hg, -⟩ := hN.piece_of_isBelow hb
    obtain ⟨hne, -⟩ := hN.deformedElement_mem hop x hg
    have hp := (hN.below_mem hS hQ hdisc hK hop hv hP hb ⟨v, hv₁⟩).1
    obtain ⟨u, hu, he, -⟩ := hN.exists_marking_chart hS hQ hop hk w ⟨v, hv₁⟩
    have hd := discImage_subset hS hk ((hN.mem_discImage_iff_marking hk x).2 ⟨u, hu, he⟩)
    have hden : (deformedElement n x g₀).out 1 0 *
        (discChart hS hQ k (w (S.piece k)).rep).toFun v +
        (deformedElement n x g₀).out 1 1 ≠ 0 := by
      have := x.sphereMoebius_ne_infty hne hd
      rw [sphereMoebius_eq_out] at this
      exact denom_ne_zero_of_ne_infty this
    exact DifferentiableAt.comp_differentiableWithinAt (g := moebiusMap c) v
      (differentiableAt_moebiusMap (hP.mapsTo _ hp).1)
      ((differentiableAt_moebiusMap hden).comp_differentiableWithinAt v
        ((discChart hS hQ k (w (S.piece k)).rep).differentiableOn_toFun v hv₁))
  · rintro _ ⟨v, hv₁, rfl⟩
    exact hP.image_chart.symm.subset (hN.below_mem hS hQ hdisc hK hop hv hP hb ⟨v, hv₁⟩).2
  · obtain ⟨hk, hg, -⟩ := hN.piece_of_isBelow hb
    have hgy : g₀ * y * g₀⁻¹ ∈ 𝒢.G (S.piece (S.τ j)) :=
      mul_mem (mul_mem hg (by rw [← hk, hN.piece_eq]; exact hy.1)) (inv_mem hg)
    exact (hN.moebiusMap_conj_below hS hQ hdisc hK hop hv hP hb hy
      (by rw [QuotientGroup.out_eq']; exact (hN.deformedElement_mem hop x hgy).2) v).2
  · exact hN.moebiusMap_conj_top hS hQ hdisc hop hv hP hequiv hy hy' hc
      (by rw [QuotientGroup.out_eq']; exact (hN.deformedElement_mem hop x (hi ▸ hy.1)).2) τ
  · obtain ⟨m, hm, he⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    have h1 : (hK.partLift n 𝒢.G _ (⟨g, hg⟩ : liftPart n 𝒢.G K _)) ^ m = 1 := by
      rw [← map_pow, show (⟨g, hg⟩ : liftPart n 𝒢.G K _) ^ m = 1 from Subtype.ext he, map_one]
    have h2 := hK.torsionFree _ _ (hK.partLift n 𝒢.G _ (⟨g, hg⟩ : liftPart n 𝒢.G K _)).2 m hm
      (congrArg Subtype.val h1)
    exact congrArg Subtype.val (hK.injective_partLift
      ((Subtype.ext h2).trans (map_one (hK.partLift n 𝒢.G _)).symm) :
        (⟨g, hg⟩ : liftPart n 𝒢.G K _) = 1)
  · rw [← hi] at hg
    obtain ⟨a, ha, hga⟩ := hN.exists_isSeenAs hop hg
    obtain ⟨m, hm0, hmle, ⟨k, hk⟩, -⟩ :=
      Subgroup.exists_pow_mem_of_relIndex_ne_zero (hK.relIndex_ne_zero (S.piece (S.τ j))) ha
    exact ⟨m, hm0, hmle.trans (hM _), pow_mem hg m, k, fun u =>
      (hga.pow m u).trans (congrArg (fun b => sphereMoebius b _) hk.symm)⟩
  · have hm := hK.isSeenAs_deformedLift x g
    rw [show (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) =
      g₀ * (g₀⁻¹ * g * g₀) * g₀⁻¹ by group] at hm
    obtain ⟨hd, he⟩ := hN.moebiusMap_conj_below hS hQ hdisc hK hop hv hP hb hcond hm v
    refine ⟨hd, he.trans (hN.moebiusMap_conj_below hS hQ hdisc hK hop hv hP hb hcond
      (m := (deformedElement n x g).out) ?_ v).2.symm⟩
    rw [QuotientGroup.out_eq', show g₀ * (g₀⁻¹ * g * g₀) * g₀⁻¹ =
      (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) by group]
    exact (hN.deformedElement_mem hop x g.2.1).2

omit [Fintype I] [∀ i, Countable (S.frame i).group] in
include hN hop hP in
/-- **A point below is in a translate below.** -/
theorem exists_below_of_descends {k : J} (hk : S.piece k = S.piece (S.τ j)) {τ σ : ℍ}
    (g : (w (S.piece (S.τ j))).rep.deformedGroup) {u : ℂ}
    (hu : u ∈ (w (S.piece (S.τ j))).rep.domain \ S.discImage (S.τ j) (w (S.piece (S.τ j))).rep)
    (hmap : (pointTransfer hS w j).map u =
      (discChart hS hQ j (gluingMap hS w (S.piece j)).rep).toFun τ)
    (hgu : planeMap g u = (discChart hS hQ k (w (S.piece k)).rep).toFun σ) :
    ∃ g₀, 𝒢.IsBelow j k g₀ ∧ (hK.joinPlane hS hQ n 𝒢 w j c h).below k g₀ σ = h τ := by
  obtain ⟨g₀, hg₀, hseen⟩ := hN.exists_isSeenAs_deformed' (w (S.piece (S.τ j))).rep (g⁻¹).2
  have hback : planeMap (deformedElement n (w (S.piece (S.τ j))).rep g₀)
      ((discChart hS hQ k (w (S.piece k)).rep).toFun σ) = u := by
    rw [deformedElement_eq hseen, ← hgu, planeMap_inv_planeMap g hu.1]
  refine ⟨g₀, ⟨by rw [← hN.piece_eq, hk, hN.piece_eq, hN.τ_eq],
    by rwa [← hN.τ_eq, ← hN.piece_eq], fun he => hu.2 ?_⟩, ?_⟩
  · obtain ⟨u₀, hu₀, hσ, -⟩ := hN.exists_marking_chart hS hQ hop hk w σ
    refine (hN.mem_discImage_iff_marking rfl _).2 ⟨sphereMap g₀ u₀, ?_, ?_⟩
    · rw [hN.τ_eq, ← he]
      exact mem_image_of_mem _ hu₀
    · rw [deformedElement_eq hseen] at hback
      rw [← hback, coe_planeMap_deformedGroup g⁻¹
        (discImage_subset hS hk ((hN.mem_discImage_iff_marking hk _).2 ⟨u₀, hu₀, hσ⟩)),
        hseen, hσ]
  · show moebiusMap c (planeMap (deformedElement n (w (S.piece (S.τ j))).rep g₀) _) = h τ
    rw [hback, hP.chart_eq u hu τ hmap]

omit [Fintype I] [∀ i, Countable (S.frame i).group] in
include hN hop hv hP in
/-- **The joined curves at one disc.** -/
theorem exists_join_disc [MeasurableSpace J] [MeasurableSingletonClass J]
    (hequiv : ∀ j h h', h ∈ 𝒢.stab j → h' ∈ 𝒢.stab (𝒢.τ j) → 𝒢.Carries j h h' →
      ∀ x, Ψ j (sphereMap h x) = sphereMap h' (Ψ j x))
    (hΦ : (curveModel hS hN hop hQ hK).IsValid A) {M : ℕ}
    (hM : ∀ i, ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp
      (K i).subtype).range.relIndex (S.frame i).group ≤ M) {ε R : ℝ} {τ : ℍ}
    (hplane : ∀ (g : (hK.joinPlane hS hQ n 𝒢 w j c h).part) (k : ℂ → ℂ) (σ : ℍ) (act : ℍ → ℍ)
      (e : ℍ ≃ᵢ ℍ) (a : {x : ℝ // 0 < x}),
      DifferentiableOn ℂ k {z : ℂ | 0 < z.im} → InjOn k {z : ℂ | 0 < z.im} →
      k '' {z : ℂ | 0 < z.im} ⊆ h '' {z : ℂ | 0 < z.im} → k σ = h τ →
      (∀ v : ℍ, (hK.joinPlane hS hQ n 𝒢 w j c h).matrix g 1 0 * k v +
        (hK.joinPlane hS hQ n 𝒢 w j c h).matrix g 1 1 ≠ 0) →
      (∀ v : ℍ, moebiusMap ((hK.joinPlane hS hQ n 𝒢 w j c h).matrix g) (k v) = k (act v)) →
      (∀ v, e (act v) = a • e v) → (a : ℝ) ≠ 1 → |Real.log a| ≤ ε →
      dist σ (act σ) ≤ M * R → ∃ h' : (hK.joinPlane hS hQ n 𝒢 w j c h).part,
        (h' : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) ∈ 𝒢.stab (𝒢.τ j) ∧ h' ≠ 1 ∧
          Commute ((hK.joinPlane hS hQ n 𝒢 w j c h).matrix g)
            ((hK.joinPlane hS hQ n 𝒢 w j c h).matrix h'))
    {k : J} (hk : S.piece k = S.piece (S.τ j)) {σ : ℍ}
    (g : (w (S.piece (S.τ j))).rep.deformedGroup) {u : ℂ}
    (hu : u ∈ (w (S.piece (S.τ j))).rep.domain \ S.discImage (S.τ j) (w (S.piece (S.τ j))).rep)
    (hmap : (pointTransfer hS w j).map u =
      (discChart hS hQ j (gluingMap hS w (S.piece j)).rep).toFun τ)
    (hgu : planeMap g u = (discChart hS hQ k (w (S.piece k)).rep).toFun σ)
    {C : 𝒢.Curve} (hshort : (curveModel hS hN hop hQ hK).length w C < ε / M)
    (hnear : (curveModel hS hN hop hQ hK).Near w R (k, σ) C) :
    ∃ C', GluingData.Curve.Joined C C' ∧
      (curveModel hS hN hop hQ hK).length (gluingMap hS w) C' ≤
        (curveModel hS hN hop hQ hK).length w C ∧
      (curveModel hS hN hop hQ hK).Near (gluingMap hS w) R (j, τ) C' := by
  obtain ⟨g₀, hb, hσ⟩ := hN.exists_below_of_descends hS hQ hdisc hK hop hP hk g hu hmap hgu
  exact CurveModel.exists_joined_of_near hv hΦ
    (hN.isValid_joinPlane hS hQ hdisc hK hop hv hP hequiv hM)
    (hv.isLoxodromic_of_carries_partner Ψ hequiv j) hplane hb hσ hshort hnear

omit [Fintype I] [Fintype J] [∀ i, Countable (S.frame i).group] in
include hS hN hK in
/-- **The matrices over a stabiliser.**  The deformed stabiliser of a disc has a subgroup of
bounded index whose elements are the classes of matrices of lifted elements of the stabiliser. -/
theorem exists_subgroup_lift {M : ℕ}
    (hM : ∀ i, ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp
      (K i).subtype).range.relIndex (S.frame i).group ≤ M)
    {i : I} {k : J} (hk : S.piece k = i) (x : Deformation (S.frame i)) :
    ∃ L : Subgroup (S.discGroup k x), L.FiniteIndex ∧ L.index ≤ M ∧
      ∀ a ∈ L, ∃ g : liftPart n 𝒢.G K i,
      (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) ∈ 𝒢.stab k ∧
      ((hK.deformedLift i x (hK.partLift n 𝒢.G i g) : SL(2, ℂ)) :
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
          (a : x.deformedGroup) := by
  subst hk
  have hspec := (hK.deformedLift_spec (S.piece k) x).2.1
  have hidx := index_deformed_le hS x (hK.relIndex_ne_zero (S.piece k))
    (R' := (hK.deformedLift (S.piece k) x).range.map
      (QuotientGroup.mk' (Subgroup.center SL(2, ℂ))))
    (by rintro _ ⟨m, rfl⟩ b hb; exact ⟨_, ⟨m, rfl⟩, (hspec m).unique hb⟩)
  refine ⟨_, ⟨Nat.one_le_iff_ne_zero.1 hidx.1⟩, hidx.2.trans (hM _), fun a ha => ?_⟩
  obtain ⟨_, ⟨m, rfl⟩, hma⟩ := ha
  have hconj : Conjugates x.map
      ((m : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
      ((a : x.deformedGroup) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) :=
    (show _ = ((a : x.deformedGroup) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) from hma) ▸
      hspec m
  obtain ⟨g, hg, hgm⟩ := hN.exists_isSeenAs' (hK.mem (S.piece k) m m.2)
  have hmem : g ∈ liftPart n 𝒢.G K (S.piece k) := ⟨hg, m, hgm⟩
  have hlift : hK.partLift n 𝒢.G (S.piece k) ⟨g, hmem⟩ = m :=
    hK.eq_of_isSeenAs (hK.isSeenAs_partLift ⟨g, hmem⟩) hgm
  refine ⟨⟨g, hmem⟩, ⟨?_, ?_⟩, ?_⟩
  · rwa [← hN.piece_eq]
  · exact hN.mem_setStabiliser_of_mem_discGroup hS rfl a.2 (isSeenAs_marking hgm hconj)
  · rw [hlift]
    exact hma

include hN hop hv hdisc in
omit hP in
/-- **The short curves are joined to curves one step up.**  Let the curve model be valid and each
disc at an image be seen beside its partner.  Then at all but little of the mass a short curve
near the point below is joined to one above that is no longer and no farther from the point. -/
theorem exists_join_setup [MeasurableSpace J] [MeasurableSingletonClass J]
    (hequiv : ∀ j h h', h ∈ 𝒢.stab j → h' ∈ 𝒢.stab (𝒢.τ j) → 𝒢.Carries j h h' →
      ∀ x, Ψ j (sphereMap h x) = sphereMap h' (Ψ j x))
    (hA : A ≠ ⊤) (hΦ : (curveModel hS hN hop hQ hK).IsValid A)
    (hplane : ∀ w (φ : Differentials hS hQ hdisc (gluingMap hS w)) (j : J) (η : ℝ), ‖φ‖ ≤ 1 →
      ‖φ‖ - ‖gluingOperator w φ‖ ≤ η →
      ∃ c V D h T ψ ν, StepPlane hS hQ hdisc w φ j A η c V D h T ψ ν) :
    ∀ D ≥ (0 : ℝ), ∀ κ > 0, ∀ R : ℝ, ∃ ε' > 0, ∃ η > 0,
      ∀ w (φ : Differentials hS hQ hdisc (gluingMap hS w)), dist w (gluingMap hS w) ≤ D →
        ‖φ‖ ≤ 1 → ‖φ‖ - ‖gluingOperator w φ‖ < η →
        ∃ B, pointMass hS hQ hdisc (gluingMap hS w) φ B ≤ ENNReal.ofReal κ ∧
          ∀ q ∉ B, ∀ C, (curveModel hS hN hop hQ hK).length w C < ε' →
            (curveModel hS hN hop hQ hK).Near w R (pointDescent hS hQ hdisc w q) C →
            ∃ C', GluingData.Curve.Joined C C' ∧
              (curveModel hS hN hop hQ hK).length (gluingMap hS w) C' ≤
                (curveModel hS hN hop hQ hK).length w C ∧
              (curveModel hS hN hop hQ hK).Near (gluingMap hS w) R q C' := by
  intro _ _ κ hκ R
  have := fun i => hS.countable i
  set rel : I → ℕ := fun i => ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp
    (K i).subtype).range.relIndex (S.frame i).group
  set M : ℕ := ∑ i, rel i + 1 with hMdef
  have hM : ∀ i, rel i ≤ M := fun i =>
    (Finset.single_le_sum (f := rel) (fun i _ => zero_le) (Finset.mem_univ i)).trans
      (Nat.le_succ _)
  have hM0 : (0 : ℝ) < M := by positivity
  set m : ℝ := Fintype.card J + 1 with hmdef
  have hm0 : 0 < m := by positivity
  obtain ⟨ε, hε, η, hη, hjoin⟩ := exists_join_plane.{0} (κ := (κ / m).toNNReal)
    (Real.toNNReal_pos.2 (div_pos hκ hm0)).ne' hA M (M * R)
  refine ⟨ε / M, div_pos hε hM0, η, hη, fun w φ _ hφ hloss => ?_⟩
  choose c V D h T ψ ν hP using fun j => hplane w φ j η hφ hloss.le
  have key : ∀ j, ∃ B : Set ℍ, MeasurableSet B ∧
      ∫⁻ z in (fun τ : ℍ => h j τ) '' B ∩ D j, ‖ψ j z‖ₑ ≤ ((κ / m).toNNReal : ℝ≥0∞) ∧
      ∀ τ ∉ B, ∀ k σ, Descends (pc := S.piece) (τ := S.τ)
            (T := fun i (b : (w i).rep.deformedGroup) => planeMap b)
            (U := fun i => (w i).rep.domain)
            (T' := fun i (b : (gluingMap hS w i).rep.deformedGroup) => planeMap b)
            (U' := fun i => (gluingMap hS w i).rep.domain) (pointTransfer hS w)
            (fun j => (discChart hS hQ j (gluingMap hS w (S.piece j)).rep).toFun)
            (fun j => (discChart hS hQ j (w (S.piece j)).rep).toFun)
            (discTile hS hQ hdisc w) (j, τ) (k, σ) →
          ∀ C, (curveModel hS hN hop hQ hK).length w C < ε / M →
            (curveModel hS hN hop hQ hK).Near w R (k, σ) C →
            ∃ C', GluingData.Curve.Joined C C' ∧
              (curveModel hS hN hop hQ hK).length (gluingMap hS w) C' ≤
                (curveModel hS hN hop hQ hK).length w C ∧
              (curveModel hS hN hop hQ hK).Near (gluingMap hS w) R (j, τ) C' := by
    intro j
    have hP := hP j
    set x := (w (S.piece (S.τ j))).rep
    set P := hK.joinPlane hS hQ n 𝒢 w j (c j) (h j) with hPdef
    have hval := hN.isValid_joinPlane hS hQ hdisc hK hop hv hP hequiv hM
    obtain ⟨L, hLfin, hLindex, hL⟩ :=
      exists_subgroup_lift hS hK hN hM (k := S.τ j) rfl x
    have hdiscΓ : DiscreteTopology P.matrix.range := by
      have := (hK.deformedLift_spec _ x).2.2.2 (hK.discrete hdisc (S.piece (S.τ j)))
      have := Hyperbolic.Jorgensen.discreteTopology_map_conj (hK.deformedLift _ x).range (c j)
      refine DiscreteTopology.of_subset this ?_
      rintro _ ⟨g, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    have htfΓ : ∀ g ∈ P.matrix.range, ∀ l : ℕ, 0 < l → g ^ l = 1 → g = 1 := by
      rintro _ ⟨g, rfl⟩ l hl hpow
      rw [← map_pow, ← map_one P.matrix] at hpow
      have hg : g ^ l = 1 := hval.matrix_injective hpow
      rw [show g = 1 from Subtype.ext ((hval.good g g.2).2
        (isOfFinOrder_iff_pow_eq_one.2 ⟨l, hl, congrArg Subtype.val hg⟩)), map_one]
    obtain ⟨B, hBm, hBκ, hB⟩ := hjoin P.matrix.range hdiscΓ htfΓ (S.discGroup (S.τ j) x) (T j)
      (V j) (D j) (h j) (ψ j) (ν j) L
      (P.matrix '' {g | (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) ∈
        𝒢.stab (𝒢.τ j)})
      (by rintro _ ⟨g, -, rfl⟩; exact ⟨g, rfl⟩) hLindex hP.isTiling
      (fun a ha ha1 => by
        obtain ⟨g, hg, hga⟩ := hL a ha
        refine ⟨_, mem_image_of_mem _ (show g ∈ {g : P.part |
          (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) ∈ 𝒢.stab (𝒢.τ j)} by
            show _ ∈ 𝒢.stab (𝒢.τ j); rw [← hN.τ_eq]; exact hg), fun e => ha1 ?_,
          fun z hz => hP.apply_eq a _ hga z hz⟩
        have e' : hK.deformedLift _ x (hK.partLift n 𝒢.G _ g) = 1 :=
          (MulAut.conj (c j)).injective (e.trans (map_one (MulAut.conj (c j))).symm)
        rw [e'] at hga
        exact Subtype.ext (Subtype.ext hga.symm))
      hP.differentiableOn_chart hP.injOn_chart hP.image_chart hP.area hP.differentiableOn
      hP.pullback_eq hP.mass_le hP.measurable hP.norm_le hP.invariant
      (by
        rintro _ ⟨g, rfl⟩
        exact hP.invariant_group _ ⟨_, hK.mem _ _ (hK.partLift n 𝒢.G _ g).2,
          (hK.deformedLift_spec _ x).2.1 _⟩)
      hP.loss_le
    refine ⟨B, hBm, hBκ, fun τ hτ k σ hdesc C hshort hnear => ?_⟩
    obtain ⟨hk, g, u, hu, hmap, hgu, -⟩ := hdesc
    refine hN.exists_join_disc hS hQ hdisc hK hop hv hP hequiv hΦ hM ?_ hk g hu hmap hgu
      hshort hnear
    intro g k σ act e a hkd hki hksub hkσ hden hact hdil ha1 hlog hmove
    obtain ⟨_, ⟨h', hh', rfl⟩, hne, hcomm⟩ := hB τ hτ _ ⟨g, rfl⟩ k σ act e a hkd hki
      (hP.image_chart ▸ hksub) hkσ hden hact hdil ha1 hlog hmove
    exact ⟨h', hh', fun e1 => hne (by rw [e1, map_one]), hcomm⟩
  choose B hBm hBκ hB using key
  refine ⟨{q | q.2 ∈ B q.1} ∪ {q | ¬ Descends (pc := S.piece) (τ := S.τ)
      (T := fun i (b : (w i).rep.deformedGroup) => planeMap b) (U := fun i => (w i).rep.domain)
      (T' := fun i (b : (gluingMap hS w i).rep.deformedGroup) => planeMap b)
      (U' := fun i => (gluingMap hS w i).rep.domain) (pointTransfer hS w)
      (fun j => (discChart hS hQ j (gluingMap hS w (S.piece j)).rep).toFun)
      (fun j => (discChart hS hQ j (w (S.piece j)).rep).toFun)
      (discTile hS hQ hdisc w) q (pointDescent hS hQ hdisc w q)}, ?_, fun q hq => ?_⟩
  · refine (measure_union_le _ _).trans ((add_le_add ((tileMass_setOf_mem_le
      (fun j => (discChart hS hQ j _).differentiableOn_toFun)
      (fun j => (discChart hS hQ j _).injOn_toFun) (measurableSet_discTile hS hQ hdisc _)
      (fun j => measurable_of_mem_invariantDifferentials
        (isTiling_fundamentalSet hS hQ hdisc _).isOpen (φ.mem _)) hBm).trans
      (ENNReal.tsum_le_tsum fun j => ((hP j).mass_image_le _ (hBm j)).trans (hBκ j)))
      (le_of_eq (b := 0) ?_)).trans ?_)
    · exact tileMass_not_descends (pc := S.piece) (τ := S.τ)
        (T := fun i (b : (w i).rep.deformedGroup) => planeMap b) (U := fun i => (w i).rep.domain)
        (T' := fun i (b : (gluingMap hS w i).rep.deformedGroup) => planeMap b)
        (U' := fun i => (gluingMap hS w i).rep.domain) (d := pointTransfer hS w)
        (fun i => isTiling_fundamentalSet hS hQ hdisc (gluingMap hS w i).rep)
        (h := fun j => (discChart hS hQ j (w (S.piece j)).rep).toFun)
        (discTile_subset_range hS hQ hdisc w) (ae_exists_mem_discTile hS hQ hdisc w)
        (fun j => (discChart hS hQ j (gluingMap hS w (S.piece j)).rep).differentiableOn_toFun)
        (fun j => (discChart hS hQ j (gluingMap hS w (S.piece j)).rep).injOn_toFun)
        (ψ := fun i => (φ i).val) (fun i => φ.mem i)
    rw [add_zero, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', div_le_iff₀ hm0, hmdef]
    nlinarith
  · simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hq
    exact fun C hshort hnear => hB q.1 q.2 hq.1 _ _ hq.2 C hshort hnear

end IsNormalisation

end Kleinian.Gluing.Setup
