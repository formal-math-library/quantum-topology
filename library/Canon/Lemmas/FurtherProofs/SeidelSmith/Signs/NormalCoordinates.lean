/-
Crossed sections on which holomorphic coordinates vanish.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedCount
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.LiftedRep
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.TriangularTerms

/-!
# Crossed sections with normal coordinates

Let a crossed section be the place where holomorphic coordinates vanish, and let its normal frame be
dual to them.  Then the linearised equation at a disc of the section is, on the normal vectors, the
normal form of a crossing, up to terms with values in the section.  So the discs that are regular in
the manifold are regular in the section, with the same signs.

## Main definitions

* `SeidelSmith.IsNormalCoordinate J j N f`: the coordinates.
* `SeidelSmith.IsNormalCoordinateOn J j N f V`: coordinates near the section.

## Main results

* `SeidelSmith.IsCrossedSection.isRegularFor`: regular structures.
* `SeidelSmith.IsCrossedSection.IsRestriction.signedCount_eq_of_isNormalCoordinate`: signed numbers.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs Function
open EmbeddedKahler (rigidStrips IsCutOutWithIndex)
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace SeidelSmith

/-- The map `f` gives normal coordinates of the submanifold `j` with the normal frame `N`: it is
holomorphic for the path `J` and zero on the submanifold, and its derivative is dual to the
frame. -/
structure IsNormalCoordinate {m n : ℕ} {Z X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin m → ℂ) X] (J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X) (j : Z → X)
    (N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)) (f : X → Fin n → ℂ) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ f
  isHolomorphicForOn : IsHolomorphicForOn J f univ
  apply_section : ∀ z, f (j z) = 0
  apply_normal : ∀ z w, derivAt f (j z) (N z w) = w

/-- The map `f` gives normal coordinates on the open set `V` about the submanifold `j`. -/
structure IsNormalCoordinateOn {m n : ℕ} {Z X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin m → ℂ) X] (J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X) (j : Z → X)
    (N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)) (f : X → Fin n → ℂ) (V : Set X) : Prop where
  isOpen : IsOpen V
  mem : ∀ z, j z ∈ V
  contMDiffOn : ContMDiffOn 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ f V
  isHolomorphicForOn : IsHolomorphicForOn J f V
  apply_section : ∀ z, f (j z) = 0
  apply_normal : ∀ z w, derivAt f (j z) (N z w) = w

/-- Normal coordinates are defined on the whole manifold. -/
theorem IsNormalCoordinate.isNormalCoordinateOn {m n : ℕ} {Z X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin m → ℂ) X] {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X} {j : Z → X}
    {N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)} {f : X → Fin n → ℂ} (h : IsNormalCoordinate J j N f) :
    IsNormalCoordinateOn J j N f univ :=
  ⟨isOpen_univ, fun _ => mem_univ _, h.contMDiff.contMDiffOn, h.isHolomorphicForOn, h.apply_section,
    h.apply_normal⟩

variable {d n m : ℕ} {e : FibreSplitting d n m} {Z X : Type} [TopologicalSpace Z]
  [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) X] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] {c : Fin n → ℝ} {j : C(Z, X)}
  {N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X} {Aα Aβ : Set Z} {Tα Tβ : Set X} {f : X → Fin n → ℂ}
  {V : Set X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X)}

namespace IsCrossedSection

/-- **The normal part of the term of order zero** is the normal form of a crossing. -/
theorem snd_potential_inr (h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ)
    (hf : IsNormalCoordinateOn J j N f V) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J) {x y : Z}
    {φ : WhitneyClass Aα Aβ x y} {u : C(closedBall (0 : ℂ) 1, Z)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J' Aα Aβ x y φ) {r : StripRep d Z} {r' : StripRep m X}
    (hr' : r'.IsOver (crossedClass h.mapsTo_fst h.mapsTo_snd φ)) (hL : IsLift e c j N J' J r r')
    (hmap : ∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) (hl' : r'.IsLinearization J)
    {p : ℝ × ℝ} (hp : p ∈ strip) (w : Fin n → ℂ) :
    e.snd (r'.potential p (e.inr w)) = diagI c w := by
  suffices h0 : EqOn (fun p => e.snd (r'.potential p (e.inr w))) (fun _ => diagI c w)
      (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) from
    h0.of_subset_closure (e.snd.continuous.comp_continuousOn
      (hr'.2.2.2.1.continuousOn.clm_apply continuousOn_const)) continuousOn_const
      (prod_mono Ioo_subset_Icc_self Subset.rfl) strip_subset_closure_interior hp
  intro p hp
  have hd : HasFDerivAt (fun q : ℝ × ℝ => TR.endRotation c q.1 w) ((ContinuousLinearMap.fst ℝ ℝ
      ℝ).smulRight ((TR.endRotation c p.1 * diagI c) w)) p :=
    ((((ContinuousLinearMap.apply ℝ (Fin n → ℂ) w).hasFDerivAt.comp_hasDerivAt p.1
      (TR.hasDerivAt_endRotation c p.1)).hasFDerivAt).comp p hasFDerivAt_fst).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
  obtain ⟨-, h2⟩ := h.fderiv_normal_add hJ hu hr' hL.map_eq hL.frame_eq hmap hl' hf.isOpen
    hf.contMDiffOn hf.isHolomorphicForOn (fun z _ => hf.apply_section z) hp (hf.mem _) w
    (g := fun q => TR.endRotation c q.1 w)
    (Eventually.of_forall fun q => (hf.apply_normal _ _).symm)
  rw [hf.apply_normal, hd.fderiv] at h2
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', one_smul, zero_smul,
    smul_zero, add_zero] at h2
  have h3 := congrArg (TR.endRotation c (-p.1)) h2
  rw [TR.endRotation_neg_apply] at h3
  exact h3.symm.trans (TR.endRotation_neg_apply c p.1 _)

/-- The normal form of a crossing is injective. -/
theorem _root_.SeidelSmith.eq_zero_of_isGeneric (hc : IsGeneric c)
    {B : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} (hB : ∀ p ∈ strip, ∀ w, B p w = diagI c w)
    {ξ : ℝ × ℝ → Fin n → ℂ} (hξ : ξ ∈ stripSections n)
    (h0 : fieldOperator (fun _ => Gauge.mulI n) B ξ = 0) : ξ = 0 := by
  have h1 : ∀ η : ℝ × ℝ → Fin n → ℂ,
      fieldOperator (fun _ => Gauge.mulI n) (fun _ => diagI c) η =
        fieldOperator (fun _ => Gauge.mulI n) B η := fun η => funext fun p => by
    by_cases hp : p ∈ strip
    · rw [fieldOperator_apply _ _ _ hp, fieldOperator_apply _ _ _ hp, hB p hp]
    · rw [fieldOperator_of_notMem _ _ _ hp, fieldOperator_of_notMem _ _ _ hp]
  exact (existsUnique_modelOperator_const hc (targetSubmodule n).zero_mem).unique
    ⟨hξ, (h1 ξ).trans h0⟩ ⟨(sectionSubmodule n).zero_mem,
      (isLinearMap_fieldOperator (fun _ => Gauge.mulI n) fun _ => diagI c).map_zero⟩

variable [T2Space X] (h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ)
  (hf : IsNormalCoordinate J j N f) (hV : IsNormalCoordinateOn J j N f V)
  (hT : IsStraightPair (d := m) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
  (hI : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) (complexStructurePath (d := m) X))
  {x y : ↥(Aα ∩ Aβ)} {φ : WhitneyClass Aα Aβ x.1 y} {u : C(closedBall (0 : ℂ) 1, Z)}
  (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J' Aα Aβ x.1 y φ)
include hV hT hJ hI hu

/-- **The linearised equation at a disc of the section** has in the manifold the framings that it
has in the section, with their signs. -/
theorem exists_isLift_sign (hJ𝒥 : J ∈ 𝒥) (o : CoherentOrientation 𝒥 Tα Tβ) {r : StripRep d Z}
    (hr : r.IsOver φ) (hmap : ∀ p ∈ strip, r.map p = diskExtension u (stripPoint p))
    (hl : r.IsLinearization J') :
    ∃ r' : StripRep m X, IsLift e c j N J' J r r' ∧
      r'.IsOver (crossedClass h.mapsTo_fst h.mapsTo_snd φ) ∧ r'.IsLinearization J ∧
      ∀ b : StripBorder d,
        b.IsFraming (r.operator J') (stripSections d) (stripTargets d) (stripForms d) →
        (liftBorder e b).IsFraming (r'.operator J) (stripSections m) (stripTargets m)
            (stripForms m) ∧
          o.sign (x := h.point x) (y := h.point y) (crossedClass h.mapsTo_fst h.mapsTo_snd φ) J
              r' (liftBorder e b) =
            o.sign (x := h.point x) (y := h.point y) (crossedClass h.mapsTo_fst h.mapsTo_snd φ)
              J (crossedRep e c j N r) (liftBorder e b) := by
  obtain ⟨r', hL, hr', hl', hg, h1⟩ := h.exists_isLift hT hJ hu hr hmap hl
  refine ⟨r', hL, hr', hl', fun b hb => ?_⟩
  rw [operator_eq_fieldOperator] at hb
  refine hT.sign_liftBorder_eq_of_injective hI hJ hJ𝒥 o (x := h.point x) (y := h.point y)
    (h.isOver_crossedRep hr) hr' hL.map_eq hL.frame_eq hg (fun p hp => h.lead_crossedRep r hp)
    h.isGeneric (fun _ _ => rfl) h1 (fun τ _ ξ hξ h0 => eq_zero_of_isGeneric h.isGeneric
      (fun p hp w => ?_) hξ h0) hb
  change (1 - τ) • diagI c w + τ • e.snd (r'.potential p (e.inr w)) = _
  rw [h.snd_potential_inr hV hJ.1 hu hr' hL hmap hl' hp]
  module

omit hI in
/-- **Discs that are cut out in the manifold are cut out in the section.** -/
theorem exists_isCutOutWithIndex_of_comp [T2Space Z] (hT' : IsStraightPair (d := d) Aα Aβ)
    (hJ' : IsTamedPath Aα Aβ J')
    (hI' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) Z)) {k : ℕ}
    (hk : IsCutOutWithIndex J (crossedClass h.mapsTo_fst h.mapsTo_snd φ) (j.comp u) k) :
    ∃ l, IsCutOutWithIndex J' φ u l := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨-, hw, hφ, hol⟩ := hu
  have hd : IsDiscBetween Aα Aβ J' x.1 y u := ⟨x.2, y.2, hw, hol⟩
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hsec⟩ := hT'.exists_sectionChart hJ' 4 hd.left_mem hd.right_mem
    hd.isWhitneyDisk hd.isHolomorphicDisk
  obtain ⟨hr, -⟩ := hT'.linearisation_eq hJ' hp hp' hd hΦ hsec
  obtain ⟨hm, hl⟩ := hT'.isLinearization_section hJ' hp hp' hd hΦ hsec
  set r := Transverse.chartRep Φ J' (CR.rep ξ)
  rw [show (Quot.mk _ ⟨u, hd.isWhitneyDisk⟩ : WhitneyClass Aα Aβ x.1 y) = φ from hφ] at hr
  have hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J' Aα Aβ x.1 y φ := ⟨hJ'.1, hw, hφ, hol⟩
  obtain ⟨r', hL, hr', hl', hg', h1⟩ := h.exists_isLift hT hJ hu hr hm hl
  obtain ⟨r₁, b₁, hr₁, hm₁, hl₁, hb₀, -, hb⟩ := hk
  have hs := surjOn_operator_of_frame hJ.1 hr₁ hr' (fun q hq => by
    rw [hL.map_eq, hm₁ q hq]
    exact (congrArg j (hm q hq)).trans (MaslovTransport.diskExtension_comp j u _).symm) hl₁ hl'
      (surjOn_of_isFraming hb₀ hb)
  have hsurj : ∀ g ∈ stripTargets d, ∃ ξ ∈ stripSections d, r.operator J' ξ = g := fun g hg => by
    -- the section with the value `g` has no normal part
    obtain ⟨η, hη, hηg⟩ := hs (comp_mem_stripTargets e.inl hg)
    have h2 : (fun p => e.snd (η p)) = 0 := by
      refine eq_zero_of_isGeneric h.isGeneric (B := fun p => e.snd.comp ((r'.potential p).comp
        e.inr)) (fun p hp w => h.snd_potential_inr hV hJ.1 hu hr' hL hm hl' hp w)
          (comp_mem_stripSections e.snd (fun _ hv => (e.fst_snd_mem_realVectors hv).2) hη)
            ((snd_fieldOperator_of_triangular (A := lead r J') (A' := lead r' J) (fun p hp => ?_) h1
              hη.1.2.1).trans ?_)
      · unfold lead
        rw [hL.map_eq, hL.frame_eq, hg']
        exact h.lead_crossedRep r hp
      · rw [← operator_eq_fieldOperator, hηg]
        exact funext fun p => e.snd_inl _
    have h3 : inclSection e (projSection e η) = η := funext fun p => by
      conv_rhs => rw [← e.inl_add_inr (η p), show e.snd (η p) = 0 from congrFun h2 p, map_zero,
        add_zero]
      rfl
    have h4 : projSection e η ∈ stripSections d :=
      comp_mem_stripSections e.fst (fun _ hv => (e.fst_snd_mem_realVectors hv).1) hη
    refine ⟨_, h4, funext fun p => ?_⟩
    have h5 := congrArg e.fst (congrFun ((hL.operator_inclSection _ h4.1.2.1).symm.trans
      ((congrArg (r'.operator J) h3).trans hηg)) p)
    exact (e.fst_inl _).symm.trans (h5.trans (e.fst_inl _))
  obtain ⟨hR, hF⟩ := hT'.realises_isFredholm hJ' hI' hp hp' hr x.2 y.2
  obtain ⟨b, hb⟩ := (StripIndex.exists_isFraming_iff _ hR hF _).2
    ⟨(StripIndex.surjective_iff _ hR hF).2 hsurj, rfl⟩
  exact ⟨_, r, b, hr, hm, hl, hb⟩

omit hV hu hI
include hf

include h in
/-- **Structures that are regular in the manifold are regular in the section.** -/
theorem isRegularFor [T2Space Z] (hT' : IsStraightPair (d := d) Aα Aβ)
    (hJ' : IsTamedPath Aα Aβ J')
    (hI' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) Z))
    (hreg : IsRegularFor J Tα Tβ) : IsRegularFor J' Aα Aβ := fun x hx y hy φ u hu => by
  obtain ⟨k, hk⟩ := hreg (j x) (h.point ⟨x, hx⟩).2 (j y) (h.point ⟨y, hy⟩).2 _ _
    (h.comp_mem_moduliSpace hJ.1 hu)
  exact h.exists_isCutOutWithIndex_of_comp hf.isNormalCoordinateOn hT hJ (x := ⟨x, hx⟩)
    (y := ⟨y, hy⟩) hu hT' hJ' hI' hk

include hI

/-- **The signed number of rigid strips of the section** is that of the manifold, when the section
is regular and contains the discs. -/
theorem IsRestriction.signedCount_eq_of_isNormalCoordinate
    {h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ} {o : CoherentOrientation 𝒥 Tα Tβ}
    {o' : CoherentOrientation ({J'} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)) Aα Aβ}
    (ho : h.IsRestriction o o') (hJ𝒥 : J ∈ 𝒥) (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    (hreg : IsRegularFor J' Aα Aβ) (hj : Injective j)
    (hfin : (rigidStrips J Tα Tβ (j x) (j y)).Finite)
    (hdisc : ∀ u, IsDiscBetween Tα Tβ J (j x) (j y) u →
      ∃ w, IsDiscBetween Aα Aβ J' (x : Z) y w ∧ j.comp w = u) :
    o'.signedCount J' x y (fun _ => True) =
      o.signedCount J (h.point x) (h.point y) (fun _ => True) := by
  refine IsCrossedSection.signedCount_eq (h := h) hJ.1 hJ' hj hfin hdisc (fun w hw hr =>
    h.mem_rigidStrips_of_isCutOutWithIndex hJ.1 hJ' hreg hw (fun φ v hv k hk => ?_) hr)
    fun φ w hw hcut => ho.diskSign_eq_of_isLift hJ𝒥 hJ.1 hw hcut fun r hr hmap hl =>
      h.exists_isLift_sign hf.isNormalCoordinateOn hT hJ hI hw hJ𝒥 o hr hmap hl
  obtain ⟨r, b, hr, hmap, hl, hm, hn, hb⟩ := hk
  obtain ⟨r', hL, hr', hl', hs⟩ := h.exists_isLift_sign hf.isNormalCoordinateOn hT hJ hI hv hJ𝒥 o
    hr hmap hl
  refine ⟨r', liftBorder e b, hr', fun p hp => ?_, hl', hm, hn, (hs b hb).1⟩
  rw [hL.map_eq]
  exact (congrArg j (hmap p hp)).trans (MaslovTransport.diskExtension_comp j v _).symm

end IsCrossedSection

end SeidelSmith
