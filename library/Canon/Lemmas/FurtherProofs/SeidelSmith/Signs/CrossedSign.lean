/-
The signs of rigid discs in a crossed section.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockDiskSign
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedOrientation

/-!
# Signs of discs in a crossed section

A rigid disc in a crossed section has the sign that it has in the manifold: framings and velocities
of translation correspond.

## Main definitions

* `SeidelSmith.IsLift`: a representative in the manifold extends one in the crossed section.

## Main results

* `SeidelSmith.IsCrossedSection.isTranslationVelocity_inl`: velocities in the manifold.
* `SeidelSmith.IsCrossedSection.IsRestriction.diskSign_eq_of_isLift`: the signs are equal when
  framings of the linearised equation in the section are framings in the manifold.
* `SeidelSmith.IsCrossedSection.IsRestriction.diskSign_eq`: the signs are equal when the normal form
  of a crossing is the normal part of the linearised equation.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open SingularInstanton EmbeddedKahler
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

/-- The representative `r'` in the manifold has the map and the frame that the representative `r` of
the crossed section has there, and its operator extends that of `r`. -/
structure IsLift {d n m : ℕ} (e : FibreSplitting d n m) {Z X : Type*} [TopologicalSpace Z]
    [ChartedSpace (Fin d → ℂ) Z] [TopologicalSpace X] [ChartedSpace (Fin m → ℂ) X] (c : Fin n → ℝ)
    (j : Z → X) (N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)) (J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)
    (J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X) (r : StripRep d Z) (r' : StripRep m X) : Prop where
  map_eq : r'.map = (crossedRep e c j N r).map
  frame_eq : r'.frame = (crossedRep e c j N r).frame
  operator_inclSection : ∀ v, ContDiffOn ℝ ∞ v strip →
    r'.operator J (inclSection e v) = inclSection e (r.operator J' v)

namespace IsCrossedSection

variable {d n m : ℕ} {e : FibreSplitting d n m} {Z X : Type*} [TopologicalSpace Z]
  [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) X] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] {c : Fin n → ℝ} {j : C(Z, X)}
  {N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X} {Aα Aβ : Set Z} {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X)}

section

variable (h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ) {x y : Z} {φ : WhitneyClass Aα Aβ x y}
  {r : StripRep d Z}
include h

/-- The velocity of a strip of a crossed section in the manifold. -/
theorem fderiv_map_crossedRep (hr : r.IsOver φ) {p : ℝ × ℝ} (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ univ)
    (a : ℝ × ℝ) :
    fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin m → ℂ) (j (r.map p)) (j (r.map q))) p a =
      crossedFrame e j N (r.map p) (e.inl
        (fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q)) p a)) := by
  set z := r.map p with hz
  have hzs := mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) z
  have hjs := mem_extChartAt_source (I := 𝓘(ℝ, Fin m → ℂ)) (j z)
  have hps : p ∈ strip := ⟨Ioo_subset_Icc_self hp.1, mem_univ _⟩
  have hnhds : strip ∈ 𝓝 p := Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
    (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hU := (((contDiffWithinAt_chart_map hr hps hzs).contDiffAt hnhds).differentiableAt
    (by simp)).hasFDerivAt
  have hG := (((h.contDiffOn_crossedChart z (j z)).contDiffAt ((isOpen_crossedDomain j z
    (j z)).mem_nhds (mem_crossedDomain hzs hjs))).differentiableAt (by simp)).hasFDerivAt
  have hev : (fun q => extChartAt 𝓘(ℝ, Fin m → ℂ) (j z) (j (r.map q))) =ᶠ[𝓝 p]
      crossedChart j z (j z) ∘ fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q) := by
    filter_upwards [((continuousOn_map hr).continuousAt hnhds).preimage_mem_nhds
      ((isOpen_extChartAt_source z).mem_nhds hzs)] with q hq
    show _ = extChartAt 𝓘(ℝ, Fin m → ℂ) (j z) (j ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q))))
    rw [(extChartAt 𝓘(ℝ, Fin d → ℂ) z).left_inv hq]
  have h3 := h.fderiv_crossedChart hzs hjs
    (fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q)) p a)
  rw [chartDeriv_self, chartDeriv_self, one_apply_eq_self, one_apply_eq_self] at h3
  rw [← h3, hev.fderiv_eq, (HasFDerivAt.comp p hG hU).fderiv]
  rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] in
/-- The representative in the manifold extends that in the section. -/
theorem isLift_crossedRep (r : StripRep d Z) : IsLift e c j N J' J r (crossedRep e c j N r) :=
  ⟨rfl, rfl, fun v hv => by
    rw [operator_eq_fieldOperator, operator_eq_fieldOperator]
    exact fieldOperator_comp e.inl (fun p hp z => by rw [h.lead_crossedRep r hp, blockMap_inl])
      (fun p _ z => (blockMap_inl e _ _ z).symm) hv⟩

variable {r' : StripRep m X} (hr' : IsLift e c j N J' J r r')
include hr'

/-- **A velocity of translation in a crossed section is one in the manifold.** -/
theorem isTranslationVelocity_inl (hr : r.IsOver φ) {v : ℝ × ℝ → Fin d → ℂ}
    (hv : ContDiffOn ℝ ∞ v strip) (h' : r.IsTranslationVelocity J' v) :
    r'.IsTranslationVelocity J (inclSection e v) := by
  refine ⟨fun p hp => ?_, ?_⟩
  · rw [hr'.frame_eq, hr'.map_eq]
    refine Eq.trans ?_ (h.fderiv_map_crossedRep hr hp (0, 1)).symm
    rw [← h'.1 p hp]
    exact congrArg (crossedFrame e j N (r.map p)) (blockMap_inl e _ _ _)
  · rw [hr'.operator_inclSection v hv, h'.2, map_zero]

/-- A velocity of translation in the manifold is one in a crossed section, with no normal part. -/
theorem isTranslationVelocity_fst (hr : r.IsOver φ) {v : ℝ × ℝ → Fin m → ℂ}
    (hv : v ∈ stripTargets m) (h' : r'.IsTranslationVelocity J v) :
    r.IsTranslationVelocity J' (projSection e v) ∧ inclSection e (projSection e v) = v := by
  have h1 : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ univ, blockMap e (r.frame p) (TR.endRotation c p.1) (v p) =
      e.inl (fderiv ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q)) p (0, 1)) :=
    fun p hp => by
      have h2 := h'.1 p hp
      rw [hr'.frame_eq, hr'.map_eq] at h2
      exact (ContinuousLinearMap.isUnit_iff_bijective.1 (h.isUnit (r.map p))).1
        (h2.trans (h.fderiv_map_crossedRep hr hp (0, 1)))
  have h2 : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ univ, e.snd (v p) = 0 := fun p hp => by
    have h2 := congrArg e.snd (h1 p hp)
    rw [snd_blockMap, e.snd_inl] at h2
    rw [← TR.endRotation_neg_apply c p.1 (e.snd (v p)), h2, map_zero]
  have h3 : EqOn v (inclSection e (projSection e v)) strip :=
    EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
      (fun p hp => by
        show v p = e.inl (e.fst (v p))
        conv_lhs => rw [← e.inl_add_inr (v p), h2 p hp, map_zero, add_zero])
      hv.2.1.continuousOn
      (e.inl.continuous.comp_continuousOn (e.fst.continuous.comp_continuousOn hv.2.1.continuousOn))
      (prod_mono Ioo_subset_Icc_self Subset.rfl) strip_subset_closure_interior
  have h4 : inclSection e (projSection e v) = v := funext fun p => by
    by_cases hp : p ∈ strip
    · exact (h3 hp).symm
    · show e.inl (e.fst (v p)) = v p
      rw [hv.1 p hp, map_zero, map_zero]
  refine ⟨⟨fun p hp => ?_, funext fun p => ?_⟩, h4⟩
  · have h2 := congrArg e.fst (h1 p hp)
    rwa [fst_blockMap, e.fst_inl] at h2
  · have h5 := hr'.operator_inclSection (projSection e v)
      (e.fst.contDiff.comp_contDiffOn hv.2.1)
    rw [h4, h'.2] at h5
    have h6 := congrArg e.fst (congrFun h5 p)
    rw [show inclSection e (r.operator J' (projSection e v)) p = e.inl _ from rfl, e.fst_inl] at h6
    exact h6.symm.trans (map_zero _)

omit hr'

/-- Holomorphic discs of a crossed section are holomorphic in the manifold. -/
theorem comp_mem_moduliSpace (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J)
    {u : C(closedBall (0 : ℂ) 1, Z)} (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J' Aα Aβ x y φ) :
    j.comp u ∈ moduliSpace 𝓘(ℝ, Fin m → ℂ) J Tα Tβ (j x) (j y)
      (crossedClass h.mapsTo_fst h.mapsTo_snd φ) := by
  obtain ⟨-, hw, hφ, hs, heq⟩ := hu
  have hext : diskExtension (j.comp u) = j ∘ diskExtension u :=
    funext fun z => MaslovTransport.diskExtension_comp j u z
  refine ⟨hJ, MaslovTransport.isWhitneyDisk_comp j h.mapsTo_fst h.mapsTo_snd rfl rfl hw,
    hφ ▸ rfl, hext ▸ h.contMDiff.comp_contMDiffOn hs, fun z hz => ?_⟩
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z :=
    (hs.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  rw [hext, mfderiv_comp z ((h.contMDiff _).mdifferentiableAt (by simp)) hd]
  exact (congrArg _ (heq z hz)).trans
    (h.intertwinesPaths _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ _)

end

section Sign

variable {h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ} {o : CoherentOrientation 𝒥 Tα Tβ}
  {o' : CoherentOrientation ({J'} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)) Aα Aβ}
  {x y : ↥(Aα ∩ Aβ)} {φ : WhitneyClass Aα Aβ x.1 y} {u : C(closedBall (0 : ℂ) 1, Z)}

/-- The sign of a disc of a crossed section is a sign of the disc in the manifold. -/
theorem IsRestriction.hasDiskSign (ho : h.IsRestriction o o') (hJ : J ∈ 𝒥)
    (hJa : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J' Aα Aβ x.1 y φ) {r : StripRep d Z} (hr : r.IsOver φ)
    (hmap : ∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) (hl : r.IsLinearization J')
    {r' : StripRep m X} (hr' : IsLift e c j N J' J r r')
    (hover : r'.IsOver (crossedClass h.mapsTo_fst h.mapsTo_snd φ)) (hl' : r'.IsLinearization J)
    (hf' : ∀ f : StripBorder d,
      f.IsFraming (r.operator J') (stripSections d) (stripTargets d) (stripForms d) →
      (liftBorder e f).IsFraming (r'.operator J) (stripSections m) (stripTargets m) (stripForms m) ∧
        o.sign (x := h.point x) (y := h.point y) (crossedClass h.mapsTo_fst h.mapsTo_snd φ) J r'
            (liftBorder e f) =
          o.sign (x := h.point x) (y := h.point y) (crossedClass h.mapsTo_fst h.mapsTo_snd φ) J
            (crossedRep e c j N r) (liftBorder e f)) {ε : ℤ}
    (hε : o'.HasDiskSign J' φ {v | IsTranslate u v} ε) :
    o.HasDiskSign (x := h.point x) (y := h.point y) J
      (crossedClass h.mapsTo_fst h.mapsTo_snd φ) {v | IsTranslate (j.comp u) v} ε := by
  obtain ⟨f, hm, hn, hf, ⟨v, hv, hvel, hpos⟩, hsign⟩ := exists_framing_of_hasDiskSign hε
    (IsTranslate.refl u) (isSmoothlyOver_of_isOver hr) hmap hl
  refine ⟨hJ, ⟨j.comp u, h.comp_mem_moduliSpace hJa hu, rfl⟩, j.comp u, IsTranslate.refl _,
    r', liftBorder e f, isSmoothlyOver_of_isOver hover,
    fun p hp => ?_, hl', hm, hn, (hf' f hf).1, ⟨inclSection e v,
      comp_mem_stripSections e.inl (fun _ hz => e.inl_mem_realVectors hz) hv,
      h.isTranslationVelocity_inl hr' hr hv.1.2.1 hvel, fun i => ?_⟩,
    (hf' f hf).2.trans ((ho x y φ r f).symm.trans hsign)⟩
  · rw [hr'.map_eq]
    exact (congrArg j (hmap p hp)).trans (MaslovTransport.diskExtension_comp j u _).symm
  · show 0 < f.Q (projSection e (inclSection e v)) i
    rw [show projSection e (inclSection e v) = v from funext fun p => e.fst_inl _]
    exact hpos i

/-- A framing with no unknown shows that the operator is onto. -/
theorem _root_.SeidelSmith.surjOn_of_isFraming {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    {b : StripBorder d} (hm : b.m = 0)
    (hb : b.IsFraming D (stripSections d) (stripTargets d) (stripForms d)) :
    SurjOn D (stripSections d) (stripTargets d) := by
  obtain ⟨k, l, ψ, Q, M⟩ := b
  obtain rfl : k = 0 := hm
  intro g hg
  obtain ⟨a, ⟨ha, he⟩, -⟩ := hb.2.2.2.2 g hg 0
  exact ⟨a.1, ha, by simpa [Border.extend] using congrArg Prod.fst he⟩

/-- A framing with no unknown and one equation shows that one element of the kernel spans it. -/
theorem _root_.SeidelSmith.exists_smul_of_isFraming
    {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    (hD : IsLinearMap ℝ fun u : sectionSubmodule d => D u) {b : StripBorder d} (hm : b.m = 0)
    (hn : b.n = 1) (hb : b.IsFraming D (stripSections d) (stripTargets d) (stripForms d))
    {v ξ : ℝ × ℝ → Fin d → ℂ} (hv : v ∈ stripSections d) (hDv : D v = 0) (hv0 : v ≠ 0)
    (hξ : ξ ∈ stripSections d) (hDξ : D ξ = 0) : ∃ a : ℝ, ξ = a • v := by
  obtain ⟨k, l, ψ, Q, M⟩ := b
  obtain rfl : k = 0 := hm
  obtain rfl : l = 1 := hn
  have hsmul : ∀ a : ℝ, ∀ w ∈ stripSections d, Q (a • w) = a • Q w := hb.2.2.2.1
  have hext : ∀ w, D w = 0 → Border.extend D ψ Q M (w, Fin.elim0) = (0, Q w) := fun w h0 => by
    simp [Border.extend, h0, Matrix.mulVec_eq_sum]
  have huniq : ∀ w ∈ stripSections d, ∀ w' ∈ stripSections d, D w = 0 → D w' = 0 → Q w = Q w' →
      w = w' := fun w hw w' hw' h0 h0' hQ => congrArg Prod.fst
    ((hb.2.2.2.2 0 (targetSubmodule d).zero_mem (Q w)).unique (y₁ := (w, Fin.elim0))
      (y₂ := (w', Fin.elim0)) ⟨hw, hext w h0⟩ ⟨hw', (hext w' h0').trans (by rw [hQ])⟩)
  have hDs : ∀ a : ℝ, D (a • v) = 0 := fun a => by
    have h1 := hD.map_smul a ⟨v, hv⟩
    rw [hDv, smul_zero] at h1
    exact h1
  have hQv : Q v 0 ≠ 0 := fun h0 => hv0 (by
    have h1 := huniq v hv ((0 : ℝ) • v) ((sectionSubmodule d).smul_mem 0 hv) hDv (hDs 0) (by
      rw [hsmul 0 v hv, zero_smul]
      exact funext fun i => by rw [Subsingleton.elim i 0]; exact h0)
    rwa [zero_smul] at h1)
  refine ⟨Q ξ 0 / Q v 0, huniq ξ hξ _ ((sectionSubmodule d).smul_mem _ hv) hDξ (hDs _) ?_⟩
  rw [hsmul _ v hv]
  funext i
  rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hQv]

/-- **Rigid discs of a crossed section have the signs that they have in the manifold**, when
framings of the linearised equation in the section are framings in the manifold. -/
theorem IsRestriction.diskSign_eq_of_isLift (ho : h.IsRestriction o o') (hJ : J ∈ 𝒥)
    (hJa : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J' Aα Aβ x.1 y φ) (hcut : IsCutOutWithIndex J' φ u 1)
    (hlin : ∀ r : StripRep d Z, r.IsOver φ →
      (∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) → r.IsLinearization J' →
        ∃ r' : StripRep m X, IsLift e c j N J' J r r' ∧
          r'.IsOver (crossedClass h.mapsTo_fst h.mapsTo_snd φ) ∧ r'.IsLinearization J ∧
          ∀ f : StripBorder d,
            f.IsFraming (r.operator J') (stripSections d) (stripTargets d) (stripForms d) →
            (liftBorder e f).IsFraming (r'.operator J) (stripSections m) (stripTargets m)
                (stripForms m) ∧
              o.sign (x := h.point x) (y := h.point y) (crossedClass h.mapsTo_fst h.mapsTo_snd φ) J
                  r' (liftBorder e f) =
                o.sign (x := h.point x) (y := h.point y) (crossedClass h.mapsTo_fst h.mapsTo_snd φ)
                  J (crossedRep e c j N r) (liftBorder e f)) :
    o'.diskSign J' φ {v | IsTranslate u v} = o.diskSign (x := h.point x) (y := h.point y) J
      (crossedClass h.mapsTo_fst h.mapsTo_snd φ) {v | IsTranslate (j.comp u) v} := by
  obtain ⟨r, b, hr, hmap, hl, hm, hn, hb⟩ := hcut
  obtain ⟨r', hr', hover, hl', hf'⟩ := hlin r hr hmap hl
  by_cases H : ∃ ε, o.HasDiskSign (x := h.point x) (y := h.point y) J
      (crossedClass h.mapsTo_fst h.mapsTo_snd φ) {v | IsTranslate (j.comp u) v} ε
  · obtain ⟨ε, hε⟩ := H
    obtain ⟨f, -, hfn, hf, ⟨v, hv, hvel, hpos⟩, -⟩ := exists_framing_of_hasDiskSign hε
      (IsTranslate.refl _) (isSmoothlyOver_of_isOver hover)
      (fun p hp => by
        rw [hr'.map_eq]
        exact (congrArg j (hmap p hp)).trans (MaslovTransport.diskExtension_comp j u _).symm) hl'
    obtain ⟨hvel', hincl⟩ := h.isTranslationVelocity_fst hr' hr hv.1 hvel
    have hv' : projSection e v ∈ stripSections d :=
      comp_mem_stripSections e.fst (fun _ hz => (e.fst_snd_mem_realVectors hz).1) hv
    have hv0 : projSection e v ≠ 0 := fun h0 => by
      rw [h0, map_zero] at hincl
      have h3 := hpos (Fin.cast hfn.symm 0)
      have h4 := hf.2.2.2.1 0 v hv
      rw [zero_smul, zero_smul, hincl] at h4
      rw [h4] at h3
      exact lt_irrefl _ h3
    obtain ⟨ε', hε', -⟩ := existsUnique_hasDiskSign o' rfl hu r (isSmoothlyOver_of_isOver hr) hmap
      hl hv' hvel' hv0 (surjOn_of_isFraming hm hb) fun ξ hξ h0 =>
        exists_smul_of_isFraming (isLinearMap_operator r J') hm hn hb hv' hvel'.2 hv0 hξ h0
    rw [FloerAnalysis.Orientation.diskSign_eq o' hε', FloerAnalysis.Orientation.diskSign_eq o
      (ho.hasDiskSign hJ hJa hu hr hmap hl hr' hover hl' hf' hε')]
  · have H' : ∀ ε, ¬o'.HasDiskSign J' φ {v | IsTranslate u v} ε := fun ε hε =>
      H ⟨ε, ho.hasDiskSign hJ hJa hu hr hmap hl hr' hover hl' hf' hε⟩
    rw [not_exists] at H
    simp only [CoherentOrientation.diskSign, H, H', if_false]

/-- **Rigid discs of a crossed section have the signs that they have in the manifold**, when the
normal form of a crossing is the normal part of the linearised equation. -/
theorem IsRestriction.diskSign_eq (ho : h.IsRestriction o o') (hJ : J ∈ 𝒥)
    (hJa : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J)
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J' Aα Aβ x.1 y φ) (hcut : IsCutOutWithIndex J' φ u 1)
    (hlin : ∀ r : StripRep d Z, r.IsOver φ →
      (∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) → r.IsLinearization J' →
        (crossedRep e c j N r).IsLinearization J) :
    o'.diskSign J' φ {v | IsTranslate u v} = o.diskSign (x := h.point x) (y := h.point y) J
      (crossedClass h.mapsTo_fst h.mapsTo_snd φ) {v | IsTranslate (j.comp u) v} :=
  ho.diskSign_eq_of_isLift hJ hJa hu hcut fun r hr hmap hl => ⟨crossedRep e c j N r,
    h.isLift_crossedRep r, h.isOver_crossedRep hr, hlin r hr hmap hl, fun _ hf =>
      ⟨h.isFraming_liftBorder hf, rfl⟩⟩

end Sign

end IsCrossedSection

end SeidelSmith
