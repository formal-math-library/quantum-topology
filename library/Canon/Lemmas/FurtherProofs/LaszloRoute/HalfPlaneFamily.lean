/-
Smooth families of maps of the half-plane that carry one Fuchsian group to others.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Coordinates
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Trivialisation
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Cover
import Canon.Lemmas.FurtherProofs.LaszloRoute.PlaneFamily
import Canon.Lemmas.FurtherProofs.LaszloRoute.Uniformisation
import Canon.QuantumRep.SUn.ThetaIdentification

/-!
# Moving Fuchsian groups

Near a parameter of a smooth family of points of Teichmüller space smooth maps of the half-plane
onto itself carry the group at that parameter to those of the others.  Read in the reflection
`z ↦ -z̄` they carry the groups of the conjugate curves to each other.

## Main definitions

* `LaszloRoute.IsHalfPlaneFamily`: the maps.

## Main results

* `LaszloRoute.exists_isHalfPlaneFamily`: they exist.
* `LaszloRoute.IsHalfPlaneFamily.mirror`: the maps for the conjugate curves.
* `LaszloRoute.IsHalfPlaneFamily.exists_inverse`: their inverses.
-/

noncomputable section

open FarTopology.ConformalBlocks FurtherTheory.Faithful FlatConnection Filter Function
  LowDimensionalTopology.TwistedHodge QuantumRep.SUn Set UpperHalfPlane
open scoped ComplexConjugate Manifold ContDiff MatrixGroups Topology

namespace LaszloRoute

variable {g : ℕ}

section Reflection

/-- The deck transformations of the conjugate curve are those of the curve, reflected. -/
theorem moebius_reflectConj (a : SL(2, ℝ)) (z : ℂ) :
    moebius (reflectConj a) (-conj z) = -conj (moebius a z) := by
  have e : (reflectConj a).1 = !![a.1 0 0, -a.1 0 1; -a.1 1 0, a.1 1 1] := by
    change reflection * a.1 * reflection = _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reflection, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have h : ∀ i j, (reflectConj a) i j = !![a.1 0 0, -a.1 0 1; -a.1 1 0, a.1 1 1] i j :=
    fun i j => congrFun (congrFun e i) j
  simp only [moebius, h, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.ofReal_neg]
  rw [← neg_div]
  congr 1 <;> ring

/-- The reflection as a linear map over the reals. -/
def reflectionCLE : ℂ ≃L[ℝ] ℂ :=
  Complex.conjCLE.trans (ContinuousLinearEquiv.neg ℝ)

/-- The reflection has Jacobian `-1`. -/
theorem det_reflectionCLE : LinearMap.det (reflectionCLE : ℂ →L[ℝ] ℂ).toLinearMap = -1 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, reflectionCLE]

/-- Conjugation by the reflection does not change the Jacobian. -/
theorem det_reflectionCLE_comp (A : ℂ →L[ℝ] ℂ) :
    ((reflectionCLE : ℂ →L[ℝ] ℂ).comp (A.comp (reflectionCLE : ℂ →L[ℝ] ℂ))).det = A.det := by
  change LinearMap.det ((reflectionCLE : ℂ →L[ℝ] ℂ).toLinearMap ∘ₗ
    (A.toLinearMap ∘ₗ (reflectionCLE : ℂ →L[ℝ] ℂ).toLinearMap)) = LinearMap.det A.toLinearMap
  rw [LinearMap.det_comp, LinearMap.det_comp, det_reflectionCLE]
  ring

/-- The reflection keeps the half-plane. -/
theorem neg_conj_mem {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : -conj z ∈ upperHalfPlaneSet := by
  simpa [upperHalfPlaneSet] using hz

/-- The reflection is an involution. -/
theorem neg_conj_neg_conj (z : ℂ) : -conj (-conj z) = z := by
  simp

end Reflection

section Points

/-- The values at an element of the representations trivial on the centre are those at a word in
the generators. -/
theorem exists_eq_lift (y : SurfaceGroupExtension g) : ∃ v : FreeGroup (Fin g × Fin 2),
    ∀ h : SurfaceGroupExtension g →* SL(2, ℝ), h (SurfaceGroupExtension.centre g) = 1 →
      h y = FreeGroup.lift (markedGenerator h) v := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ y
  let F : FreeGroup (Option (Fin g × Fin 2)) →* FreeGroup (Fin g × Fin 2) :=
    FreeGroup.lift fun o => o.elim 1 FreeGroup.of
  refine ⟨F w, fun h hc => DFunLike.congr_fun (FreeGroup.ext_hom (h.comp (PresentedGroup.mk _))
    ((FreeGroup.lift (markedGenerator h)).comp F) fun o => ?_) w⟩
  rcases o with _ | x
  · simpa [F] using show h (PresentedGroup.mk _ (FreeGroup.of none)) = 1 from hc
  · simp [F, markedGenerator, PresentedGroup.of]

/-- The group of a point of Teichmüller space acts freely and cocompactly. -/
theorem isTeichmullerPoint_action (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) : (∀ a ∈ h.range, ∀ z : ℍ, a • z = z → a = 1) ∧
      ∃ K : Set ℍ, IsCompact K ∧ ∀ z, ∃ a ∈ h.range, a • z ∈ K := by
  obtain ⟨ι, hι, hp⟩ := exists_surfaceHom hg hh
  have hw : ∀ v, ι (PresentedGroup.mk _ v) = FreeGroup.lift (markedGenerator h) v :=
    DFunLike.congr_fun (FreeGroup.ext_hom (ι.comp (PresentedGroup.mk _)) _ fun x => by
      simpa [PresentedGroup.of] using hι x)
  refine ⟨?_, ?_⟩
  · rintro _ ⟨y, rfl⟩ z hz
    obtain ⟨v, hv⟩ := exists_eq_lift y
    rw [hv h hh.1, ← hw] at hz ⊢
    rw [eq_one_of_moebius_eq_self hp (fun _ => isOfFinOrder_relatorGroup hg) z.im_pos
      ((moebius_coe _ _).trans (congrArg _ hz)), map_one]
  · obtain ⟨K, hK, hKU, hcov⟩ := hp.2
    refine ⟨_, isEmbedding_coe.isCompact_preimage' hK (by rwa [range_coe]), fun z => ?_⟩
    obtain ⟨γ, hγ⟩ := hcov z z.im_pos
    obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ γ
    refine ⟨ι (PresentedGroup.mk _ v), ⟨PresentedGroup.mk _ (FreeGroup.map some v), ?_⟩,
      by rwa [mem_preimage, ← moebius_coe]⟩
    rw [hw]
    exact DFunLike.congr_fun (FreeGroup.ext_hom
      ((h.comp (PresentedGroup.mk _)).comp (FreeGroup.map some))
      (FreeGroup.lift (markedGenerator h)) fun x => by simp [markedGenerator, PresentedGroup.of]) v

/-- **The surface of a point of Teichmüller space.** -/
theorem exists_smoothUniformisation_range (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) :
    ∃ (S : BordismB.ClosedOrientedManifold 2) (P : ℂ → S.carrier),
      IsSmoothUniformisation S h.range P := by
  have := hh.2.2.1
  obtain ⟨hf, K, hK, hcov⟩ := isTeichmullerPoint_action hg hh
  exact exists_smoothUniformisation h.range hf hK hcov

/-- There is a representation in `SU(1)`. -/
theorem nonempty_irreducibleRep_one (g : ℕ) : Nonempty (IrreducibleRep g 1 0) := by
  have h1 : IsSimpleModule ℂ (Fin 1 → ℂ) := isSimpleModule_iff_finrank_eq_one.2 (by simp)
  have hs : ∀ A : Matrix.specialUnitaryGroup (Fin 1) ℂ, A = 1 := fun A => by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    have h := (Matrix.mem_specialUnitaryGroup_iff.1 A.2).2
    rw [Matrix.det_fin_one] at h
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h]
    rfl
  obtain ⟨ρ, -⟩ := exists_tuple_eq (g := g) (n := 1) (d := 0) (a := fun _ => 1)
    ⟨one_pos, fun W _ => eq_bot_or_eq_top W⟩ ((hs _).trans (hs _).symm)
  exact ⟨ρ⟩

/-- A map of the half-plane with invertible derivatives is a local homeomorphism. -/
theorem isLocalHomeomorph_halfPlane {w : ℂ → ℂ} (hw : ContDiffOn ℝ ∞ w upperHalfPlaneSet)
    (hmaps : ∀ z ∈ upperHalfPlaneSet, w z ∈ upperHalfPlaneSet ∧ 0 < (fderiv ℝ w z).det) :
    IsLocalHomeomorph fun z : ℍ => (⟨w z, (hmaps z z.im_pos).1⟩ : ℍ) := by
  have h1 : IsLocalHomeomorphOn w upperHalfPlaneSet := fun z hz => by
    have hd := hw.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
    have hf := (hd.differentiableAt (by simp)).hasFDerivAt
    rw [← ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ (hmaps z hz).2.ne'] at hf
    exact ⟨hd.toOpenPartialHomeomorph w hf (by simp),
      hd.mem_toOpenPartialHomeomorph_source hf (by simp), rfl⟩
  have h2 : IsLocalHomeomorph ((↑) : ℍ → ℂ) := isOpenEmbedding_coe.isLocalHomeomorph
  refine IsLocalHomeomorph.of_comp (g := ((↑) : ℍ → ℂ)) ?_ h2 ?_
  · refine isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.2 (h1.comp h2.isLocalHomeomorphOn ?_)
    exact fun z _ => z.im_pos
  · exact isEmbedding_coe.continuous_iff.2
      (hw.continuousOn.comp_continuous continuous_coe fun z => z.im_pos)

/-- A map of the half-plane which is equivariant between the groups of two points of Teichmüller
space and has positive Jacobian is one-to-one and onto. -/
theorem bijOn_of_equivariant (hg : 2 ≤ g) {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (hh' : IsTeichmullerPoint h') {w : ℂ → ℂ}
    (hw : ContDiffOn ℝ ∞ w upperHalfPlaneSet)
    (hmaps : ∀ z ∈ upperHalfPlaneSet, w z ∈ upperHalfPlaneSet ∧ 0 < (fderiv ℝ w z).det)
    (heq : ∀ y, ∀ z ∈ upperHalfPlaneSet, w (moebius (h y) z) = moebius (h' y) (w z)) :
    BijOn w upperHalfPlaneSet upperHalfPlaneSet := by
  obtain ⟨S, P, hP⟩ := exists_smoothUniformisation_range hg hh
  obtain ⟨S', P', hP'⟩ := exists_smoothUniformisation_range hg hh'
  have hq := hP.isQuotientCoveringMap
  have hq' := hP'.isQuotientCoveringMap
  let W : ℍ → ℍ := fun z => ⟨w z, (hmaps z z.im_pos).1⟩
  let r : S.carrier → ℍ := surjInv hq.surjective
  let b : S.carrier → S'.carrier := fun x => P' (w (r x))
  have hb : b ∘ (fun z : ℍ => P z) = (fun z : ℍ => P' z) ∘ W := funext fun z => by
    obtain ⟨⟨_, y, rfl⟩, ha⟩ := hq.apply_eq_iff_mem_orbit.1 (surjInv_eq hq.surjective (P z))
    show P' (w (r (P z))) = P' (w z)
    rw [show r (P z) = h y • z from ha.symm]
    rw [← moebius_coe, heq y z z.im_pos]
    exact (congrArg P' (moebius_coe (h' y) (W z))).trans (hq'.map_smul ⟨h' y, y, rfl⟩)
  have hW : Bijective W := bijective_of_covers hq.isCoveringMap hq.surjective hq'.isCoveringMap
    (isLocalHomeomorph_halfPlane hw hmaps) hb
  refine ⟨fun z hz => (hmaps z hz).1, fun z hz z' hz' e => ?_, fun z hz => ?_⟩
  · exact congrArg ((↑) : ℍ → ℂ) (@hW.1 ⟨z, hz⟩ ⟨z', hz'⟩ (UpperHalfPlane.ext e))
  · obtain ⟨z', e⟩ := hW.2 ⟨z, hz⟩
    exact ⟨z', z'.im_pos, congrArg ((↑) : ℍ → ℂ) e⟩

end Points

section Family

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Over the open set `U` of parameters the maps `w t` of the half-plane onto itself, smooth in the
parameter and the point together, carry the group of `h t₀` to that of `h t`; these groups act
freely. -/
structure IsHalfPlaneFamily (U : Set T) (h : T → SurfaceGroupExtension g →* SL(2, ℝ)) (t₀ : T)
    (w : T → ℂ → ℂ) : Prop where
  isOpen : IsOpen U
  mem : t₀ ∈ U
  eq_one : ∀ t ∈ U, ∀ a ∈ (h t).range, ∀ z : ℍ, a • z = z → a = 1
  contDiffOn : ContDiffOn ℝ ∞ (fun q : T × ℂ => w q.1 q.2) (U ×ˢ upperHalfPlaneSet)
  bijOn : ∀ t ∈ U, BijOn (w t) upperHalfPlaneSet upperHalfPlaneSet
  det_pos : ∀ t ∈ U, ∀ z ∈ upperHalfPlaneSet, 0 < (fderiv ℝ (w t) z).det
  map_moebius : ∀ t ∈ U, ∀ y, ∀ z ∈ upperHalfPlaneSet,
    w t (moebius (h t₀ y) z) = moebius (h t y) (w t z)
  self : ∀ z ∈ upperHalfPlaneSet, w t₀ z = z

/-- **Near a parameter the groups of a smooth family of points of Teichmüller space are carried to
each other.** -/
theorem exists_isHalfPlaneFamily [FiniteDimensional ℝ T] (hg : 2 ≤ g)
    {c : T → SurfaceGroupExtension g →* SL(2, ℝ)} {t₀ : T}
    (hc : ∀ᶠ t in 𝓝 t₀, IsTeichmullerPoint (c t))
    (hcs : ∀ᶠ t in 𝓝 t₀, ∀ x i j, ContDiffAt ℝ ∞ (fun s => (markedGenerator (c s) x).1 i j) t) :
    ∃ U w, IsHalfPlaneFamily U c t₀ w ∧ ∀ t ∈ U, IsTeichmullerPoint (c t) := by
  obtain ⟨ρ⟩ := nonempty_irreducibleRep_one g
  obtain ⟨U₁, w, u, hU₁, ht₁, hw, -, hpos, heq, hself⟩ := exists_trivialisation (J := 𝓘(ℝ, T))
    (F := fun _ => ρ) hg hc (hcs.mono fun t ht x i j => (ht x i j).contMDiffAt)
    (Eventually.of_forall fun t => isSmoothFamilyAt_const ρ t)
  obtain ⟨U₂, hU₂, hU₂o, ht₂⟩ := mem_nhds_iff.1 hc
  have hw' : ContDiffOn ℝ ∞ (fun q : T × ℂ => w q.1 q.2) ((U₁ ∩ U₂) ×ˢ upperHalfPlaneSet) :=
    contMDiffOn_iff_contDiffOn.1 ((hw.mono (prod_mono inter_subset_left subset_rfl)).comp
      (contDiff_fst.contMDiff.prodMk contDiff_snd.contMDiff).contMDiffOn fun q hq => hq)
  have heq' : ∀ t ∈ U₁ ∩ U₂, ∀ y, ∀ z ∈ upperHalfPlaneSet,
      w t (moebius (c t₀ y) z) = moebius (c t y) (w t z) := fun t ht y z hz => by
    obtain ⟨v, hv⟩ := exists_eq_lift y
    rw [hv _ (hU₂ ht₂).1, hv _ (hU₂ ht.2).1]
    exact (heq t ht.1 v z hz).1
  exact ⟨U₁ ∩ U₂, w,
    { isOpen := hU₁.inter hU₂o
      mem := ⟨ht₁, ht₂⟩
      eq_one := fun t ht => (isTeichmullerPoint_action hg (hU₂ ht.2)).1
      contDiffOn := hw'
      bijOn := fun t ht => bijOn_of_equivariant hg (hU₂ ht₂) (hU₂ ht.2)
        (hw'.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨ht, hz⟩)
        (fun z hz => ⟨(hpos t ht.1 z hz).1, (hpos t ht.1 z hz).2.1⟩) (heq' t ht)
      det_pos := fun t ht z hz => (hpos t ht.1 z hz).2.1
      map_moebius := heq'
      self := fun z hz => (hself z hz).1 }, fun t ht => hU₂ ht.2⟩

namespace IsHalfPlaneFamily

variable {U : Set T} {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {t₀ : T} {w : T → ℂ → ℂ}

/-- Each map of the family is smooth. -/
theorem contDiffOn_slice (hw : IsHalfPlaneFamily U h t₀ w) {t : T} (ht : t ∈ U) :
    ContDiffOn ℝ ∞ (w t) upperHalfPlaneSet :=
  hw.contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hz => ⟨ht, hz⟩

/-- The family over a smaller set of parameters. -/
theorem mono (hw : IsHalfPlaneFamily U h t₀ w) {V : Set T} (hV : IsOpen V) (hVU : V ⊆ U)
    (ht₀ : t₀ ∈ V) : IsHalfPlaneFamily V h t₀ w where
  isOpen := hV
  mem := ht₀
  eq_one t ht := hw.eq_one t (hVU ht)
  contDiffOn := hw.contDiffOn.mono (prod_mono hVU subset_rfl)
  bijOn t ht := hw.bijOn t (hVU ht)
  det_pos t ht := hw.det_pos t (hVU ht)
  map_moebius t ht := hw.map_moebius t (hVU ht)
  self := hw.self

/-- **The family of the conjugate curves**: the maps read in the reflection. -/
theorem mirror (hw : IsHalfPlaneFamily U h t₀ w) :
    IsHalfPlaneFamily U (fun t => mirrorMarking (h t)) t₀ fun t z => -conj (w t (-conj z)) := by
  have hR : ContDiff ℝ ∞ fun z : ℂ => -conj z := reflectionCLE.contDiff
  refine ⟨hw.isOpen, hw.mem, ?_, ?_, fun t ht => ⟨fun z hz => ?_, fun z hz z' hz' e => ?_,
    fun z hz => ?_⟩, fun t ht z hz => ?_, fun t ht y z hz => ?_, fun z hz => ?_⟩
  · rintro t ht _ ⟨y, rfl⟩ z hz
    have h1 : h t y • (ofComplex (-conj (z : ℂ))) = ofComplex (-conj (z : ℂ)) := by
      refine UpperHalfPlane.ext ?_
      have hm : 0 < (-conj (z : ℂ)).im := neg_conj_mem z.im_pos
      rw [← moebius_coe, ofComplex_apply_of_im_pos hm]
      change moebius (h t y) (-conj (z : ℂ)) = -conj (z : ℂ)
      rw [← neg_conj_neg_conj (moebius _ _), ← moebius_reflectConj, neg_conj_neg_conj]
      exact congrArg (fun x => -conj x) ((moebius_coe _ z).trans (congrArg _ hz))
    show reflectConj (h t y) = 1
    rw [hw.eq_one t ht _ ⟨y, rfl⟩ _ h1, map_one]
  · exact hR.comp_contDiffOn (hw.contDiffOn.comp (contDiff_fst.prodMk
      (hR.comp contDiff_snd)).contDiffOn fun q hq => ⟨hq.1, neg_conj_mem hq.2⟩)
  · exact neg_conj_mem ((hw.bijOn t ht).mapsTo (neg_conj_mem hz))
  · have h1 := (hw.bijOn t ht).injOn (neg_conj_mem hz) (neg_conj_mem hz')
      ((star_injective (neg_injective e)))
    exact star_injective (neg_injective h1)
  · obtain ⟨x, hx, e⟩ := (hw.bijOn t ht).surjOn (neg_conj_mem hz)
    exact ⟨-conj x, neg_conj_mem hx, by
      show -conj (w t (-conj (-conj x))) = z
      rw [neg_conj_neg_conj, e, neg_conj_neg_conj]⟩
  · have hz' := neg_conj_mem hz
    have h1 : HasFDerivAt (w t) (fderiv ℝ (w t) (-conj z)) (-conj z) :=
      (((hw.contDiffOn_slice ht).contDiffAt
        (isOpen_upperHalfPlaneSet.mem_nhds hz')).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun z => -conj (w t (-conj z)))
        ((reflectionCLE : ℂ →L[ℝ] ℂ).comp ((fderiv ℝ (w t) (-conj z)).comp
          (reflectionCLE : ℂ →L[ℝ] ℂ))) z :=
      reflectionCLE.hasFDerivAt.comp z (h1.comp z reflectionCLE.hasFDerivAt)
    rw [h2.fderiv, det_reflectionCLE_comp]
    exact hw.det_pos t ht _ hz'
  · have h1 : ∀ s, moebius (mirrorMarking (h s) y) z = -conj (moebius (h s y) (-conj z)) :=
      fun s => by
        rw [← moebius_reflectConj, neg_conj_neg_conj]
        rfl
    show -conj (w t (-conj (moebius (mirrorMarking (h t₀) y) z))) =
      moebius (reflectConj (h t y)) (-conj (w t (-conj z)))
    rw [h1, neg_conj_neg_conj, hw.map_moebius t ht y _ (neg_conj_mem hz), moebius_reflectConj]
  · rw [hw.self _ (neg_conj_mem hz), neg_conj_neg_conj]

/-- **The inverse maps** are smooth in the parameter and the point together. -/
theorem exists_inverse [FiniteDimensional ℝ T] (hw : IsHalfPlaneFamily U h t₀ w) :
    ∃ v : T → ℂ → ℂ, ContDiffOn ℝ ∞ (fun q : T × ℂ => v q.1 q.2) (U ×ˢ upperHalfPlaneSet) ∧
      ∀ t ∈ U, ∀ z ∈ upperHalfPlaneSet, v t z ∈ upperHalfPlaneSet ∧ w t (v t z) = z ∧
        v t (w t z) = z := by
  let v : T → ℂ → ℂ := fun t => invFunOn (w t) upperHalfPlaneSet
  have hv : ∀ t ∈ U, ∀ z ∈ upperHalfPlaneSet, v t z ∈ upperHalfPlaneSet ∧ w t (v t z) = z :=
    fun t ht z hz => ⟨invFunOn_mem ((hw.bijOn t ht).surjOn hz),
      invFunOn_eq ((hw.bijOn t ht).surjOn hz)⟩
  refine ⟨v, contDiffOn_inverse_family hw.isOpen isOpen_upperHalfPlaneSet hw.contDiffOn
    hw.det_pos (fun t ht => (hw.bijOn t ht).injOn) hv, fun t ht z hz =>
      ⟨(hv t ht z hz).1, (hv t ht z hz).2, ?_⟩⟩
  have h1 := hv t ht _ ((hw.bijOn t ht).mapsTo hz)
  exact (hw.bijOn t ht).injOn h1.1 hz h1.2

end IsHalfPlaneFamily

end Family

end LaszloRoute

end
