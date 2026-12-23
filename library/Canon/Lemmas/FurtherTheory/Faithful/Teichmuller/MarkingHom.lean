/-
Points of Teichmüller space as discrete faithful representations of the surface group.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Marking.Intertwined
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.CellFuchsian

/-!
# Markings as representations of the surface group

A point of Teichmüller space is trivial on the centre of the extension, so it is a representation
of the surface group in `SL(2, ℝ)`.  It is a point exactly when the representation underneath in
`PSL(2, ℝ)` is discrete and faithful and the relator has positive area, and two of them give one
point exactly when the representations in `PGL(2, ℝ)` are conjugate.

## Main definitions and results

* `FurtherTheory.Faithful.inflate`, `FurtherTheory.Faithful.projectivise`
* `FurtherTheory.Faithful.isTeichmullerPoint_inflate_iff`
* `FurtherTheory.Faithful.isProperCocompact_of_isDiscreteFaithful`
* `FurtherTheory.Faithful.sameMarkedStructure_inflate_iff`
-/

open FlatConnection FockGoncharov GarsideBaxter.HigherTeichmuller QuantumRep.SUn Set
open scoped MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

/-- The surface group, by its one relator. -/
local notation "RelatorGroup" g:max => PresentedGroup {FreeGroup.mk (surfaceWord g)}

variable {g : ℕ}

/-- The group of the cell is the surface group. -/
theorem nonempty_cellGroup_mulEquiv_relatorGroup (r : ℕ) :
    Nonempty (CellGroup r ≃* RelatorGroup (r + 2)) := by
  obtain ⟨e⟩ := nonempty_presentedGroup_symmetricWord_mulEquiv (r + 2)
  obtain ⟨e'⟩ : Nonempty (PresentedGroup {Surface.surfaceRelator (r + 2)} ≃*
      PresentedGroup {FreeGroup.mk (surfaceWord (r + 2))}) := by
    rw [← Surface.PunctureMarking.congr_surfaceRelator, ← Set.image_singleton
      (f := FreeGroup.freeGroupCongr (Surface.PunctureMarking.pairIndex (r + 2)))
      (a := Surface.surfaceRelator (r + 2))]
    exact ⟨PresentedGroup.equivPresentedGroup _ _⟩
  exact ⟨e.trans e'⟩

/-- A representation of the surface group in `SL(2, ℝ)`, on the central extension. -/
def inflate (ι : RelatorGroup g →* SL(2, ℝ)) : SurfaceGroupExtension g →* SL(2, ℝ) :=
  ι.comp (SurfaceGroupExtension.toSurfaceGroup g)

/-- The representation in `PSL(2, ℝ)` underneath a representation in `SL(2, ℝ)`. -/
def projectivise (ι : RelatorGroup g →* SL(2, ℝ)) : RelatorGroup g →* PSL(2, ℝ) :=
  (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).comp ι

/-- The value at a generator. -/
@[simp] theorem markedGenerator_inflate (ι : RelatorGroup g →* SL(2, ℝ)) (x : Fin g × Fin 2) :
    markedGenerator (inflate ι) x = ι (PresentedGroup.of x) := by
  simp [markedGenerator, inflate, SurfaceGroupExtension.toSurfaceGroup]

/-- The value at the central generator. -/
@[simp] theorem inflate_centre (ι : RelatorGroup g →* SL(2, ℝ)) :
    inflate ι (SurfaceGroupExtension.centre g) = 1 := by
  simp [inflate, SurfaceGroupExtension.toSurfaceGroup, SurfaceGroupExtension.centre]

/-- A representation of the extension that is trivial on the centre comes from the surface
group. -/
theorem exists_inflate_eq {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : h (SurfaceGroupExtension.centre g) = 1) : ∃ ι, inflate ι = h := by
  have hk : (SurfaceGroupExtension.toSurfaceGroup g).ker ≤ h.ker := by
    rw [Marking.ker_toSurfaceGroup, Subgroup.zpowers_le]
    exact hc
  have hs := Marking.toSurfaceGroup_surjective g
  exact ⟨(SurfaceGroupExtension.toSurfaceGroup g).liftOfSurjective hs ⟨h, hk⟩,
    (SurfaceGroupExtension.toSurfaceGroup g).liftOfRightInverse_comp _
      (Function.rightInverse_surjInv hs) ⟨h, hk⟩⟩

/-- The image of the extension. -/
theorem range_inflate (ι : RelatorGroup g →* SL(2, ℝ)) : (inflate ι).range = ι.range := by
  rw [inflate, MonoidHom.range_comp, MonoidHom.range_eq_top.2
    (Marking.toSurfaceGroup_surjective g), ← MonoidHom.range_eq_map]

/-- A representation in `SL(2, ℝ)` with discrete image in `PSL(2, ℝ)` has discrete image. -/
theorem discreteTopology_range {ι : RelatorGroup g →* SL(2, ℝ)}
    (h : DiscreteTopology (projectivise ι).range) : DiscreteTopology ι.range := by
  have := GarsideBaxter.Fuchsian.discreteTopology_comap_mk (projectivise ι).range
  exact DiscreteTopology.of_subset this fun _ ⟨γ, hγ⟩ => ⟨γ, congrArg _ hγ⟩

/-- A representation in `SL(2, ℝ)` faithful in `PSL(2, ℝ)` has no central value but at `1`. -/
theorem eq_one_of_mem_center {ι : RelatorGroup g →* SL(2, ℝ)}
    (h : Function.Injective (projectivise ι)) {γ : RelatorGroup g}
    (hγ : ι γ ∈ Subgroup.center SL(2, ℝ)) : γ = 1 :=
  h (((QuotientGroup.eq_one_iff _).2 hγ).trans (map_one _).symm)

/-- A discrete representation in `SL(2, ℝ)` with no central value but at `1` is discrete and
faithful in `PSL(2, ℝ)`. -/
theorem isDiscreteFaithful_projectivise {ι : RelatorGroup g →* SL(2, ℝ)}
    (hd : DiscreteTopology ι.range) (h : ∀ γ, ι γ ∈ Subgroup.center SL(2, ℝ) → γ = 1) :
    IsDiscreteFaithful (projectivise ι) := by
  have hs : ∀ z ∈ Subgroup.center SL(2, ℝ), z * z = 1 := fun z hz => by
    obtain ⟨r, hr, e⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hz
    rw [Fintype.card_fin] at hr
    refine Subtype.ext ?_
    show z.1 * z.1 = 1
    rw [← e, ← map_mul, ← pow_two, hr, map_one]
  have hc : ∀ a : SL(2, ℝ), a * a = 1 → a ∈ Subgroup.center SL(2, ℝ) := fun a ha => by
    have ei : a = a⁻¹ := eq_inv_of_mul_eq_one_left ha
    have e : a.1 = a.1.adjugate := by
      have e' := congrArg (fun b : SL(2, ℝ) => b.1) ei
      exact e'
    rw [Matrix.adjugate_fin_two] at e
    have e00 : a.1 0 0 = a.1 1 1 := by
      have e' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) e
      exact e'
    have e01 : a.1 0 1 = -a.1 0 1 := by
      have e' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) e
      exact e'
    have e10 : a.1 1 0 = -a.1 1 0 := by
      have e' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) e
      exact e'
    have h01 : a.1 0 1 = 0 := by linarith
    have h10 : a.1 1 0 = 0 := by linarith
    have hdet : a.1.det = 1 := a.2
    rw [Matrix.det_fin_two, ← e00, h01] at hdet
    refine Matrix.SpecialLinearGroup.mem_center_iff.2 ⟨a.1 0 0, ?_, ?_⟩
    · rw [Fintype.card_fin, pow_two]
      linarith
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply, h01, h10, e00]
  refine ⟨(injective_iff_map_eq_one _).2 fun γ hγ => h γ ((QuotientGroup.eq_one_iff _).1 hγ), ?_⟩
  have ho : IsOpen ({1} : Set ι.range) := isOpen_discrete _
  obtain ⟨U, hU, hU1⟩ := isOpen_induced_iff.1 ho
  have hsq : Continuous fun a : SL(2, ℝ) => a * a := continuous_id.mul continuous_id
  have ho' : IsOpen ({1} : Set (projectivise ι).range) := by
    refine isOpen_induced_iff.2
      ⟨QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) '' ((fun a : SL(2, ℝ) => a * a) ⁻¹' U),
        QuotientGroup.isOpenMap_coe _ (hU.preimage hsq), ?_⟩
    refine Set.ext fun x => ?_
    obtain ⟨_, γ, rfl⟩ := x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨w, hw, e⟩
      obtain ⟨z, hz, hwz⟩ : ∃ z ∈ Subgroup.center SL(2, ℝ), ι γ = w * z :=
        ⟨w⁻¹ * ι γ, QuotientGroup.eq.1 (show (QuotientGroup.mk w :
          SL(2, ℝ) ⧸ Subgroup.center SL(2, ℝ)) = QuotientGroup.mk (ι γ) from e),
          (mul_inv_cancel_left _ _).symm⟩
      have e2 : ι γ * ι γ = w * w := by
        calc ι γ * ι γ = w * z * (w * z) := by rw [hwz]
          _ = w * w * (z * z) := by
            rw [mul_assoc, ← mul_assoc z w, ← Subgroup.mem_center_iff.1 hz w]
            simp only [mul_assoc]
          _ = w * w := by rw [hs z hz, mul_one]
      have h2 : (⟨ι (γ * γ), γ * γ, rfl⟩ : ι.range) ∈ ({1} : Set ι.range) := by
        rw [← hU1]
        show ι (γ * γ) ∈ U
        rw [map_mul, e2]
        exact hw
      have h1 : ι (γ * γ) = 1 := by
        have h3 := congrArg (fun x : ι.range => x.1) (Set.mem_singleton_iff.1 h2)
        exact h3
      have hγ : γ = 1 := h γ (hc _ ((map_mul ι γ γ).symm.trans h1))
      refine Set.mem_singleton_iff.2 (Subtype.ext ?_)
      show projectivise ι γ = 1
      rw [hγ, map_one]
    · have hγ : projectivise ι γ = 1 := by
        have h3 := congrArg (fun x : (projectivise ι).range => x.1) (Set.mem_singleton_iff.1 hx)
        exact h3
      have h1 : (1 : SL(2, ℝ)) ∈ U := (Set.ext_iff.1 hU1 1).2 (Set.mem_singleton _)
      refine ⟨1, ?_, (map_one _).trans hγ.symm⟩
      show (1 : SL(2, ℝ)) * 1 ∈ U
      rw [mul_one]
      exact h1
  exact discreteTopology_of_isOpen_singleton_one ho'

/-- **Points of Teichmüller space among the representations of the surface group.** -/
theorem isTeichmullerPoint_inflate_iff {ι : RelatorGroup g →* SL(2, ℝ)} :
    IsTeichmullerPoint (inflate ι) ↔
      IsDiscreteFaithful (projectivise ι) ∧ 0 < relatorArea (inflate ι) UpperHalfPlane.I := by
  refine ⟨fun ⟨_, hk, hd, ha⟩ => ⟨isDiscreteFaithful_projectivise (range_inflate ι ▸ hd)
    fun γ hγ => ?_, ha⟩, fun ⟨⟨hi, hd⟩, ha⟩ => ⟨inflate_centre ι, ?_, ?_, ha⟩⟩
  · obtain ⟨y, rfl⟩ := Marking.toSurfaceGroup_surjective g γ
    rw [← MonoidHom.mem_ker, Marking.ker_toSurfaceGroup, ← hk]
    exact hγ
  · rw [← Marking.ker_toSurfaceGroup]
    ext y
    refine ⟨fun hy => eq_one_of_mem_center hi hy, fun hy => ?_⟩
    show ι _ ∈ Subgroup.center SL(2, ℝ)
    rw [MonoidHom.mem_ker.1 hy, map_one]
    exact one_mem _
  · rw [range_inflate]
    exact discreteTopology_range hd

/-- A discrete faithful representation of a surface group acts properly and cocompactly. -/
theorem isProperCocompact_of_isDiscreteFaithful (hg : 2 ≤ g) {ι : RelatorGroup g →* SL(2, ℝ)}
    (h : IsDiscreteFaithful (projectivise ι)) :
    (∀ K L : Set UpperHalfPlane, IsCompact K → IsCompact L →
      {γ | ∃ z ∈ K, ι γ • z ∈ L}.Finite) ∧
    ∃ K : Set UpperHalfPlane, IsCompact K ∧ ∀ w : UpperHalfPlane, ∃ γ, ι γ • w ∈ K := by
  have := discreteTopology_range h.2
  have hinj : Function.Injective ι := (injective_iff_map_eq_one _).2 fun γ hγ =>
    eq_one_of_mem_center h.1 (hγ ▸ one_mem _)
  refine ⟨fun K L hK hL => ?_, ?_⟩
  · refine ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := ι.range) hK hL).preimage
      (f := fun γ => (⟨ι γ, γ, rfl⟩ : ι.range))
      (fun _ _ _ _ e => hinj (congrArg Subtype.val e))).subset ?_
    rintro γ ⟨z, hz, hzL⟩
    exact ⟨_, ⟨z, hz, rfl⟩, hzL⟩
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hg
    obtain ⟨e⟩ := nonempty_cellGroup_mulEquiv_relatorGroup r
    obtain ⟨C, hC, hcov⟩ := isCocompactRep_cellGroup (isDiscreteFaithful_comp_mulEquiv h e)
    refine ⟨(fun a : SL(2, ℝ) => (a • UpperHalfPlane.I : UpperHalfPlane)) '' C,
      hC.image (by fun_prop), fun w => ?_⟩
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I w
    obtain ⟨γ, M, hM, hMc⟩ := hcov a
    refine ⟨(e γ)⁻¹, M⁻¹ * a, hMc, ?_⟩
    rw [← ha, map_inv]
    show ((M⁻¹ * a) • UpperHalfPlane.I : UpperHalfPlane) = _
    rw [mul_smul]
    refine Marking.smul_eq_of_mk_eq ?_ _
    rw [map_inv, map_inv]
    exact congrArg _ hM

/-- Conjugation of `SL(2, ℝ)` by an invertible matrix. -/
def conjHom (A : GL (Fin 2) ℝ) : SL(2, ℝ) →* SL(2, ℝ) where
  toFun a := ⟨A.1 * a.1 * A⁻¹.1, by
    rw [Matrix.det_mul_right_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, a.2]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext <| by
    show A.1 * (a.1 * b.1) * A⁻¹.1 = A.1 * a.1 * A⁻¹.1 * (A.1 * b.1 * A⁻¹.1)
    simp only [mul_assoc, Units.inv_mul_cancel_left]

/-- The class of a conjugate. -/
theorem pslToPGL_conjHom (A : GL (Fin 2) ℝ) (a : SL(2, ℝ)) :
    pslToPGL (conjHom A a : SL(2, ℝ)) =
      (A : RealPGL 2) * pslToPGL (a : SL(2, ℝ)) * (A : RealPGL 2)⁻¹ := by
  have e : Matrix.SpecialLinearGroup.toGL (conjHom A a) =
      A * Matrix.SpecialLinearGroup.toGL a * A⁻¹ := Units.ext rfl
  exact congrArg Matrix.ProjGenLinGroup.mk e

/-- **Two points are one when the representations in `PGL(2, ℝ)` are conjugate.** -/
theorem sameMarkedStructure_inflate_iff {ι ι' : RelatorGroup g →* SL(2, ℝ)}
    (h : IsTeichmullerPoint (inflate ι)) (h' : IsTeichmullerPoint (inflate ι')) :
    SameMarkedStructure (inflate ι) (inflate ι') ↔ ∃ a : RealPGL 2, ∀ γ,
      pslToPGL (projectivise ι' γ) = a * pslToPGL (projectivise ι γ) * a⁻¹ := by
  refine ⟨fun ⟨_, _, a, ha⟩ => ⟨pslToPGL a, fun γ => ?_⟩, fun ⟨a, ha⟩ => ?_⟩
  · obtain ⟨y, rfl⟩ := Marking.toSurfaceGroup_surjective g γ
    rw [← map_inv, ← map_mul, ← map_mul]
    exact congrArg _ (ha y)
  · obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective a
    have hs : SameMarkedStructure (inflate ι') (inflate ((conjHom A).comp ι)) :=
      Marking.sameMarkedStructure_of_sign h' fun y => eq_or_eq_neg_of_coe_eq <|
        Matrix.ProjectiveSpecialLinearGroup.toPGL_injective <|
          (ha _).trans (pslToPGL_conjHom A _).symm
    refine Marking.sameMarkedStructure_trans
      (LowDimensionalTopology.SUn.sameMarkedStructure_of_intertwines h hs.2.1 (M := A.1)
        ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero fun x => ?_)
      (Marking.sameMarkedStructure_symm hs)
    rw [markedGenerator_inflate, markedGenerator_inflate]
    show A.1 * (ι _).1 * A⁻¹.1 * A.1 = _
    rw [mul_assoc, Units.inv_mul, mul_one]

end FurtherTheory.Faithful
