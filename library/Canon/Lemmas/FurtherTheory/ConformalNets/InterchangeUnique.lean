/-
The interchange maps are determined by their defining squares.
-/
import Canon.Lemmas.FurtherTheory.ConformalNets.RelaxedMaps
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionPentagon
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.InterchangeSlices
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalUnit
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TripleAssociator

/-!
# Uniqueness of the interchange maps

The relaxed morphisms into vacuum sectors separate the vectors of a vertical composite of
whiskers. So there is at most one right and one left dewhisker, at most one switch and at most one
of each whisker associator, for a given `1 ⊠ 1` isomorphism.

## Main results

* `FurtherTheory.ConformalNets.IsRightDewhiskerMap.unique`,
  `FurtherTheory.ConformalNets.IsLeftDewhiskerMap.unique`,
  `FurtherTheory.ConformalNets.IsSwitchMap.unique`: the dewhiskers and the switch.
* `FurtherTheory.ConformalNets.IsRightWhiskerAssociatorMap.unique` and the like: the associators.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConformalNets Supplements.ConformalNets

noncomputable section

namespace FurtherTheory.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open BiInterval

section Pairing

variable {A B : Net} {D E G : BicolouredNet A B} {S : StandardForm (E.alg standard).alg}
  {H : Sector D E} {K : Sector E G} {L : Sector D G} {H₀ : Sector E E}
  {c : VerticalFusion S H K L} {u : S.space ≃ₗᵢ[ℂ] H₀.space} {a : H.space →L[ℂ] H₀.space}
  {b : K.space →L[ℂ] H₀.space} {W : L.space →L[ℂ] H.space}

/-- A map after a slice is the map that it and the map of the slice induce by the unitor. -/
theorem isVacuumPairing_of_isSlice (h : IsSlice c u b W) : IsVacuumPairing c u a b (a ∘L W) :=
  fun ξ η => congrArg a (h ξ η)

end Pairing

variable {O : FieldTheoryResults.ConformalNets.Operations} {Ω : VacuumFusion O} {A B C N : FiniteNet}

/-- The chosen vacuum sectors are vacuum sectors. -/
theorem isVacuum_vacuum (D : Defect A B) : (O.vacuum D).sector.IsVacuum :=
  ⟨O.standard D, O.vacuumIso D, O.isBimoduleUnitary_vacuumIso D⟩

/-- The left vertical identity expansion preserves norms. -/
theorem norm_expansionLeft {D : Defect A B} {E : Defect B C} {r l}
    (h : IsVacuumExpansion O Ω D E r l) (v) : ‖l.toCLM v‖ = ‖v‖ :=
  h.2 ▸ Ω.norm_hom D E v

/-- The identity alone resolves its space. -/
theorem isResolution_id (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] :
    IsResolution fun _ : Unit => ContinuousLinearMap.id ℂ X :=
  IsResolution.of_hasSum fun w => hasSum_unique fun _ : Unit => ‖w‖ ^ 2

/-- A map that preserves norms is injective. -/
theorem injective_of_norm {X Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {r : X →L[ℂ] Y} (hr : ∀ v, ‖r v‖ = ‖v‖) :
    Function.Injective r :=
  fun v w h => sub_eq_zero.1 (norm_eq_zero.1 (by
    rw [← hr, map_sub]; exact norm_eq_zero.2 (sub_eq_zero.2 h)))

/-- **There is at most one right dewhisker.** -/
theorem IsRightDewhiskerMap.unique {D₁ D₂ D₃ : Defect A B} {H : DefectSector D₁ D₂}
    {K : DefectSector D₂ D₃} {E : Defect B C} {f g} (hf : IsRightDewhiskerMap O Ω H K E f)
    (hg : IsRightDewhiskerMap O Ω H K E g) : f = g := by
  obtain ⟨⟨hf₁, hf₂⟩, hf⟩ := isRightDewhiskerMap_iff.1 hf
  obtain ⟨⟨hg₁, hg₂⟩, hg⟩ := isRightDewhiskerMap_iff.1 hg
  let r := Ω.hom D₂ E
  have hu := (Ω.hom_boundary D₂ E).1
  have hr := Ω.norm_hom D₂ E
  refine Operations.sectorHom_eq (hf₁.trans hg₁.symm) (hf₂.trans hg₂.symm) fun v => ?_
  let V₀ := (O.vacuum D₂).sector
  have hV₀ := isVacuum_vacuum (O := O) D₂
  have huD := O.isBimoduleUnitary_vacuumIso D₂
  obtain ⟨ι, a, ha, har⟩ := exists_resolution_upperRelaxed H.sector hV₀ A.isConformal B.isConformal
    D₂.isDefect
  obtain ⟨κ, b, hb, hbr⟩ := exists_resolution_lowerRelaxed K.sector hV₀ A.isConformal B.isConformal
    D₂.isDefect
  obtain ⟨W, hW, -⟩ := exists_isSlice_resolution (c := O.verticalFusion H K) huD
    fun j => (hbr j).isBlackEndMap.comp_upper
  obtain ⟨P, hP, hPres⟩ := exists_isPairMap_resolution (O.rightFusion H E)
    (O.rightFusion (O.vacuum D₂) E) (T := a)
    (T' := fun _ : Unit => ContinuousLinearMap.id ℂ _) (fun i => (har i).commutesFirst)
    fun _ _ => rfl
  obtain ⟨Q, hQ, hQres⟩ := exists_isPairMap_resolution (O.rightFusion K E)
    (O.rightFusion (O.vacuum D₂) E) (T := b)
    (T' := fun _ : Unit => ContinuousLinearMap.id ℂ _)
    (fun j => (hbr j).isBlackEndMap.commutesFirst) fun _ _ => rfl
  have hone := isResolution_id (O.vacuum E).sector.space
  have hup : ∀ q x, (r.toCLM ∘L Q q) ∘L
      (O.whiskerRight K E).sector.upper _ isUpper_standard x =
        (O.vacuum (O.comp D₂ E)).sector.upper _ isUpper_standard x ∘L (r.toCLM ∘L Q q) :=
    fun q x => by
    rw [ContinuousLinearMap.comp_assoc, (hQ q).comp_upper (hbr q.1).isBlackEndMap.commutesFirst
      (hbr q.1).isBlackEndMap.comp_leftPart (fun _ => rfl) x, ← ContinuousLinearMap.comp_assoc,
      comp_upper_of_map_eq_id hu _ isUpper_standard x, ContinuousLinearMap.comp_assoc]
  obtain ⟨S, hS, hSres⟩ := exists_isSlice_resolution
    (c := O.verticalFusion (O.whiskerRight H E) (O.whiskerRight K E))
    (O.isBimoduleUnitary_vacuumIso (O.comp D₂ E)) hup
  refine (hSres ((hQres hb hone).comp_isometry _ hr)).ext fun q => ?_
  refine (hPres ha hone).ext fun p => ?_
  have hc : CommutesFirst (O.vertical H K).sector V₀ (a p.1 ∘L W q.1) :=
    ((har p.1).commutesFirst).comp fun y =>
      (hW q.1).comp_blackEnd B.isConformal huD isUpper_toBlackEnd_standard (hbr q.1).isBlackEndMap
        (B.net.map toGluingBlack y)
  obtain ⟨Y, hY, -⟩ := exists_isPairMap_resolution (O.rightFusion (O.vertical H K) E)
    (O.rightFusion (O.vacuum D₂) E) (T := fun _ : Unit => a p.1 ∘L W q.1)
    (T' := fun _ : Unit => ContinuousLinearMap.id ℂ _) (fun _ => hc) fun _ _ => rfl
  have hY' := isFusedMap_of_isPairMap hc (fun _ => rfl) (hY ((), ()))
  have hP' := isFusedMap_of_isPairMap (har p.1).commutesFirst (fun _ => rfl) (hP p)
  have hQ' := isFusedMap_of_isPairMap (hbr q.1).isBlackEndMap.commutesFirst (fun _ => rfl) (hQ q)
  have key := hf (a p.1) (b q.1) _ _ _ _ ((r.toCLM ∘L P p) ∘L S q) (har p.1) (hbr q.1)
    (isVacuumPairing_of_isSlice (hW q.1)) hY' hP' hQ' (isVacuumPairing_of_isSlice (hS q))
  have key' := hg (a p.1) (b q.1) _ _ _ _ ((r.toCLM ∘L P p) ∘L S q) (har p.1) (hbr q.1)
    (isVacuumPairing_of_isSlice (hW q.1)) hY' hP' hQ' (isVacuumPairing_of_isSlice (hS q))
  exact injective_of_norm hr (DFunLike.congr_fun (key.trans key'.symm) v)

/-- **There is at most one left dewhisker.** -/
theorem IsLeftDewhiskerMap.unique {D : Defect A B} {E₁ E₂ E₃ : Defect B C}
    {H : DefectSector E₁ E₂} {K : DefectSector E₂ E₃} {f g} (hf : IsLeftDewhiskerMap O Ω D H K f)
    (hg : IsLeftDewhiskerMap O Ω D H K g) : f = g := by
  obtain ⟨⟨l, _⟩, hx⟩ := Ω.exists_expansionLeft D E₂
  obtain ⟨⟨hf₁, hf₂⟩, hf⟩ := (isLeftDewhiskerMap_iff hx).1 hf
  obtain ⟨⟨hg₁, hg₂⟩, hg⟩ := (isLeftDewhiskerMap_iff hx).1 hg
  have hu := hx.upper_left
  have hl := norm_expansionLeft hx
  refine Operations.sectorHom_eq (hf₁.trans hg₁.symm) (hf₂.trans hg₂.symm) fun v => ?_
  let V₀ := (O.vacuum E₂).sector
  have hV₀ := isVacuum_vacuum (O := O) E₂
  have huE := O.isBimoduleUnitary_vacuumIso E₂
  have hone := isResolution_id (O.vacuum D).sector.space
  obtain ⟨ι, a, ha, har⟩ := exists_resolution_upperRelaxed H.sector hV₀ B.isConformal C.isConformal
    E₂.isDefect
  obtain ⟨κ, b, hb, hbr⟩ := exists_resolution_lowerRelaxed K.sector hV₀ B.isConformal C.isConformal
    E₂.isDefect
  obtain ⟨W, hW, -⟩ := exists_isSlice_resolution (c := O.verticalFusion H K) huE
    fun j => (hbr j).isBlackEndMap.comp_upper
  obtain ⟨P, hP, hPres⟩ := exists_isPairMap_resolution (O.leftFusion D H)
    (O.leftFusion D (O.vacuum E₂)) (T := fun _ : Unit => ContinuousLinearMap.id ℂ _) (T' := a)
    (fun _ => commutesFirst_id _) fun i => (har i).commutesSecond
  obtain ⟨Q, hQ, hQres⟩ := exists_isPairMap_resolution (O.leftFusion D K)
    (O.leftFusion D (O.vacuum E₂)) (T := fun _ : Unit => ContinuousLinearMap.id ℂ _) (T' := b)
    (fun _ => commutesFirst_id _) fun j => (hbr j).isWhiteEndMap.commutesSecond
  have hup : ∀ q x, (l.toCLM ∘L Q q) ∘L
      (O.whiskerLeft D K).sector.upper _ isUpper_standard x =
        (O.vacuum (O.comp D E₂)).sector.upper _ isUpper_standard x ∘L (l.toCLM ∘L Q q) :=
    fun q x => by
    rw [ContinuousLinearMap.comp_assoc, (hQ q).comp_upper (commutesFirst_id _) (fun _ => rfl)
      (hbr q.2).isWhiteEndMap.comp_rightPart x, ← ContinuousLinearMap.comp_assoc,
      comp_upper_of_map_eq_id hu _ isUpper_standard x, ContinuousLinearMap.comp_assoc]
  obtain ⟨S, hS, hSres⟩ := exists_isSlice_resolution
    (c := O.verticalFusion (O.whiskerLeft D H) (O.whiskerLeft D K))
    (O.isBimoduleUnitary_vacuumIso (O.comp D E₂)) hup
  refine (hSres ((hQres hone hb).comp_isometry _ hl)).ext fun q => ?_
  refine (hPres hone ha).ext fun p => ?_
  have hWc : CommutesSecond (O.vertical H K).sector H.sector (W q.2) := fun y =>
    (hW q.2).comp_whiteEnd B.isConformal huE isUpper_toWhiteEnd_standard (hbr q.2).isWhiteEndMap
      (B.net.map toGluingWhite y)
  have hc : CommutesSecond (O.vertical H K).sector V₀ (a p.2 ∘L W q.2) := fun y =>
    ContinuousLinearMap.ext fun w => (congrArg (a p.2) (DFunLike.congr_fun (hWc y) w)).trans
      (DFunLike.congr_fun ((har p.2).commutesSecond y) (W q.2 w))
  obtain ⟨Y, hY, -⟩ := exists_isPairMap_resolution (O.leftFusion D (O.vertical H K))
    (O.leftFusion D (O.vacuum E₂)) (T := fun _ : Unit => ContinuousLinearMap.id ℂ _)
    (T' := fun _ : Unit => a p.2 ∘L W q.2) (fun _ => commutesFirst_id _) fun _ => hc
  have hY' := isFusedMap_of_isPairMap (commutesFirst_id _) hc (hY ((), ()))
  have hP' := isFusedMap_of_isPairMap (commutesFirst_id _) (har p.2).commutesSecond (hP p)
  have hQ' := isFusedMap_of_isPairMap (commutesFirst_id _) (hbr q.2).isWhiteEndMap.commutesSecond
    (hQ q)
  have key := hf (a p.2) (b q.2) _ _ _ _ ((l.toCLM ∘L P p) ∘L S q) (har p.2) (hbr q.2)
    (isVacuumPairing_of_isSlice (hW q.2)) hY' hP' hQ' (isVacuumPairing_of_isSlice (hS q))
  have key' := hg (a p.2) (b q.2) _ _ _ _ ((l.toCLM ∘L P p) ∘L S q) (har p.2) (hbr q.2)
    (isVacuumPairing_of_isSlice (hW q.2)) hY' hP' hQ' (isVacuumPairing_of_isSlice (hS q))
  exact injective_of_norm hl (DFunLike.congr_fun (key.trans key'.symm) v)

section Switch

variable {D D' : Defect A B} {E E' : Defect B C} {H : DefectSector D D'} {K : DefectSector E E'}
  {Y Y' : DefectSector (O.comp D E) (O.comp D' E')}
  {c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y.sector}
  {c' : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y'.sector}
  {u : Y.sector.space →L[ℂ] Y'.sector.space}

/-- First half switches to two horizontal fusions differ by their comparison. -/
theorem IsFirstHalfSwitch.comp_comparison {r l r' l' σ σ'}
    (h : IsFirstHalfSwitch O H K r l c σ) (h' : IsFirstHalfSwitch O H K r' l' c' σ')
    (hc : IsPairMap c c' (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) u) :
    σ'.hom.toCLM = u ∘L σ.hom.toCLM := by
  obtain ⟨hx, -, h⟩ := h
  obtain ⟨hx', -, h'⟩ := h'
  obtain rfl := hx.1.trans hx'.1.symm
  obtain rfl := hx.eq_left hx'
  have hl := hx.upper_left
  have hr : ∀ v, ‖r.toCLM v‖ = ‖v‖ := hx.1 ▸ (vacuumFusion O).norm_hom D' E
  obtain ⟨ι, a, ha, har⟩ := exists_resolution_upperRelaxed H.sector (isVacuum_vacuum (O := O) D')
    A.isConformal B.isConformal D'.isDefect
  obtain ⟨κ, b, hb, hbr⟩ := exists_resolution_lowerRelaxed K.sector (isVacuum_vacuum (O := O) E)
    B.isConformal C.isConformal E.isDefect
  obtain ⟨P, hP, -⟩ := exists_isPairMap_resolution (O.rightFusion H E)
    (O.rightFusion (O.vacuum D') E) (T := a)
    (T' := fun _ : Unit => ContinuousLinearMap.id ℂ _) (fun i => (har i).commutesFirst)
    fun _ _ => rfl
  obtain ⟨Q, hQ, -⟩ := exists_isPairMap_resolution (O.leftFusion D' K)
    (O.leftFusion D' (O.vacuum E)) (T := fun _ : Unit => ContinuousLinearMap.id ℂ _) (T' := b)
    (fun _ => commutesFirst_id _) fun j => (hbr j).isWhiteEndMap.commutesSecond
  obtain ⟨M, hM, -⟩ := exists_isPairMap_resolution c (O.rightFusion (O.vacuum D') E) (T := a)
    (T' := b) (fun i => (har i).commutesFirst) fun j => (hbr j).isWhiteEndMap.commutesSecond
  obtain ⟨M', hM', hM'res⟩ := exists_isPairMap_resolution c' (O.rightFusion (O.vacuum D') E)
    (T := a) (T' := b) (fun i => (har i).commutesFirst)
    fun j => (hbr j).isWhiteEndMap.commutesSecond
  refine ContinuousLinearMap.ext fun v => (hM'res ha hb).ext fun p => ?_
  have hMu : M' p ∘L u = M p := by
    have hh := IsPairMap.comp (hM' p) (commutesFirst_id _) hc
    rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_id] at hh
    exact hh.unique (har p.1).commutesFirst (hM p)
  have hup : ∀ x, (l.toCLM ∘L Q ((), p.2)) ∘L
      (O.whiskerLeft D' K).sector.upper _ isUpper_standard x =
        (O.vacuum (O.comp D' E)).sector.upper _ isUpper_standard x ∘L (l.toCLM ∘L Q ((), p.2)) :=
    fun x => by
    rw [ContinuousLinearMap.comp_assoc, (hQ ((), p.2)).comp_upper (commutesFirst_id _)
      (fun _ => rfl) (hbr p.2).isWhiteEndMap.comp_rightPart x, ← ContinuousLinearMap.comp_assoc,
      comp_upper_of_map_eq_id hl _ isUpper_standard x, ContinuousLinearMap.comp_assoc]
  obtain ⟨S, hS⟩ := exists_isSlice
    (c := O.verticalFusion (O.whiskerRight H E) (O.whiskerLeft D' K))
    (O.isBimoduleUnitary_vacuumIso (O.comp D' E)) hup
  have hP' := isFusedMap_of_isPairMap (har p.1).commutesFirst (fun _ => rfl) (hP (p.1, ()))
  have hQ' := isFusedMap_of_isPairMap (commutesFirst_id _)
    (hbr p.2).isWhiteEndMap.commutesSecond (hQ ((), p.2))
  have key := h (a p.1) (b p.2) _ _ _ ((r.toCLM ∘L P (p.1, ())) ∘L S) (har p.1) (hbr p.2) hP' hQ'
    (isFusedMap_of_isPairMap (har p.1).commutesFirst (hbr p.2).isWhiteEndMap.commutesSecond (hM p))
    (isVacuumPairing_of_isSlice hS)
  have key' := h' (a p.1) (b p.2) _ _ _ ((r.toCLM ∘L P (p.1, ())) ∘L S) (har p.1) (hbr p.2) hP' hQ'
    (isFusedMap_of_isPairMap (har p.1).commutesFirst (hbr p.2).isWhiteEndMap.commutesSecond (hM' p))
    (isVacuumPairing_of_isSlice hS)
  rw [← hMu] at key
  exact injective_of_norm hr (DFunLike.congr_fun (key'.trans key.symm) v)

/-- Second half switches from two horizontal fusions differ by their comparison. -/
theorem IsSecondHalfSwitch.comp_comparison {r l r' l' σ σ'}
    (h : IsSecondHalfSwitch O Ω H K r l c σ) (h' : IsSecondHalfSwitch O Ω H K r' l' c' σ')
    (hc : IsPairMap c c' (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) u) :
    σ'.inv.toCLM = u ∘L σ.inv.toCLM := by
  obtain ⟨hx, -, h⟩ := h
  obtain ⟨hx', -, h'⟩ := h'
  obtain rfl := hx.1.trans hx'.1.symm
  obtain rfl := hx.eq_left hx'
  have hru : SectorObj.upperFunctor.map r = 𝟙 (⟨A, C, O.comp D E'⟩ : DefectObj) :=
    hx.1 ▸ (Ω.hom_boundary D E').1
  have hr : ∀ v, ‖r.toCLM v‖ = ‖v‖ := hx.1 ▸ Ω.norm_hom D E'
  obtain ⟨ι, a, ha, har⟩ := exists_resolution_lowerRelaxed H.sector (isVacuum_vacuum (O := O) D)
    A.isConformal B.isConformal D.isDefect
  obtain ⟨κ, b, hb, hbr⟩ := exists_resolution_upperRelaxed K.sector (isVacuum_vacuum (O := O) E')
    B.isConformal C.isConformal E'.isDefect
  obtain ⟨P, hP, -⟩ := exists_isPairMap_resolution (O.leftFusion D K)
    (O.leftFusion D (O.vacuum E')) (T := fun _ : Unit => ContinuousLinearMap.id ℂ _) (T' := b)
    (fun _ => commutesFirst_id _) fun j => (hbr j).commutesSecond
  obtain ⟨Q, hQ, -⟩ := exists_isPairMap_resolution (O.rightFusion H E')
    (O.rightFusion (O.vacuum D) E') (T := a)
    (T' := fun _ : Unit => ContinuousLinearMap.id ℂ _)
    (fun i => (har i).isBlackEndMap.commutesFirst) fun _ _ => rfl
  obtain ⟨M, hM, -⟩ := exists_isPairMap_resolution c (O.rightFusion (O.vacuum D) E') (T := a)
    (T' := b) (fun i => (har i).isBlackEndMap.commutesFirst) fun j => (hbr j).commutesSecond
  obtain ⟨M', hM', hM'res⟩ := exists_isPairMap_resolution c' (O.rightFusion (O.vacuum D) E')
    (T := a) (T' := b) (fun i => (har i).isBlackEndMap.commutesFirst)
    fun j => (hbr j).commutesSecond
  refine ContinuousLinearMap.ext fun v => (hM'res ha hb).ext fun p => ?_
  have hMu : M' p ∘L u = M p := by
    have hh := IsPairMap.comp (hM' p) (commutesFirst_id _) hc
    rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_id] at hh
    exact hh.unique (har p.1).isBlackEndMap.commutesFirst (hM p)
  have hup : ∀ x, (r.toCLM ∘L Q (p.1, ())) ∘L
      (O.whiskerRight H E').sector.upper _ isUpper_standard x =
        (O.vacuum (O.comp D E')).sector.upper _ isUpper_standard x ∘L (r.toCLM ∘L Q (p.1, ())) :=
    fun x => by
    rw [ContinuousLinearMap.comp_assoc, (hQ (p.1, ())).comp_upper
      (har p.1).isBlackEndMap.commutesFirst (har p.1).isBlackEndMap.comp_leftPart (fun _ => rfl) x,
      ← ContinuousLinearMap.comp_assoc, comp_upper_of_map_eq_id hru _ isUpper_standard x,
      ContinuousLinearMap.comp_assoc]
  obtain ⟨S, hS⟩ := exists_isSlice
    (c := O.verticalFusion (O.whiskerLeft D K) (O.whiskerRight H E'))
    (O.isBimoduleUnitary_vacuumIso (O.comp D E')) hup
  have hP' := isFusedMap_of_isPairMap (commutesFirst_id _) (hbr p.2).commutesSecond (hP ((), p.2))
  have hQ' := isFusedMap_of_isPairMap (har p.1).isBlackEndMap.commutesFirst (fun _ => rfl)
    (hQ (p.1, ()))
  have key := h (a p.1) (b p.2) _ _ _ ((l.toCLM ∘L P ((), p.2)) ∘L S) (har p.1) (hbr p.2) hP' hQ'
    (isFusedMap_of_isPairMap (har p.1).isBlackEndMap.commutesFirst (hbr p.2).commutesSecond (hM p))
    (isVacuumPairing_of_isSlice hS)
  have key' := h' (a p.1) (b p.2) _ _ _ ((l.toCLM ∘L P ((), p.2)) ∘L S) (har p.1) (hbr p.2) hP' hQ'
    (isFusedMap_of_isPairMap (har p.1).isBlackEndMap.commutesFirst (hbr p.2).commutesSecond (hM' p))
    (isVacuumPairing_of_isSlice hS)
  have hσ := DFunLike.congr_fun (congrArg SectorHom.toCLM σ.inv_hom_id :) v
  have hσ' := DFunLike.congr_fun (congrArg SectorHom.toCLM σ'.inv_hom_id :) v
  rw [← hMu] at key
  exact injective_of_norm hr ((DFunLike.congr_fun key' (σ'.inv.toCLM v)).trans
    ((congrArg ((l.toCLM ∘L P ((), p.2)) ∘L S) (hσ'.trans hσ.symm)).trans
      (DFunLike.congr_fun key (σ.inv.toCLM v)).symm))

/-- **There is at most one switch**, whatever horizontal fusion stands in the middle. -/
theorem IsSwitchMap.unique {f g} (hf : IsSwitchMap O H K f) (hg : IsSwitchMap O H K g) :
    f = g := by
  obtain ⟨Y, c, σ₁, σ₂, hσ₁, hσ₂, rfl⟩ := hf
  obtain ⟨Y', c', τ₁, τ₂, hτ₁, hτ₂, rfl⟩ := hg
  obtain ⟨e, he₁, he₂, he⟩ := exists_fusionComparison c c'
  have hp := he.isPairMap rfl
  obtain ⟨h₁, h₂⟩ := hσ₁.2.1
  obtain ⟨k₁, k₂⟩ := hτ₁.2.1
  obtain ⟨h₃, h₄⟩ := map_inv_boundary _ hσ₂.2.1.1 hσ₂.2.1.2
  obtain ⟨k₃, k₄⟩ := map_inv_boundary _ hτ₂.2.1.1 hτ₂.2.1.2
  have s₁ : τ₁.hom = σ₁.hom ≫ e.hom := Operations.sectorHom_eq
    (by rw [k₁, Functor.map_comp, h₁, he₁]; exact (Category.id_comp _).symm)
    (by rw [k₂, Functor.map_comp, h₂, he₂]; exact (Category.id_comp _).symm)
    fun v => DFunLike.congr_fun (hσ₁.comp_comparison hτ₁ hp) v
  have s₂ : τ₂.inv = σ₂.inv ≫ e.hom := Operations.sectorHom_eq
    (by rw [k₃, Functor.map_comp, h₃, he₁]; exact (Category.id_comp _).symm)
    (by rw [k₄, Functor.map_comp, h₄, he₂]; exact (Category.id_comp _).symm)
    fun v => DFunLike.congr_fun (hσ₂.comp_comparison hτ₂ hp) v
  rw [s₁, σ₂.inv_comp_eq.1 s₂.symm]
  simp

end Switch

/-- **There is one associator of three defects.** -/
theorem IsDefectAssociatorMap.unique {D : Defect A B} {E : Defect B C} {G : Defect C N} {f g}
    (hf : IsDefectAssociatorMap O D E G f) (hg : IsDefectAssociatorMap O D E G g) : f = g := by
  obtain ⟨⟨hf₁, hf₂⟩, α, hα, hf⟩ := hf
  obtain ⟨⟨hg₁, hg₂⟩, β, hβ, hg⟩ := hg
  obtain rfl := isAssociator_unique hf hg
  exact DefectHom.ext (hf₁.trans hg₁.symm) (hf₂.trans hg₂.symm)
    fun I x => (hα I x).trans (hβ I x).symm

/-- **There is at most one associator of two right whiskers.** -/
theorem IsRightWhiskerAssociatorMap.unique {D D' : Defect A B} {H : DefectSector D D'}
    {E : Defect B C} {G : Defect C N} {f g} (hf : IsRightWhiskerAssociatorMap O Ω H E G f)
    (hg : IsRightWhiskerAssociatorMap O Ω H E G g) : f = g := by
  obtain ⟨c, hr, -⟩ := Ω.exists_presentation E G
  obtain ⟨⟨hf₁, hf₂⟩, hf⟩ := hf.isTripleAssociator hr
  obtain ⟨⟨hg₁, hg₂⟩, hg⟩ := hg.isTripleAssociator hr
  exact Operations.sectorHom_eq (hf₁.unique hg₁) (hf₂.unique hg₂)
    (DFunLike.congr_fun (hf.unique hg))

/-- **There is at most one associator of two left whiskers.** -/
theorem IsLeftWhiskerAssociatorMap.unique {D : Defect A B} {E : Defect B C} {G G' : Defect C N}
    {K : DefectSector G G'} {f g} (hf : IsLeftWhiskerAssociatorMap O Ω D E K f)
    (hg : IsLeftWhiskerAssociatorMap O Ω D E K g) : f = g := by
  obtain ⟨c, hr, -⟩ := Ω.exists_presentation D E
  obtain ⟨⟨hf₁, hf₂⟩, hf⟩ := hf.isTripleAssociator hr
  obtain ⟨⟨hg₁, hg₂⟩, hg⟩ := hg.isTripleAssociator hr
  exact Operations.sectorHom_eq (hf₁.unique hg₁) (hf₂.unique hg₂)
    (DFunLike.congr_fun (hf.unique hg))

/-- **There is at most one associator of a left and a right whisker.** -/
theorem IsMiddleWhiskerAssociatorMap.unique {D : Defect A B} {E E' : Defect B C}
    {K : DefectSector E E'} {G : Defect C N} {f g}
    (hf : IsMiddleWhiskerAssociatorMap O D K G f) (hg : IsMiddleWhiskerAssociatorMap O D K G g) :
    f = g :=
  Operations.sectorHom_eq (hf.1.1.unique hg.1.1) (hf.1.2.unique hg.1.2)
    (DFunLike.congr_fun (ext_of_triples (O.leftFusion D K) (O.rightFusion (O.whiskerLeft D K) G)
      fun ξ η θ ζ hθ => (hf.2 ξ η θ ζ hθ).trans (hg.2 ξ η θ ζ hθ).symm))

end FurtherTheory.ConformalNets

end
