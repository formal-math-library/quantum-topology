/-
The interchange maps are natural in all relaxed morphisms of sectors.
-/
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeUnique

/-!
# Naturality of the interchange maps

The dewhiskers and the half switches are fixed by naturality in relaxed morphisms into vacuum
sectors. These separate the vectors, so the maps are natural in the relaxed morphisms between any
two sectors.

## Main results

* `FurtherTheory.ConformalNets.IsRightDewhiskerMap.natural`,
  `FurtherTheory.ConformalNets.IsLeftDewhiskerMap.natural`: the dewhiskers are natural.
* `FurtherTheory.ConformalNets.IsFirstHalfSwitch.natural`,
  `FurtherTheory.ConformalNets.IsSecondHalfSwitch.natural`,
  `FurtherTheory.ConformalNets.IsSwitchMap.natural`: the half switches and the switch are natural.
* `FurtherTheory.ConformalNets.IsRightWhiskerAssociatorMap.natural`,
  `FurtherTheory.ConformalNets.IsLeftWhiskerAssociatorMap.natural`,
  `FurtherTheory.ConformalNets.IsMiddleWhiskerAssociatorMap.natural`: the associators are natural.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConformalNets Supplements.ConformalNets

noncomputable section

namespace FurtherTheory.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open BiInterval

variable {O : FieldTheoryResults.ConformalNets.Operations} {Ω : VacuumFusion O} {A B C : FiniteNet}

/-- Relaxed morphisms around the upper point compose. -/
theorem IsUpperRelaxedMap.comp {D D' D'' E : Defect A B} {H : DefectSector D E}
    {K : DefectSector D' E} {L : DefectSector D'' E} {f : H.sector.space →L[ℂ] K.sector.space}
    {g : K.sector.space →L[ℂ] L.sector.space}
    (hg : IsUpperRelaxedMap (DefectIsoOver.id E.net) K.sector L.sector g)
    (hf : IsUpperRelaxedMap (DefectIsoOver.id E.net) H.sector K.sector f) :
    IsUpperRelaxedMap (DefectIsoOver.id E.net) H.sector L.sector (g ∘L f) := fun x =>
  ContinuousLinearMap.ext fun v => (congrArg g (DFunLike.congr_fun (hf x) v)).trans
    (DFunLike.congr_fun (hg x) (f v))

/-- Relaxed morphisms around the lower point compose. -/
theorem IsLowerRelaxedMap.comp {D E E' E'' : Defect A B} {H : DefectSector D E}
    {K : DefectSector D E'} {L : DefectSector D E''} {f : H.sector.space →L[ℂ] K.sector.space}
    {g : K.sector.space →L[ℂ] L.sector.space}
    (hg : IsLowerRelaxedMap (DefectIsoOver.id D.net) K.sector L.sector g)
    (hf : IsLowerRelaxedMap (DefectIsoOver.id D.net) H.sector K.sector f) :
    IsLowerRelaxedMap (DefectIsoOver.id D.net) H.sector L.sector (g ∘L f) := fun x =>
  ContinuousLinearMap.ext fun v => (congrArg g (DFunLike.congr_fun (hf x) v)).trans
    (DFunLike.congr_fun (hg x) (f v))

/-- **The right dewhisker is natural** in the relaxed morphisms of both sectors. -/
theorem IsRightDewhiskerMap.natural {D₁ D₁' D₂ D₃ D₃' : Defect A B} {H : DefectSector D₁ D₂}
    {H' : DefectSector D₁' D₂} {K : DefectSector D₂ D₃} {K' : DefectSector D₂ D₃'}
    {E : Defect B C} {f f'} (hf : IsRightDewhiskerMap O Ω H K E f)
    (hf' : IsRightDewhiskerMap O Ω H' K' E f') {a b V Y P Q W}
    (ha : IsUpperRelaxedMap (DefectIsoOver.id D₂.net) H.sector H'.sector a)
    (hb : IsLowerRelaxedMap (DefectIsoOver.id D₂.net) K.sector K'.sector b)
    (hV : IsVerticalMap (O.verticalFusion H K) (O.verticalFusion H' K') a b V)
    (hY : IsFusedMap (O.rightFusion (O.vertical H K) E) (O.rightFusion (O.vertical H' K') E) V
      (ContinuousLinearMap.id ℂ _) Y)
    (hP : IsFusedMap (O.rightFusion H E) (O.rightFusion H' E) a (ContinuousLinearMap.id ℂ _) P)
    (hQ : IsFusedMap (O.rightFusion K E) (O.rightFusion K' E) b (ContinuousLinearMap.id ℂ _) Q)
    (hW : IsVerticalMap (O.verticalFusion (O.whiskerRight H E) (O.whiskerRight K E))
      (O.verticalFusion (O.whiskerRight H' E) (O.whiskerRight K' E)) P Q W) :
    W ∘L f.toCLM = f'.toCLM ∘L Y := by
  obtain ⟨-, hf⟩ := isRightDewhiskerMap_iff.1 hf
  obtain ⟨-, hf'⟩ := isRightDewhiskerMap_iff.1 hf'
  let r := Ω.hom D₂ E
  have hu := (Ω.hom_boundary D₂ E).1
  have hr := Ω.norm_hom D₂ E
  refine ContinuousLinearMap.ext fun v => ?_
  let V₀ := (O.vacuum D₂).sector
  have hV₀ := isVacuum_vacuum (O := O) D₂
  have huD := O.isBimoduleUnitary_vacuumIso D₂
  obtain ⟨ι, α, hα, hαr⟩ := exists_resolution_upperRelaxed H'.sector hV₀ A.isConformal
    B.isConformal D₂.isDefect
  obtain ⟨κ, β, hβ, hβr⟩ := exists_resolution_lowerRelaxed K'.sector hV₀ A.isConformal
    B.isConformal D₂.isDefect
  obtain ⟨T, hT, -⟩ := exists_isSlice_resolution (c := O.verticalFusion H' K') huD
    fun j => (hβr j).isBlackEndMap.comp_upper
  obtain ⟨P', hP', hPres⟩ := exists_isPairMap_resolution (O.rightFusion H' E)
    (O.rightFusion (O.vacuum D₂) E) (T := α)
    (T' := fun _ : Unit => ContinuousLinearMap.id ℂ _) (fun i => (hαr i).commutesFirst)
    fun _ _ => rfl
  obtain ⟨Q', hQ', hQres⟩ := exists_isPairMap_resolution (O.rightFusion K' E)
    (O.rightFusion (O.vacuum D₂) E) (T := β)
    (T' := fun _ : Unit => ContinuousLinearMap.id ℂ _)
    (fun j => (hβr j).isBlackEndMap.commutesFirst) fun _ _ => rfl
  have hone := isResolution_id (O.vacuum E).sector.space
  have hup : ∀ q x, (r.toCLM ∘L Q' q) ∘L
      (O.whiskerRight K' E).sector.upper _ isUpper_standard x =
        (O.vacuum (O.comp D₂ E)).sector.upper _ isUpper_standard x ∘L (r.toCLM ∘L Q' q) :=
    fun q x => by
    rw [ContinuousLinearMap.comp_assoc, (hQ' q).comp_upper (hβr q.1).isBlackEndMap.commutesFirst
      (hβr q.1).isBlackEndMap.comp_leftPart (fun _ => rfl) x, ← ContinuousLinearMap.comp_assoc,
      comp_upper_of_map_eq_id hu _ isUpper_standard x, ContinuousLinearMap.comp_assoc]
  obtain ⟨S, hS, hSres⟩ := exists_isSlice_resolution
    (c := O.verticalFusion (O.whiskerRight H' E) (O.whiskerRight K' E))
    (O.isBimoduleUnitary_vacuumIso (O.comp D₂ E)) hup
  refine (hSres ((hQres hβ hone).comp_isometry _ hr)).ext fun q => ?_
  refine (hPres hα hone).ext fun p => ?_
  have hc : CommutesFirst (O.vertical H' K').sector V₀ (α p.1 ∘L T q.1) :=
    ((hαr p.1).commutesFirst).comp fun y =>
      (hT q.1).comp_blackEnd B.isConformal huD isUpper_toBlackEnd_standard (hβr q.1).isBlackEndMap
        (B.net.map toGluingBlack y)
  obtain ⟨Y', hY', -⟩ := exists_isPairMap_resolution (O.rightFusion (O.vertical H' K') E)
    (O.rightFusion (O.vacuum D₂) E) (T := fun _ : Unit => α p.1 ∘L T q.1)
    (T' := fun _ : Unit => ContinuousLinearMap.id ℂ _) (fun _ => hc) fun _ _ => rfl
  have hY' := isFusedMap_of_isPairMap hc (fun _ => rfl) (hY' ((), ()))
  have hP' := isFusedMap_of_isPairMap (hαr p.1).commutesFirst (fun _ => rfl) (hP' p)
  have hQ' := isFusedMap_of_isPairMap (hβr q.1).isBlackEndMap.commutesFirst (fun _ => rfl) (hQ' q)
  have hZ := isVacuumPairing_of_isSlice (a := r.toCLM ∘L P' p) (hS q)
  have key' := hf' (α p.1) (β q.1) _ _ _ _ _ (hαr p.1) (hβr q.1)
    (isVacuumPairing_of_isSlice (hT q.1)) hY' hP' hQ' hZ
  have key := hf (α p.1 ∘L a) (β q.1 ∘L b) _ _ _ _ _ ((hαr p.1).comp ha) ((hβr q.1).comp hb)
    ((isVacuumPairing_of_isSlice (hT q.1)).comp hV) (hY'.comp hY) (hP'.comp hP) (hQ'.comp hQ)
    (hZ.comp hW)
  exact injective_of_norm hr ((DFunLike.congr_fun key v).trans
    (DFunLike.congr_fun key' (Y v)).symm)

/-- **The left dewhisker is natural** in the relaxed morphisms of both sectors. -/
theorem IsLeftDewhiskerMap.natural {D : Defect A B} {E₁ E₁' E₂ E₃ E₃' : Defect B C}
    {H : DefectSector E₁ E₂} {H' : DefectSector E₁' E₂} {K : DefectSector E₂ E₃}
    {K' : DefectSector E₂ E₃'} {f f'} (hf : IsLeftDewhiskerMap O Ω D H K f)
    (hf' : IsLeftDewhiskerMap O Ω D H' K' f') {a b V Y P Q W}
    (ha : IsUpperRelaxedMap (DefectIsoOver.id E₂.net) H.sector H'.sector a)
    (hb : IsLowerRelaxedMap (DefectIsoOver.id E₂.net) K.sector K'.sector b)
    (hV : IsVerticalMap (O.verticalFusion H K) (O.verticalFusion H' K') a b V)
    (hY : IsFusedMap (O.leftFusion D (O.vertical H K)) (O.leftFusion D (O.vertical H' K'))
      (ContinuousLinearMap.id ℂ _) V Y)
    (hP : IsFusedMap (O.leftFusion D H) (O.leftFusion D H') (ContinuousLinearMap.id ℂ _) a P)
    (hQ : IsFusedMap (O.leftFusion D K) (O.leftFusion D K') (ContinuousLinearMap.id ℂ _) b Q)
    (hW : IsVerticalMap (O.verticalFusion (O.whiskerLeft D H) (O.whiskerLeft D K))
      (O.verticalFusion (O.whiskerLeft D H') (O.whiskerLeft D K')) P Q W) :
    W ∘L f.toCLM = f'.toCLM ∘L Y := by
  obtain ⟨⟨l, _⟩, hx⟩ := Ω.exists_expansionLeft D E₂
  obtain ⟨-, hf⟩ := (isLeftDewhiskerMap_iff hx).1 hf
  obtain ⟨-, hf'⟩ := (isLeftDewhiskerMap_iff hx).1 hf'
  have hu := hx.upper_left
  have hl := norm_expansionLeft hx
  refine ContinuousLinearMap.ext fun v => ?_
  let V₀ := (O.vacuum E₂).sector
  have hV₀ := isVacuum_vacuum (O := O) E₂
  have huE := O.isBimoduleUnitary_vacuumIso E₂
  have hone := isResolution_id (O.vacuum D).sector.space
  obtain ⟨ι, α, hα, hαr⟩ := exists_resolution_upperRelaxed H'.sector hV₀ B.isConformal
    C.isConformal E₂.isDefect
  obtain ⟨κ, β, hβ, hβr⟩ := exists_resolution_lowerRelaxed K'.sector hV₀ B.isConformal
    C.isConformal E₂.isDefect
  obtain ⟨T, hT, -⟩ := exists_isSlice_resolution (c := O.verticalFusion H' K') huE
    fun j => (hβr j).isBlackEndMap.comp_upper
  obtain ⟨P', hP', hPres⟩ := exists_isPairMap_resolution (O.leftFusion D H')
    (O.leftFusion D (O.vacuum E₂)) (T := fun _ : Unit => ContinuousLinearMap.id ℂ _) (T' := α)
    (fun _ => commutesFirst_id _) fun i => (hαr i).commutesSecond
  obtain ⟨Q', hQ', hQres⟩ := exists_isPairMap_resolution (O.leftFusion D K')
    (O.leftFusion D (O.vacuum E₂)) (T := fun _ : Unit => ContinuousLinearMap.id ℂ _) (T' := β)
    (fun _ => commutesFirst_id _) fun j => (hβr j).isWhiteEndMap.commutesSecond
  have hup : ∀ q x, (l.toCLM ∘L Q' q) ∘L
      (O.whiskerLeft D K').sector.upper _ isUpper_standard x =
        (O.vacuum (O.comp D E₂)).sector.upper _ isUpper_standard x ∘L (l.toCLM ∘L Q' q) :=
    fun q x => by
    rw [ContinuousLinearMap.comp_assoc, (hQ' q).comp_upper (commutesFirst_id _) (fun _ => rfl)
      (hβr q.2).isWhiteEndMap.comp_rightPart x, ← ContinuousLinearMap.comp_assoc,
      comp_upper_of_map_eq_id hu _ isUpper_standard x, ContinuousLinearMap.comp_assoc]
  obtain ⟨S, hS, hSres⟩ := exists_isSlice_resolution
    (c := O.verticalFusion (O.whiskerLeft D H') (O.whiskerLeft D K'))
    (O.isBimoduleUnitary_vacuumIso (O.comp D E₂)) hup
  refine (hSres ((hQres hone hβ).comp_isometry _ hl)).ext fun q => ?_
  refine (hPres hone hα).ext fun p => ?_
  have hTc : CommutesSecond (O.vertical H' K').sector H'.sector (T q.2) := fun y =>
    (hT q.2).comp_whiteEnd B.isConformal huE isUpper_toWhiteEnd_standard (hβr q.2).isWhiteEndMap
      (B.net.map toGluingWhite y)
  have hc : CommutesSecond (O.vertical H' K').sector V₀ (α p.2 ∘L T q.2) := fun y =>
    ContinuousLinearMap.ext fun w => (congrArg (α p.2) (DFunLike.congr_fun (hTc y) w)).trans
      (DFunLike.congr_fun ((hαr p.2).commutesSecond y) (T q.2 w))
  obtain ⟨Y', hY', -⟩ := exists_isPairMap_resolution (O.leftFusion D (O.vertical H' K'))
    (O.leftFusion D (O.vacuum E₂)) (T := fun _ : Unit => ContinuousLinearMap.id ℂ _)
    (T' := fun _ : Unit => α p.2 ∘L T q.2) (fun _ => commutesFirst_id _) fun _ => hc
  have hY' := isFusedMap_of_isPairMap (commutesFirst_id _) hc (hY' ((), ()))
  have hP' := isFusedMap_of_isPairMap (commutesFirst_id _) (hαr p.2).commutesSecond (hP' p)
  have hQ' := isFusedMap_of_isPairMap (commutesFirst_id _)
    (hβr q.2).isWhiteEndMap.commutesSecond (hQ' q)
  have hZ := isVacuumPairing_of_isSlice (a := l.toCLM ∘L P' p) (hS q)
  have key' := hf' (α p.2) (β q.2) _ _ _ _ _ (hαr p.2) (hβr q.2)
    (isVacuumPairing_of_isSlice (hT q.2)) hY' hP' hQ' hZ
  have key := hf (α p.2 ∘L a) (β q.2 ∘L b) _ _ _ _ _ ((hαr p.2).comp ha) ((hβr q.2).comp hb)
    ((isVacuumPairing_of_isSlice (hT q.2)).comp hV) (hY'.comp hY) (hP'.comp hP) (hQ'.comp hQ)
    (hZ.comp hW)
  exact injective_of_norm hl ((DFunLike.congr_fun key v).trans
    (DFunLike.congr_fun key' (Y v)).symm)

section Switch

/-- **The first half switch is natural** in the relaxed morphisms of both sectors. -/
theorem IsFirstHalfSwitch.natural {D D₁ D' : Defect A B} {E E' E₁' : Defect B C}
    {H : DefectSector D D'} {H₁ : DefectSector D₁ D'} {K : DefectSector E E'}
    {K₁ : DefectSector E E₁'} {Y : DefectSector (O.comp D E) (O.comp D' E')}
    {Y₁ : DefectSector (O.comp D₁ E) (O.comp D' E₁')}
    {c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y.sector}
    {c₁ : HorizontalFusion (O.middle B) (O.fusion D₁ E) (O.fusion D' E₁') H₁.sector K₁.sector
      Y₁.sector}
    {r l r₁ l₁ σ σ₁} (h : IsFirstHalfSwitch O H K r l c σ)
    (h₁ : IsFirstHalfSwitch O H₁ K₁ r₁ l₁ c₁ σ₁) {a b P Q M W}
    (ha : IsUpperRelaxedMap (DefectIsoOver.id D'.net) H.sector H₁.sector a)
    (hb : IsLowerRelaxedMap (DefectIsoOver.id E.net) K.sector K₁.sector b)
    (hP : IsFusedMap (O.rightFusion H E) (O.rightFusion H₁ E) a (ContinuousLinearMap.id ℂ _) P)
    (hQ : IsFusedMap (O.leftFusion D' K) (O.leftFusion D' K₁) (ContinuousLinearMap.id ℂ _) b Q)
    (hM : IsFusedMap c c₁ a b M)
    (hW : IsVerticalMap (O.verticalFusion (O.whiskerRight H E) (O.whiskerLeft D' K))
      (O.verticalFusion (O.whiskerRight H₁ E) (O.whiskerLeft D' K₁)) P Q W) :
    M ∘L σ.hom.toCLM = σ₁.hom.toCLM ∘L W := by
  obtain ⟨hx, -, h⟩ := h
  obtain ⟨hx₁, -, h₁⟩ := h₁
  obtain rfl := hx.1.trans hx₁.1.symm
  obtain rfl := hx.eq_left hx₁
  have hl := hx.upper_left
  have hr : ∀ v, ‖r.toCLM v‖ = ‖v‖ := hx.1 ▸ (vacuumFusion O).norm_hom D' E
  obtain ⟨ι, α, hα, hαr⟩ := exists_resolution_upperRelaxed H₁.sector
    (isVacuum_vacuum (O := O) D') A.isConformal B.isConformal D'.isDefect
  obtain ⟨κ, β, hβ, hβr⟩ := exists_resolution_lowerRelaxed K₁.sector (isVacuum_vacuum (O := O) E)
    B.isConformal C.isConformal E.isDefect
  obtain ⟨M', hM', hMres⟩ := exists_isPairMap_resolution c₁ (O.rightFusion (O.vacuum D') E)
    (T := α) (T' := β) (fun i => (hαr i).commutesFirst)
    fun j => (hβr j).isWhiteEndMap.commutesSecond
  refine ContinuousLinearMap.ext fun v => (hMres hα hβ).ext fun p => ?_
  obtain ⟨P', hP'⟩ := exists_isPairMap (O.rightFusion H₁ E) (O.rightFusion (O.vacuum D') E)
    (hαr p.1).commutesFirst (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  obtain ⟨Q', hQ'⟩ := exists_isPairMap (O.leftFusion D' K₁) (O.leftFusion D' (O.vacuum E))
    (commutesFirst_id _) (hβr p.2).isWhiteEndMap.commutesSecond
  have hup : ∀ x, (l.toCLM ∘L Q') ∘L (O.whiskerLeft D' K₁).sector.upper _ isUpper_standard x =
      (O.vacuum (O.comp D' E)).sector.upper _ isUpper_standard x ∘L (l.toCLM ∘L Q') := fun x => by
    rw [ContinuousLinearMap.comp_assoc, hQ'.comp_upper (commutesFirst_id _) (fun _ => rfl)
      (hβr p.2).isWhiteEndMap.comp_rightPart x, ← ContinuousLinearMap.comp_assoc,
      comp_upper_of_map_eq_id hl _ isUpper_standard x, ContinuousLinearMap.comp_assoc]
  obtain ⟨S, hS⟩ := exists_isSlice
    (c := O.verticalFusion (O.whiskerRight H₁ E) (O.whiskerLeft D' K₁))
    (O.isBimoduleUnitary_vacuumIso (O.comp D' E)) hup
  have hP' := isFusedMap_of_isPairMap (hαr p.1).commutesFirst (fun _ => rfl) hP'
  have hQ' := isFusedMap_of_isPairMap (commutesFirst_id _)
    (hβr p.2).isWhiteEndMap.commutesSecond hQ'
  have hM' := isFusedMap_of_isPairMap (hαr p.1).commutesFirst
    (hβr p.2).isWhiteEndMap.commutesSecond (hM' p)
  have hZ := isVacuumPairing_of_isSlice (a := r.toCLM ∘L P') hS
  have key₁ := h₁ (α p.1) (β p.2) _ _ _ _ (hαr p.1) (hβr p.2) hP' hQ' hM' hZ
  have key := h (α p.1 ∘L a) (β p.2 ∘L b) _ _ _ _ ((hαr p.1).comp ha) ((hβr p.2).comp hb)
    (hP'.comp hP) (hQ'.comp hQ) (hM'.comp hM) (hZ.comp hW)
  exact injective_of_norm hr ((DFunLike.congr_fun key v).trans
    (DFunLike.congr_fun key₁ (W v)).symm)

/-- **The second half switch is natural** in the relaxed morphisms of both sectors. -/
theorem IsSecondHalfSwitch.natural {D D' D₁' : Defect A B} {E E₁ E' : Defect B C}
    {H : DefectSector D D'} {H₁ : DefectSector D D₁'} {K : DefectSector E E'}
    {K₁ : DefectSector E₁ E'} {Y : DefectSector (O.comp D E) (O.comp D' E')}
    {Y₁ : DefectSector (O.comp D E₁) (O.comp D₁' E')}
    {c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y.sector}
    {c₁ : HorizontalFusion (O.middle B) (O.fusion D E₁) (O.fusion D₁' E') H₁.sector K₁.sector
      Y₁.sector}
    {r l r₁ l₁ σ σ₁} (h : IsSecondHalfSwitch O Ω H K r l c σ)
    (h₁ : IsSecondHalfSwitch O Ω H₁ K₁ r₁ l₁ c₁ σ₁) {a b P Q M W}
    (ha : IsLowerRelaxedMap (DefectIsoOver.id D.net) H.sector H₁.sector a)
    (hb : IsUpperRelaxedMap (DefectIsoOver.id E'.net) K.sector K₁.sector b)
    (hP : IsFusedMap (O.leftFusion D K) (O.leftFusion D K₁) (ContinuousLinearMap.id ℂ _) b P)
    (hQ : IsFusedMap (O.rightFusion H E') (O.rightFusion H₁ E') a (ContinuousLinearMap.id ℂ _) Q)
    (hM : IsFusedMap c c₁ a b M)
    (hW : IsVerticalMap (O.verticalFusion (O.whiskerLeft D K) (O.whiskerRight H E'))
      (O.verticalFusion (O.whiskerLeft D K₁) (O.whiskerRight H₁ E')) P Q W) :
    W ∘L σ.hom.toCLM = σ₁.hom.toCLM ∘L M := by
  obtain ⟨hx, -, h⟩ := h
  obtain ⟨hx₁, -, h₁⟩ := h₁
  obtain rfl := hx.1.trans hx₁.1.symm
  obtain rfl := hx.eq_left hx₁
  have hru : SectorObj.upperFunctor.map r = 𝟙 (⟨A, C, O.comp D E'⟩ : DefectObj) :=
    hx.1 ▸ (Ω.hom_boundary D E').1
  have hr : ∀ v, ‖r.toCLM v‖ = ‖v‖ := hx.1 ▸ Ω.norm_hom D E'
  obtain ⟨ι, α, hα, hαr⟩ := exists_resolution_lowerRelaxed H₁.sector (isVacuum_vacuum (O := O) D)
    A.isConformal B.isConformal D.isDefect
  obtain ⟨κ, β, hβ, hβr⟩ := exists_resolution_upperRelaxed K₁.sector
    (isVacuum_vacuum (O := O) E') B.isConformal C.isConformal E'.isDefect
  obtain ⟨M', hM', hMres⟩ := exists_isPairMap_resolution c₁ (O.rightFusion (O.vacuum D) E')
    (T := α) (T' := β) (fun i => (hαr i).isBlackEndMap.commutesFirst)
    fun j => (hβr j).commutesSecond
  have hinv : ∀ v, M (σ.inv.toCLM v) = σ₁.inv.toCLM (W v) := fun v =>
      (hMres hα hβ).ext fun p => by
    obtain ⟨P', hP'⟩ := exists_isPairMap (O.leftFusion D K₁) (O.leftFusion D (O.vacuum E'))
      (commutesFirst_id _) (hβr p.2).commutesSecond
    obtain ⟨Q', hQ'⟩ := exists_isPairMap (O.rightFusion H₁ E') (O.rightFusion (O.vacuum D) E')
      (hαr p.1).isBlackEndMap.commutesFirst (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
    have hup : ∀ x, (r.toCLM ∘L Q') ∘L (O.whiskerRight H₁ E').sector.upper _ isUpper_standard x =
        (O.vacuum (O.comp D E')).sector.upper _ isUpper_standard x ∘L (r.toCLM ∘L Q') :=
      fun x => by
      rw [ContinuousLinearMap.comp_assoc, hQ'.comp_upper (hαr p.1).isBlackEndMap.commutesFirst
        (hαr p.1).isBlackEndMap.comp_leftPart (fun _ => rfl) x, ← ContinuousLinearMap.comp_assoc,
        comp_upper_of_map_eq_id hru _ isUpper_standard x, ContinuousLinearMap.comp_assoc]
    obtain ⟨S, hS⟩ := exists_isSlice
      (c := O.verticalFusion (O.whiskerLeft D K₁) (O.whiskerRight H₁ E'))
      (O.isBimoduleUnitary_vacuumIso (O.comp D E')) hup
    have hP' := isFusedMap_of_isPairMap (commutesFirst_id _) (hβr p.2).commutesSecond hP'
    have hQ' := isFusedMap_of_isPairMap (hαr p.1).isBlackEndMap.commutesFirst (fun _ => rfl) hQ'
    have hM' := isFusedMap_of_isPairMap (hαr p.1).isBlackEndMap.commutesFirst
      (hβr p.2).commutesSecond (hM' p)
    have hZ := isVacuumPairing_of_isSlice (a := l.toCLM ∘L P') hS
    have key₁ := h₁ (α p.1) (β p.2) _ _ _ _ (hαr p.1) (hβr p.2) hP' hQ' hM' hZ
    have key := h (α p.1 ∘L a) (β p.2 ∘L b) _ _ _ _ ((hαr p.1).comp ha) ((hβr p.2).comp hb)
      (hP'.comp hP) (hQ'.comp hQ) (hM'.comp hM) (hZ.comp hW)
    have hσ := DFunLike.congr_fun (congrArg SectorHom.toCLM σ.inv_hom_id :) v
    have hσ₁ := DFunLike.congr_fun (congrArg SectorHom.toCLM σ₁.inv_hom_id :) (W v)
    exact injective_of_norm hr ((DFunLike.congr_fun key (σ.inv.toCLM v)).trans
      ((congrArg (((l.toCLM ∘L P') ∘L S) ∘L W) hσ).trans
        ((congrArg ((l.toCLM ∘L P') ∘L S) hσ₁.symm).trans
          (DFunLike.congr_fun key₁ (σ₁.inv.toCLM (W v))).symm)))
  refine ContinuousLinearMap.ext fun v => ?_
  have hσ := DFunLike.congr_fun (congrArg SectorHom.toCLM σ.hom_inv_id :) v
  have hσ₁ := DFunLike.congr_fun (congrArg SectorHom.toCLM σ₁.inv_hom_id :) (W (σ.hom.toCLM v))
  exact hσ₁.symm.trans (congrArg σ₁.hom.toCLM ((hinv (σ.hom.toCLM v)).symm.trans (congrArg M hσ)))

/-- **The switch is natural** in the maps of both sectors that are relaxed morphisms around both
points. -/
theorem IsSwitchMap.natural {D D' : Defect A B} {E E' : Defect B C} {H H₁ : DefectSector D D'}
    {K K₁ : DefectSector E E'} {f f₁} (hf : IsSwitchMap O H K f)
    (hf₁ : IsSwitchMap O H₁ K₁ f₁) {a b P Q W P' Q' W'}
    (ha : IsUpperRelaxedMap (DefectIsoOver.id D'.net) H.sector H₁.sector a)
    (ha' : IsLowerRelaxedMap (DefectIsoOver.id D.net) H.sector H₁.sector a)
    (hb : IsUpperRelaxedMap (DefectIsoOver.id E'.net) K.sector K₁.sector b)
    (hb' : IsLowerRelaxedMap (DefectIsoOver.id E.net) K.sector K₁.sector b)
    (hP : IsFusedMap (O.rightFusion H E) (O.rightFusion H₁ E) a (ContinuousLinearMap.id ℂ _) P)
    (hQ : IsFusedMap (O.leftFusion D' K) (O.leftFusion D' K₁) (ContinuousLinearMap.id ℂ _) b Q)
    (hW : IsVerticalMap (O.verticalFusion (O.whiskerRight H E) (O.whiskerLeft D' K))
      (O.verticalFusion (O.whiskerRight H₁ E) (O.whiskerLeft D' K₁)) P Q W)
    (hP' : IsFusedMap (O.leftFusion D K) (O.leftFusion D K₁) (ContinuousLinearMap.id ℂ _) b P')
    (hQ' : IsFusedMap (O.rightFusion H E') (O.rightFusion H₁ E') a (ContinuousLinearMap.id ℂ _) Q')
    (hW' : IsVerticalMap (O.verticalFusion (O.whiskerLeft D K) (O.whiskerRight H E'))
      (O.verticalFusion (O.whiskerLeft D K₁) (O.whiskerRight H₁ E')) P' Q' W') :
    W' ∘L f.toCLM = f₁.toCLM ∘L W := by
  obtain ⟨Y, c, σ, τ, hσ, hτ, rfl⟩ := hf
  obtain ⟨Y₁, c₁, σ₁, τ₁, hσ₁, hτ₁, rfl⟩ := hf₁
  obtain ⟨M, hM⟩ := exists_isPairMap c c₁ hP.first_linear hQ.second_linear
  have hM := isFusedMap_of_isPairMap hP.first_linear hQ.second_linear hM
  exact ContinuousLinearMap.ext fun v =>
    (DFunLike.congr_fun (hτ.natural hτ₁ ha' hb hP' hQ' hM hW') (σ.hom.toCLM v)).trans
      (congrArg τ₁.hom.toCLM (DFunLike.congr_fun (hσ.natural hσ₁ ha hb' hP hQ hM hW) v))

end Switch

section Associators

variable {N : FiniteNet}

/-- **The associator of two right whiskers is natural.** -/
theorem IsRightWhiskerAssociatorMap.natural {D D' D₁ D₁' : Defect A B} {H : DefectSector D D'}
    {H₁ : DefectSector D₁ D₁'} {E : Defect B C} {G : Defect C N} {f f₁}
    (hf : IsRightWhiskerAssociatorMap O Ω H E G f)
    (hf₁ : IsRightWhiskerAssociatorMap O Ω H₁ E G f₁) {a P Q R}
    (hP : IsFusedMap (O.rightFusion H E) (O.rightFusion H₁ E) a (ContinuousLinearMap.id ℂ _) P)
    (hQ : IsFusedMap (O.rightFusion (O.whiskerRight H E) G)
      (O.rightFusion (O.whiskerRight H₁ E) G) P (ContinuousLinearMap.id ℂ _) Q)
    (hR : IsFusedMap (O.rightFusion H (O.comp E G)) (O.rightFusion H₁ (O.comp E G)) a
      (ContinuousLinearMap.id ℂ _) R) :
    R ∘L f.toCLM = f₁.toCLM ∘L Q := by
  obtain ⟨c, hr, -⟩ := Ω.exists_presentation E G
  obtain ⟨-, hf⟩ := hf.isTripleAssociator hr
  obtain ⟨-, hf₁⟩ := hf₁.isTripleAssociator hr
  refine ext_of_triples (O.rightFusion H E) (O.rightFusion (O.whiskerRight H E) G)
    fun ξ η θ ζ hθ => ?_
  let ξ' := (O.middle B).boundedVectorsComp (X := H.sector.firstBimodule)
    (X' := H₁.sector.firstBimodule) a hP.first_linear ξ
  let θ' := (O.middle C).boundedVectorsComp (X := (O.whiskerRight H E).sector.firstBimodule)
    (X' := (O.whiskerRight H₁ E).sector.firstBimodule) P hQ.first_linear θ
  refine (congrArg R (hf ξ η θ ζ hθ)).trans ((hR.isPairMap.apply ξ ξ' _ rfl).trans
    ((hf₁ ξ' η θ' ζ fun v => ?_).symm.trans
      (congrArg f₁.toCLM (hQ.isPairMap.apply θ θ' ζ rfl).symm)))
  exact (congrArg P (hθ v)).trans (hP.isPairMap.apply ξ ξ' _ rfl)

/-- **The associator of two left whiskers is natural.** -/
theorem IsLeftWhiskerAssociatorMap.natural {D : Defect A B} {E : Defect B C}
    {G G' G₁ G₁' : Defect C N} {K : DefectSector G G'} {K₁ : DefectSector G₁ G₁'} {f f₁}
    (hf : IsLeftWhiskerAssociatorMap O Ω D E K f)
    (hf₁ : IsLeftWhiskerAssociatorMap O Ω D E K₁ f₁) {b P Q R}
    (hP : IsFusedMap (O.leftFusion (O.comp D E) K) (O.leftFusion (O.comp D E) K₁)
      (ContinuousLinearMap.id ℂ _) b P)
    (hQ : IsFusedMap (O.leftFusion E K) (O.leftFusion E K₁) (ContinuousLinearMap.id ℂ _) b Q)
    (hR : IsFusedMap (O.leftFusion D (O.whiskerLeft E K)) (O.leftFusion D (O.whiskerLeft E K₁))
      (ContinuousLinearMap.id ℂ _) Q R) :
    R ∘L f.toCLM = f₁.toCLM ∘L P := by
  obtain ⟨c, hr, -⟩ := Ω.exists_presentation D E
  obtain ⟨-, hf⟩ := hf.isTripleAssociator hr
  obtain ⟨-, hf₁⟩ := hf₁.isTripleAssociator hr
  refine ext_of_triples c (O.leftFusion (O.comp D E) K) fun ξ η θ ζ hθ => ?_
  refine (congrArg R (hf ξ η θ ζ hθ)).trans ((hR.isPairMap.apply ξ ξ _ rfl).trans
    (Eq.trans ?_ ((hf₁ ξ η θ (b ζ) hθ).symm.trans
      (congrArg f₁.toCLM (hP.isPairMap.apply θ θ ζ rfl).symm))))
  exact congrArg (fun z => (O.leftFusion D (O.whiskerLeft E K₁)).iso
    ((O.leftFusion D (O.whiskerLeft E K₁)).product.tmul ξ z)) (hQ.isPairMap.apply η η ζ rfl)

/-- **The associator of a left and a right whisker is natural.** -/
theorem IsMiddleWhiskerAssociatorMap.natural {D : Defect A B} {E E' E₁ E₁' : Defect B C}
    {K : DefectSector E E'} {K₁ : DefectSector E₁ E₁'} {G : Defect C N} {f f₁}
    (hf : IsMiddleWhiskerAssociatorMap O D K G f) (hf₁ : IsMiddleWhiskerAssociatorMap O D K₁ G f₁)
    {k P P' Q Q'}
    (hP : IsFusedMap (O.leftFusion D K) (O.leftFusion D K₁) (ContinuousLinearMap.id ℂ _) k P)
    (hP' : IsFusedMap (O.rightFusion (O.whiskerLeft D K) G) (O.rightFusion (O.whiskerLeft D K₁) G)
      P (ContinuousLinearMap.id ℂ _) P')
    (hQ : IsFusedMap (O.rightFusion K G) (O.rightFusion K₁ G) k (ContinuousLinearMap.id ℂ _) Q)
    (hQ' : IsFusedMap (O.leftFusion D (O.whiskerRight K G)) (O.leftFusion D (O.whiskerRight K₁ G))
      (ContinuousLinearMap.id ℂ _) Q Q') :
    Q' ∘L f.toCLM = f₁.toCLM ∘L P' :=
  ext_of_triples (O.leftFusion D K) (O.rightFusion (O.whiskerLeft D K) G) fun ξ η θ ζ hθ => by
    let η' := (O.middle C).boundedVectorsComp (X := K.sector.firstBimodule)
      (X' := K₁.sector.firstBimodule) k hQ.first_linear η
    let θ' := (O.middle C).boundedVectorsComp (X := (O.whiskerLeft D K).sector.firstBimodule)
      (X' := (O.whiskerLeft D K₁).sector.firstBimodule) P hP'.first_linear θ
    refine (congrArg Q' (hf.2 ξ η θ ζ hθ)).trans ((hQ'.isPairMap.apply ξ ξ _ rfl).trans
      (Eq.trans ?_ ((hf₁.2 ξ η' θ' ζ fun v => ?_).symm.trans
        (congrArg f₁.toCLM (hP'.isPairMap.apply θ θ' ζ rfl).symm))))
    · exact congrArg (fun z => (O.leftFusion D (O.whiskerRight K₁ G)).iso
        ((O.leftFusion D (O.whiskerRight K₁ G)).product.tmul ξ z)) (hQ.isPairMap.apply η η' ζ rfl)
    · exact (congrArg P (hθ v)).trans (hP.isPairMap.apply ξ ξ _ rfl)

end Associators

end FurtherTheory.ConformalNets

end
