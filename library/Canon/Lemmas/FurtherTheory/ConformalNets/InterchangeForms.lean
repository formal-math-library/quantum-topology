/-
The dewhiskers as extensions of pairings into one vacuum sector.
-/
import Canon.Lemmas.FurtherTheory.ConformalNets.FusedIsomorphisms
import Canon.Lemmas.FurtherTheory.ConformalNets.VacuumFusionPresentation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.InterchangeSlices
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.SwitchIdentity.LongLower
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.VerticalCoherence
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory.Interchange

/-!
# The dewhiskers read in one vacuum sector

A dewhisker is the map `τ₀` on vacuum sectors, extended by naturality in relaxed morphisms. The map
`τ₀` ends with two inverses. Without them, both sides of the naturality square end in the vacuum
sector of the fused defect, where two morphisms are paired by the unitor.

## Main results

* `FurtherTheory.ConformalNets.exists_isVerticalMap`: maps of vertical fusions exist.
* `FurtherTheory.ConformalNets.IsVacuumDoubling.comp_eq_iff`: reading a doubled sector.
* `FurtherTheory.ConformalNets.isRightDewhiskerMap_iff`,
  `FurtherTheory.ConformalNets.isLeftDewhiskerMap_iff`: the dewhiskers.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConformalNets

noncomputable section

namespace FurtherTheory.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open BiInterval

section Relaxed

variable {A B : Net} {D E E' : BicolouredNet A B} {H : Sector D E} {H' : Sector D E'}
  {T : H.space →L[ℂ] H'.space}

/-- A morphism relaxed around the lower point commutes with the upper half continued to the black
end. -/
theorem IsLowerRelaxedMap.isBlackEndMap {K : Sector D E} {H₀ : Sector D D}
    {b : K.space →L[ℂ] H₀.space} (h : IsLowerRelaxedMap (DefectIsoOver.id D) K H₀ b) :
    IsBlackEndMap K H₀ b := fun z =>
  comp_upper_incl isUpper_awayFromDefect h isUpper_toBlackEnd_standard
    (show -(5 / 3 : ℝ) ≤ -1 by norm_num) (le_refl _) z

/-- A morphism relaxed around the lower point commutes with the upper half continued to the white
end. -/
theorem IsLowerRelaxedMap.isWhiteEndMap {K : Sector D E} {H₀ : Sector D D}
    {b : K.space →L[ℂ] H₀.space} (h : IsLowerRelaxedMap (DefectIsoOver.id D) K H₀ b) :
    IsWhiteEndMap K H₀ b := fun z =>
  comp_upper_incl isUpper_awayFromDefect h isUpper_toWhiteEnd_standard
    (le_refl _) (show (1 : ℝ) ≤ 5 / 3 by norm_num) z

/-- A morphism relaxed around the upper point commutes with the gluing interval on the black
side. -/
theorem IsUpperRelaxedMap.commutesFirst {D' : BicolouredNet A B} {K : Sector D' E}
    {H₀ : Sector E E} {a : K.space →L[ℂ] H₀.space}
    (h : IsUpperRelaxedMap (DefectIsoOver.id E) K H₀ a) : CommutesFirst K H₀ a := fun y => by
  have hh : 2 - gluingBlack.lo ≤ awayFromDefect.reverse.hi :=
    show (2 : ℝ) - 1 / 3 ≤ 5 / 3 by norm_num
  show a ∘L K.black _ isBlack_gluingBlack (B.map toGluingBlack y) =
    H₀.black _ isBlack_gluingBlack (B.map toGluingBlack y) ∘L a
  rw [← K.lower_black isBlack_gluingBlack isLower_awayFromDefect_reverse hh,
    ← H₀.lower_black isBlack_gluingBlack isLower_awayFromDefect_reverse hh]
  exact h _

/-- A morphism relaxed around the upper point commutes with the gluing interval on the white
side. -/
theorem IsUpperRelaxedMap.commutesSecond {D' : BicolouredNet A B} {K : Sector D' E}
    {H₀ : Sector E E} {a : K.space →L[ℂ] H₀.space}
    (h : IsUpperRelaxedMap (DefectIsoOver.id E) K H₀ a) : CommutesSecond K H₀ a := fun y => by
  have hh : awayFromDefect.reverse.lo ≤ -2 - gluingWhite.hi :=
    show -(5 / 3 : ℝ) ≤ -2 - -1 / 3 by norm_num
  show a ∘L K.white _ isWhite_gluingWhite (A.map toGluingWhite y) =
    H₀.white _ isWhite_gluingWhite (A.map toGluingWhite y) ∘L a
  rw [← K.lower_white isWhite_gluingWhite isLower_awayFromDefect_reverse hh,
    ← H₀.lower_white isWhite_gluingWhite isLower_awayFromDefect_reverse hh]
  exact h _

/-- A morphism relaxed around the upper point commutes with the intervals around the lower point
that avoid the middle third above. -/
theorem IsUpperRelaxedMap.comp_lower {D' : BicolouredNet A B} {K : Sector D' E} {K' : Sector D E}
    {a : K.space →L[ℂ] K'.space} (h : IsUpperRelaxedMap (DefectIsoOver.id E) K K' a)
    {J : BiInterval} (hJ : J.IsLower) (h₁ : -(5 / 3) ≤ J.lo) (h₂ : J.hi ≤ 5 / 3)
    (x : (E.alg J).Elements) : a ∘L K.lower J hJ x = K'.lower J hJ x ∘L a := by
  rw [← K.lower_incl hJ isLower_awayFromDefect_reverse h₁ h₂,
    ← K'.lower_incl hJ isLower_awayFromDefect_reverse h₁ h₂]
  exact h _

/-- A morphism relaxed around the lower point commutes with the intervals around the upper point
that avoid the middle third below. -/
theorem IsLowerRelaxedMap.comp_upper {E' : BicolouredNet A B} {K : Sector D E} {K' : Sector D E'}
    {b : K.space →L[ℂ] K'.space} (h : IsLowerRelaxedMap (DefectIsoOver.id D) K K' b)
    {J : BiInterval} (hJ : J.IsUpper) (h₁ : -(5 / 3) ≤ J.lo) (h₂ : J.hi ≤ 5 / 3)
    (x : (D.alg J).Elements) : b ∘L K.upper J hJ x = K'.upper J hJ x ∘L b :=
  comp_upper_incl isUpper_awayFromDefect h hJ h₁ h₂ x

/-- A morphism relaxed around the upper point is linear for the lower half. -/
theorem IsUpperRelaxedMap.comp_right {D' : BicolouredNet A B} {K : Sector D' E} {K' : Sector D E}
    {a : K.space →L[ℂ] K'.space} (h : IsUpperRelaxedMap (DefectIsoOver.id E) K K' a)
    (y : (E.alg standard).Elements) :
    a ∘L (K.toBimodule.right y).unop = (K'.toBimodule.right y).unop ∘L a :=
  h.comp_lower isLower_standard_reverse (show -(5 / 3 : ℝ) ≤ -1 by norm_num)
    (show (1 : ℝ) ≤ 5 / 3 by norm_num) _

/-- A morphism relaxed around the lower point is linear for the upper half. -/
theorem IsLowerRelaxedMap.comp_left {E' : BicolouredNet A B} {K : Sector D E} {K' : Sector D E'}
    {b : K.space →L[ℂ] K'.space} (h : IsLowerRelaxedMap (DefectIsoOver.id D) K K' b)
    (x : (D.alg standard).Elements) :
    b ∘L K.toBimodule.left x = K'.toBimodule.left x ∘L b :=
  h.comp_upper isUpper_standard (show -(5 / 3 : ℝ) ≤ -1 by norm_num)
    (show (1 : ℝ) ≤ 5 / 3 by norm_num) x

end Relaxed

section Fused

variable {A B C : Net} {D₁ E₁ D₁' E₁' D₁'' E₁'' : BicolouredNet A B}
  {D₂ E₂ D₂' E₂' D₂'' E₂'' : BicolouredNet B C} {F₁ F₂ F₁' F₂' F₁'' F₂'' : BicolouredNet A C}
  {S : StandardForm (B.alg gluingInterval).alg} {φ : BicolouredNet.Fusion D₁ D₂ F₁}
  {ψ : BicolouredNet.Fusion E₁ E₂ F₂} {φ' : BicolouredNet.Fusion D₁' D₂' F₁'}
  {ψ' : BicolouredNet.Fusion E₁' E₂' F₂'} {φ'' : BicolouredNet.Fusion D₁'' D₂'' F₁''}
  {ψ'' : BicolouredNet.Fusion E₁'' E₂'' F₂''} {H : Sector D₁ E₁} {K : Sector D₂ E₂}
  {L : Sector F₁ F₂} {H' : Sector D₁' E₁'} {K' : Sector D₂' E₂'} {L' : Sector F₁' F₂'}
  {H'' : Sector D₁'' E₁''} {K'' : Sector D₂'' E₂''} {L'' : Sector F₁'' F₂''}
  {c : HorizontalFusion S φ ψ H K L} {c' : HorizontalFusion S φ' ψ' H' K' L'}
  {c'' : HorizontalFusion S φ'' ψ'' H'' K'' L''} {f : H.space →L[ℂ] H'.space}
  {g : K.space →L[ℂ] K'.space} {h : L.space →L[ℂ] L'.space}

/-- An induced map of horizontal fusions is the fused map. -/
theorem IsFusedMap.isPairMap (hh : IsFusedMap c c' f g h) : IsPairMap c c' f g h :=
  fun ξ ξ' η e => hh.map_tmul ξ ξ' η fun v => DFunLike.congr_fun e v

/-- A fused map of two linear maps is the map induced by them. -/
theorem isFusedMap_of_isPairMap (hf : CommutesFirst H H' f) (hg : CommutesSecond K K' g)
    (hp : IsPairMap c c' f g h) : IsFusedMap c c' f g h :=
  isFusedOperator_of_linear hf hg fun ξ ξ' η e => hp ξ ξ' η (ContinuousLinearMap.ext e)

/-- A map followed by an injective map commutes with the gluing interval when the composite
does. -/
theorem commutesFirst_of_injective {f' : H'.space →L[ℂ] H''.space} (hf' : CommutesFirst H' H'' f')
    (hi : Function.Injective f') (h : CommutesFirst H H'' (f' ∘L f)) : CommutesFirst H H' f :=
  fun y => ContinuousLinearMap.ext fun v => hi <| (DFunLike.congr_fun (h y) v).trans
    (DFunLike.congr_fun (hf' y) (f v)).symm

/-- A map followed by an injective map commutes with the gluing interval, seen from the other side,
when the composite does. -/
theorem commutesSecond_of_injective {g' : K'.space →L[ℂ] K''.space}
    (hg' : CommutesSecond K' K'' g') (hi : Function.Injective g')
    (h : CommutesSecond K K'' (g' ∘L g)) : CommutesSecond K K' g :=
  fun y => ContinuousLinearMap.ext fun v => hi <| (DFunLike.congr_fun (h y) v).trans
    (DFunLike.congr_fun (hg' y) (g v)).symm

/-- Induced maps of horizontal fusions compose. -/
theorem IsFusedMap.comp {f' : H'.space →L[ℂ] H''.space} {g' : K'.space →L[ℂ] K''.space}
    {h' : L'.space →L[ℂ] L''.space} (hh' : IsFusedMap c' c'' f' g' h')
    (hh : IsFusedMap c c' f g h) : IsFusedMap c c'' (f' ∘L f) (g' ∘L g) (h' ∘L h) :=
  isFusedMap_of_isPairMap
    (fun n => ContinuousLinearMap.ext fun v =>
      (congrArg f' (DFunLike.congr_fun (hh.first_linear n) v)).trans
        (DFunLike.congr_fun (hh'.first_linear n) (f v)))
    (fun n => ContinuousLinearMap.ext fun v =>
      (congrArg g' (DFunLike.congr_fun (hh.second_linear n) v)).trans
        (DFunLike.congr_fun (hh'.second_linear n) (g v)))
    (hh'.isPairMap.comp hh.first_linear hh.isPairMap)

end Fused

section Vertical

variable {A B : Net} {D D' E G G' : BicolouredNet A B} {S : StandardForm (E.alg standard).alg}
  {H : Sector D E} {K : Sector E G} {L : Sector D G} {H' : Sector D' E} {K' : Sector E G'}
  {L' : Sector D' G'} {H₀ : Sector E E} {c : VerticalFusion S H K L}
  {c' : VerticalFusion S H' K' L'}
  {u : S.space ≃ₗᵢ[ℂ] H₀.space} {a : H.space →L[ℂ] H'.space} {b : K.space →L[ℂ] K'.space}
  {V V' : L.space →L[ℂ] L'.space}

/-- **Two linear maps induce a map of vertical fusions.** -/
theorem exists_isVerticalMap (c : VerticalFusion S H K L) (c' : VerticalFusion S H' K' L')
    (ha : ∀ y, a ∘L (H.toBimodule.right y).unop = (H'.toBimodule.right y).unop ∘L a)
    (hb : ∀ x, b ∘L K.toBimodule.left x = K'.toBimodule.left x ∘L b) :
    ∃ V, IsVerticalMap c c' a b V :=
  exists_verticalMap c c' ha hb

/-- A map of vertical fusions is determined by the two maps. -/
theorem IsVerticalMap.unique (h : IsVerticalMap c c' a b V) (h' : IsVerticalMap c c' a b V') :
    V = V' :=
  c.ext_tmul fun ξ η => by
    obtain ⟨ξ', hξ⟩ := IsFusedOperator.exists_boundedVector h ξ
    exact c'.iso.symm.injective ((h.map_tmul ξ ξ' η hξ).trans (h'.map_tmul ξ ξ' η hξ).symm)

/-- Maps into a vacuum sector after a map of vertical fusions. -/
theorem IsVacuumPairing.comp {a' : H'.space →L[ℂ] H₀.space} {b' : K'.space →L[ℂ] H₀.space}
    {V' : L'.space →L[ℂ] H₀.space} (h' : IsVacuumPairing c' u a' b' V')
    (h : IsVerticalMap c c' a b V) : IsVacuumPairing c u (a' ∘L a) (b' ∘L b) (V' ∘L V) :=
  fun ξ η => by
    let ξ' := S.boundedVectorsComp (X := H.toBimodule) (X' := H'.toBimodule) a h.first_linear ξ
    exact (congrArg V' (c'.iso.symm_apply_eq.1 (h.map_tmul ξ ξ' η fun _ => rfl))).trans
      (h' ξ' (b η))

/-- A pairing into a vacuum sector is determined by the two maps. -/
theorem IsVacuumPairing.unique {a : H.space →L[ℂ] H₀.space} {b : K.space →L[ℂ] H₀.space}
    {V V' : L.space →L[ℂ] H₀.space} (h : IsVacuumPairing c u a b V)
    (h' : IsVacuumPairing c u a b V') : V = V' :=
  c.ext_tmul fun ξ η => (h ξ η).trans (h' ξ η).symm

end Vertical

variable {O : FieldTheoryResults.ConformalNets.Operations} {A B C N : FiniteNet}

/-- A top identity is the upper unitor. -/
theorem exists_iso_of_isTopUnitMap {D E : Defect A B} {H : DefectSector D E} {f}
    (h : IsTopUnitMap O H f) : ∃ e, O.IsTopUnit H e ∧ f = e.hom := by
  obtain ⟨e, he⟩ := O.exists_isTopUnit H
  obtain ⟨Υ, hΥ, hinv⟩ := he.inv_apply
  refine ⟨e, he, Operations.sectorHom_eq (h.1.trans he.1.symm) (h.2.1.trans he.2.1.symm)
    fun v => ?_⟩
  obtain ⟨η, rfl⟩ := Υ.surjective v
  refine Eq.trans ?_
    ((congrArg (SectorHom.toCLM e.hom) (hinv η).symm).trans (Operations.toCLM_hom_inv e η)).symm
  rw [hΥ.apply (O.isBimoduleUnitary_vacuumIso D).2 η]
  refine (h.2.2.map_tmul _ 1 η fun v => ?_).trans (by rw [map_one]; rfl)
  rw [map_one]; rfl

/-- The upper unitor of a vacuum sector pairs its identity maps. -/
theorem isVacuumPairing_of_isTopUnitMap {F : Defect A B} {j} (h : IsTopUnitMap O (O.vacuum F) j) :
    IsVacuumPairing (O.verticalFusion (O.vacuum F) (O.vacuum F)) (O.vacuumIso F)
      (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _) j.toCLM := fun ξ η => by
  obtain ⟨n, hn⟩ := Operations.exists_vacuum_coord ξ
  refine (h.2.2.map_tmul ξ n η hn).trans (Eq.trans ?_ (hn _).symm)
  exact (congrArg _ ((O.vacuumIso F).apply_symm_apply η).symm).trans
    ((O.isBimoduleUnitary_vacuumIso F).1 n _).symm

section Doubling

variable {F : Defect A C} {W : DefectSector F F}
  {r : (⟨A, C, F, F, W⟩ : SectorObj) ⟶ ⟨A, C, F, F, O.vacuum F⟩}
  {t t' : W.sector.space →L[ℂ] (O.vertical W W).sector.space}

/-- **Reading a doubled sector in the vacuum sector.** A map followed by the map of vertical fusions
of `P` and `Q` ends in the doubled map of `g` if, followed by the pairing of `P` and `Q`, it
ends in `g`. -/
theorem IsVacuumDoubling.comp_eq_iff (h : IsVacuumDoubling O r t) {D G : Defect A C}
    {X : DefectSector D F} {Y : DefectSector F G} {L : DefectSector D G}
    {c : VerticalFusion (O.standard F) X.sector Y.sector L.sector}
    {P : X.sector.space →L[ℂ] W.sector.space} {Q : Y.sector.space →L[ℂ] W.sector.space}
    {Z : L.sector.space →L[ℂ] (O.vertical W W).sector.space}
    {Z' : L.sector.space →L[ℂ] (O.vacuum F).sector.space}
    (hZ : IsVerticalMap c (O.verticalFusion W W) P Q Z)
    (hZ' : IsVacuumPairing c (O.vacuumIso F) (r.toCLM ∘L P) (r.toCLM ∘L Q) Z')
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : V →L[ℂ] L.sector.space}
    {g : V →L[ℂ] W.sector.space} : Z ∘L f = t ∘L g ↔ Z' ∘L f = r.toCLM ∘L g := by
  obtain ⟨j, q, hj, hq, rfl⟩ := h
  have e : Z' = j.hom.toCLM ∘L (q : (O.vertical W W).sector.space →L[ℂ] _) ∘L Z :=
    hZ'.unique (((isVacuumPairing_of_isTopUnitMap hj).comp hq).comp hZ)
  have h₁ : ∀ v, j.hom.toCLM (j.inv.toCLM v) = v := Operations.toCLM_hom_inv j
  have h₂ : ∀ v, j.inv.toCLM (j.hom.toCLM v) = v := Operations.toCLM_hom_inv j.symm
  subst e
  refine ⟨fun k => ContinuousLinearMap.ext fun v => ?_,
    fun k => ContinuousLinearMap.ext fun v => ?_⟩
  · have k := DFunLike.congr_fun k v
    show j.hom.toCLM (q (Z (f v))) = r.toCLM (g v)
    refine (congrArg (fun w => j.hom.toCLM (q w)) k).trans ?_
    exact (congrArg j.hom.toCLM (q.apply_symm_apply _)).trans (h₁ _)
  · refine q.injective ((h₂ _).symm.trans ?_)
    exact (congrArg j.inv.toCLM (DFunLike.congr_fun k v)).trans (q.apply_symm_apply _).symm

/-- Two maps into a doubled sector are paired in the vacuum sector. -/
theorem IsVacuumDoubling.exists_pairing (h : IsVacuumDoubling O r t) {D G : Defect A C}
    {X : DefectSector D F} {Y : DefectSector F G} {L : DefectSector D G}
    {c : VerticalFusion (O.standard F) X.sector Y.sector L.sector}
    {P : X.sector.space →L[ℂ] W.sector.space} {Q : Y.sector.space →L[ℂ] W.sector.space}
    {Z : L.sector.space →L[ℂ] (O.vertical W W).sector.space}
    (hZ : IsVerticalMap c (O.verticalFusion W W) P Q Z) :
    ∃ Z', IsVacuumPairing c (O.vacuumIso F) (r.toCLM ∘L P) (r.toCLM ∘L Q) Z' :=
  let ⟨_, _, hj, hq, _⟩ := h
  ⟨_, ((isVacuumPairing_of_isTopUnitMap hj).comp hq).comp hZ⟩

/-- The map of a doubled sector is unique. -/
theorem IsVacuumDoubling.unique (h : IsVacuumDoubling O r t) (h' : IsVacuumDoubling O r t') :
    t = t' := by
  obtain ⟨j, q, hj, hq, rfl⟩ := h
  obtain ⟨j', q', hj', hq', rfl⟩ := h'
  obtain ⟨e, he, h₁⟩ := exists_iso_of_isTopUnitMap hj
  obtain ⟨e', he', h₂⟩ := exists_iso_of_isTopUnitMap hj'
  obtain rfl : q = q' := ContinuousLinearEquiv.coe_injective (hq.unique hq')
  obtain rfl : j = j' := Iso.ext (h₁.trans ((congrArg Iso.hom (he.unique he')).trans h₂.symm))
  rfl

/-- **Every isomorphism with a vacuum sector over the identities doubles its sector.** -/
theorem exists_isVacuumDoubling [IsIso r]
    (hu : SectorObj.upperFunctor.map r = 𝟙 (⟨A, C, F⟩ : DefectObj))
    (hl : SectorObj.lowerFunctor.map r = 𝟙 (⟨A, C, F⟩ : DefectObj)) :
    ∃ t, IsVacuumDoubling O r t :=
  let ⟨j, q, hj, hq⟩ := exists_vacuumDoubling (O := O) (asIso r) hu hl
  ⟨_, j, q, hj, hq, rfl⟩

end Doubling

/-- **The right dewhisker, read in the vacuum sector of the fused defect.** -/
theorem isRightDewhiskerMap_iff {Ω : VacuumFusion O} {D₁ D₂ D₃ : Defect A B}
    {H : DefectSector D₁ D₂} {K : DefectSector D₂ D₃} {E : Defect B C} {f} :
    IsRightDewhiskerMap O Ω H K E f ↔
      (SectorObj.upperFunctor.map f = 𝟙 (⟨A, C, O.comp D₁ E⟩ : DefectObj) ∧
        SectorObj.lowerFunctor.map f = 𝟙 (⟨A, C, O.comp D₃ E⟩ : DefectObj)) ∧
      ∀ a b V Y P Q Z,
        IsUpperRelaxedMap (DefectIsoOver.id D₂.net) H.sector (O.vacuum D₂).sector a →
        IsLowerRelaxedMap (DefectIsoOver.id D₂.net) K.sector (O.vacuum D₂).sector b →
        IsVacuumPairing (O.verticalFusion H K) (O.vacuumIso D₂) a b V →
        IsFusedMap (O.rightFusion (O.vertical H K) E) (O.rightFusion (O.vacuum D₂) E) V
          (ContinuousLinearMap.id ℂ _) Y →
        IsFusedMap (O.rightFusion H E) (O.rightFusion (O.vacuum D₂) E)
          a (ContinuousLinearMap.id ℂ _) P →
        IsFusedMap (O.rightFusion K E) (O.rightFusion (O.vacuum D₂) E)
          b (ContinuousLinearMap.id ℂ _) Q →
        IsVacuumPairing (O.verticalFusion (O.whiskerRight H E) (O.whiskerRight K E))
          (O.vacuumIso (O.comp D₂ E)) ((Ω.hom D₂ E).toCLM ∘L P) ((Ω.hom D₂ E).toCLM ∘L Q) Z →
          Z ∘L f.toCLM = (Ω.hom D₂ E).toCLM ∘L Y := by
  constructor
  · rintro ⟨hb, i, p, t, hi, hp, ht, h⟩
    refine ⟨hb, fun a b V Y P Q Z ha hb hV hY hP hQ hZ => ?_⟩
    obtain ⟨V₁, hV₁⟩ := exists_isVerticalMap (O.verticalFusion H K)
      (O.verticalFusion (O.vacuum D₂) (O.vacuum D₂)) ha.comp_right hb.comp_left
    obtain rfl : V = i.toCLM ∘L V₁ := hV.unique ((isVacuumPairing_of_isTopUnitMap hi).comp hV₁)
    obtain ⟨e, he, rfl⟩ := exists_iso_of_isTopUnitMap hi
    have hc : CommutesFirst (O.vertical H K).sector (O.vertical (O.vacuum D₂) (O.vacuum D₂)).sector
      V₁ := commutesFirst_of_injective hp.first_linear
        (Function.LeftInverse.injective (Operations.toCLM_hom_inv e.symm)) hY.first_linear
    obtain ⟨X, hX⟩ := exists_isPairMap (O.rightFusion (O.vertical H K) E)
      (O.rightFusion (O.vertical (O.vacuum D₂) (O.vacuum D₂)) E) hc
      (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
    have hX := isFusedMap_of_isPairMap hc (fun _ => rfl) hX
    obtain rfl : Y = p ∘L X := hY.isPairMap.unique hY.first_linear (hp.comp hX).isPairMap
    obtain ⟨Z₁, hZ₁⟩ := exists_isVerticalMap
      (O.verticalFusion (O.whiskerRight H E) (O.whiskerRight K E)) (O.verticalFusion _ _)
      (a := P) (b := Q)
      (fun y => hP.isPairMap.comp_lower hP.first_linear
        (ha.comp_lower _ (show -(5 / 3 : ℝ) ≤ -1 by norm_num)
          (show (1 / 3 : ℝ) ≤ 5 / 3 by norm_num)) (fun _ => rfl) _)
      fun x => hQ.isPairMap.comp_upper hQ.first_linear
        (hb.comp_upper _ (show -(5 / 3 : ℝ) ≤ -1 by norm_num)
          (show (1 / 3 : ℝ) ≤ 5 / 3 by norm_num)) (fun _ => rfl) x
    exact (ht.comp_eq_iff hZ₁ hZ).1 (h a b V₁ X P Q Z₁ ha hb hV₁ hX hP hQ hZ₁)
  · rintro ⟨hb, h⟩
    have := Ω.isIso_hom D₂ E
    obtain ⟨e, he⟩ := O.exists_isTopUnit (O.vacuum D₂)
    obtain ⟨t, ht⟩ := exists_isVacuumDoubling (Ω.hom_boundary D₂ E).1 (Ω.hom_boundary D₂ E).2
    have hc := SectorHom.commutesFirst e.hom (congrArg DefectHom.tgt he.1 :)
    obtain ⟨p, hp⟩ := exists_isPairMap
      (O.rightFusion (O.vertical (O.vacuum D₂) (O.vacuum D₂)) E) (O.rightFusion (O.vacuum D₂) E) hc
      (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
    have hp := isFusedMap_of_isPairMap hc (fun _ => rfl) hp
    refine ⟨hb, e.hom, p, t, he, hp, ht, fun a b V X P Q Z ha hb hV hX hP hQ hZ => ?_⟩
    obtain ⟨Z', hZ'⟩ := ht.exists_pairing hZ
    exact (ht.comp_eq_iff hZ hZ').2 (h a b _ _ P Q Z' ha hb
      ((isVacuumPairing_of_isTopUnitMap he).comp hV) (hp.comp hX) hP hQ hZ')

/-- **The left dewhisker, read in the vacuum sector of the fused defect.** -/
theorem isLeftDewhiskerMap_iff {Ω : VacuumFusion O} {D : Defect A B} {E₁ E₂ E₃ : Defect B C}
    {H : DefectSector E₁ E₂} {K : DefectSector E₂ E₃} {l}
    (hl : IsVacuumExpansion O Ω D E₂ (Ω.hom D E₂) l) {f} :
    IsLeftDewhiskerMap O Ω D H K f ↔
      (SectorObj.upperFunctor.map f = 𝟙 (⟨A, C, O.comp D E₁⟩ : DefectObj) ∧
        SectorObj.lowerFunctor.map f = 𝟙 (⟨A, C, O.comp D E₃⟩ : DefectObj)) ∧
      ∀ a b V Y P Q Z,
        IsUpperRelaxedMap (DefectIsoOver.id E₂.net) H.sector (O.vacuum E₂).sector a →
        IsLowerRelaxedMap (DefectIsoOver.id E₂.net) K.sector (O.vacuum E₂).sector b →
        IsVacuumPairing (O.verticalFusion H K) (O.vacuumIso E₂) a b V →
        IsFusedMap (O.leftFusion D (O.vertical H K)) (O.leftFusion D (O.vacuum E₂))
          (ContinuousLinearMap.id ℂ _) V Y →
        IsFusedMap (O.leftFusion D H) (O.leftFusion D (O.vacuum E₂))
          (ContinuousLinearMap.id ℂ _) a P →
        IsFusedMap (O.leftFusion D K) (O.leftFusion D (O.vacuum E₂))
          (ContinuousLinearMap.id ℂ _) b Q →
        IsVacuumPairing (O.verticalFusion (O.whiskerLeft D H) (O.whiskerLeft D K))
          (O.vacuumIso (O.comp D E₂)) (l.toCLM ∘L P) (l.toCLM ∘L Q) Z →
          Z ∘L f.toCLM = l.toCLM ∘L Y := by
  constructor
  · rintro ⟨hb, i, p, l', t, hi, hp, hl', ht, h⟩
    obtain rfl := hl.eq_left hl'
    refine ⟨hb, fun a b V Y P Q Z ha hb hV hY hP hQ hZ => ?_⟩
    obtain ⟨V₁, hV₁⟩ := exists_isVerticalMap (O.verticalFusion H K)
      (O.verticalFusion (O.vacuum E₂) (O.vacuum E₂)) ha.comp_right hb.comp_left
    obtain rfl : V = i.toCLM ∘L V₁ := hV.unique ((isVacuumPairing_of_isTopUnitMap hi).comp hV₁)
    obtain ⟨e, he, rfl⟩ := exists_iso_of_isTopUnitMap hi
    have hc : CommutesSecond (O.vertical H K).sector
      (O.vertical (O.vacuum E₂) (O.vacuum E₂)).sector V₁ :=
        commutesSecond_of_injective hp.second_linear
          (Function.LeftInverse.injective (Operations.toCLM_hom_inv e.symm)) hY.second_linear
    obtain ⟨X, hX⟩ := exists_isPairMap (O.leftFusion D (O.vertical H K))
      (O.leftFusion D (O.vertical (O.vacuum E₂) (O.vacuum E₂))) (commutesFirst_id _) hc
    have hX := isFusedMap_of_isPairMap (commutesFirst_id _) hc hX
    obtain rfl : Y = p ∘L X := hY.isPairMap.unique hY.first_linear (hp.comp hX).isPairMap
    obtain ⟨Z₁, hZ₁⟩ := exists_isVerticalMap
      (O.verticalFusion (O.whiskerLeft D H) (O.whiskerLeft D K)) (O.verticalFusion _ _)
      (a := P) (b := Q)
      (fun y => hP.isPairMap.comp_lower hP.first_linear (fun _ => rfl)
        (ha.comp_lower _ (show -(5 / 3 : ℝ) ≤ -(1 / 3) by norm_num)
          (show (1 : ℝ) ≤ 5 / 3 by norm_num)) _)
      fun x => hQ.isPairMap.comp_upper hQ.first_linear (fun _ => rfl)
        (hb.comp_upper _ (show -(5 / 3 : ℝ) ≤ -(1 / 3) by norm_num)
          (show (1 : ℝ) ≤ 5 / 3 by norm_num)) x
    exact (ht.comp_eq_iff hZ₁ hZ).1 (h a b V₁ X P Q Z₁ ha hb hV₁ hX hP hQ hZ₁)
  · rintro ⟨hb, h⟩
    obtain ⟨e', he'⟩ := Ω.exists_expansionLeft D E₂
    obtain rfl := hl.eq_left he'
    obtain ⟨e, he⟩ := O.exists_isTopUnit (O.vacuum E₂)
    obtain ⟨hu, hv⟩ := Ω.hom_boundary D E₂
    obtain ⟨t, ht⟩ := exists_isVacuumDoubling (he'.2 ▸ hu) (he'.2 ▸ hv)
    have hc : CommutesSecond _ _ e.hom.toCLM := fun n => (SectorHom.comm_second e.hom n).trans
      (congrArg (fun α : DefectHom ⟨B, C, E₂⟩ ⟨B, C, E₂⟩ =>
        (O.vacuum E₂).sector.secondBimodule.left (α.src.hom gluingInterval n) ∘L e.hom.toCLM) he.1)
    obtain ⟨p, hp⟩ := exists_isPairMap
      (O.leftFusion D (O.vertical (O.vacuum E₂) (O.vacuum E₂))) (O.leftFusion D (O.vacuum E₂))
      (commutesFirst_id _) hc
    have hp := isFusedMap_of_isPairMap (commutesFirst_id _) hc hp
    refine ⟨hb, e.hom, p, e'.hom, t, he, hp, hl, ht, fun a b V X P Q Z ha hb hV hX hP hQ hZ => ?_⟩
    obtain ⟨Z', hZ'⟩ := ht.exists_pairing hZ
    exact (ht.comp_eq_iff hZ hZ').2 (h a b _ _ P Q Z' ha hb
      ((isVacuumPairing_of_isTopUnitMap he).comp hV) (hp.comp hX) hP hQ hZ')

end FurtherTheory.ConformalNets

end
