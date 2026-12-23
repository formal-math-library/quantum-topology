/-
Whiskers of finite sets.
-/
import Canon.Lemmas.ConformalNet.Dual.SectorRelabel
import Canon.Lemmas.ConformalNet.Dual.VacuumUnique
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionPentagon
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalHalves
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Halves
import Canon.Lemmas.FurtherNotions.ConformalNets.FiniteSets

/-!
# Whiskers of finite sets

A finite set over two others, seen as a sector, has as its whiskers with a third set the fibre
products over the set of the middle net.

## Main results

* `FurtherNotions.ConformalNets.nonempty_whiskerRight_iso`,
  `FurtherNotions.ConformalNets.nonempty_whiskerLeft_iso`: whiskers are fibre products.
-/

open CategoryTheory VonNeumannAlgebra GroupVonNeumann ConformalNet FieldTheoryResults.ConformalNets
open BiInterval (standard isUpper_standard isLower_standard_reverse)

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {X Y Z S S' T : Type} [DecidableEq X] [Finite X] [DecidableEq Y] [Finite Y]
  [DecidableEq Z] [Finite Z] [DecidableEq S] [Finite S] [DecidableEq S'] [Finite S']
  [DecidableEq T] [Finite T] {W : Type} [Finite W]

/-- The fusion of two finite sets. -/
def setFusion (w : S → X) (k : S → Y) (v : T → Y) (l : T → Z) :
    BicolouredNet.Fusion (setDefect w k).net (setDefect v l).net (fibreDefect w k v l).net :=
  functionFusion (isPointDefect_setPoint w k) (isPointDefect_setPoint v l)
    isPointNet_constantPoint (fun _ => rfl) (fun _ => rfl) (isFibreProduct_subtype k v)
    (fun _ => rfl) fun _ => rfl

/-- A point of the fibre product lies over its components. -/
theorem isFusionPoint_fibrePoint (w : S → X) (k : S → Y) (v : T → Y) (l : T → Z) (r : Fibre k v) :
    IsFusionPoint (setFusion w k v l) (setPoint w k r.1.1) (setPoint v l r.1.2)
      (fibrePoint w k v l r) where
  left I x := value_restrictDefect _ I.leftPart x r
  right I y := value_restrictDefect _ I.rightPart y r

/-- A unitary between horizontal fusions over isomorphisms of the fused defects is an isomorphism of
sectors. -/
theorem nonempty_iso_of_isHorizontalFusion {A B C : FiniteNet} {D₁ E₁ : Defect A B}
    {D₂ E₂ : Defect B C} {F₁ F₂ F₁' F₂' : Defect A C}
    {φ : BicolouredNet.Fusion D₁.net D₂.net F₁.net} {ψ : BicolouredNet.Fusion E₁.net E₂.net F₂.net}
    {φ' : BicolouredNet.Fusion D₁.net D₂.net F₁'.net}
    {ψ' : BicolouredNet.Fusion E₁.net E₂.net F₂'.net} {H H' : Sector D₁.net E₁.net}
    {K K' : Sector D₂.net E₂.net} {L : DefectSector F₁ F₂} {L' : DefectSector F₁' F₂'}
    (h : Sector.IsHorizontalFusion φ ψ H K L.sector)
    (h' : Sector.IsHorizontalFusion φ' ψ' H' K' L'.sector)
    (hH : ∃ U : H.space ≃ₗᵢ[ℂ] H'.space,
      (∀ x v, U (H.upper _ isUpper_standard x v) = H'.upper _ isUpper_standard x (U v)) ∧
      ∀ x v, U (H.lower _ isLower_standard_reverse x v) =
        H'.lower _ isLower_standard_reverse x (U v))
    (hK : ∃ U : K.space ≃ₗᵢ[ℂ] K'.space,
      (∀ x v, U (K.upper _ isUpper_standard x v) = K'.upper _ isUpper_standard x (U v)) ∧
      ∀ x v, U (K.lower _ isLower_standard_reverse x v) =
        K'.lower _ isLower_standard_reverse x (U v)) :
    Nonempty ((⟨_, _, _, _, L⟩ : SectorObj) ≅ ⟨_, _, _, _, L'⟩) := by
  obtain ⟨U, hU, hU'⟩ := hH
  obtain ⟨V, hV, hV'⟩ := hK
  obtain ⟨α, hα, -⟩ := exists_fusedHom B.isConformal φ φ' (DefectIso.refl _)
    (DefectIso.refl _)
  obtain ⟨β, hβ, -⟩ := exists_fusedHom B.isConformal ψ ψ' (DefectIso.refl _)
    (DefectIso.refl _)
  obtain ⟨W, hl, hr⟩ := h.exists_unitary_relabel B.isConformal h' α (hα _).1 (hα _).2 β (hβ _).1
    (hβ _).2 U hU hU' V hV hV'
  obtain ⟨e, -⟩ := exists_sectorIso_of_halves
    (⟨α.hom, α.bijective, α.natural, α.natural_white, α.natural_black⟩ :
      DefectIsoOver (NetIso.id A.net) (NetIso.id C.net) F₁.net F₁'.net)
    (⟨β.hom, β.bijective, β.natural, β.natural_white, β.natural_black⟩ :
      DefectIsoOver (NetIso.id A.net) (NetIso.id C.net) F₂.net F₂'.net) W hl fun x v => by
        let back : BiInterval.Emb standard.reverse standard :=
          ⟨Interval.Emb.id _, 1, one_pos, fun _ _ => rfl⟩
        have hx : F₂.net.map standard.flip (F₂.net.map back x) = x :=
          (F₂.net.map_comp _ _ x).symm.trans (F₂.net.map_id _ x)
        rw [← hx]
        refine (hr (F₂.net.map back x) v).trans (congrArg
          (fun T : L'.sector.space →L[ℂ] L'.sector.space => T (W v)) ?_)
        show L'.sector.lower _ _ (F₂'.net.map standard.flip (β.hom _ _)) =
          L'.sector.lower _ _ (β.hom _ _)
        exact congrArg _ (β.natural _ _).symm
  exact ⟨e⟩

section Right

variable {w : S → X} {k : S → Y} {w' : S' → X} {k' : S' → Y} (p : W → S) (q : W → S')
  (hw : ∀ i, w (p i) = w' (q i)) (hk : ∀ i, k (p i) = k' (q i)) (v : T → Y) (l : T → Z)

/-- The fibre product of a set over two others with a third on their black side. -/
def rightFibre : DefectSector (fibreDefect w k v l) (fibreDefect w' k' v l) :=
  setSector (W := Fibre (fun i => k (p i)) v) (fun r => (⟨(p r.1.1, r.1.2), r.2⟩ : Fibre k v))
    (fun r => (⟨(q r.1.1, r.1.2), (hk r.1.1).symm.trans r.2⟩ : Fibre k' v)) (fun r => hw r.1.1)
    fun _ => rfl

/-- It is the horizontal fusion. -/
theorem isHorizontalFusion_rightFibre :
    Sector.IsHorizontalFusion (setFusion w k v l) (setFusion w' k' v l) (setSector p q hw hk).sector
      (pointSector (setPoint v l) (setPoint v l) (fun _ => rfl) fun _ => rfl)
      (rightFibre p q hw hk v l).sector :=
  isHorizontalFusion_pointSector (d₁ := fun i => setPoint w k (p i))
    (e₁ := fun i => setPoint w' k' (q i)) (d₂ := setPoint v l) (e₂ := setPoint v l)
    (j := fun i => k (p i)) (j' := v) (p := fun r : Fibre (fun i => k (p i)) v => r.1.1)
    (q := fun r => r.1.2) (f₁ := fun r => fibrePoint w k v l ⟨(p r.1.1, r.1.2), r.2⟩)
    (f₂ := fun r => fibrePoint w' k' v l ⟨(q r.1.1, r.1.2), (hk r.1.1).symm.trans r.2⟩)
    isPointNet_constantPoint (fun i => congrArg constantPoint (hw i))
    (fun i => congrArg constantPoint (hk i)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (isFibreProduct_subtype (fun i => k (p i)) v)
    (fun r => isFusionPoint_fibrePoint w k v l ⟨(p r.1.1, r.1.2), r.2⟩)
    (fun r => isFusionPoint_fibrePoint w' k' v l ⟨(q r.1.1, r.1.2), (hk r.1.1).symm.trans r.2⟩)
    (fun r => congrArg constantPoint (hw r.1.1)) fun _ => rfl

/-- **The right whisker of finite sets is the fibre product.** -/
theorem nonempty_whiskerRight_iso (O : Operations) :
    Nonempty ((⟨_, _, _, _, O.whiskerRight (setSector p q hw hk) (setDefect v l)⟩ : SectorObj) ≅
      ⟨_, _, _, _, rightFibre p q hw hk v l⟩) :=
  nonempty_iso_of_isHorizontalFusion
    (O.rightFusion (setSector p q hw hk)
      (setDefect v l)).isHorizontalFusionUnitary.isHorizontalFusion
    (isHorizontalFusion_rightFibre p q hw hk v l)
    ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩
    (Sector.IsVacuum.exists_unitary_halves ⟨_, _, (O.isBimoduleUnitary_vacuumIso (setDefect v l))⟩
      (isVacuum_pointSector (isPointDefect_setPoint v l)))

end Right

section Left

variable (w : S → X) (k : S → Y) {T' : Type} [DecidableEq T'] [Finite T'] {v : T → Y} {l : T → Z}
  {v' : T' → Y} {l' : T' → Z} (p : W → T) (q : W → T') (hv : ∀ i, v (p i) = v' (q i))
  (hl : ∀ i, l (p i) = l' (q i))

/-- The fibre product of a set over two others with a third on their white side. -/
def leftFibre : DefectSector (fibreDefect w k v l) (fibreDefect w k v' l') :=
  setSector (W := Fibre k fun i => v (p i)) (fun r => (⟨(r.1.1, p r.1.2), r.2⟩ : Fibre k v))
    (fun r => (⟨(r.1.1, q r.1.2), r.2.trans (hv r.1.2)⟩ : Fibre k v')) (fun _ => rfl)
    fun r => hl r.1.2

/-- It is the horizontal fusion. -/
theorem isHorizontalFusion_leftFibre :
    Sector.IsHorizontalFusion (setFusion w k v l) (setFusion w k v' l')
      (pointSector (setPoint w k) (setPoint w k) (fun _ => rfl) fun _ => rfl)
      (setSector p q hv hl).sector (leftFibre w k p q hv hl).sector :=
  isHorizontalFusion_pointSector (d₁ := setPoint w k) (e₁ := setPoint w k)
    (d₂ := fun i => setPoint v l (p i)) (e₂ := fun i => setPoint v' l' (q i)) (j := k)
    (j' := fun i => v (p i)) (p := fun r : Fibre k fun i => v (p i) => r.1.1)
    (q := fun r => r.1.2) (f₁ := fun r => fibrePoint w k v l ⟨(r.1.1, p r.1.2), r.2⟩)
    (f₂ := fun r => fibrePoint w k v' l' ⟨(r.1.1, q r.1.2), r.2.trans (hv r.1.2)⟩)
    isPointNet_constantPoint (fun _ => rfl) (fun _ => rfl)
    (fun i => congrArg constantPoint (hv i)) (fun i => congrArg constantPoint (hl i))
    (fun _ => rfl) (fun _ => rfl) (isFibreProduct_subtype k fun i => v (p i))
    (fun r => isFusionPoint_fibrePoint w k v l ⟨(r.1.1, p r.1.2), r.2⟩)
    (fun r => isFusionPoint_fibrePoint w k v' l' ⟨(r.1.1, q r.1.2), r.2.trans (hv r.1.2)⟩)
    (fun _ => rfl) fun r => congrArg constantPoint (hl r.1.2)

/-- **The left whisker of finite sets is the fibre product.** -/
theorem nonempty_whiskerLeft_iso (O : Operations) :
    Nonempty ((⟨_, _, _, _, O.whiskerLeft (setDefect w k) (setSector p q hv hl)⟩ : SectorObj) ≅
      ⟨_, _, _, _, leftFibre w k p q hv hl⟩) :=
  nonempty_iso_of_isHorizontalFusion
    (O.leftFusion (setDefect w k)
      (setSector p q hv hl)).isHorizontalFusionUnitary.isHorizontalFusion
    (isHorizontalFusion_leftFibre w k p q hv hl)
    (Sector.IsVacuum.exists_unitary_halves ⟨_, _, (O.isBimoduleUnitary_vacuumIso (setDefect w k))⟩
      (isVacuum_pointSector (isPointDefect_setPoint w k)))
    ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ => rfl, fun _ _ => rfl⟩

end Left

end FurtherNotions.ConformalNets
