/-
The dewhiskers and the half switches are natural over isomorphisms of nets and defects.
-/
import Canon.Lemmas.FurtherTheory.ConformalNets.InterchangeNatural

/-!
# The interchange maps over isomorphisms of defects

The morphisms of `CN^∼` and `CN_∼` lie over isomorphisms of nets and defects. Along the maps of
vacuum sectors of these isomorphisms, a morphism into a vacuum sector comes from one over the
identity. So the dewhiskers and the half switches, which are fixed by the morphisms over identities,
are natural in all of them.

## Main definitions

* `FurtherTheory.ConformalNets.IsVacuumMapOver`, `FurtherTheory.ConformalNets.IsFusedMapOver`,
  `FurtherTheory.ConformalNets.IsVerticalMapOver`: vacuum sectors and fusions on morphisms.

## Main results

* `FurtherTheory.ConformalNets.vacuumFusion_comp_fusedMap`: the `1 ⊠ 1` isomorphism is natural.
* `FurtherTheory.ConformalNets.IsRightDewhiskerMap.natural_over`,
  `FurtherTheory.ConformalNets.IsLeftDewhiskerMap.natural_over`: the dewhiskers are natural.
* `FurtherTheory.ConformalNets.IsFirstHalfSwitch.natural_over`,
  `FurtherTheory.ConformalNets.IsSecondHalfSwitch.natural_over`: the half switches are natural.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra
open FieldTheoryResults.ConformalNets Supplements.ConformalNets

noncomputable section

namespace FurtherTheory.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open BiInterval

variable (O : FieldTheoryResults.ConformalNets.Operations) {A B C A₁ B₁ C₁ : FiniteNet}
  {α : NetIso A.net A₁.net} {β : NetIso B.net B₁.net} {γ : NetIso C.net C₁.net}

/-- `v` is the map `H₀(ε)` of vacuum sectors of the isomorphism `ε` of defects. -/
abbrev IsVacuumMapOver {D : Defect A B} {D₁ : Defect A₁ B₁} (ε : DefectIsoOver α β D.net D₁.net)
    (v : (O.vacuum D).sector.space →L[ℂ] (O.vacuum D₁).sector.space) : Prop :=
  IsVacuumMap (X := (O.vacuum D).sector.toBimodule) (X' := (O.vacuum D₁).sector.toBimodule)
    (ε.hom standard) (O.vacuumIso D) (O.vacuumIso D₁) v

section Fusions

variable {D D' : BicolouredNet A.net B.net} {E E' : BicolouredNet B.net C.net}
  {F F' : BicolouredNet A.net C.net} {D₁ D₁' : BicolouredNet A₁.net B₁.net}
  {E₁ E₁' : BicolouredNet B₁.net C₁.net} {F₁ F₁' : BicolouredNet A₁.net C₁.net}
  {S : StandardForm (B.net.alg gluingInterval).alg}
  {S₁ : StandardForm (B₁.net.alg gluingInterval).alg} {φ : BicolouredNet.Fusion D E F}
  {φ' : BicolouredNet.Fusion D' E' F'} {φ₁ : BicolouredNet.Fusion D₁ E₁ F₁}
  {φ₁' : BicolouredNet.Fusion D₁' E₁' F₁'} {H : Sector D D'} {K : Sector E E'} {L : Sector F F'}
  {H₁ : Sector D₁ D₁'} {K₁ : Sector E₁ E₁'} {L₁ : Sector F₁ F₁'}

/-- `M` is the map `a ⊠ b` of horizontal fusions, over the isomorphism `β` of the middle nets. -/
abbrev IsFusedMapOver (β : NetIso B.net B₁.net) (c : HorizontalFusion S φ φ' H K L)
    (c₁ : HorizontalFusion S₁ φ₁ φ₁' H₁ K₁ L₁) (a : H.space →L[ℂ] H₁.space)
    (b : K.space →L[ℂ] K₁.space) (M : L.space →L[ℂ] L₁.space) : Prop :=
  IsConnesFusionMap (β.hom gluingInterval) c.product c.iso c₁.product c₁.iso a b M

end Fusions

section Vertical

variable {D E G : BicolouredNet A.net B.net} {D₁ E₁ G₁ : BicolouredNet A₁.net B₁.net}
  {S : StandardForm (E.alg standard).alg} {S₁ : StandardForm (E₁.alg standard).alg}
  {H : Sector D E} {K : Sector E G} {L : Sector D G} {H₁ : Sector D₁ E₁} {K₁ : Sector E₁ G₁}
  {L₁ : Sector D₁ G₁}

/-- `W` is the map `a ⊠ b` of vertical fusions, over the isomorphism `ε` of the middle defects. -/
abbrev IsVerticalMapOver (ε : DefectIsoOver α β E E₁) (c : VerticalFusion S H K L)
    (c₁ : VerticalFusion S₁ H₁ K₁ L₁) (a : H.space →L[ℂ] H₁.space) (b : K.space →L[ℂ] K₁.space)
    (W : L.space →L[ℂ] L₁.space) : Prop :=
  IsConnesFusionMap (ε.hom standard) c.product c.iso c₁.product c₁.iso a b W

end Vertical

variable {O}

section Square

variable {D₀ D₀' D D' : BicolouredNet A.net B.net} {E₀ E₀' E E' : BicolouredNet B.net C.net}
  {F₀ F₀' F F' : BicolouredNet A.net C.net} {D₁ D₁' D₂ D₂' : BicolouredNet A₁.net B₁.net}
  {E₁ E₁' E₂ E₂' : BicolouredNet B₁.net C₁.net} {F₁ F₁' F₂ F₂' : BicolouredNet A₁.net C₁.net}
  {S : StandardForm (B.net.alg gluingInterval).alg}
  {S₁ : StandardForm (B₁.net.alg gluingInterval).alg} {φ₀ : BicolouredNet.Fusion D₀ E₀ F₀}
  {φ₀' : BicolouredNet.Fusion D₀' E₀' F₀'} {φ : BicolouredNet.Fusion D E F}
  {φ' : BicolouredNet.Fusion D' E' F'} {φ₁ : BicolouredNet.Fusion D₁ E₁ F₁}
  {φ₁' : BicolouredNet.Fusion D₁' E₁' F₁'} {φ₂ : BicolouredNet.Fusion D₂ E₂ F₂}
  {φ₂' : BicolouredNet.Fusion D₂' E₂' F₂'} {H₀ : Sector D₀ D₀'} {K₀ : Sector E₀ E₀'}
  {L₀ : Sector F₀ F₀'} {H : Sector D D'} {K : Sector E E'} {L : Sector F F'}
  {H₁ : Sector D₁ D₁'} {K₁ : Sector E₁ E₁'} {L₁ : Sector F₁ F₁'} {H₂ : Sector D₂ D₂'}
  {K₂ : Sector E₂ E₂'} {L₂ : Sector F₂ F₂'} {c₀ : HorizontalFusion S φ₀ φ₀' H₀ K₀ L₀}
  {c : HorizontalFusion S φ φ' H K L} {c₁ : HorizontalFusion S₁ φ₁ φ₁' H₁ K₁ L₁}
  {c₂ : HorizontalFusion S₁ φ₂ φ₂' H₂ K₂ L₂}

/-- Commuting squares of maps of the two factors give a commuting square of their fusions. -/
theorem IsFusedMapOver.square {a : H₀.space →L[ℂ] H₁.space} {b : K₀.space →L[ℂ] K₁.space}
    {p : H₁.space →L[ℂ] H₂.space} {q : K₁.space →L[ℂ] K₂.space} {v : H.space →L[ℂ] H₂.space}
    {w : K.space →L[ℂ] K₂.space} {a' : H₀.space →L[ℂ] H.space} {b' : K₀.space →L[ℂ] K.space}
    {M N X M'} (hM : IsFusedMapOver β c₀ c₁ a b M) (hN : IsFusedMap c₁ c₂ p q N)
    (hX : IsFusedMapOver β c c₂ v w X) (hM' : IsFusedMap c₀ c a' b' M')
    (ea : p ∘L a = v ∘L a') (eb : q ∘L b = w ∘L b') : N ∘L M = X ∘L M' := by
  have h₁ : IsFusedMapOver β c₀ c₂ (p ∘L a) (q ∘L b) (N ∘L M) :=
    IsConnesFusionMap.comp hM ⟨_, hN⟩
  have h₂ : IsFusedMapOver β c₀ c₂ (v ∘L a') (w ∘L b') (X ∘L M') :=
    IsConnesFusionMap.comp ⟨_, hM'⟩ hX
  exact IsConnesFusionMap.unique (ea ▸ eb ▸ h₁) h₂

end Square

/-- **The `1 ⊠ 1` isomorphism is natural**: it carries the fusion of the maps of vacuum sectors of
two isomorphisms of defects to that of the fused isomorphism. -/
theorem vacuumFusion_comp_fusedMap (Ω : VacuumFusion O) {D : Defect A B} {D₁ : Defect A₁ B₁}
    {E : Defect B C} {E₁ : Defect B₁ C₁} {ε : DefectIsoOver α β D.net D₁.net}
    {δ : DefectIsoOver β γ E.net E₁.net}
    {κ : DefectIsoOver α γ (O.comp D E).net (O.comp D₁ E₁).net}
    (hκ : IsFusedIso (O.fusion D E) (O.fusion D₁ E₁) ε δ κ) {v w t X}
    (hv : IsVacuumMapOver O ε v) (hw : IsVacuumMapOver O δ w) (ht : IsVacuumMapOver O κ t)
    (hX : IsFusedMapOver β (O.horizontalFusion (O.vacuum D) (O.vacuum E))
      (O.horizontalFusion (O.vacuum D₁) (O.vacuum E₁)) v w X) :
    (Ω.hom D₁ E₁).toCLM ∘L X = t ∘L (Ω.hom D E).toCLM := by
  obtain ⟨K, rfl, -⟩ := exists_choices O
  obtain ⟨Ω', hΩ⟩ := exists_vacuumFusion K
  obtain rfl : Ω = Ω' := Subsingleton.elim _ _
  let d : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A₁, B₁, D₁⟩ := ⟨α, β, ε⟩
  let e : (⟨B, C, E⟩ : DefectObj) ⟶ ⟨B₁, C₁, E₁⟩ := ⟨β, γ, δ⟩
  obtain ⟨W', hc⟩ := K.respectsVacuumMaps (D := D) (D' := D₁) (E := E) (E' := E₁) d γ δ κ hκ
  obtain ⟨W, hX⟩ := hX
  obtain ⟨T, hT, hTp⟩ := K.exists_unitary_expandRight D E
  obtain ⟨T₁, hT₁, hTp₁⟩ := K.exists_unitary_expandRight D₁ E₁
  obtain rfl := hv.unique (K.op.isVacuumMap_vacuumFunctor d)
  obtain rfl := hw.unique (K.op.isVacuumMap_vacuumFunctor e)
  obtain rfl := ht.unique (K.op.isVacuumMap_vacuumFunctor
    (⟨α, γ, κ⟩ : (⟨A, C, K.op.comp D E⟩ : DefectObj) ⟶ ⟨A₁, C₁, K.op.comp D₁ E₁⟩))
  have hs : SectorHom.src (K.op.vacuumFunctor.map e) = β :=
    congrArg DefectHom.src (K.op.vacuumFunctor_map_boundary e).1
  obtain rfl : W = W' := hX.isCanonicalUnitary.unique (β.bijective _)
    ⟨fun x v => (hc.isCanonicalUnitary.1 x v).trans
      (congrArg (fun q : NetIso _ _ => (K.op.middle B₁).rep (q.hom gluingInterval x) (W' v)) hs),
      hc.isCanonicalUnitary.2⟩
  refine (K.op.horizontalFusion (K.op.vacuum D) (K.op.vacuum E)).ext_tmul fun ξ η => ?_
  obtain ⟨ξ', hξ⟩ := hX.exists_boundedVector ξ
  rw [hΩ, hΩ]
  refine (congrArg _ ((LinearIsometryEquiv.symm_apply_eq _).1 (hX.map_tmul ξ ξ' η hξ))).trans ?_
  refine ((hT₁ _).trans (hTp₁ ξ' _)).trans (Eq.trans ?_ (congrArg _ ((hT _).trans (hTp ξ η))).symm)
  exact ((LinearIsometryEquiv.symm_apply_eq _).1 (hc.map_tmul ξ ξ' η hξ)).symm

/-- The identity is the map of vacuum sectors of the identity. -/
theorem isVacuumMapOver_id (D : Defect A B) :
    IsVacuumMapOver O (DefectIsoOver.id D.net) (ContinuousLinearMap.id ℂ _) :=
  Operations.isVacuumValue (f := 𝟙 (⟨A, B, D⟩ : DefectObj)) (isCanonicalUnitary_id _) fun _ => rfl

/-- The identities induce the identity of a vertical fusion. -/
theorem IsVerticalMap.refl {A B : Net} {D E G : BicolouredNet A B}
    {S : StandardForm (E.alg standard).alg} {H : Sector D E} {K : Sector E G} {L : Sector D G}
    (c : VerticalFusion S H K L) :
    IsVerticalMap c c (ContinuousLinearMap.id ℂ _) (ContinuousLinearMap.id ℂ _)
      (ContinuousLinearMap.id ℂ _) :=
  isFusedOperator_of_linear (fun _ => rfl) (fun _ => rfl) fun _ _ η e =>
    (c.iso.symm_apply_apply _).trans (congrArg (fun z => c.product.tmul z η)
      (Subtype.ext (ContinuousLinearMap.ext fun v => (e v).symm)))

/-- The map of vacuum sectors of an isomorphism of defects has an inverse and is linear over the
isomorphism for all intervals. -/
theorem IsVacuumMapOver.exists_inverse {D : Defect A B} {D₁ : Defect A₁ B₁}
    {ε : DefectIsoOver α β D.net D₁.net} {v} (hv : IsVacuumMapOver O ε v) :
    ∃ v' : (O.vacuum D₁).sector.space →L[ℂ] (O.vacuum D).sector.space,
      (∀ x, v (v' x) = x) ∧ (∀ x, v' (v x) = x) ∧
        (∀ I hI x, v ∘L (O.vacuum D).sector.upper I hI x =
          (O.vacuum D₁).sector.upper I hI (ε.hom I x) ∘L v) ∧
        ∀ I hI x, v ∘L (O.vacuum D).sector.lower I hI x =
          (O.vacuum D₁).sector.lower I hI (ε.hom I x) ∘L v := by
  let d : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A₁, B₁, D₁⟩ := ⟨α, β, ε⟩
  obtain rfl := hv.unique (O.isVacuumMap_vacuumFunctor d)
  obtain ⟨hu, hl⟩ := O.vacuumFunctor_map_boundary d
  let e := O.vacuumFunctor.mapIso (asIso d)
  refine ⟨SectorHom.toCLM e.inv, Operations.toCLM_hom_inv e, Operations.toCLM_hom_inv e.symm,
    fun I hI x => ?_, fun I hI x => ?_⟩
  · exact (SectorHom.comm_upper (O.vacuumFunctor.map d) I hI x).trans
      (congrArg (fun q : DefectHom _ _ => (O.vacuum D₁).sector.upper I hI (q.iso.hom I x) ∘L
        SectorHom.toCLM (O.vacuumFunctor.map d)) hu)
  · exact (SectorHom.comm_lower (O.vacuumFunctor.map d) I hI x).trans
      (congrArg (fun q : DefectHom _ _ => (O.vacuum D₁).sector.lower I hI (q.iso.hom I x) ∘L
        SectorHom.toCLM (O.vacuumFunctor.map d)) hl)

/-- If `f` carries `h` to `s₁` and the invertible map `v` carries `s` to `s₁`, then `f`, followed by
the inverse of `v`, carries `h` to `s`. -/
theorem comp_inverse {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {v : X →L[ℂ] Y} {v' : Y →L[ℂ] X} (h₁ : ∀ y, v (v' y) = y) (h₂ : ∀ x, v' (v x) = x)
    {s : X →L[ℂ] X} {s₁ : Y →L[ℂ] Y} (hs : v ∘L s = s₁ ∘L v) {h : Z →L[ℂ] Z} {f : Z →L[ℂ] Y}
    (hf : f ∘L h = s₁ ∘L f) : (v' ∘L f) ∘L h = s ∘L v' ∘L f :=
  ContinuousLinearMap.ext fun z => (congrArg v' (DFunLike.congr_fun hf z)).trans <|
    (congrArg (fun y => v' (s₁ y)) (h₁ (f z)).symm).trans <|
      (congrArg v' (DFunLike.congr_fun hs (v' (f z))).symm).trans (h₂ _)

/-- A relaxed morphism over `ε` into a vacuum sector is one over the identity, followed by the map
of vacuum sectors of `ε`. -/
theorem IsUpperRelaxedMap.exists_lift {D D' : Defect A B} {D₁ D₁' : Defect A₁ B₁}
    {ε : DefectIsoOver α β D'.net D₁'.net} {H : DefectSector D D'} {H₁ : DefectSector D₁ D₁'}
    {a p v} (ha : IsUpperRelaxedMap ε H.sector H₁.sector a)
    (hp : IsUpperRelaxedMap (DefectIsoOver.id D₁'.net) H₁.sector (O.vacuum D₁').sector p)
    (hv : IsVacuumMapOver O ε v) :
    ∃ a', IsUpperRelaxedMap (DefectIsoOver.id D'.net) H.sector (O.vacuum D').sector a' ∧
      p ∘L a = v ∘L a' := by
  obtain ⟨v', hv₁, hv₂, -, hvl⟩ := hv.exists_inverse
  refine ⟨v' ∘L p ∘L a, fun x => comp_inverse hv₁ hv₂ (hvl _ _ x)
    (ContinuousLinearMap.ext fun y => ?_), ContinuousLinearMap.ext fun y => (hv₁ _).symm⟩
  exact (congrArg p (DFunLike.congr_fun (ha x) y)).trans
    (DFunLike.congr_fun (hp (ε.hom _ x)) (a y))

/-- A relaxed morphism over `δ` into a vacuum sector is one over the identity, followed by the map
of vacuum sectors of `δ`. -/
theorem IsLowerRelaxedMap.exists_lift {E E' : Defect A B} {E₁ E₁' : Defect A₁ B₁}
    {δ : DefectIsoOver α β E.net E₁.net} {K : DefectSector E E'} {K₁ : DefectSector E₁ E₁'} {b q w}
    (hb : IsLowerRelaxedMap δ K.sector K₁.sector b)
    (hq : IsLowerRelaxedMap (DefectIsoOver.id E₁.net) K₁.sector (O.vacuum E₁).sector q)
    (hw : IsVacuumMapOver O δ w) :
    ∃ b', IsLowerRelaxedMap (DefectIsoOver.id E.net) K.sector (O.vacuum E).sector b' ∧
      q ∘L b = w ∘L b' := by
  obtain ⟨w', hw₁, hw₂, hwu, -⟩ := hw.exists_inverse
  refine ⟨w' ∘L q ∘L b, fun x => comp_inverse hw₁ hw₂ (hwu _ _ x)
    (ContinuousLinearMap.ext fun y => ?_), ContinuousLinearMap.ext fun y => (hw₁ _).symm⟩
  exact (congrArg q (DFunLike.congr_fun (hb x) y)).trans
    (DFunLike.congr_fun (hq (δ.hom _ x)) (b y))

/-- The maps of vacuum sectors of two isomorphisms of defects have a fusion. -/
theorem IsVacuumMapOver.exists_fusedMap {D : Defect A B} {D₁ : Defect A₁ B₁} {E : Defect B C}
    {E₁ : Defect B₁ C₁} {ε : DefectIsoOver α β D.net D₁.net} {δ : DefectIsoOver β γ E.net E₁.net}
    {v w} (hv : IsVacuumMapOver O ε v) (hw : IsVacuumMapOver O δ w) :
    ∃ X, IsFusedMapOver β (O.horizontalFusion (O.vacuum D) (O.vacuum E))
      (O.horizontalFusion (O.vacuum D₁) (O.vacuum E₁)) v w X := by
  let d : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A₁, B₁, D₁⟩ := ⟨α, β, ε⟩
  let e : (⟨B, C, E⟩ : DefectObj) ⟶ ⟨B₁, C₁, E₁⟩ := ⟨β, γ, δ⟩
  obtain rfl := hv.unique (O.isVacuumMap_vacuumFunctor d)
  obtain rfl := hw.unique (O.isVacuumMap_vacuumFunctor e)
  obtain ⟨W, hW⟩ := exists_isCanonicalUnitary (O.middle B) (O.middle B₁) (β.hom gluingInterval)
    (β.bijective _)
  let V := (O.horizontalFusion (O.vacuum D) (O.vacuum E)).iso
  let V₁ := (O.horizontalFusion (O.vacuum D₁) (O.vacuum E₁)).iso
  obtain ⟨X, hX⟩ := exists_isFusedOperator (W := W)
    (O.horizontalFusion (O.vacuum D) (O.vacuum E)).product
    (O.horizontalFusion (O.vacuum D₁) (O.vacuum E₁)).product (ε.hom standard.leftPart)
    (δ.hom standard.rightPart) (β.bijective _) hW
    (SectorHom.comm_first (O.vacuumFunctor.map d) β
      (congrArg DefectHom.tgt (O.vacuumFunctor_map_boundary d).1))
    fun n => (SectorHom.comm_second (O.vacuumFunctor.map e) n).trans
      (congrArg (fun q : DefectHom _ _ => (O.vacuum E₁).sector.secondBimodule.left
        (q.src.hom gluingInterval n) ∘L SectorHom.toCLM (O.vacuumFunctor.map e))
          (O.vacuumFunctor_map_boundary e).1)
  refine ⟨(V₁ : _ →L[ℂ] (O.horizontal (O.vacuum D₁) (O.vacuum E₁)).sector.space) ∘L X ∘L
    (V.symm : (O.horizontal (O.vacuum D) (O.vacuum E)).sector.space →L[ℂ] _), W, ?_⟩
  convert hX using 1
  refine ContinuousLinearMap.ext fun z => ?_
  show V₁.symm (V₁ (X (V.symm (V z)))) = X z
  rw [V₁.symm_apply_apply, V.symm_apply_apply]

section Pairing

variable {D G : BicolouredNet A.net B.net} {D₁ G₁ : BicolouredNet A₁.net B₁.net} {F : Defect A B}
  {F₁ : Defect A₁ B₁} {H : Sector D F.net} {K : Sector F.net G} {L : Sector D G}
  {H₁ : Sector D₁ F₁.net} {K₁ : Sector F₁.net G₁} {L₁ : Sector D₁ G₁}
  {c : VerticalFusion (O.standard F) H K L} {c₁ : VerticalFusion (O.standard F₁) H₁ K₁ L₁}

/-- Maps of the two rows that carry morphisms into vacuum sectors to each other, over the map `t` of
vacuum sectors, carry their pairings to each other. -/
theorem IsVerticalMapOver.pairing {κ : DefectIsoOver α β F.net F₁.net} {t}
    {P : H.space →L[ℂ] H₁.space} {Q : K.space →L[ℂ] K₁.space} {W a b Z a₁ b₁ Z₁}
    (hW : IsVerticalMapOver κ c c₁ P Q W) (ht : IsVacuumMapOver O κ t)
    (h : IsVacuumPairing c (O.vacuumIso F) a b Z)
    (h₁ : IsVacuumPairing c₁ (O.vacuumIso F₁) a₁ b₁ Z₁) (ea : a₁ ∘L P = t ∘L a)
    (eb : b₁ ∘L Q = t ∘L b) : Z₁ ∘L W = t ∘L Z := by
  obtain ⟨U, hU⟩ := hW
  obtain ⟨U', hU', htU⟩ := ht.exists_isCanonicalUnitary
  obtain rfl := hU.isCanonicalUnitary.unique hU.bijective hU'
  refine c.ext_tmul fun ξ η => ?_
  obtain ⟨ξ', hξ⟩ := hU.exists_boundedVector ξ
  have e : (O.vacuumIso F₁).symm (b₁ (Q η)) = U ((O.vacuumIso F).symm (b η)) :=
    (O.vacuumIso F₁).symm_apply_eq.2 ((DFunLike.congr_fun eb η).trans
      ((congrArg t ((O.vacuumIso F).apply_symm_apply (b η)).symm).trans (htU _)))
  refine (congrArg Z₁ (c₁.iso.symm_apply_eq.1 (hU.map_tmul ξ ξ' η hξ))).trans
    ((h₁ ξ' (Q η)).trans ?_)
  refine (congrArg (fun x => a₁ (ξ'.1 x)) e).trans ((congrArg a₁ (hξ _)).trans ?_)
  exact (DFunLike.congr_fun ea _).trans (congrArg t (h ξ η)).symm

end Pairing

/-- **The right dewhisker is natural** in the morphisms of `CN^∼` and `CN_∼` and in isomorphisms of
the whiskered defect. -/
theorem IsRightDewhiskerMap.natural_over {Ω : VacuumFusion O} {D₁ D₂ D₃ : Defect A B}
    {E : Defect B C} {D₁' D₂' D₃' : Defect A₁ B₁} {E' : Defect B₁ C₁} {H : DefectSector D₁ D₂}
    {K : DefectSector D₂ D₃} {H' : DefectSector D₁' D₂'} {K' : DefectSector D₂' D₃'} {f f'}
    (hf : IsRightDewhiskerMap O Ω H K E f) (hf' : IsRightDewhiskerMap O Ω H' K' E' f')
    {ε : DefectIsoOver α β D₂.net D₂'.net} {δ : DefectIsoOver β γ E.net E'.net}
    {κ : DefectIsoOver α γ (O.comp D₂ E).net (O.comp D₂' E').net}
    (hκ : IsFusedIso (O.fusion D₂ E) (O.fusion D₂' E') ε δ κ) {a b w V Y P Q W}
    (ha : IsUpperRelaxedMap ε H.sector H'.sector a) (hb : IsLowerRelaxedMap ε K.sector K'.sector b)
    (hw : IsVacuumMapOver O δ w)
    (hV : IsVerticalMapOver ε (O.verticalFusion H K) (O.verticalFusion H' K') a b V)
    (hY : IsFusedMapOver β (O.rightFusion (O.vertical H K) E) (O.rightFusion (O.vertical H' K') E')
      V w Y)
    (hP : IsFusedMapOver β (O.rightFusion H E) (O.rightFusion H' E') a w P)
    (hQ : IsFusedMapOver β (O.rightFusion K E) (O.rightFusion K' E') b w Q)
    (hW : IsVerticalMapOver κ (O.verticalFusion (O.whiskerRight H E) (O.whiskerRight K E))
      (O.verticalFusion (O.whiskerRight H' E') (O.whiskerRight K' E')) P Q W) :
    W ∘L f.toCLM = f'.toCLM ∘L Y := by
  obtain ⟨-, hf⟩ := isRightDewhiskerMap_iff.1 hf
  obtain ⟨-, hf'⟩ := isRightDewhiskerMap_iff.1 hf'
  let r := Ω.hom D₂ E
  let r' := Ω.hom D₂' E'
  have hu := (Ω.hom_boundary D₂ E).1
  have hu' := (Ω.hom_boundary D₂' E').1
  have hr' := Ω.norm_hom D₂' E'
  -- the maps of vacuum sectors
  let k : (⟨A, C, O.comp D₂ E⟩ : DefectObj) ⟶ ⟨A₁, C₁, O.comp D₂' E'⟩ := ⟨α, γ, κ⟩
  let t := SectorHom.toCLM (O.vacuumFunctor.map k)
  have ht : IsVacuumMapOver O κ t := O.isVacuumMap_vacuumFunctor k
  let d : (⟨A, B, D₂⟩ : DefectObj) ⟶ ⟨A₁, B₁, D₂'⟩ := ⟨α, β, ε⟩
  let v := SectorHom.toCLM (O.vacuumFunctor.map d)
  have hv : IsVacuumMapOver O ε v := O.isVacuumMap_vacuumFunctor d
  obtain ⟨X, hX⟩ := hv.exists_fusedMap hw
  have key : r'.toCLM ∘L X = t ∘L r.toCLM := vacuumFusion_comp_fusedMap _ hκ hv hw ht hX
  -- relaxed morphisms into vacuum sectors
  have huD := O.isBimoduleUnitary_vacuumIso D₂
  have huD' := O.isBimoduleUnitary_vacuumIso D₂'
  obtain ⟨ι, p, hp, hpr⟩ := exists_resolution_upperRelaxed H'.sector
    (isVacuum_vacuum (O := O) D₂') A₁.isConformal B₁.isConformal D₂'.isDefect
  obtain ⟨ι', q, hq, hqr⟩ := exists_resolution_lowerRelaxed K'.sector
    (isVacuum_vacuum (O := O) D₂') A₁.isConformal B₁.isConformal D₂'.isDefect
  obtain ⟨T', hT', -⟩ := exists_isSlice_resolution (c := O.verticalFusion H' K') huD'
    fun j => (hqr j).isBlackEndMap.comp_upper
  obtain ⟨P', hP', hPres⟩ := exists_isPairMap_resolution (O.rightFusion H' E')
    (O.rightFusion (O.vacuum D₂') E') (T := p)
    (T' := fun _ : Unit => ContinuousLinearMap.id ℂ _) (fun i => (hpr i).commutesFirst)
    fun _ _ => rfl
  obtain ⟨Q', hQ', hQres⟩ := exists_isPairMap_resolution (O.rightFusion K' E')
    (O.rightFusion (O.vacuum D₂') E') (T := q)
    (T' := fun _ : Unit => ContinuousLinearMap.id ℂ _)
    (fun j => (hqr j).isBlackEndMap.commutesFirst) fun _ _ => rfl
  have hone := isResolution_id (O.vacuum E').sector.space
  obtain ⟨S', hS', hSres⟩ := exists_isSlice_resolution
    (c := O.verticalFusion (O.whiskerRight H' E') (O.whiskerRight K' E'))
    (T := fun j => r'.toCLM ∘L Q' j) (O.isBimoduleUnitary_vacuumIso (O.comp D₂' E')) fun j x => by
      rw [ContinuousLinearMap.comp_assoc, (hQ' j).comp_upper (hqr j.1).isBlackEndMap.commutesFirst
        (hqr j.1).isBlackEndMap.comp_leftPart (fun _ => rfl) x, ← ContinuousLinearMap.comp_assoc,
        comp_upper_of_map_eq_id hu' _ isUpper_standard x, ContinuousLinearMap.comp_assoc]
  refine ContinuousLinearMap.ext fun z => (hSres ((hQres hq hone).comp_isometry _ hr')).ext
    fun j => (hPres hp hone).ext fun i => injective_of_norm hr' ?_
  obtain ⟨a', ha', eva⟩ := ha.exists_lift (hpr i.1) hv
  obtain ⟨b', hb', evb⟩ := hb.exists_lift (hqr j.1) hv
  -- the two rows on top of each other
  obtain ⟨T, hT⟩ := exists_isSlice (c := O.verticalFusion H K) huD hb'.isBlackEndMap.comp_upper
  have eV := hV.pairing hv (isVacuumPairing_of_isSlice hT) (isVacuumPairing_of_isSlice (hT' j.1))
    eva evb
  have hc : CommutesFirst (O.vertical H K).sector (O.vacuum D₂).sector (a' ∘L T) :=
    ha'.commutesFirst.comp fun y => hT.comp_blackEnd B.isConformal huD isUpper_toBlackEnd_standard
      hb'.isBlackEndMap (B.net.map toGluingBlack y)
  have hc' : CommutesFirst (O.vertical H' K').sector (O.vacuum D₂').sector (p i.1 ∘L T' j.1) :=
    (hpr i.1).commutesFirst.comp fun y => (hT' j.1).comp_blackEnd B₁.isConformal huD'
      isUpper_toBlackEnd_standard (hqr j.1).isBlackEndMap (B₁.net.map toGluingBlack y)
  obtain ⟨Y₀, hY₀⟩ := exists_isPairMap (O.rightFusion (O.vertical H K) E)
    (O.rightFusion (O.vacuum D₂) E) hc (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  obtain ⟨Y₁, hY₁⟩ := exists_isPairMap (O.rightFusion (O.vertical H' K') E')
    (O.rightFusion (O.vacuum D₂') E') hc' (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  have hY₀ := isFusedMap_of_isPairMap hc (fun _ => rfl) hY₀
  have hY₁ := isFusedMap_of_isPairMap hc' (fun _ => rfl) hY₁
  have eY := hY.square hY₁ hX hY₀ eV rfl
  -- the whiskered rows
  obtain ⟨P₀, hP₀⟩ := exists_isPairMap (O.rightFusion H E) (O.rightFusion (O.vacuum D₂) E)
    ha'.commutesFirst (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  obtain ⟨Q₀, hQ₀⟩ := exists_isPairMap (O.rightFusion K E) (O.rightFusion (O.vacuum D₂) E)
    hb'.isBlackEndMap.commutesFirst (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  obtain ⟨S, hS⟩ := exists_isSlice
    (c := O.verticalFusion (O.whiskerRight H E) (O.whiskerRight K E)) (T := r.toCLM ∘L Q₀)
    (O.isBimoduleUnitary_vacuumIso (O.comp D₂ E)) fun x => by
      rw [ContinuousLinearMap.comp_assoc, hQ₀.comp_upper hb'.isBlackEndMap.commutesFirst
        hb'.isBlackEndMap.comp_leftPart (fun _ => rfl) x, ← ContinuousLinearMap.comp_assoc,
        comp_upper_of_map_eq_id hu _ isUpper_standard x, ContinuousLinearMap.comp_assoc]
  have hP₀ := isFusedMap_of_isPairMap ha'.commutesFirst (fun _ => rfl) hP₀
  have hQ₀ := isFusedMap_of_isPairMap hb'.isBlackEndMap.commutesFirst (fun _ => rfl) hQ₀
  have hP₁ := isFusedMap_of_isPairMap (hpr i.1).commutesFirst (fun _ => rfl) (hP' i)
  have hQ₁ := isFusedMap_of_isPairMap (hqr j.1).isBlackEndMap.commutesFirst (fun _ => rfl) (hQ' j)
  have eP := hP.square hP₁ hX hP₀ eva rfl
  have eQ := hQ.square hQ₁ hX hQ₀ evb rfl
  have hZ := isVacuumPairing_of_isSlice (a := r.toCLM ∘L P₀) hS
  have hZ' := isVacuumPairing_of_isSlice (a := r'.toCLM ∘L P' i) (hS' j)
  have eZ := hW.pairing ht hZ hZ'
    (ContinuousLinearMap.ext fun y => (congrArg r'.toCLM (DFunLike.congr_fun eP y)).trans
      (DFunLike.congr_fun key (P₀ y)))
    (ContinuousLinearMap.ext fun y => (congrArg r'.toCLM (DFunLike.congr_fun eQ y)).trans
      (DFunLike.congr_fun key (Q₀ y)))
  have e := hf a' b' _ _ _ _ _ ha' hb' (isVacuumPairing_of_isSlice hT) hY₀ hP₀ hQ₀ hZ
  have e' := hf' (p i.1) (q j.1) _ _ _ _ _ (hpr i.1) (hqr j.1)
    (isVacuumPairing_of_isSlice (hT' j.1)) hY₁ hP₁ hQ₁ hZ'
  exact (DFunLike.congr_fun eZ _).trans <| (congrArg t (DFunLike.congr_fun e z)).trans <|
    (DFunLike.congr_fun key _).symm.trans <|
      (congrArg r'.toCLM (DFunLike.congr_fun eY z)).symm.trans (DFunLike.congr_fun e' (Y z)).symm

/-- **The left dewhisker is natural** in the morphisms of `CN^∼` and `CN_∼` and in isomorphisms of
the whiskered defect. -/
theorem IsLeftDewhiskerMap.natural_over {Ω : VacuumFusion O} {D : Defect A B}
    {E₁ E₂ E₃ : Defect B C} {D' : Defect A₁ B₁} {E₁' E₂' E₃' : Defect B₁ C₁}
    {H : DefectSector E₁ E₂} {K : DefectSector E₂ E₃} {H' : DefectSector E₁' E₂'}
    {K' : DefectSector E₂' E₃'} {f f'} (hf : IsLeftDewhiskerMap O Ω D H K f)
    (hf' : IsLeftDewhiskerMap O Ω D' H' K' f') {δ : DefectIsoOver α β D.net D'.net}
    {ε : DefectIsoOver β γ E₂.net E₂'.net}
    {κ : DefectIsoOver α γ (O.comp D E₂).net (O.comp D' E₂').net}
    (hκ : IsFusedIso (O.fusion D E₂) (O.fusion D' E₂') δ ε κ) {a b w V Y P Q W}
    (ha : IsUpperRelaxedMap ε H.sector H'.sector a) (hb : IsLowerRelaxedMap ε K.sector K'.sector b)
    (hw : IsVacuumMapOver O δ w)
    (hV : IsVerticalMapOver ε (O.verticalFusion H K) (O.verticalFusion H' K') a b V)
    (hY : IsFusedMapOver β (O.leftFusion D (O.vertical H K)) (O.leftFusion D' (O.vertical H' K'))
      w V Y)
    (hP : IsFusedMapOver β (O.leftFusion D H) (O.leftFusion D' H') w a P)
    (hQ : IsFusedMapOver β (O.leftFusion D K) (O.leftFusion D' K') w b Q)
    (hW : IsVerticalMapOver κ (O.verticalFusion (O.whiskerLeft D H) (O.whiskerLeft D K))
      (O.verticalFusion (O.whiskerLeft D' H') (O.whiskerLeft D' K')) P Q W) :
    W ∘L f.toCLM = f'.toCLM ∘L Y := by
  obtain ⟨-, hf⟩ := (isLeftDewhiskerMap_iff ⟨rfl, rfl⟩).1 hf
  obtain ⟨-, hf'⟩ := (isLeftDewhiskerMap_iff ⟨rfl, rfl⟩).1 hf'
  let r := Ω.hom D E₂
  let r' := Ω.hom D' E₂'
  have hu := (Ω.hom_boundary D E₂).1
  have hu' := (Ω.hom_boundary D' E₂').1
  have hr' := Ω.norm_hom D' E₂'
  -- the maps of vacuum sectors
  let k : (⟨A, C, O.comp D E₂⟩ : DefectObj) ⟶ ⟨A₁, C₁, O.comp D' E₂'⟩ := ⟨α, γ, κ⟩
  let t := SectorHom.toCLM (O.vacuumFunctor.map k)
  have ht : IsVacuumMapOver O κ t := O.isVacuumMap_vacuumFunctor k
  let e : (⟨B, C, E₂⟩ : DefectObj) ⟶ ⟨B₁, C₁, E₂'⟩ := ⟨β, γ, ε⟩
  let v := SectorHom.toCLM (O.vacuumFunctor.map e)
  have hv : IsVacuumMapOver O ε v := O.isVacuumMap_vacuumFunctor e
  obtain ⟨X, hX⟩ := hw.exists_fusedMap hv
  have key : r'.toCLM ∘L X = t ∘L r.toCLM := vacuumFusion_comp_fusedMap _ hκ hw hv ht hX
  -- relaxed morphisms into vacuum sectors
  have huE := O.isBimoduleUnitary_vacuumIso E₂
  have huE' := O.isBimoduleUnitary_vacuumIso E₂'
  obtain ⟨ι, p, hp, hpr⟩ := exists_resolution_upperRelaxed H'.sector
    (isVacuum_vacuum (O := O) E₂') B₁.isConformal C₁.isConformal E₂'.isDefect
  obtain ⟨ι', q, hq, hqr⟩ := exists_resolution_lowerRelaxed K'.sector
    (isVacuum_vacuum (O := O) E₂') B₁.isConformal C₁.isConformal E₂'.isDefect
  obtain ⟨T', hT', -⟩ := exists_isSlice_resolution (c := O.verticalFusion H' K') huE'
    fun j => (hqr j).isBlackEndMap.comp_upper
  obtain ⟨P', hP', hPres⟩ := exists_isPairMap_resolution (O.leftFusion D' H')
    (O.leftFusion D' (O.vacuum E₂')) (T := fun _ : Unit => ContinuousLinearMap.id ℂ _) (T' := p)
    (fun _ => commutesFirst_id _) fun i => (hpr i).commutesSecond
  obtain ⟨Q', hQ', hQres⟩ := exists_isPairMap_resolution (O.leftFusion D' K')
    (O.leftFusion D' (O.vacuum E₂')) (T := fun _ : Unit => ContinuousLinearMap.id ℂ _) (T' := q)
    (fun _ => commutesFirst_id _) fun j => (hqr j).isWhiteEndMap.commutesSecond
  have hone := isResolution_id (O.vacuum D').sector.space
  obtain ⟨S', hS', hSres⟩ := exists_isSlice_resolution
    (c := O.verticalFusion (O.whiskerLeft D' H') (O.whiskerLeft D' K'))
    (T := fun j => r'.toCLM ∘L Q' j) (O.isBimoduleUnitary_vacuumIso (O.comp D' E₂')) fun j x => by
      rw [ContinuousLinearMap.comp_assoc, (hQ' j).comp_upper (commutesFirst_id _) (fun _ => rfl)
        (hqr j.2).isWhiteEndMap.comp_rightPart x, ← ContinuousLinearMap.comp_assoc,
        comp_upper_of_map_eq_id hu' _ isUpper_standard x, ContinuousLinearMap.comp_assoc]
  refine ContinuousLinearMap.ext fun z => (hSres ((hQres hone hq).comp_isometry _ hr')).ext
    fun j => (hPres hone hp).ext fun i => injective_of_norm hr' ?_
  obtain ⟨a', ha', eva⟩ := ha.exists_lift (hpr i.2) hv
  obtain ⟨b', hb', evb⟩ := hb.exists_lift (hqr j.2) hv
  -- the two rows on top of each other
  obtain ⟨T, hT⟩ := exists_isSlice (c := O.verticalFusion H K) huE hb'.isBlackEndMap.comp_upper
  have eV := hV.pairing hv (isVacuumPairing_of_isSlice hT) (isVacuumPairing_of_isSlice (hT' j.2))
    eva evb
  have hTc : CommutesSecond (O.vertical H K).sector H.sector T := fun y =>
    hT.comp_whiteEnd B.isConformal huE isUpper_toWhiteEnd_standard hb'.isWhiteEndMap
      (B.net.map toGluingWhite y)
  have hTc' : CommutesSecond (O.vertical H' K').sector H'.sector (T' j.2) := fun y =>
    (hT' j.2).comp_whiteEnd B₁.isConformal huE' isUpper_toWhiteEnd_standard
      (hqr j.2).isWhiteEndMap (B₁.net.map toGluingWhite y)
  have hc : CommutesSecond (O.vertical H K).sector (O.vacuum E₂).sector (a' ∘L T) := fun y =>
    ContinuousLinearMap.ext fun x => (congrArg a' (DFunLike.congr_fun (hTc y) x)).trans
      (DFunLike.congr_fun (ha'.commutesSecond y) (T x))
  have hc' : CommutesSecond (O.vertical H' K').sector (O.vacuum E₂').sector (p i.2 ∘L T' j.2) :=
    fun y => ContinuousLinearMap.ext fun x =>
      (congrArg (p i.2) (DFunLike.congr_fun (hTc' y) x)).trans
        (DFunLike.congr_fun ((hpr i.2).commutesSecond y) (T' j.2 x))
  obtain ⟨Y₀, hY₀⟩ := exists_isPairMap (O.leftFusion D (O.vertical H K))
    (O.leftFusion D (O.vacuum E₂)) (commutesFirst_id _) hc
  obtain ⟨Y₁, hY₁⟩ := exists_isPairMap (O.leftFusion D' (O.vertical H' K'))
    (O.leftFusion D' (O.vacuum E₂')) (commutesFirst_id _) hc'
  have hY₀ := isFusedMap_of_isPairMap (commutesFirst_id _) hc hY₀
  have hY₁ := isFusedMap_of_isPairMap (commutesFirst_id _) hc' hY₁
  have eY := hY.square hY₁ hX hY₀ rfl eV
  -- the whiskered rows
  obtain ⟨P₀, hP₀⟩ := exists_isPairMap (O.leftFusion D H) (O.leftFusion D (O.vacuum E₂))
    (commutesFirst_id _) ha'.commutesSecond
  obtain ⟨Q₀, hQ₀⟩ := exists_isPairMap (O.leftFusion D K) (O.leftFusion D (O.vacuum E₂))
    (commutesFirst_id _) hb'.isWhiteEndMap.commutesSecond
  obtain ⟨S, hS⟩ := exists_isSlice
    (c := O.verticalFusion (O.whiskerLeft D H) (O.whiskerLeft D K)) (T := r.toCLM ∘L Q₀)
    (O.isBimoduleUnitary_vacuumIso (O.comp D E₂)) fun x => by
      rw [ContinuousLinearMap.comp_assoc, hQ₀.comp_upper (commutesFirst_id _) (fun _ => rfl)
        hb'.isWhiteEndMap.comp_rightPart x, ← ContinuousLinearMap.comp_assoc,
        comp_upper_of_map_eq_id hu _ isUpper_standard x, ContinuousLinearMap.comp_assoc]
  have hP₀ := isFusedMap_of_isPairMap (commutesFirst_id _) ha'.commutesSecond hP₀
  have hQ₀ := isFusedMap_of_isPairMap (commutesFirst_id _) hb'.isWhiteEndMap.commutesSecond hQ₀
  have hP₁ := isFusedMap_of_isPairMap (commutesFirst_id _) (hpr i.2).commutesSecond (hP' i)
  have hQ₁ := isFusedMap_of_isPairMap (commutesFirst_id _)
    (hqr j.2).isWhiteEndMap.commutesSecond (hQ' j)
  have eP := hP.square hP₁ hX hP₀ rfl eva
  have eQ := hQ.square hQ₁ hX hQ₀ rfl evb
  have hZ := isVacuumPairing_of_isSlice (a := r.toCLM ∘L P₀) hS
  have hZ' := isVacuumPairing_of_isSlice (a := r'.toCLM ∘L P' i) (hS' j)
  have eZ := hW.pairing ht hZ hZ'
    (ContinuousLinearMap.ext fun y => (congrArg r'.toCLM (DFunLike.congr_fun eP y)).trans
      (DFunLike.congr_fun key (P₀ y)))
    (ContinuousLinearMap.ext fun y => (congrArg r'.toCLM (DFunLike.congr_fun eQ y)).trans
      (DFunLike.congr_fun key (Q₀ y)))
  have e := hf a' b' _ _ _ _ _ ha' hb' (isVacuumPairing_of_isSlice hT) hY₀ hP₀ hQ₀ hZ
  have e' := hf' (p i.2) (q j.2) _ _ _ _ _ (hpr i.2) (hqr j.2)
    (isVacuumPairing_of_isSlice (hT' j.2)) hY₁ hP₁ hQ₁ hZ'
  exact (DFunLike.congr_fun eZ _).trans <| (congrArg t (DFunLike.congr_fun e z)).trans <|
    (DFunLike.congr_fun key _).symm.trans <|
      (congrArg r'.toCLM (DFunLike.congr_fun eY z)).symm.trans (DFunLike.congr_fun e' (Y z)).symm

section Switch

variable {D D' : Defect A B} {E E' : Defect B C} {D₁ D₁' : Defect A₁ B₁} {E₁ E₁' : Defect B₁ C₁}
  {H : DefectSector D D'} {K : DefectSector E E'} {H₁ : DefectSector D₁ D₁'}
  {K₁ : DefectSector E₁ E₁'} {Y : DefectSector (O.comp D E) (O.comp D' E')}
  {Y₁ : DefectSector (O.comp D₁ E₁) (O.comp D₁' E₁')}
  {c : HorizontalFusion (O.middle B) (O.fusion D E) (O.fusion D' E') H.sector K.sector Y.sector}
  {c₁ : HorizontalFusion (O.middle B₁) (O.fusion D₁ E₁) (O.fusion D₁' E₁') H₁.sector K₁.sector
    Y₁.sector} {r l r₁ l₁ σ σ₁}

/-- **The first half switch is natural** in the morphisms of `CN^∼` and `CN_∼`. -/
theorem IsFirstHalfSwitch.natural_over (h : IsFirstHalfSwitch O H K r l c σ)
    (h₁ : IsFirstHalfSwitch O H₁ K₁ r₁ l₁ c₁ σ₁) {ε : DefectIsoOver α β D'.net D₁'.net}
    {δ : DefectIsoOver β γ E.net E₁.net}
    {κ : DefectIsoOver α γ (O.comp D' E).net (O.comp D₁' E₁).net}
    (hκ : IsFusedIso (O.fusion D' E) (O.fusion D₁' E₁) ε δ κ) {a b v w P Q M W}
    (ha : IsUpperRelaxedMap ε H.sector H₁.sector a) (hb : IsLowerRelaxedMap δ K.sector K₁.sector b)
    (hv : IsVacuumMapOver O ε v) (hw : IsVacuumMapOver O δ w)
    (hP : IsFusedMapOver β (O.rightFusion H E) (O.rightFusion H₁ E₁) a w P)
    (hQ : IsFusedMapOver β (O.leftFusion D' K) (O.leftFusion D₁' K₁) v b Q)
    (hM : IsFusedMapOver β c c₁ a b M)
    (hW : IsVerticalMapOver κ (O.verticalFusion (O.whiskerRight H E) (O.whiskerLeft D' K))
      (O.verticalFusion (O.whiskerRight H₁ E₁) (O.whiskerLeft D₁' K₁)) P Q W) :
    M ∘L σ.hom.toCLM = σ₁.hom.toCLM ∘L W := by
  obtain ⟨⟨rfl, rfl⟩, -, h⟩ := h
  obtain ⟨⟨rfl, rfl⟩, -, h₁⟩ := h₁
  let r := (vacuumFusion O).hom D' E
  let r₁ := (vacuumFusion O).hom D₁' E₁
  have hu := ((vacuumFusion O).hom_boundary D' E).1
  have hu₁ := ((vacuumFusion O).hom_boundary D₁' E₁).1
  -- the maps of vacuum sectors
  let k : (⟨A, C, O.comp D' E⟩ : DefectObj) ⟶ ⟨A₁, C₁, O.comp D₁' E₁⟩ := ⟨α, γ, κ⟩
  let t := SectorHom.toCLM (O.vacuumFunctor.map k)
  have ht : IsVacuumMapOver O κ t := O.isVacuumMap_vacuumFunctor k
  obtain ⟨X, hX⟩ := hv.exists_fusedMap hw
  have key : r₁.toCLM ∘L X = t ∘L r.toCLM := vacuumFusion_comp_fusedMap _ hκ hv hw ht hX
  -- relaxed morphisms into vacuum sectors
  obtain ⟨ι, p, hp, hpr⟩ := exists_resolution_upperRelaxed H₁.sector
    (isVacuum_vacuum (O := O) D₁') A₁.isConformal B₁.isConformal D₁'.isDefect
  obtain ⟨ι', q, hq, hqr⟩ := exists_resolution_lowerRelaxed K₁.sector
    (isVacuum_vacuum (O := O) E₁) B₁.isConformal C₁.isConformal E₁.isDefect
  obtain ⟨M₁, hM₁, hMres⟩ := exists_isPairMap_resolution c₁ (O.rightFusion (O.vacuum D₁') E₁)
    (T := p) (T' := q) (fun i => (hpr i).commutesFirst)
    fun j => (hqr j).isWhiteEndMap.commutesSecond
  refine ContinuousLinearMap.ext fun z => (hMres hp hq).ext fun i =>
    injective_of_norm ((vacuumFusion O).norm_hom D₁' E₁) ?_
  obtain ⟨a', ha', eva⟩ := ha.exists_lift (hpr i.1) hv
  obtain ⟨b', hb', ewb⟩ := hb.exists_lift (hqr i.2) hw
  obtain ⟨M₀, hM₀⟩ := exists_isPairMap c (O.rightFusion (O.vacuum D') E) ha'.commutesFirst
    hb'.isWhiteEndMap.commutesSecond
  obtain ⟨P₀, hP₀⟩ := exists_isPairMap (O.rightFusion H E) (O.rightFusion (O.vacuum D') E)
    ha'.commutesFirst (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  obtain ⟨P₁, hP₁⟩ := exists_isPairMap (O.rightFusion H₁ E₁) (O.rightFusion (O.vacuum D₁') E₁)
    (hpr i.1).commutesFirst (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
  obtain ⟨Q₀, hQ₀⟩ := exists_isPairMap (O.leftFusion D' K) (O.leftFusion D' (O.vacuum E))
    (commutesFirst_id _) hb'.isWhiteEndMap.commutesSecond
  obtain ⟨Q₁, hQ₁⟩ := exists_isPairMap (O.leftFusion D₁' K₁) (O.leftFusion D₁' (O.vacuum E₁))
    (commutesFirst_id _) (hqr i.2).isWhiteEndMap.commutesSecond
  obtain ⟨S, hS⟩ := exists_isSlice
    (c := O.verticalFusion (O.whiskerRight H E) (O.whiskerLeft D' K)) (T := r.toCLM ∘L Q₀)
    (O.isBimoduleUnitary_vacuumIso (O.comp D' E)) fun x => by
      rw [ContinuousLinearMap.comp_assoc, hQ₀.comp_upper (commutesFirst_id _) (fun _ => rfl)
        hb'.isWhiteEndMap.comp_rightPart x, ← ContinuousLinearMap.comp_assoc,
        comp_upper_of_map_eq_id hu _ isUpper_standard x, ContinuousLinearMap.comp_assoc]
  obtain ⟨S₁, hS₁⟩ := exists_isSlice
    (c := O.verticalFusion (O.whiskerRight H₁ E₁) (O.whiskerLeft D₁' K₁)) (T := r₁.toCLM ∘L Q₁)
    (O.isBimoduleUnitary_vacuumIso (O.comp D₁' E₁)) fun x => by
      rw [ContinuousLinearMap.comp_assoc, hQ₁.comp_upper (commutesFirst_id _) (fun _ => rfl)
        (hqr i.2).isWhiteEndMap.comp_rightPart x, ← ContinuousLinearMap.comp_assoc,
        comp_upper_of_map_eq_id hu₁ _ isUpper_standard x, ContinuousLinearMap.comp_assoc]
  have hM₀ := isFusedMap_of_isPairMap ha'.commutesFirst hb'.isWhiteEndMap.commutesSecond hM₀
  have hM₁ := isFusedMap_of_isPairMap (hpr i.1).commutesFirst
    (hqr i.2).isWhiteEndMap.commutesSecond (hM₁ i)
  have hP₀ := isFusedMap_of_isPairMap ha'.commutesFirst (fun _ => rfl) hP₀
  have hP₁ := isFusedMap_of_isPairMap (hpr i.1).commutesFirst (fun _ => rfl) hP₁
  have hQ₀ := isFusedMap_of_isPairMap (commutesFirst_id _) hb'.isWhiteEndMap.commutesSecond hQ₀
  have hQ₁ := isFusedMap_of_isPairMap (commutesFirst_id _)
    (hqr i.2).isWhiteEndMap.commutesSecond hQ₁
  have eM := hM.square hM₁ hX hM₀ eva ewb
  have eP := hP.square hP₁ hX hP₀ eva rfl
  have eQ := hQ.square hQ₁ hX hQ₀ rfl ewb
  have hZ := isVacuumPairing_of_isSlice (a := r.toCLM ∘L P₀) hS
  have hZ₁ := isVacuumPairing_of_isSlice (a := r₁.toCLM ∘L P₁) hS₁
  have eZ := hW.pairing ht hZ hZ₁
    (ContinuousLinearMap.ext fun y => (congrArg r₁.toCLM (DFunLike.congr_fun eP y)).trans
      (DFunLike.congr_fun key (P₀ y)))
    (ContinuousLinearMap.ext fun y => (congrArg r₁.toCLM (DFunLike.congr_fun eQ y)).trans
      (DFunLike.congr_fun key (Q₀ y)))
  have e := h a' b' _ _ _ _ ha' hb' hP₀ hQ₀ hM₀ hZ
  have e₁ := h₁ (p i.1) (q i.2) _ _ _ _ (hpr i.1) (hqr i.2) hP₁ hQ₁ hM₁ hZ₁
  exact (congrArg r₁.toCLM (DFunLike.congr_fun eM _)).trans <| (DFunLike.congr_fun key _).trans <|
    (congrArg t (DFunLike.congr_fun e z)).trans <| (DFunLike.congr_fun eZ z).symm.trans
      (DFunLike.congr_fun e₁ (W z)).symm

/-- **The second half switch is natural** in the morphisms of `CN_∼` and `CN^∼`. -/
theorem IsSecondHalfSwitch.natural_over {Ω : VacuumFusion O} {r l r₁ l₁ σ σ₁}
    (h : IsSecondHalfSwitch O Ω H K r l c σ) (h₁ : IsSecondHalfSwitch O Ω H₁ K₁ r₁ l₁ c₁ σ₁)
    {δ : DefectIsoOver α β D.net D₁.net} {ε : DefectIsoOver β γ E'.net E₁'.net}
    {κ : DefectIsoOver α γ (O.comp D E').net (O.comp D₁ E₁').net}
    (hκ : IsFusedIso (O.fusion D E') (O.fusion D₁ E₁') δ ε κ) {a b v w P Q M W}
    (ha : IsLowerRelaxedMap δ H.sector H₁.sector a) (hb : IsUpperRelaxedMap ε K.sector K₁.sector b)
    (hv : IsVacuumMapOver O δ v) (hw : IsVacuumMapOver O ε w)
    (hP : IsFusedMapOver β (O.leftFusion D K) (O.leftFusion D₁ K₁) v b P)
    (hQ : IsFusedMapOver β (O.rightFusion H E') (O.rightFusion H₁ E₁') a w Q)
    (hM : IsFusedMapOver β c c₁ a b M)
    (hW : IsVerticalMapOver κ (O.verticalFusion (O.whiskerLeft D K) (O.whiskerRight H E'))
      (O.verticalFusion (O.whiskerLeft D₁ K₁) (O.whiskerRight H₁ E₁')) P Q W) :
    W ∘L σ.hom.toCLM = σ₁.hom.toCLM ∘L M := by
  obtain ⟨⟨rfl, rfl⟩, -, h⟩ := h
  obtain ⟨⟨rfl, rfl⟩, -, h₁⟩ := h₁
  let r := Ω.hom D E'
  let r₁ := Ω.hom D₁ E₁'
  have hu := (Ω.hom_boundary D E').1
  have hu₁ := (Ω.hom_boundary D₁ E₁').1
  -- the maps of vacuum sectors
  let k : (⟨A, C, O.comp D E'⟩ : DefectObj) ⟶ ⟨A₁, C₁, O.comp D₁ E₁'⟩ := ⟨α, γ, κ⟩
  let t := SectorHom.toCLM (O.vacuumFunctor.map k)
  have ht : IsVacuumMapOver O κ t := O.isVacuumMap_vacuumFunctor k
  obtain ⟨X, hX⟩ := hv.exists_fusedMap hw
  have key : r₁.toCLM ∘L X = t ∘L r.toCLM := vacuumFusion_comp_fusedMap _ hκ hv hw ht hX
  -- relaxed morphisms into vacuum sectors
  obtain ⟨ι, p, hp, hpr⟩ := exists_resolution_lowerRelaxed H₁.sector
    (isVacuum_vacuum (O := O) D₁) A₁.isConformal B₁.isConformal D₁.isDefect
  obtain ⟨ι', q, hq, hqr⟩ := exists_resolution_upperRelaxed K₁.sector
    (isVacuum_vacuum (O := O) E₁') B₁.isConformal C₁.isConformal E₁'.isDefect
  obtain ⟨M₁, hM₁, hMres⟩ := exists_isPairMap_resolution c₁ (O.rightFusion (O.vacuum D₁) E₁')
    (T := p) (T' := q) (fun i => (hpr i).isBlackEndMap.commutesFirst)
    fun j => (hqr j).commutesSecond
  have hinv : ∀ y, M (σ.inv.toCLM y) = σ₁.inv.toCLM (W y) := fun y => (hMres hp hq).ext fun i =>
      injective_of_norm (Ω.norm_hom D₁ E₁') (by
    obtain ⟨a', ha', eva⟩ := ha.exists_lift (hpr i.1) hv
    obtain ⟨b', hb', ewb⟩ := hb.exists_lift (hqr i.2) hw
    obtain ⟨M₀, hM₀⟩ := exists_isPairMap c (O.rightFusion (O.vacuum D) E')
      ha'.isBlackEndMap.commutesFirst hb'.commutesSecond
    obtain ⟨P₀, hP₀⟩ := exists_isPairMap (O.leftFusion D K) (O.leftFusion D (O.vacuum E'))
      (commutesFirst_id _) hb'.commutesSecond
    obtain ⟨P₁, hP₁⟩ := exists_isPairMap (O.leftFusion D₁ K₁) (O.leftFusion D₁ (O.vacuum E₁'))
      (commutesFirst_id _) (hqr i.2).commutesSecond
    obtain ⟨Q₀, hQ₀⟩ := exists_isPairMap (O.rightFusion H E') (O.rightFusion (O.vacuum D) E')
      ha'.isBlackEndMap.commutesFirst (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
    obtain ⟨Q₁, hQ₁⟩ := exists_isPairMap (O.rightFusion H₁ E₁') (O.rightFusion (O.vacuum D₁) E₁')
      (hpr i.1).isBlackEndMap.commutesFirst (b := ContinuousLinearMap.id ℂ _) fun _ => rfl
    obtain ⟨S, hS⟩ := exists_isSlice
      (c := O.verticalFusion (O.whiskerLeft D K) (O.whiskerRight H E')) (T := r.toCLM ∘L Q₀)
      (O.isBimoduleUnitary_vacuumIso (O.comp D E')) fun x => by
        rw [ContinuousLinearMap.comp_assoc, hQ₀.comp_upper ha'.isBlackEndMap.commutesFirst
          ha'.isBlackEndMap.comp_leftPart (fun _ => rfl) x, ← ContinuousLinearMap.comp_assoc,
          comp_upper_of_map_eq_id hu _ isUpper_standard x, ContinuousLinearMap.comp_assoc]
    obtain ⟨S₁, hS₁⟩ := exists_isSlice
      (c := O.verticalFusion (O.whiskerLeft D₁ K₁) (O.whiskerRight H₁ E₁')) (T := r₁.toCLM ∘L Q₁)
      (O.isBimoduleUnitary_vacuumIso (O.comp D₁ E₁')) fun x => by
        rw [ContinuousLinearMap.comp_assoc, hQ₁.comp_upper (hpr i.1).isBlackEndMap.commutesFirst
          (hpr i.1).isBlackEndMap.comp_leftPart (fun _ => rfl) x, ← ContinuousLinearMap.comp_assoc,
          comp_upper_of_map_eq_id hu₁ _ isUpper_standard x, ContinuousLinearMap.comp_assoc]
    have hM₀ := isFusedMap_of_isPairMap ha'.isBlackEndMap.commutesFirst hb'.commutesSecond hM₀
    have hM₁ := isFusedMap_of_isPairMap (hpr i.1).isBlackEndMap.commutesFirst
      (hqr i.2).commutesSecond (hM₁ i)
    have hP₀ := isFusedMap_of_isPairMap (commutesFirst_id _) hb'.commutesSecond hP₀
    have hP₁ := isFusedMap_of_isPairMap (commutesFirst_id _) (hqr i.2).commutesSecond hP₁
    have hQ₀ := isFusedMap_of_isPairMap ha'.isBlackEndMap.commutesFirst (fun _ => rfl) hQ₀
    have hQ₁ := isFusedMap_of_isPairMap (hpr i.1).isBlackEndMap.commutesFirst (fun _ => rfl) hQ₁
    have eM := hM.square hM₁ hX hM₀ eva ewb
    have eP := hP.square hP₁ hX hP₀ rfl ewb
    have eQ := hQ.square hQ₁ hX hQ₀ eva rfl
    have hZ := isVacuumPairing_of_isSlice (a := r.toCLM ∘L P₀) hS
    have hZ₁ := isVacuumPairing_of_isSlice (a := r₁.toCLM ∘L P₁) hS₁
    have eZ := hW.pairing ht hZ hZ₁
      (ContinuousLinearMap.ext fun y => (congrArg r₁.toCLM (DFunLike.congr_fun eP y)).trans
        (DFunLike.congr_fun key (P₀ y)))
      (ContinuousLinearMap.ext fun y => (congrArg r₁.toCLM (DFunLike.congr_fun eQ y)).trans
        (DFunLike.congr_fun key (Q₀ y)))
    have e := h a' b' _ _ _ _ ha' hb' hP₀ hQ₀ hM₀ hZ
    have e₁ := h₁ (p i.1) (q i.2) _ _ _ _ (hpr i.1) (hqr i.2) hP₁ hQ₁ hM₁ hZ₁
    have hσ := Operations.toCLM_hom_inv σ y
    have hσ₁ := Operations.toCLM_hom_inv σ₁ (W y)
    exact (congrArg r₁.toCLM (DFunLike.congr_fun eM _)).trans <|
      (DFunLike.congr_fun key _).trans <| (congrArg t ((DFunLike.congr_fun e _).trans
        (congrArg ((r.toCLM ∘L P₀) ∘L S) hσ))).trans <| (DFunLike.congr_fun eZ y).symm.trans <|
          (congrArg ((r₁.toCLM ∘L P₁) ∘L S₁) hσ₁.symm).trans (DFunLike.congr_fun e₁ _).symm)
  refine ContinuousLinearMap.ext fun z => ?_
  exact (Operations.toCLM_hom_inv σ₁ _).symm.trans (congrArg σ₁.hom.toCLM
    ((hinv _).symm.trans (congrArg M (Operations.toCLM_hom_inv σ.symm z))))

end Switch

end FurtherTheory.ConformalNets

end
