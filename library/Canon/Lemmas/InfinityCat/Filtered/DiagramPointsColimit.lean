import Canon.Lemmas.DerivedGeometry.ReducedPoints.FibreProductPoints
import Canon.Lemmas.InfinityCat.DiagramPointsUnion
import Canon.Lemmas.InfinityCat.Filtered.PullbackDescent
import Canon.Lemmas.InfinityCat.LocalCospanComponents

/-!
# Filtered colimits along families of local squares

Let `ψ : L ⊗ B ⟶ S` be a family of cones over cospans, `W` a left fibration over `S` local along
the cospan in each member, and `h` a cocone on a filtered diagram in `B`.  Each vertex of `L`
turns `h` into a cocone in `S`.  If `W` takes the three cocones at the corners of the cospan to
colimits, so it does with that at the apex, as the points over the squares are the fibre products
of the points over the legs.  If it takes those at the apex and at the feet to colimits and every
point over the end extends to both legs, so it does with that at the end.

## Main results

* `SSet.Eventual.isWeakEquivalence_start_comp_iff`: goodness and change of base.
* `SSet.Eventual.isWeakEquivalence_start_iff_of_rlp`: invariance under trivial fibrations.
* `SSet.Eventual.isWeakEquivalence_start_apex`, `SSet.Eventual.isWeakEquivalence_start_end`:
  the apex and the end of a family of squares.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace SSet

/-- Maps out of a simplicial set with one simplex in each dimension are determined by a vertex. -/
theorem hom_ext_of_subsingleton {X Y : SSet.{u}} [∀ n, Subsingleton (X.obj n)] {f g : X ⟶ Y}
    (p : X _⦋0⦌) (h : f.app _ p = g.app _ p) : f = g := by
  refine hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  have hx : x = X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op p := Subsingleton.elim _ _
  rw [hx, NatTrans.naturality_apply, NatTrans.naturality_apply, h]

/-- The common end of the legs of a cospan has one simplex in each dimension. -/
instance subsingleton_leftLeg_inf_rightLeg (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((((leftLeg.{u} ⊓ rightLeg : _) : SSet.{u})).obj n) := by
  refine ⟨fun x y ↦ Subtype.ext ?_⟩
  have hone : ∀ (z : (leftLeg.{u} ⊓ rightLeg : (nerve (AsSmall.{u, 0, 0} WalkingCospan)).Subcomplex
      ).toSSet.obj n) (i : Fin (n.unop.len + 1)),
      (z.1 : ComposableArrows _ n.unop.len).obj i = AsSmall.up.obj WalkingCospan.one := fun z i ↦ by
    have h₁ := (mem_objectSubcomplex_iff _).1 z.2.1 i
    have h₂ := (mem_objectSubcomplex_iff _).1 z.2.2 i
    generalize (z.1 : ComposableArrows _ n.unop.len).obj i = o at h₁ h₂ ⊢
    obtain ⟨_ | _ | _⟩ := o
    exacts [rfl, (h₂ rfl).elim, (h₁ rfl).elim]
  exact ComposableArrows.ext (fun i ↦ (hone x i).trans (hone y i).symm) fun _ _ ↦
    ULift.ext _ _ (Subsingleton.elim _ _)

namespace Eventual

variable {Y Y' S B K L J : SSet.{u}}

/-- A left fibration pulled back along `f` takes a cocone to a colimit when the original one
takes its image along `f` to one. -/
theorem isWeakEquivalence_start_comp_iff {p : Y ⟶ S} {p' : Y' ⟶ B} {g : Y' ⟶ Y} {f : B ⟶ S}
    (sq : IsPullback g p' p f) (h : K ⊗ Δ[1] ⟶ B) :
    HigherCat.IsWeakEquivalence (pullback.fst
        (pullback.snd p' (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀) ↔
      HigherCat.IsWeakEquivalence (pullback.fst
        (pullback.snd p (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫ f)) ι₀) := by
  let h₀ := snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h
  let h₁ := snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫ f
  have sq₁ : IsPullback (pullback.fst p' h₀ ≫ g) (pullback.snd p' h₀) p h₁ := by
    simpa [h₀, h₁] using (IsPullback.of_hasPullback p' h₀).paste_horiz sq
  let e := sq₁.isoPullback
  have sq₀ : IsPullback (pullback.fst (pullback.snd p' h₀) ι₀ ≫ e.hom)
      (pullback.snd (pullback.snd p' h₀) ι₀) (pullback.snd p h₁) ι₀ :=
    (IsPullback.of_hasPullback _ _).of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp [e]) (by simp)
  let e₀ := sq₀.isoPullback
  have hc : e₀.hom ≫ pullback.fst (pullback.snd p h₁) ι₀ =
      pullback.fst (pullback.snd p' h₀) ι₀ ≫ e.hom := sq₀.isoPullback_hom_fst
  change HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p' h₀) ι₀) ↔
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p h₁) ι₀)
  refine ⟨fun hw ↦ HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso e₀.hom) ?_, fun hw ↦
    HigherCat.IsWeakEquivalence.of_comp_right (HigherCat.isWeakEquivalence_of_isIso e.hom) ?_⟩
  · rw [hc]
    exact hw.comp (HigherCat.isWeakEquivalence_of_isIso _)
  · rw [← hc]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp hw

/-- Goodness of the image of a cocone depends only on the map along which it is taken. -/
theorem isWeakEquivalence_start_congr {p : Y ⟶ S} {f f' : B ⟶ S} (h : K ⊗ Δ[1] ⟶ B)
    (e : f = f') :
    HigherCat.IsWeakEquivalence (pullback.fst
        (pullback.snd p (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫ f)) ι₀) ↔
      HigherCat.IsWeakEquivalence (pullback.fst
        (pullback.snd p (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫ f')) ι₀) := by
  subst e
  rfl

/-- A trivial fibration over the base preserves and reflects goodness of a cocone. -/
theorem isWeakEquivalence_start_iff_of_rlp {p : Y ⟶ S} {p' : Y' ⟶ S} (hp : leftFibrations p)
    (hp' : leftFibrations p') (φ : Y ⟶ Y') (hφ : φ ≫ p' = p)
    (hr : (MorphismProperty.monomorphisms SSet.{u}).rlp φ) (h₀ : K ⊗ Δ[1] ⟶ S) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p h₀) ι₀) ↔
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p' h₀) ι₀) := by
  have hfib : ∀ b : S _⦋0⦌,
      HigherCat.IsWeakEquivalence (pullbackFibreMap φ hφ (const (X := Δ[0]) b)) := fun b ↦ by
    refine HigherCat.isWeakEquivalence_of_rlp_monomorphisms (MorphismProperty.of_isPullback
      (f' := pullback.fst p (const (X := Δ[0]) b)) (f := pullback.fst p' (const (X := Δ[0]) b))
      ?_ hr)
    refine IsPullback.of_bot ?_ (pullbackFibreMap_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
    rw [pullbackFibreMap_snd, hφ]
    exact IsPullback.of_hasPullback p (const b)
  refine ⟨fun hw ↦ ?_, isWeakEquivalence_start_of_fibrewise hp hp' φ hφ hfib⟩
  -- a section
  have := hr _ (MorphismProperty.monomorphisms.infer_property (⊥ : Y'.Subcomplex).ι)
  have sq : CommSq (Subcomplex.isInitialBot.to Y) (⊥ : Y'.Subcomplex).ι φ (𝟙 Y') :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  refine isWeakEquivalence_start_of_fibrewise hp' hp sq.lift
    (by rw [← hφ, sq.fac_right_assoc, Category.id_comp]) (fun b ↦ ?_) hw
  refine HigherCat.IsWeakEquivalence.of_comp_right (hfib b) ?_
  rw [show pullbackFibreMap sq.lift
      (by rw [← hφ, sq.fac_right_assoc, Category.id_comp] : sq.lift ≫ p = p')
      (const (X := Δ[0]) b) ≫ pullbackFibreMap φ hφ (const b) = 𝟙 _ from
    pullback.hom_ext (by rw [Category.assoc, pullbackFibreMap_fst, pullbackFibreMap_fst_assoc,
      sq.fac_right, Category.comp_id, Category.id_comp])
      (by rw [Category.assoc, pullbackFibreMap_snd, pullbackFibreMap_snd, Category.id_comp])]
  exact HigherCat.isWeakEquivalence_id _

variable {ψ : L ⊗ B ⟶ S} {W : Over S} {h : K ⊗ Δ[1] ⟶ B}

/-- The points over diagrams with an initial vertex are good when the values there are. -/
theorem isWeakEquivalence_start_diagramPoints_iff (hW : leftFibrations W.hom) {v : L _⦋0⦌}
    (hv : leftAnodyne (const v : (Δ[0] : SSet.{u}) ⟶ L)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (diagramPoints ψ W).hom
        (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀) ↔
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd W.hom
        (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫ lift (const v) (𝟙 B) ≫ ψ)) ι₀) := by
  have : Mono (const v : (Δ[0] : SSet.{u}) ⟶ L) := mono_of_mono_fac
    (show _ ≫ stdSimplex.isTerminalObj₀.from L = 𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _)
  let φ := ((const v : (Δ[0] : SSet.{u}) ⟶ L) ▷ B) ≫ ψ
  refine (isWeakEquivalence_start_iff_of_rlp (leftFibrations_diagramPoints hW)
    (leftFibrations_diagramPoints hW) _
    (Over.w (diagramPointsMap (W := W) (const v) (rfl : _ = φ)))
    (rlp_diagramPointsMap_of_leftAnodyne hW hv rfl) _).trans ?_
  refine (isWeakEquivalence_start_comp_iff (isPullback_diagramPointsPoint φ) h).trans ?_
  have e : lift (stdSimplex.isTerminalObj₀.from B) (𝟙 B) ≫ φ = lift (const v) (𝟙 B) ≫ ψ := by
    simp only [φ, ← Category.assoc]
    exact congrArg (· ≫ ψ) (CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp))
  exact isWeakEquivalence_start_congr h e

/-- The points over diagrams on a part with an initial vertex are good when the values there
are. -/
theorem isWeakEquivalence_start_part_iff (hW : leftFibrations W.hom) (A : L.Subcomplex)
    {v : (A : SSet.{u}) _⦋0⦌} (hv : leftAnodyne (const v : (Δ[0] : SSet.{u}) ⟶ (A : SSet.{u}))) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (diagramPoints ((A.ι ▷ B) ≫ ψ) W).hom
        (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀) ↔
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd W.hom
        (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫ lift (const v.1) (𝟙 B) ≫ ψ)) ι₀) := by
  refine (isWeakEquivalence_start_diagramPoints_iff hW hv).trans ?_
  refine isWeakEquivalence_start_congr _ ?_
  rw [lift_whiskerRight_assoc, const_comp]
  rfl

variable {D : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⟶ L} [Mono D] {t : L _⦋0⦌}
  {x : B _⦋0⦌}

/-- The points over the squares, the cospans and the parts of the cospans. -/
theorem isWeakEquivalence_start_parts (hW : leftFibrations W.hom)
    (ht : leftAnodyne (const t : (Δ[0] : SSet.{u}) ⟶ L))
    (hloc : ∀ b, Restricts (diagramAt ψ D b) W) :
    (HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (diagramPoints ((D ▷ B) ≫ ψ) W).hom
        (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀) ↔
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd W.hom
        (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫ lift (const t) (𝟙 B) ≫ ψ)) ι₀)) ∧
    (HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd
        (diagramPoints ((leftLeg.ι ▷ B) ≫ (D ▷ B) ≫ ψ) W).hom
        (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀) ↔
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd W.hom
        (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫
          lift (const (D.app _ (cospanVertex WalkingCospan.left))) (𝟙 B) ≫ ψ)) ι₀)) ∧
    (HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd
        (diagramPoints ((rightLeg.ι ▷ B) ≫ (D ▷ B) ≫ ψ) W).hom
        (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀) ↔
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd W.hom
        (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫
          lift (const (D.app _ (cospanVertex WalkingCospan.right))) (𝟙 B) ≫ ψ)) ι₀)) ∧
    (HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd
        (diagramPoints (((leftLeg ⊓ rightLeg).ι ▷ B) ≫ (D ▷ B) ≫ ψ) W).hom
        (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀) ↔
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd W.hom
        (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫
          lift (const (D.app _ (cospanVertex WalkingCospan.one))) (𝟙 B) ≫ ψ)) ι₀)) := by
  obtain ⟨⟨vl, hvl, al⟩, ⟨vr, hvr, ar⟩, vo, hvo, ao⟩ := exists_leg_vertices.{u}
  refine ⟨((isWeakEquivalence_start_iff_of_rlp (leftFibrations_diagramPoints hW)
    (leftFibrations_diagramPoints hW) _ (Over.w (diagramPointsRestrict ψ W D))
    (rlp_diagramPointsRestrict_of_restricts hW hloc) _).symm.trans
      (isWeakEquivalence_start_diagramPoints_iff hW ht)), ?_, ?_, ?_⟩
  · refine (isWeakEquivalence_start_part_iff hW _ al).trans ?_
    refine isWeakEquivalence_start_congr _ ?_
    rw [lift_whiskerRight_assoc, const_comp, hvl]
  · refine (isWeakEquivalence_start_part_iff hW _ ar).trans ?_
    refine isWeakEquivalence_start_congr _ ?_
    rw [lift_whiskerRight_assoc, const_comp, hvr]
  · refine (isWeakEquivalence_start_part_iff hW _ ao).trans ?_
    refine isWeakEquivalence_start_congr _ ?_
    rw [lift_whiskerRight_assoc, const_comp, hvo]

variable [Quasicategory K]

/-- **Colimits at the apex of a family of squares.** -/
theorem isWeakEquivalence_start_apex (hW : leftFibrations W.hom)
    (ht : leftAnodyne (const t : (Δ[0] : SSet.{u}) ⟶ L))
    (hloc : ∀ b, Restricts (diagramAt ψ D b) W) (hx : ι₁ ≫ h = const x)
    (hK : ∀ (A : SSet.{u}) [A.Finite] (s : A ⟶ K), ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (hl :
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd W.hom
        (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫
          lift (const (D.app _ (cospanVertex WalkingCospan.left))) (𝟙 B) ≫ ψ)) ι₀))
    (hr :
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd W.hom
        (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫
          lift (const (D.app _ (cospanVertex WalkingCospan.right))) (𝟙 B) ≫ ψ)) ι₀))
    (ho :
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd W.hom
        (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫
          lift (const (D.app _ (cospanVertex WalkingCospan.one))) (𝟙 B) ≫ ψ)) ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd W.hom
      (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫ lift (const t) (𝟙 B) ≫ ψ)) ι₀) := by
  obtain ⟨hD, hL, hR, hO⟩ := isWeakEquivalence_start_parts (h := h) hW ht hloc
  refine hD.1 (isWeakEquivalence_start_of_isPullback
    (isPullback_diagramPointsMap_union (ψ := (D ▷ B) ≫ ψ) (W := W) leftLeg_sup_rightLeg
      (by rw [← comp_whiskerRight_assoc, Subcomplex.homOfLE_ι])
      (by rw [← comp_whiskerRight_assoc, Subcomplex.homOfLE_ι]))
    (Over.w _) (Over.w _) (Over.w _) (leftFibrations_diagramPointsMap hW _)
    (leftFibrations_diagramPoints hW) (leftFibrations_diagramPoints hW) hx hK
    (hL.2 hl) (hR.2 hr) (hO.2 ho))

/-- Restriction of points is surjective on vertices when diagrams extend from a vertex of a
shape with one simplex in each dimension. -/
theorem surjective_diagramPointsMap {a : J ⟶ L} [∀ n, Subsingleton (J.obj n)] (p : J _⦋0⦌)
    {φ : J ⊗ B ⟶ S} (ha : (a ▷ B) ≫ ψ = φ)
    (hext : ∀ (b : B _⦋0⦌) (y : W.left _⦋0⦌), W.hom.app _ y = ψ.app _ (a.app _ p, b) →
      ∃ τ : L ⟶ W.left, τ ≫ W.hom = lift (𝟙 L) (const b) ≫ ψ ∧ τ.app _ (a.app _ p) = y) :
    Function.Surjective ((diagramPointsMap (W := W) a ha).left.app (op ⦋0⦌)) := by
  subst ha
  intro z
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let zm : (Δ[0] : SSet.{u}) ⟶ (diagramPoints ((a ▷ B) ≫ ψ) W).left := const z
  let b := (diagramPoints ((a ▷ B) ≫ ψ) W).hom.app _ z
  let v : (J ⊗ (Δ[0] : SSet.{u})) _⦋0⦌ := (p, pt)
  let y := (diagramPointsEval zm).app _ v
  have hb : zm ≫ (diagramPoints _ W).hom = const b := const_comp _ _
  obtain ⟨τ, hτ, hτp⟩ := hext b y (by
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (diagramPointsEval_comp zm) (op ⦋0⦌))
      v
    rw [hb] at h₁
    refine h₁.trans ?_
    exact congrArg (fun c => ψ.app (op ⦋0⦌) (a.app _ p, c)) (const_app_vertex b pt))
  have hU : (fst L (Δ[0] : SSet.{u}) ≫ τ) ≫ W.hom = (L ◁ const b) ≫ ψ := by
    rw [Category.assoc, hτ, ← Category.assoc]
    exact congrArg (· ≫ ψ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  let w := diagramPointsLift _ _ hU
  refine ⟨yonedaEquiv w, ?_⟩
  rw [← yonedaEquiv_comp, show w ≫ (diagramPointsMap (W := W) a rfl).left = zm from
    diagramPoints_hom_ext ?_ ?_, yonedaEquiv_const]
  · have : ∀ n, Subsingleton ((J ⊗ (Δ[0] : SSet.{u})).obj n) := fun n => by
      have : Subsingleton ((Δ[0] : SSet.{u}).obj n) := ⟨fun c d => stdSimplex.objEquiv.injective
        (SimplexCategory.isTerminalZero.hom_ext _ _)⟩
      exact inferInstanceAs (Subsingleton (J.obj n × (Δ[0] : SSet.{u}).obj n))
    refine hom_ext_of_subsingleton v ?_
    rw [diagramPointsEval_map, diagramPointsEval_lift]
    exact hτp
  · rw [Category.assoc, Over.w, diagramPointsLift_hom, hb]

/-- **Colimits at the end of a family of squares.** -/
theorem isWeakEquivalence_start_end (hW : leftFibrations W.hom)
    (ht : leftAnodyne (const t : (Δ[0] : SSet.{u}) ⟶ L))
    (hloc : ∀ b, Restricts (diagramAt ψ D b) W) (hx : ι₁ ≫ h = const x)
    (hK : ∀ (A : SSet.{u}) [A.Finite] (s : A ⟶ K), ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (hsl : ∀ (b : B _⦋0⦌) (y : W.left _⦋0⦌) (p : (leftLeg : SSet.{u}) _⦋0⦌),
      p.1 = ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one) →
      W.hom.app _ y = ψ.app _ (D.app _ p.1, b) → ∃ τ : (leftLeg : SSet.{u}) ⟶ W.left,
        τ ≫ W.hom = leftLeg.ι ≫ D ≫ lift (𝟙 L) (const b) ≫ ψ ∧ τ.app _ p = y)
    (hsr : ∀ (b : B _⦋0⦌) (y : W.left _⦋0⦌) (p : (rightLeg : SSet.{u}) _⦋0⦌),
      p.1 = ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one) →
      W.hom.app _ y = ψ.app _ (D.app _ p.1, b) → ∃ τ : (rightLeg : SSet.{u}) ⟶ W.left,
        τ ≫ W.hom = rightLeg.ι ≫ D ≫ lift (𝟙 L) (const b) ≫ ψ ∧ τ.app _ p = y)
    (hapex :
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd W.hom
        (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫ lift (const t) (𝟙 B) ≫ ψ)) ι₀)) (hl :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd W.hom
      (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫
        lift (const (D.app _ (cospanVertex WalkingCospan.left))) (𝟙 B) ≫ ψ)) ι₀))
    (hr :
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd W.hom
        (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫
          lift (const (D.app _ (cospanVertex WalkingCospan.right))) (𝟙 B) ≫ ψ)) ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd W.hom
      (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫
        lift (const (D.app _ (cospanVertex WalkingCospan.one))) (𝟙 B) ≫ ψ)) ι₀) := by
  obtain ⟨-, -, vo, hvo, -⟩ := exists_leg_vertices.{u}
  obtain ⟨hD, hL, hR, hO⟩ := isWeakEquivalence_start_parts (h := h) hW ht hloc
  have e : ∀ (A : (nerve (AsSmall.{u, 0, 0} WalkingCospan)).Subcomplex) (b : B _⦋0⦌),
      lift (𝟙 (A : SSet.{u})) (const b) ≫ (A.ι ▷ B) ≫ (D ▷ B) ≫ ψ =
        A.ι ≫ D ≫ lift (𝟙 L) (const b) ≫ ψ := fun A b => by
    simp only [← Category.assoc]
    exact congrArg (· ≫ ψ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const]))
  refine hO.1 (isWeakEquivalence_start_of_isPullback_of_surjective
    (isPullback_diagramPointsMap_union (ψ := (D ▷ B) ≫ ψ) (W := W) leftLeg_sup_rightLeg
      (by rw [← comp_whiskerRight_assoc, Subcomplex.homOfLE_ι])
      (by rw [← comp_whiskerRight_assoc, Subcomplex.homOfLE_ι]))
    (Over.w _) (Over.w _) (Over.w _) (leftFibrations_diagramPointsMap hW _)
    (leftFibrations_diagramPointsMap hW _) (leftFibrations_diagramPoints hW)
    (surjective_diagramPointsMap vo _ fun b y hy => ?_)
    (surjective_diagramPointsMap vo _ fun b y hy => ?_) hx hK (hD.2 hapex) (hL.2 hl) (hR.2 hr))
  · obtain ⟨τ, hτ, hτp⟩ := hsl b y _ hvo hy
    exact ⟨τ, hτ.trans (e _ b).symm, hτp⟩
  · obtain ⟨τ, hτ, hτp⟩ := hsr b y _ hvo hy
    exact ⟨τ, hτ.trans (e _ b).symm, hτp⟩

end Eventual

end SSet
