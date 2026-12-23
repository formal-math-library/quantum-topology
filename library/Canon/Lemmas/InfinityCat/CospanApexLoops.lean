import Canon.Lemmas.HigherCat.SquareLoops
import Canon.Lemmas.InfinityCat.RelativeFibreMaps

/-!
# The apex of a cospan with contractible feet as loops at its end

Let `W` be a left fibration over `B`, local along a cone over a cospan, with weakly contractible
fibres over the feet. A section over the cone identifies the path components of the fibre over
the apex with those of the loops of the fibre over the end at its value there, its value at the
apex going to the constant loop, naturally in `W`.

## Main definitions and results

* `InfinityCat.mapOver.exists_comp_evalTo`: every point of the fibre over a left anodyne vertex
  is the value of a section.
* `SSet.IsLocalAlong.apexLoopsEquiv`, `SSet.IsLocalAlong.apexLoopsEquiv_mk`,
  `SSet.IsLocalAlong.apexLoopsEquiv_map`.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.mapOver

variable {K B W : SSet.{u}} {p : K ⟶ B} {q : W ⟶ B} {v : K _⦋0⦌} {b : B _⦋0⦌}

/-- Every point of the fibre over a left anodyne vertex is the value of a section. -/
theorem exists_comp_evalTo (hq : SSet.leftFibrations q) (hv : p.app _ v = b)
    (ha : SSet.leftAnodyne (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K))
    (y : Δ[0] ⟶ pullback q (SSet.const (X := Δ[0]) b)) :
    ∃ z : Δ[0] ⟶ mapOver p q, z ≫ evalTo q hv = y := by
  have := ha q hq
  have sq : CommSq (y ≫ pullback.fst _ _) (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) q p :=
    ⟨by rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
      SSet.const_comp, hv]⟩
  refine ⟨curry p q (fst _ _ ≫ sq.lift) (by rw [Category.assoc, sq.fac_right]),
    pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  rw [Category.assoc, evalTo_fst]
  have h : ∀ {Z : SSet.{u}} (c : Z ⟶ mapOver p q),
      c ≫ lift (SSet.const v) (𝟙 _) = lift (SSet.const v) (𝟙 _) ≫ K ◁ c := fun c =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp [SSet.comp_const]) (by simp)
  rw [reassoc_of% h, whiskerLeft_curry_ev, lift_fst_assoc, sq.fac_left]

end InfinityCat.mapOver

namespace SSet

open InfinityCat InfinityCat.mapOver

variable {B : SSet.{u}} {D : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⟶ B} {T' : Over B}
  (j : Over.mk D ⟶ T') {W W' : Over B}

/-- The end of the cospan in a cone over it. -/
abbrev coneEndVertex : T'.left _⦋0⦌ :=
  j.left.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one))

/-- The end of the cospan lies over its image. -/
theorem coneEndVertex_app : T'.hom.app _ (coneEndVertex j) =
    D.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w j) (op ⦋0⦌)) _

/-- The value at the end of the cospan of a section over the cone. -/
abbrev coneEndPoint (z : Δ[0] ⟶ mapOver T'.hom W.hom) :
    Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0])
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)))) :=
  z ≫ evalTo W.hom (coneEndVertex_app j)

/-- The end of a map of sections. -/
theorem coneEndPoint_postcomp (f : W ⟶ W') (z : Δ[0] ⟶ mapOver T'.hom W.hom) :
    coneEndPoint j z ≫ overFibreMap f _ =
      𝟙 _ ≫ coneEndPoint j (z ≫ postcomp T'.hom f.left (Over.w f)) := by
  simp only [coneEndPoint, Category.assoc, Category.id_comp, postcomp_evalTo]

variable {j} {t' : T'.left _⦋0⦌}

/-- The left leg of the square of maps out of a cone over a cospan. -/
abbrev toLeftLeg (j : Over.mk D ⟶ T') (W : Over B) :
    mapOver T'.hom W.hom ⟶ mapOver (leftLeg.ι ≫ D) W.hom :=
  precomp j.left (Over.w j) W.hom ≫ precomp leftLeg.ι rfl W.hom

/-- The right leg of the square of maps out of a cone over a cospan. -/
abbrev toRightLeg (j : Over.mk D ⟶ T') (W : Over B) :
    mapOver T'.hom W.hom ⟶ mapOver (rightLeg.ι ≫ D) W.hom :=
  precomp j.left (Over.w j) W.hom ≫ precomp rightLeg.ι rfl W.hom

/-- The value at the end of the left leg. -/
abbrev leftLegEval (D : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⟶ B) (W : Over B) :
    mapOver (leftLeg.ι ≫ D) W.hom ⟶ pullback W.hom (SSet.const (X := Δ[0])
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)))) :=
  evalTo W.hom (v := objectVertex (P := {c | c ≠ WalkingCospan.right}) (z := WalkingCospan.one)
    nofun) rfl

/-- The value at the end of the right leg. -/
abbrev rightLegEval (D : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⟶ B) (W : Over B) :
    mapOver (rightLeg.ι ≫ D) W.hom ⟶ pullback W.hom (SSet.const (X := Δ[0])
      (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)))) :=
  evalTo W.hom (v := objectVertex (P := {c | c ≠ WalkingCospan.left}) (z := WalkingCospan.one)
    nofun) rfl

/-- Both ways round the square are the value at the end. -/
theorem toLeftLeg_eval : toLeftLeg j W ≫ leftLegEval D W = evalTo W.hom (coneEndVertex_app j) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (precomp_evalTo W.hom leftLeg.ι rfl rfl rfl
    rfl)).trans (precomp_evalTo W.hom j.left (Over.w j) rfl _ _))

/-- Both ways round the square are the value at the end. -/
theorem toRightLeg_eval : toRightLeg j W ≫ rightLegEval D W = evalTo W.hom (coneEndVertex_app j) :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (precomp_evalTo W.hom rightLeg.ι rfl rfl rfl
    rfl)).trans (precomp_evalTo W.hom j.left (Over.w j) rfl _ _))

/-- The square of values at the end commutes. -/
theorem apexSquare_w : toLeftLeg j W ≫ leftLegEval D W = toRightLeg j W ≫ rightLegEval D W :=
  toLeftLeg_eval.trans toRightLeg_eval.symm

section

variable (hW : leftFibrations W.hom) (hj : IsLocalAlong j W)
  (hl : HigherCat.IsWeakEquivalence (toUnit (pullback W.hom (SSet.const (X := Δ[0])
    (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.left)))))))
  (hr : HigherCat.IsWeakEquivalence (toUnit (pullback W.hom (SSet.const (X := Δ[0])
    (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.right)))))))

include hW hj hl hr

/-- The square of maps out of the cone is homotopy cartesian with contractible sides. -/
theorem IsLocalAlong.apexSquare :
    HigherCat.IsWeakEquivalence (HigherCat.hoPullback.lift (apexSquare_w (j := j) (W := W))) ∧
      HigherCat.IsWeakEquivalence (toUnit (mapOver (leftLeg.ι ≫ D) W.hom)) ∧
      HigherCat.IsWeakEquivalence (toUnit (mapOver (rightLeg.ι ≫ D) W.hom)) := by
  have := fun {A : SSet.{u}} (g : A ⟶ B) => hW.kanComplex_mapOver g
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW
    (D.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)))
  obtain ⟨-, -, vo, hvo, ao⟩ := exists_leg_vertices.{u}
  obtain ⟨sq, hE₁, hE₂⟩ := exists_cospanParts hW hl hr
  have := hW.fibration_precomp (Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _))
    (by rw [← Category.assoc, Subcomplex.homOfLE_ι] : _ ≫ leftLeg.ι ≫ D = _)
  have hb : ((leftLeg.{u} ⊓ rightLeg).ι ≫ D).app _ vo =
      D.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)) :=
    congrArg (fun x => D.app (op ⦋0⦌) x) hvo
  have el := precomp_evalTo W.hom (Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _))
    (by rw [← Category.assoc, Subcomplex.homOfLE_ι] : _ ≫ leftLeg.ι ≫ D = _)
    (v := objectVertex (P := {c | c ≠ WalkingCospan.right}) (z := WalkingCospan.one) nofun)
    (Subtype.ext hvo) rfl hb
  have er := precomp_evalTo W.hom (Subcomplex.homOfLE (inf_le_right : leftLeg.{u} ⊓ rightLeg ≤ _))
    (by rw [← Category.assoc, Subcomplex.homOfLE_ι] : _ ≫ rightLeg.ι ≫ D = _)
    (v := objectVertex (P := {c | c ≠ WalkingCospan.left}) (z := WalkingCospan.one) nofun)
    (Subtype.ext hvo) rfl hb
  rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence] at hj
  have hsq := HigherCat.isWeakEquivalence_hoPullback_lift_of_fibration_fst sq
  have w₀ : toLeftLeg j W ≫ precomp _ _ W.hom = toRightLeg j W ≫ precomp _ _ W.hom :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) sq.w).trans (Category.assoc _ _ _).symm)
  have hlift : HigherCat.IsWeakEquivalence (HigherCat.hoPullback.lift w₀) := by
    convert hj.comp hsq using 1
    rw [HigherCat.hoPullback.comp_lift]
  refine ⟨?_, hE₁, hE₂⟩
  have key := (HigherCat.isWeakEquivalence_hoPullback_lift_comp_iff
    (HigherCat.isWeakEquivalence_id (mapOver (leftLeg.ι ≫ D) W.hom))
    (HigherCat.isWeakEquivalence_id (mapOver (rightLeg.ι ≫ D) W.hom))
    (isWeakEquivalence_evalTo hW hb ao) (f' := leftLegEval D W) (g' := rightLegEval D W)
    (el.trans (Category.id_comp _).symm) (er.trans (Category.id_comp _).symm) w₀
    (by simp only [Category.comp_id]; exact apexSquare_w)).2 hlift
  refine (congrArg HigherCat.IsWeakEquivalence ?_).mp key
  exact HigherCat.hoPullback.lift_congr _ (Category.comp_id _) (Category.comp_id _)

variable (ht' : leftAnodyne (SSet.const t' : (Δ[0] : SSet.{u}) ⟶ T'.left))
include ht'

/-- **The components of the fibre over the apex are those of the loops at the end.** -/
def IsLocalAlong.apexLoopsEquiv (z : Δ[0] ⟶ mapOver T'.hom W.hom) :
    π₀ (pullback W.hom (SSet.const (X := Δ[0]) (T'.hom.app _ t'))) ≃
      π₀ (HigherCat.hoPullback (coneEndPoint j z) (coneEndPoint j z)) :=
  haveI := hW.kanComplex_mapOver (leftLeg.ι ≫ D)
  haveI := hW.kanComplex_mapOver (rightLeg.ι ≫ D)
  haveI := InfinityCat.kanComplex_fibre_of_leftFibration hW
    (D.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)))
  (Equiv.ofBijective _
      (isWeakEquivalence_evalTo hW (rfl : T'.hom.app _ t' = _) ht').bijective_mapπ₀).symm.trans
    (HigherCat.squareLoopsEquiv _ (IsLocalAlong.apexSquare hW hj hl hr).1
      (IsLocalAlong.apexSquare hW hj hl hr).2.1 (IsLocalAlong.apexSquare hW hj hl hr).2.2 z
      (congrArg (z ≫ ·) toLeftLeg_eval))

/-- **The value at the apex goes to the constant loop.** -/
theorem IsLocalAlong.apexLoopsEquiv_mk (z : Δ[0] ⟶ mapOver T'.hom W.hom) :
    IsLocalAlong.apexLoopsEquiv hW hj hl hr ht' z
        (π₀.mk (yonedaEquiv (z ≫ evalTo W.hom (rfl : T'.hom.app _ t' = _)))) =
      π₀.mk (HigherCat.constLoop (coneEndPoint j z)) := by
  have := hW.kanComplex_mapOver (leftLeg.ι ≫ D)
  have := hW.kanComplex_mapOver (rightLeg.ι ≫ D)
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW
    (D.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)))
  rw [IsLocalAlong.apexLoopsEquiv, Equiv.trans_apply]
  have e : (Equiv.ofBijective (mapπ₀ (evalTo W.hom (rfl : T'.hom.app _ t' = _)))
      (isWeakEquivalence_evalTo hW rfl ht').bijective_mapπ₀).symm
      (π₀.mk (yonedaEquiv (z ≫ evalTo W.hom rfl))) = π₀.mk (yonedaEquiv z) := by
    rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply, mapπ₀_mk, ← yonedaEquiv_comp]
  rw [e]
  exact HigherCat.squareLoopsEquiv_mk _ _ _ _ z _

variable (hW' : leftFibrations W'.hom) (hj' : IsLocalAlong j W')
  (hl' : HigherCat.IsWeakEquivalence (toUnit (pullback W'.hom (SSet.const (X := Δ[0])
    (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.left)))))))
  (hr' : HigherCat.IsWeakEquivalence (toUnit (pullback W'.hom (SSet.const (X := Δ[0])
    (D.app _ (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.right)))))))
include hW' hj' hl' hr'

/-- **The bijection is natural in the left fibration.** -/
theorem IsLocalAlong.apexLoopsEquiv_map (f : W ⟶ W') (z : Δ[0] ⟶ mapOver T'.hom W.hom)
    (c : π₀ (pullback W.hom (SSet.const (X := Δ[0]) (T'.hom.app _ t')))) :
    IsLocalAlong.apexLoopsEquiv hW' hj' hl' hr' ht' (z ≫ postcomp T'.hom f.left (Over.w f))
        (mapπ₀ (overFibreMap f _) c) =
      mapπ₀ (HigherCat.hoPullback.map (𝟙 _) (𝟙 _) (overFibreMap f _)
          (coneEndPoint_postcomp j f z) (coneEndPoint_postcomp j f z))
        (IsLocalAlong.apexLoopsEquiv hW hj hl hr ht' z c) := by
  have := fun {A : SSet.{u}} (g : A ⟶ B) => hW.kanComplex_mapOver g
  have := fun {A : SSet.{u}} (g : A ⟶ B) => hW'.kanComplex_mapOver g
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW
    (D.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)))
  have := InfinityCat.kanComplex_fibre_of_leftFibration hW'
    (D.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one)))
  have he := (isWeakEquivalence_evalTo hW (rfl : T'.hom.app _ t' = _) ht').bijective_mapπ₀
  obtain ⟨m, rfl⟩ := he.2 c
  have e : (Equiv.ofBijective _
      (isWeakEquivalence_evalTo hW' (rfl : T'.hom.app _ t' = _) ht').bijective_mapπ₀).symm
      (mapπ₀ (overFibreMap f _) (mapπ₀ (evalTo W.hom (rfl : T'.hom.app _ t' = _)) m)) =
      mapπ₀ (postcomp T'.hom f.left (Over.w f)) m := by
    rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply, ← mapπ₀_comp_apply, ← mapπ₀_comp_apply,
      postcomp_evalTo]
  have e' : (Equiv.ofBijective _ he).symm
      (mapπ₀ (evalTo W.hom (rfl : T'.hom.app _ t' = _)) m) = m :=
    (Equiv.ofBijective _ he).symm_apply_apply m
  rw [IsLocalAlong.apexLoopsEquiv, Equiv.trans_apply, IsLocalAlong.apexLoopsEquiv,
    Equiv.trans_apply, e, e']
  refine HigherCat.squareLoopsEquiv_map apexSquare_w _ _ _ _ _ _ _
    (α := postcomp _ f.left (Over.w f)) (β := postcomp _ f.left (Over.w f)) ?_ ?_
    (postcomp_evalTo W.hom f.left (Over.w f) _).symm
    (postcomp_evalTo W.hom f.left (Over.w f) _).symm z _ _ rfl _ _ m
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ precomp leftLeg.ι rfl W'.hom)
        (postcomp_precomp j.left (Over.w j) f.left (Over.w f))).trans
      ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (postcomp_precomp leftLeg.ι rfl f.left (Over.w f))).trans
      (Category.assoc _ _ _).symm)))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ precomp rightLeg.ι rfl W'.hom)
        (postcomp_precomp j.left (Over.w j) f.left (Over.w f))).trans
      ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (postcomp_precomp rightLeg.ι rfl f.left (Over.w f))).trans
      (Category.assoc _ _ _).symm)))

end

end SSet

end
