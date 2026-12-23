import Canon.InfinityCat.LocallyCoCartesianEdge
import Canon.LanglandsStatement.HeckeActionOperad.ModuleObject
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.LanglandsStatement.RightAdjointOn

/-!
# Families over the action of a scalar

Two small families of posets over the arrow by which a scalar acts on the module without labels:
two points in order, whose edge is locally coCartesian, and three points in order, whose long edge
is not.

## Main definitions

* `LanglandsStatement.scalarArrow`: the two points over the arrow.
* `LanglandsStatement.scalarArrowThree`: the three points over the arrow.
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory InfinityCat
  CartesianMonoidalCategory

noncomputable section

namespace LanglandsStatement

universe u

/-- An edge of a monomorphism is locally coCartesian. -/
theorem isLocallyCoCartesianEdge_of_mono {A S : SSet.{u}} (q : A ⟶ S) [Mono q] (e : A _⦋1⦌) :
    IsLocallyCoCartesianEdge q e := by
  intro n σ₀ τ hσ _
  let t : Δ[1] ⟶ pullback q (SSet.yonedaEquiv.symm (q.app _ e)) :=
    pullback.lift (SSet.yonedaEquiv.symm e) (𝟙 _)
      ((SSet.yonedaEquiv_symm_comp _ _).trans (Category.id_comp _).symm)
  refine ⟨τ ≫ t, ?_, (Category.assoc _ _ _).trans
    ((congrArg (τ ≫ ·) (pullback.lift_snd _ _ _)).trans (Category.comp_id _))⟩
  refine (cancel_mono (pullback.snd q _)).1 ?_
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ hσ.symm)
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (τ ≫ ·) (pullback.lift_snd _ _ _)).trans (Category.comp_id _)))

/-- The identity has every functor as values of a right adjoint, at that functor. -/
theorem isRightAdjointOn_self {C : SSet.QCat.{u}} {X : SSet.{u}} (T : X ⟶ C.obj) :
    IsRightAdjointOn (𝟙 C.obj) T T := by
  let adj : InfinityCat.Adjunction (𝟙 C) (𝟙 C) :=
    { unit := fst _ _
      counit := fst _ _
      ι₀_unit := SSet.ι₀_fst _
      ι₁_unit := SSet.ι₁_fst _
      ι₀_counit := SSet.ι₀_fst _
      ι₁_counit := SSet.ι₁_fst _
      left_triangle := ⟨fst _ _, whiskerLeft_fst _ _,
        by rw [show (𝟙 C : C ⟶ C).hom = 𝟙 C.obj from rfl]; simp, whiskerLeft_fst _ _⟩
      right_triangle := ⟨fst _ _, whiskerLeft_fst _ _,
        by rw [show (𝟙 C : C ⟶ C).hom = 𝟙 C.obj from rfl]; simp, whiskerLeft_fst _ _⟩ }
  exact (isRightAdjointOn_iff adj T T).2 (areNaturallyEquivalent_refl T)

/-- One scalar and the module without labels. -/
def scalarObject : HeckeActionOperad.{u + 1} where
  points := ⟨FinPtd.of 0, Fin.elim0⟩
  scalars := MarkedFin.of 1
  size := 0

/-- The scalar acts on the module. -/
def scalarActs : scalarObject.{u} ⟶ HeckeActionOperad.moduleObject 0 where
  points := 𝟙 _
  scalars _ := MarkedPos.marked ()
  act a := Fin.elim0 a
  index_of_act a := Fin.elim0 a
  cluster_of_act a := Fin.elim0 a
  label := id
  before a := Fin.elim0 a
  acting_of_before a := Fin.elim0 a
  before_irrefl a := Fin.elim0 a
  before_trans a := Fin.elim0 a
  before_total a := Fin.elim0 a

/-- The ends of the arrow of the scalar. -/
theorem positions_scalarActs (b : Fin 2) :
    ((ComposableArrows.mk₁ scalarActs.{u}).obj b).positions = 2 - b.val := by
  fin_cases b <;> rfl

/-- Two points in order over the arrow of the scalar. -/
def scalarArrow : nerve (ULift.{u + 1} (Fin 2)) ⟶ nerve HeckeActionOperad.{u + 1} where
  app _ := ↾fun c => (c ⋙ (Monotone.functor (f := ULift.down)
    fun (_ _ : ULift.{u + 1} (Fin 2)) h => h) ⋙
    (ComposableArrows.mk₁ scalarActs.{u} : ComposableArrows HeckeActionOperad.{u + 1} 1) : _)
  naturality _ _ _ := rfl

/-- The two points map injectively. -/
instance : Mono scalarArrow.{u} := by
  refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun d => ?_
  rw [CategoryTheory.mono_iff_injective]
  intro c c' h
  have hobj : ∀ i, c.obj i = c'.obj i := fun i => by
    have := congrArg HeckeActionOperad.positions (Functor.congr_obj h i)
    change ((ComposableArrows.mk₁ scalarActs.{u}).obj (c.obj i).down).positions =
      ((ComposableArrows.mk₁ scalarActs.{u}).obj (c'.obj i).down).positions at this
    rw [positions_scalarActs, positions_scalarActs] at this
    refine ULift.ext _ _ (Fin.ext ?_)
    have := (c.obj i).down.isLt
    have := (c'.obj i).down.isLt
    omega
  exact CategoryTheory.Functor.ext hobj fun _ _ _ => Subsingleton.elim _ _

/-- The upper two of three points lie over the end of the arrow. -/
def threeToTwo : ULift.{u + 1} (Fin 3) ⥤ ULift.{u + 1} (Fin 2) :=
  Monotone.functor (f := fun a => ULift.up (![0, 1, 1] a.down)) fun a b h => by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    fin_cases a <;> fin_cases b <;> first | decide | exact absurd h (by decide)

/-- The first and the last of three points. -/
def twoToThree : ULift.{u + 1} (Fin 2) ⥤ ULift.{u + 1} (Fin 3) :=
  Monotone.functor (f := fun a => ULift.up (![0, 2] a.down)) fun a b h => by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    fin_cases a <;> fin_cases b <;> first | decide | exact absurd h (by decide)

/-- Three points in order over the arrow of the scalar. -/
def scalarArrowThree : nerve (ULift.{u + 1} (Fin 3)) ⟶ nerve HeckeActionOperad.{u + 1} :=
  nerveMap threeToTwo ≫ scalarArrow

/-- The long edge lies over the arrow. -/
theorem twoToThree_scalarArrowThree :
    nerveMap twoToThree.{u} ≫ scalarArrowThree = scalarArrow := by
  refine Eq.trans ?_ (Category.id_comp _)
  rw [scalarArrowThree, ← Category.assoc]
  refine congrArg (· ≫ scalarArrow.{u}) (NatTrans.ext (funext fun d =>
    ConcreteCategory.hom_ext _ _ fun c => ?_))
  refine CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ => Subsingleton.elim _ _
  change ULift.up (![0, 1, 1] (![0, 2] (c.obj i).down)) = c.obj i
  obtain ⟨a⟩ := c.obj i
  fin_cases a <;> rfl

/-- **The long edge is not locally coCartesian**: the short one does not factor through it. -/
theorem not_isLocallyCoCartesianEdge_long (e : (nerve (ULift.{u + 1} (Fin 3))) _⦋1⦌)
    (h₀ : e.obj 0 = ULift.up 0) (h₁ : e.obj 1 = ULift.up 2) :
    ¬ IsLocallyCoCartesianEdge scalarArrowThree.{u} e := by
  intro he
  let f : Δ[1] ⟶ nerve HeckeActionOperad.{u + 1} :=
    SSet.yonedaEquiv.symm (scalarArrowThree.{u}.app _ e)
  let s : (nerve (ULift.{u + 1} (Fin 3))) _⦋1⦌ :=
    ComposableArrows.mk₁ (homOfLE (Fin.zero_le _ : (ULift.up 0 : ULift.{u + 1} (Fin 3)) ≤ ULift.up 1))
  have hs : scalarArrowThree.{u}.app _ s = scalarArrowThree.app _ e := by
    refine congrArg (scalarArrow.{u}.app _) (CategoryTheory.Functor.ext (fun i => ?_)
      fun _ _ _ => Subsingleton.elim _ _)
    change ULift.up (![0, 1, 1] (s.obj i).down) = ULift.up (![0, 1, 1] (e.obj i).down)
    fin_cases i
    · exact congrArg (fun a : ULift.{u + 1} (Fin 3) => ULift.up (![0, 1, 1] a.down)) h₀.symm
    · exact Eq.trans (b := ULift.up (![0, 1, 1] (2 : Fin 3))) rfl
        (congrArg (fun a : ULift.{u + 1} (Fin 3) => ULift.up (![0, 1, 1] a.down)) h₁.symm)
  let s' : Δ[1] ⟶ pullback scalarArrowThree.{u} f := pullback.lift (SSet.yonedaEquiv.symm s) (𝟙 _)
    ((SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg SSet.yonedaEquiv.symm hs).trans (Category.id_comp _).symm))
  let π : pullback scalarArrowThree.{u} f ⟶ nerve (ULift.{u + 1} (Fin 3)) := pullback.fst _ _
  have he' : π.app _ (edgeOverImage scalarArrowThree e) = e := by
    rw [edgeOverImage, ← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hs' : π.app _ (SSet.yonedaEquiv s') = s := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hv : (nerve (ULift.{u + 1} (Fin 3))).δ 1 s = (nerve (ULift.{u + 1} (Fin 3))).δ 1 e :=
    ComposableArrows.ext₀ h₀.symm
  have hd : (pullback scalarArrowThree.{u} f).δ 1 (SSet.yonedaEquiv s') =
      (pullback scalarArrowThree.{u} f).δ 1 (edgeOverImage scalarArrowThree e) := by
    apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm ((pullback scalarArrowThree.{u} f).map _ (SSet.yonedaEquiv s')) =
      SSet.yonedaEquiv.symm ((pullback scalarArrowThree.{u} f).map _ (edgeOverImage scalarArrowThree e))
    rw [← SSet.yonedaEquiv_symm_naturality_left, ← SSet.yonedaEquiv_symm_naturality_left, edgeOverImage,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst,
        SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_naturality_left]
      exact congrArg _ hv
    · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
  let τ : (Δ[1] : SSet.{u + 1}) _⦋2⦌ :=
    (Δ[1] : SSet.{u + 1}).σ 1 (SSet.yonedaEquiv (𝟙 _))
  have hsnd : ∀ g : Δ[1] ⟶ pullback scalarArrowThree.{u} f, g ≫ pullback.snd _ _ = 𝟙 _ →
      (pullback.snd scalarArrowThree.{u} f).app _ (SSet.yonedaEquiv g) = SSet.yonedaEquiv (𝟙 _) :=
    fun g hg => (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg _ hg)
  obtain ⟨σ, hσ₂, hσ₁, -⟩ := IsCoCartesianEdge.exists_two_simplex he (SSet.yonedaEquiv s') hd τ
    ((SSet.δ_comp_σ_succ_apply (i := 1) _).trans (hsnd _ (pullback.lift_snd _ _ _)).symm)
    ((SSet.δ_comp_σ_self_apply (i := 1) _).trans (hsnd _ (pullback.lift_snd _ _ _)).symm)
  let c : (nerve (ULift.{u + 1} (Fin 3))) _⦋2⦌ := π.app _ σ
  have c₂ : (nerve (ULift.{u + 1} (Fin 3))).δ 2 c = e :=
    (SSet.δ_naturality_apply π _ σ).symm.trans ((congrArg _ hσ₂).trans he')
  have c₁ : (nerve (ULift.{u + 1} (Fin 3))).δ 1 c = s :=
    (SSet.δ_naturality_apply π _ σ).symm.trans ((congrArg _ hσ₁).trans hs')
  have a : c.obj 1 = ULift.up 2 :=
    (congrArg (fun w : ComposableArrows (ULift.{u + 1} (Fin 3)) 1 => w.obj 1) c₂).trans h₁
  have b : c.obj 2 = ULift.up 1 :=
    congrArg (fun w : ComposableArrows (ULift.{u + 1} (Fin 3)) 1 => w.obj 1) c₁
  have hle : c.obj 1 ≤ c.obj 2 := leOfHom (c.map (homOfLE (by decide : (1 : Fin 3) ≤ 2)))
  rw [a, b] at hle
  exact absurd (show (2 : Fin 3) ≤ 1 from hle) (by decide)

/-- The end of the two points, over the module without labels. -/
def scalarArrowEnd : (Δ[0] : SSet.{u + 1}) ⟶
    fibre scalarArrow.{u} (ComposableArrows.mk₀ (HeckeActionOperad.moduleObject 0)) :=
  SSet.const ⟨nerveEquiv.symm (ULift.up 1),
    (vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ rfl)⟩

/-- The last of the three points, over the module without labels. -/
def scalarArrowThreeEnd : (Δ[0] : SSet.{u + 1}) ⟶
    fibre scalarArrowThree.{u} (ComposableArrows.mk₀ (HeckeActionOperad.moduleObject 0)) :=
  SSet.const ⟨nerveEquiv.symm (ULift.up 2),
    (vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ rfl)⟩

end LanglandsStatement

end
