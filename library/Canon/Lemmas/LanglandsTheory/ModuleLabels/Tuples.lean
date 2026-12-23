import Canon.LanglandsStatement.LocalSystemsWithTuples
import Canon.Lemmas.LanglandsTheory.ModuleLabels.Triples

/-!
# Tuples over the identity of the module with labels

The tuples of Hecke operations with the identity of the module with `n` labels as operation are the
tuples of `n` points of the curve: the labels form one cluster, so there is no condition on them.

## Main definitions and results

* `LanglandsTheory.ModuleLabels.labelIdentity n`: the operation.
* `LanglandsTheory.ModuleLabels.labelTuples X n`: the points of the de Rham stack of the `n`-th power
  of the curve as tuples over it, a monomorphism.
* `LanglandsTheory.ModuleLabels.exists_eq_labelTuples`: every tuple over it is one of these.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  LanglandsStatement.HeckeActionOperad
open LanglandsTheory.SpectralFibration (tupleChains isDiscreteLeftFibration_heckeTuples)

noncomputable section

namespace LanglandsTheory.ModuleLabels

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) (n : ℕ)

/-- The position of the module in the object with `n` labels. -/
abbrev labelRoot : Fin (HeckeActionOperad.toFinPtd.obj (moduleObject.{u + 1} n)).card :=
  (Fin.natAdd _ (Fin.last _) : Fin (moduleObject.{u + 1} n).positions)

/-- It is the only position. -/
theorem eq_labelRoot
    (s : Fin (HeckeActionOperad.toFinPtd.obj (moduleObject.{u + 1} n)).card) :
    s = labelRoot.{u} n :=
  Subsingleton.elim (α := Fin 1) s (labelRoot.{u} n)

/-- The identity operation of the module with `n` labels. -/
abbrev labelIdentity : HeckeOperation.{u} :=
  Operation.identity (moduleObject.{u + 1} n) (labelRoot.{u} n)

/-- Its output is the module. -/
theorem outputSlot_labelIdentity : outputSlot (labelIdentity.{u} n) = .module :=
  (slot_natAdd _).trans Fin.lastCases_last

/-- It has `n` labels. -/
theorem labels_labelIdentity : (outputSlot (labelIdentity.{u} n)).labels = n :=
  congrArg Slot.labels (outputSlot_labelIdentity n)

/-- Its labels form one cluster. -/
theorem sameCluster_labelIdentity (i j : Fin (outputSlot (labelIdentity.{u} n)).labels) :
    (outputSlot (labelIdentity.{u} n)).SameCluster i j := by
  have h : ∀ (s : Slot (moduleObject.{u + 1} n)), s = .module → ∀ i j, s.SameCluster i j := by
    rintro s rfl i j
    trivial
  exact h _ (outputSlot_labelIdentity n) i j

/-- Tuples of points, as tuples over the identity of the module with `n` labels. -/
def labelTupleFunctor :
    (tupleFunctor X (ULift.{u} (Fin n))).Elements ⥤ (heckeTupleFunctor X).Elements where
  obj e := ⟨(labelIdentity n, e.1),
    ⟨⟨fun i => e.2.down ⟨Fin.cast (labels_labelIdentity n) i⟩,
      fun i j h => (h (sameCluster_labelIdentity n i j)).elim⟩⟩⟩
  map {e e'} f := ⟨(𝟙 _, f.1), congrArg ULift.up (Subtype.ext (funext fun i => by
    refine Eq.trans ?_ (congrFun (congrArg ULift.down f.2) ⟨Fin.cast (labels_labelIdentity n) i⟩)
    exact congrArg (fun l => (algSpec (CommRingCat.of k)).map f.1.op ≫
      e.2.down ⟨Fin.cast (labels_labelIdentity n) l⟩) (slotLabel_id _ _ i)))⟩
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ (Prod.ext (Category.id_comp _).symm rfl)

/-- **The points of the de Rham stack of the power of the curve as tuples over the module.** -/
def labelTuples : (tuplesDeRham X (ULift.{u} (Fin n))).points ⟶ (heckeTuples X).left :=
  pullback.lift
    (lift (SSet.const (nerveEquiv.symm (labelIdentity n)))
      (tuplesDeRham X (ULift.{u} (Fin n))).proj)
    (pullback.snd _ _ ≫ nerveMap (labelTupleFunctor X n))
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z =>
      congrArg (fun c => Functor.prod' _ c) (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := animatedAlgebras.reducedPiZero k)
          (g := nerveMap (CategoryOfElements.π (tupleFunctor X (ULift.{u} (Fin n)))))) d) z)))

/-- Their operation is the identity of the module. -/
theorem labelTuples_operations :
    labelTuples X n ≫ (heckeTuples X).hom ≫ fst _ _ =
      SSet.const (nerveEquiv.symm (labelIdentity n)) :=
  (pullback.lift_fst_assoc _ _ _ _).trans (lift_fst _ _)

/-- Their algebras are the given ones. -/
theorem labelTuples_toAlgebras :
    labelTuples X n ≫ heckeTuples.toAlgebras X = (tuplesDeRham X (ULift.{u} (Fin n))).proj :=
  (pullback.lift_fst_assoc _ _ _ _).trans (lift_snd _ _)

/-- Their chains are the tuples of the labels. -/
theorem labelTuples_chains :
    labelTuples X n ≫ tupleChains X = pullback.snd _ _ ≫ nerveMap (labelTupleFunctor X n) :=
  pullback.lift_snd _ _ _

/-- Families of these tuples have module output. -/
theorem hasModuleOutput_comp_labelTuples {M : SSet.{u + 1}}
    (τ : M ⟶ (tuplesDeRham X (ULift.{u} (Fin n))).points) :
    HasModuleOutput (τ ≫ labelTuples X n) :=
  (HasModuleOutput.of_const (outputSlot_labelIdentity n) (labelTuples_operations X n)).comp τ

/-- The tuples over the module are those of the labels, on objects. -/
theorem labelTupleFunctor_injective :
    Function.Injective (labelTupleFunctor X n).obj := by
  rintro ⟨R, ⟨x⟩⟩ ⟨R', ⟨x'⟩⟩ h
  obtain rfl : R = R' := congrArg (fun c : (heckeTupleFunctor X).Elements => c.1.2) h
  have e := congrArg (fun z => (ULift.down z).1) (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  refine congrArg (fun z => (⟨R, ⟨z⟩⟩ : (tupleFunctor X (ULift.{u} (Fin n))).Elements))
    (funext fun i => ?_)
  exact congrFun e (Fin.cast (labels_labelIdentity n).symm i.down)

/-- Every tuple over the identity of the module is one of the labels, on objects. -/
theorem exists_labelTupleFunctor_obj_eq (c : (heckeTupleFunctor X).Elements)
    (hc : c.1.1 = labelIdentity n) :
    ∃ e, (labelTupleFunctor X n).obj e = c := by
  obtain ⟨⟨ρ, R⟩, ⟨x⟩⟩ := c
  obtain rfl : ρ = labelIdentity n := hc
  exact ⟨⟨R, ⟨fun i => x.1 (Fin.cast (labels_labelIdentity n).symm i.down)⟩⟩,
    congrArg (fun z => (⟨(labelIdentity n, R), ⟨z⟩⟩ : (heckeTupleFunctor X).Elements))
      (Subtype.ext rfl)⟩

/-- Simplices of a fibre product with the same images are equal. -/
theorem pullback_simplex_ext {A B C : SSet.{u + 1}} {f : A ⟶ C} {g : B ⟶ C} {m : ℕ}
    {y y' : (pullback f g) _⦋m⦌}
    (h₁ : (pullback.fst f g).app _ y = (pullback.fst f g).app _ y')
    (h₂ : (pullback.snd f g).app _ y = (pullback.snd f g).app _ y') : y = y' := by
  refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_) <;>
    refine SSet.yonedaEquiv.injective ?_ <;>
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exacts [h₁, h₂]

/-- Every vertex over the identity of the module comes from a tuple of the labels. -/
theorem exists_labelTuples_vertex (v : (heckeTuples X).left _⦋0⦌)
    (hv : ((heckeTuples X).hom ≫ fst _ _).app _ v = nerveEquiv.symm (labelIdentity n)) :
    ∃ x, (labelTuples X n).app _ x = v := by
  let a := (heckeTuples.toAlgebras X).app _ v
  let c := nerveEquiv ((tupleChains X).app _ v)
  have hop : (SpectralFibration.tupleOperations X).app _ ((tupleChains X).app _ v) =
      nerveEquiv.symm (labelIdentity n) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (SpectralFibration.tupleChains_operations X) _) v).trans hv
  have hc₁ : c.1.1 = labelIdentity n :=
    (congrArg nerveEquiv hop).trans (nerveEquiv.apply_symm_apply _)
  obtain ⟨e, he⟩ := exists_labelTupleFunctor_obj_eq X n c hc₁
  let ev : (nerve (tupleFunctor X (ULift.{u} (Fin n))).Elements : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm e
  have hea : (nerveMap (CategoryOfElements.π (tupleFunctor X (ULift.{u} (Fin n))))).app _ ev =
      (animatedAlgebras.reducedPiZero k).app _ a := by
    refine nerveEquiv.injective ?_
    refine (congrArg (fun z : (heckeTupleFunctor X).Elements => z.1.2) he).trans ?_
    exact congrArg nerveEquiv (ConcreteCategory.congr_hom (NatTrans.congr_app
      (SpectralFibration.tupleChains_algebras X) _) v)
  let x := SSet.yonedaEquiv (pullback.lift (f := animatedAlgebras.reducedPiZero k)
    (g := nerveMap (CategoryOfElements.π (tupleFunctor X (ULift.{u} (Fin n)))))
    (SSet.yonedaEquiv.symm a) (SSet.yonedaEquiv.symm ev) (by
      refine SSet.yonedaEquiv.injective ?_
      simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hea.symm))
  have hx₁ : (tuplesDeRham X (ULift.{u} (Fin n))).proj.app _ x = a :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans (Equiv.apply_symm_apply _ _))
  have hx₂ : (pullback.snd (animatedAlgebras.reducedPiZero k)
      (nerveMap (CategoryOfElements.π (tupleFunctor X (ULift.{u} (Fin n)))))).app _ x = ev :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ _)).trans (Equiv.apply_symm_apply _ _))
  refine ⟨x, pullback_simplex_ext (Prod.ext ?_ ?_) ?_⟩
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (labelTuples_operations X n) _) x).trans
      hv.symm
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (labelTuples_toAlgebras X n) _) x).trans
      hx₁
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (labelTuples_chains X n) _) x).trans ?_
    refine nerveEquiv.injective ?_
    exact (congrArg (fun z => (labelTupleFunctor X n).obj (nerveEquiv z)) hx₂).trans
      ((congrArg (labelTupleFunctor X n).obj (nerveEquiv.apply_symm_apply e)).trans he)

/-- The tuples of the labels are tuples over the module in one way only. -/
theorem labelTuples_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((labelTuples X n).app d) := by
  obtain ⟨⟨m⟩⟩ := d
  intro y y' h
  have hproj : ∀ {l : ℕ} (z z' : (tuplesDeRham X (ULift.{u} (Fin n))).points _⦋l⦌),
      (labelTuples X n).app _ z = (labelTuples X n).app _ z' →
        (tuplesDeRham X (ULift.{u} (Fin n))).proj.app _ z =
          (tuplesDeRham X (ULift.{u} (Fin n))).proj.app _ z' := fun z z' e =>
    (ConcreteCategory.congr_hom (NatTrans.congr_app (labelTuples_toAlgebras X n) _) z).symm.trans
      ((congrArg ((heckeTuples.toAlgebras X).app _) e).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (labelTuples_toAlgebras X n) _) z'))
  refine (isDiscreteLeftFibration_nerveElements _ _).eq_of_app_eq (hproj y y' h) ?_
  have h₀ := (vertexOf_app (labelTuples X n) y 0).symm.trans
    ((congrArg (vertexOf · 0) h).trans (vertexOf_app (labelTuples X n) y' 0))
  refine pullback_simplex_ext (hproj _ _ h₀) (nerveEquiv.injective
    (labelTupleFunctor_injective X n ?_))
  exact congrArg nerveEquiv
    (((ConcreteCategory.congr_hom (NatTrans.congr_app (labelTuples_chains X n) _) _).symm.trans
      (congrArg ((tupleChains X).app _) h₀)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (labelTuples_chains X n) _) _))

instance : Mono (labelTuples X n) :=
  (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2 (labelTuples_injective X n d)

/-- **Every tuple over the identity of the module is a tuple of the labels.** -/
theorem exists_eq_labelTuples {M : SSet.{u + 1}} (σ : M ⟶ (heckeTuples X).left)
    (h : σ ≫ (heckeTuples X).hom ≫ fst _ _ = SSet.const (nerveEquiv.symm (labelIdentity n))) :
    ∃ τ : M ⟶ (tuplesDeRham X (ULift.{u} (Fin n))).points, τ ≫ labelTuples X n = σ := by
  have hex : ∀ d (s : M.obj d), ∃ y, (labelTuples X n).app d y = σ.app d s := by
    rintro ⟨⟨m⟩⟩ s
    obtain ⟨x, hx⟩ := exists_labelTuples_vertex X n (vertexOf (σ.app _ s) 0) (by
      refine (congrArg (((heckeTuples X).hom ≫ fst _ _).app _) (vertexOf_app σ s 0)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h _) (vertexOf s 0))
    have hxp : (tuplesDeRham X (ULift.{u} (Fin n))).proj.app _ x =
        vertexOf ((heckeTuples.toAlgebras X).app _ (σ.app _ s)) 0 :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (labelTuples_toAlgebras X n) _) x).symm.trans
        ((congrArg ((heckeTuples.toAlgebras X).app _) hx).trans
          (vertexOf_app (heckeTuples.toAlgebras X) (σ.app _ s) 0).symm)
    obtain ⟨y, ⟨hy, hy₀⟩, -⟩ := isDiscreteLeftFibration_nerveElements
      (animatedAlgebras.reducedPiZero k) (tupleFunctor X (ULift.{u} (Fin n))) m _ x hxp
    refine ⟨y, (isDiscreteLeftFibration_heckeTuples X).eq_of_app_eq (Prod.ext ?_ ?_) ?_⟩
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (labelTuples_operations X n) _) y).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app h _) s).symm
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (labelTuples_toAlgebras X n) _) y).trans
        hy
    · exact (vertexOf_app (labelTuples X n) y 0).trans
        ((congrArg ((labelTuples X n).app _) hy₀).trans hx)
  choose f hf using hex
  refine ⟨{ app d := ↾(f d)
            naturality d d' θ := ConcreteCategory.hom_ext _ _ fun s => ?_ },
    NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun s => hf d s)⟩
  refine labelTuples_injective X n d' ?_
  exact (hf d' _).trans ((NatTrans.naturality_apply σ θ s).trans
    (((congrArg ((heckeTuples X).left.map θ) (hf d s)).symm).trans
      (NatTrans.naturality_apply (labelTuples X n) θ (f d s)).symm))

end LanglandsTheory.ModuleLabels

end
