import Canon.Lemmas.InfinityCat.KanExtension.Extension
import Canon.Lemmas.SSet.JoyalHorn.Dual
import Canon.Lemmas.SSet.NerveOppositeCategory

/-!
# Extension of relative right Kan extensions

Reading chains backwards and times downwards turns a map on chains in `Q × [k]` into one on
chains in `Qᵒᵖ × [k]` with values in the opposite simplicial set.  So the extension theorem for
relative left Kan extensions gives the one for relative right Kan extensions, with limit cones
read as colimit cones in the opposite (Lurie, *Higher topos theory*, Proposition 4.3.2.15).

## Main definitions and results

* `InfinityCat.KanExtension.dual`: the map on chains read backwards.
* `InfinityCat.KanExtension.exists_extension_dual`
-/

universe v u

open CategoryTheory Simplicial SSet Opposite
open InfinityCat.Stair

namespace InfinityCat.KanExtension

section Reverse

variable {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ Dᵒᵖ)

/-- The chains that, read backwards through a contravariant functor, lie in a subcomplex. -/
def reverseSubcomplex (R : (nerve D).Subcomplex) : (nerve C).Subcomplex where
  obj d := {x | opObjEquiv ((nerveReverseAlong F).app d x) ∈ R.obj d}
  map {d d'} φ x hx := by
    change opObjEquiv ((nerveReverseAlong F).app d' ((nerve C).map φ x)) ∈ R.obj d'
    rw [NatTrans.naturality_apply]
    exact R.map (SimplexCategory.rev.map φ.unop).op hx

/-- Reading backwards, between the two subcomplexes. -/
def reverseRestrict (R : (nerve D).Subcomplex) :
    (reverseSubcomplex F R : SSet.{max u v}) ⟶ (R : SSet.{max u v}).op where
  app d := ↾fun x ↦ opObjEquiv.symm ⟨opObjEquiv ((nerveReverseAlong F).app d x.1), x.2⟩
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    exact congrArg opObjEquiv (NatTrans.naturality_apply (nerveReverseAlong F) φ x.1)

variable {X : SSet.{max u v}}

/-- A map on the nerve of `D` read on chains of `C` backwards. -/
def dual (g : nerve D ⟶ X) : nerve C ⟶ X.op :=
  nerveReverseAlong F ≫ opFunctor.map g

/-- Reading backwards twice changes nothing, if the functors are inverse to each other. -/
theorem reverse_reverse (F' : D ⥤ Cᵒᵖ) (hFF' : F' ⋙ F.leftOp = 𝟭 D) (d : SimplexCategoryᵒᵖ)
    (x : (nerve D).obj d) :
    opObjEquiv ((nerveReverseAlong F).app d (opObjEquiv ((nerveReverseAlong F').app d x))) = x := by
  suffices h : reversedChain F (reversedChain F' (x : ComposableArrows D d.unop.len)) =
      (x : ComposableArrows D d.unop.len) ⋙ F' ⋙ F.leftOp by
    exact h.trans ((congrArg ((x : ComposableArrows D d.unop.len) ⋙ ·) hFF').trans
      (Functor.comp_id _))
  let c : ComposableArrows D d.unop.len := x
  change reversedChain F (reversedChain F' c) = c ⋙ F' ⋙ F.leftOp
  refine CategoryTheory.Functor.hext (fun i ↦ ?_) fun i j f ↦ ?_
  · change (F.obj (F'.obj (c.obj i.rev.rev)).unop).unop = (F.obj (F'.obj (c.obj i)).unop).unop
    rw [Fin.rev_rev]
  · have key : ∀ {a b a' b' : Fin (d.unop.len + 1)} (g : a ⟶ b) (g' : a' ⟶ b'), a = a' → b = b' →
        HEq (F.map (F'.map (c.map g)).unop).unop (F.map (F'.map (c.map g')).unop).unop := by
      intro a b a' b' g g' ha hb
      subst ha hb
      rw [Subsingleton.elim g g']
    exact key _ f (Fin.rev_rev _) (Fin.rev_rev _)

end Reverse

variable {Q : Type (max u v)} [Category.{v} Q] {k : ℕ}

variable (Q k) in
/-- The opposite of the category with times, with the times reversed. -/
@[simps]
def reverseTime : Qᵒᵖ × Fin (k + 1) ⥤ (Q × Fin (k + 1))ᵒᵖ where
  obj a := op (a.1.unop, a.2.rev)
  map f := (Prod.mkHom f.1.unop (homOfLE (Fin.rev_le_rev.2 (leOfHom f.2)))).op

variable (Q k) in
/-- The inverse of the reversal of times. -/
@[simps]
def reverseTimeInv : Q × Fin (k + 1) ⥤ (Qᵒᵖ × Fin (k + 1))ᵒᵖ where
  obj a := op (op a.1, a.2.rev)
  map f := (Prod.mkHom f.1.op (homOfLE (Fin.rev_le_rev.2 (leOfHom f.2)))).op

/-- The two reversals are inverse to each other. -/
theorem reverseTimeInv_comp_leftOp : reverseTimeInv Q k ⋙ (reverseTime Q k).leftOp = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ ↦ Prod.ext rfl (Fin.rev_rev _)) fun _ _ f ↦
    ((Arrow.mk_eq_mk_iff _ _).1 (arrow_ext (f := (reverseTimeInv Q k ⋙ (reverseTime Q k).leftOp).map f)
      (g := f) rfl (Fin.rev_rev _) (Fin.rev_rev _))).2.2

/-- The two reversals are inverse to each other. -/
theorem reverseTime_comp_leftOp : reverseTime Q k ⋙ (reverseTimeInv Q k).leftOp = 𝟭 _ :=
  CategoryTheory.Functor.ext (fun _ ↦ Prod.ext rfl (Fin.rev_rev _)) fun _ _ f ↦
    ((Arrow.mk_eq_mk_iff _ _).1 (arrow_ext (f := (reverseTime Q k ⋙ (reverseTimeInv Q k).leftOp).map f)
      (g := f) rfl (Fin.rev_rev _) (Fin.rev_rev _))).2.2

variable {X S : SSet.{max u v}} {q : X ⟶ S} {Y : Qᵒᵖ → Prop}
  {R : (nerve (Q × Fin (k + 1))).Subcomplex}

/-- A map on a part whose reverse is closed under stairs and cones extends with given limit cones
at the outside objects of the last time. -/
theorem exists_extension_dual_of_cones [InnerFibration q]
    (hR : IsStairClosed Y (reverseSubcomplex (reverseTime Q k) R))
    (hclosed : IsConeClosed Y (reverseSubcomplex (reverseTime Q k) R))
    (f : (R : SSet.{max u v}) ⟶ X) (v : nerve (Q × Fin (k + 1)) ⟶ S) (hfv : f ≫ q = R.ι ≫ v)
    (F : ∀ π : ComposableArrows (Qᵒᵖ × Fin (k + 1)) 0, IsStart Y π →
      (nerve (Join (Below Y (π.obj 0).1) (Fin 1)) ⟶ X.op))
    (hFv : ∀ π hπ, F π hπ ≫ opFunctor.map q =
      nerveMap (coneFunctor Y π) ≫ dual (reverseTime Q k) v)
    (hF : ∀ π hπ, NerveCone.IsColimitOver (opFunctor.map q) (F π hπ))
    (hFf : ∀ π hπ d x (hx : (nerveMap (coneFunctor Y π)).app d x ∈
        (reverseSubcomplex (reverseTime Q k) R).obj d),
      (F π hπ).app d x =
        (reverseRestrict (reverseTime Q k) R ≫ opFunctor.map f).app d ⟨_, hx⟩) :
    ∃ G : nerve (Q × Fin (k + 1)) ⟶ X, R.ι ≫ G = f ∧ G ≫ q = v ∧
      ∀ π hπ, nerveMap (coneFunctor Y π) ≫ dual (reverseTime Q k) G = F π hπ := by
  have := SSet.JoyalHorn.innerFibration_op (F := q)
  obtain ⟨G', hG', hG'v, hG'c⟩ := exists_extension_of_cones hR hclosed
    (reverseRestrict (reverseTime Q k) R ≫ opFunctor.map f) (dual (reverseTime Q k) v) (by
      ext d x
      exact congrArg opObjEquiv.symm
        (congrArg (fun φ ↦ φ.app d ⟨_, x.2⟩) hfv)) F hFv hF hFf
  let G : nerve (Q × Fin (k + 1)) ⟶ X :=
    dual (reverseTimeInv Q k) G' ≫ opFunctorCompOpFunctorIso.hom.app X
  have hG : ∀ d x, G.app d x =
      opObjEquiv (G'.app d (opObjEquiv ((nerveReverseAlong (reverseTimeInv Q k)).app d x))) :=
    fun d x ↦ rfl
  refine ⟨G, ?_, ?_, fun π hπ ↦ ?_⟩
  · ext d ⟨x, hx⟩
    have hx' : opObjEquiv ((nerveReverseAlong (reverseTimeInv Q k)).app d x) ∈
        (reverseSubcomplex (reverseTime Q k) R).obj d := by
      change _ ∈ R.obj d
      rwa [reverse_reverse _ _ reverseTimeInv_comp_leftOp]
    refine (congrArg opObjEquiv (congrArg (fun φ ↦ φ.app d ⟨_, hx'⟩) hG')).trans ?_
    exact congrArg (f.app d) (Subtype.ext (reverse_reverse _ _ reverseTimeInv_comp_leftOp d x))
  · ext d x
    refine (congrArg opObjEquiv (congrArg (fun φ ↦ φ.app d (opObjEquiv
      ((nerveReverseAlong (reverseTimeInv Q k)).app d x))) hG'v)).trans ?_
    exact congrArg (v.app d) (reverse_reverse _ _ reverseTimeInv_comp_leftOp d x)
  · rw [← hG'c π hπ]
    congr 1
    ext d x
    refine congrArg opObjEquiv.symm ((hG d _).trans (congrArg opObjEquiv (congrArg (G'.app d) ?_)))
    exact reverse_reverse _ _ reverseTime_comp_leftOp d x


/-- **Extension of relative right Kan extensions.**  A map on a part whose reverse is closed
under stairs and cones extends, with limit cones at the outside objects of the last time, as
soon as it has them there.  A limit cone over `q` is a colimit cone over the opposite of `q`. -/
theorem exists_extension_dual [InnerFibration q]
    (hR : IsStairClosed Y (reverseSubcomplex (reverseTime Q k) R))
    (hclosed : IsConeClosed Y (reverseSubcomplex (reverseTime Q k) R))
    (f : (R : SSet.{max u v}) ⟶ X) (v : nerve (Q × Fin (k + 1)) ⟶ S) (hfv : f ≫ q = R.ι ≫ v)
    (hcone : ∀ π : ComposableArrows (Qᵒᵖ × Fin (k + 1)) 0, IsStart Y π →
      ∃ F : nerve (Join (Below Y (π.obj 0).1) (Fin 1)) ⟶ X.op,
        F ≫ opFunctor.map q = nerveMap (coneFunctor Y π) ≫ dual (reverseTime Q k) v ∧
          NerveCone.IsColimitOver (opFunctor.map q) F ∧
          ∀ d x (hx : (nerveMap (coneFunctor Y π)).app d x ∈
              (reverseSubcomplex (reverseTime Q k) R).obj d),
            F.app d x = (reverseRestrict (reverseTime Q k) R ≫ opFunctor.map f).app d ⟨_, hx⟩) :
    ∃ G : nerve (Q × Fin (k + 1)) ⟶ X, R.ι ≫ G = f ∧ G ≫ q = v ∧
      ∀ π : ComposableArrows (Qᵒᵖ × Fin (k + 1)) 0, IsStart Y π →
        NerveCone.IsColimitOver (opFunctor.map q)
          (nerveMap (coneFunctor Y π) ≫ dual (reverseTime Q k) G) := by
  choose F hFv hF hFf using hcone
  obtain ⟨G, hG, hGv, hGF⟩ := exists_extension_dual_of_cones hR hclosed f v hfv F hFv hF hFf
  exact ⟨G, hG, hGv, fun π hπ ↦ (hGF π hπ).symm ▸ hF π hπ⟩

end InfinityCat.KanExtension
