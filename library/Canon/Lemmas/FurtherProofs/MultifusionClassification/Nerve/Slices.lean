/-
Functors over a category that are weak equivalences of nerves on all slices.
-/
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.CoefficientBar

/-!
# Relative Theorem A

A functor `F : A ⥤ B` over a category `G` is a weak equivalence of nerves if it is one on the
slices over all objects of `G`, as in Quillen's Theorem A.  For `q : C ⥤ G` the strings `s` of `G`
together with strings of objects of `C` over the first object of `s` form a bisimplicial set. In one
direction it consists of the nerves of the slices, so `F` is a weak equivalence there. In the other
one it consists of the nerves of categories of objects under an object of `G`, which are
contractible, so its diagonal is weakly equivalent to the nerve of `C`.

## Main results

* `FurtherProofs.MultifusionClassification.isWeakEquivalence_nerveMap_of_slices`: **relative
  Theorem A**.
-/

universe v u v' u'

open CategoryTheory HigherCat MonoidalCategory CartesianMonoidalCategory
open CobordismProgram.Bisimplicial

namespace FurtherProofs.MultifusionClassification

/-- Functors to a comma category agree if their two parts and their maps do. -/
theorem comma_functor_ext {J A B T : Type*} [Category* J] [Category* A] [Category* B] [Category* T]
    {L : A ⥤ T} {R : B ⥤ T} {x y : J ⥤ Comma L R} (h₁ : x ⋙ Comma.fst L R = y ⋙ Comma.fst L R)
    (h₂ : x ⋙ Comma.snd L R = y ⋙ Comma.snd L R) (h : ∀ j, HEq (x.obj j).hom (y.obj j).hom) :
    x = y := by
  have key {a a' : J ⥤ A} {b b' : J ⥤ B} {f : a ⋙ L ⟶ b ⋙ R} {f' : a' ⋙ L ⟶ b' ⋙ R}
      (h₁ : a = a') (h₂ : b = b') (h : ∀ j, HEq (f.app j) (f'.app j)) :
      ({ obj := fun j => ⟨_, _, f.app j⟩
         map := fun m => ⟨a.map m, b.map m, f.naturality m⟩ } : J ⥤ Comma L R) =
      { obj := fun j => ⟨_, _, f'.app j⟩
        map := fun m => ⟨a'.map m, b'.map m, f'.naturality m⟩ } := by
    subst h₁ h₂
    obtain rfl : f = f' := NatTrans.ext (funext fun j => eq_of_heq (h j))
    rfl
  exact key (f := Functor.whiskerLeft x (Comma.natTrans L R))
    (f' := Functor.whiskerLeft y (Comma.natTrans L R)) h₁ h₂ h

section

variable {C G : Type*} [Category* C] [Category* G] {n : ℕ} {g : G}

/-- A string with a map to its first object, as a string of objects under an object. -/
def underString (s : ComposableArrows G n) (f : g ⟶ s.obj 0) : ComposableArrows (Under g) n :=
  s.toUnder g (fun j => f ≫ s.map (homOfLE (Fin.zero_le j))) fun m => by
    rw [Category.assoc, ← s.map_comp]
    rfl

/-- Every string of objects under an object is given by its first map. -/
theorem underString_forget (x : ComposableArrows (Under g) n) {f : g ⟶ (x.obj 0).right}
    (h : f = (x.obj 0).hom) : underString (x ⋙ Under.forget g) f = x :=
  comma_functor_ext rfl rfl fun j => heq_of_eq (by
    subst h
    exact Under.w (x.map (homOfLE (Fin.zero_le j))))

variable {q : C ⥤ G}

/-- A string with a map from the value at its last object, as a string of objects over an object. -/
def overString (c : ComposableArrows C n) (f : q.obj (c.obj (Fin.last n)) ⟶ g) :
    ComposableArrows (CostructuredArrow q g) n :=
  c.toCostructuredArrow q g (fun j => q.map (c.map (homOfLE (Fin.le_last j))) ≫ f) fun m => by
    rw [← Category.assoc, ← q.map_comp, ← c.map_comp]
    rfl

/-- Every string of objects over an object is given by its last map. -/
theorem overString_proj (x : ComposableArrows (CostructuredArrow q g) n)
    {f : q.obj (x.obj (Fin.last n)).left ⟶ g} (h : f = (x.obj (Fin.last n)).hom) :
    overString (x ⋙ CostructuredArrow.proj q g) f = x :=
  comma_functor_ext rfl rfl fun j => heq_of_eq (by
    subst h
    exact CostructuredArrow.w (x.map (homOfLE (Fin.le_last j))))

end

variable {C : Type (max u u')} [Category.{max v v'} C] {G : Type u'} [Category.{v'} G] (q : C ⥤ G)

/-- The strings of `G` with a string of objects of `C` over the first object. -/
def slices : SimplexCategoryᵒᵖ ⥤ SSet.{max u v u' v'} where
  obj m := sigmaSSet fun s : ComposableArrows (AsSmall.{max u v} G) m.unop.len =>
    nerve (CostructuredArrow q (AsSmall.down.obj (s.obj 0)))
  map {m m'} θ := sigmaDesc fun s =>
    nerveMap (CostructuredArrow.map
      (AsSmall.down.map (s.map (homOfLE (Fin.zero_le (θ.unop.toOrderHom 0)))))) ≫
      sigmaInj (fun s : ComposableArrows (AsSmall.{max u v} G) m'.unop.len =>
        nerve (CostructuredArrow q (AsSmall.down.obj (s.obj 0))))
        (s.whiskerLeft θ.unop.toOrderHom.monotone.functor)
  map_id m := by
    ext l ⟨s, x⟩
    refine congrArg (Sigma.mk s) (comma_functor_ext rfl rfl fun j => heq_of_eq ?_)
    exact (congrArg _ ((congrArg _ (s.map_id 0)).trans (AsSmall.down.map_id _))).trans
      (Category.comp_id _)
  map_comp θ θ' := by
    ext l ⟨s, x⟩
    refine congrArg (Sigma.mk _) (comma_functor_ext rfl rfl fun j => heq_of_eq ?_)
    exact (congrArg _ ((congrArg _ (s.map_comp (homOfLE _) (homOfLE _))).trans
      (AsSmall.down.map_comp _ _))).trans (Category.assoc _ _ _).symm

/-- The projection to the strings of `C`. -/
def slicesProj : slices.{v, u} q ⟶ (Functor.const _).obj (nerve C) where
  app m := { app := fun l => ↾fun z => z.2 ⋙ CostructuredArrow.proj _ _ }

/-- The strings of `G` over a string of `C`, as strings of objects under the value at its last
object. -/
def toCoslices (l : SimplexCategoryᵒᵖ) : (slices.{v, u} q).flip.obj l ⟶
    sigmaSSet fun c : ComposableArrows C l.unop.len =>
      nerve (Under (AsSmall.up.{v', u', max u v}.obj (q.obj (c.obj (Fin.last _))))) where
  app m := ↾fun z => ⟨z.2 ⋙ CostructuredArrow.proj _ _,
    underString z.1 (AsSmall.up.map (z.2.obj (Fin.last _)).hom)⟩
  naturality m m' θ := by
    ext ⟨s, y⟩
    refine congrArg (Sigma.mk _) (comma_functor_ext rfl rfl fun j => heq_of_eq ?_)
    exact (Category.assoc (AsSmall.up.map (y.obj (Fin.last _)).hom) _ _).trans
      (congrArg _ (s.map_comp (homOfLE _) (homOfLE _)).symm)

instance (l : SimplexCategoryᵒᵖ) : IsIso (toCoslices.{v, u} q l) := by
  have (m : SimplexCategoryᵒᵖ) : IsIso ((toCoslices.{v, u} q l).app m) := by
    refine (isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2
      ⟨fun z => ⟨z.2 ⋙ Under.forget _, overString z.1 (AsSmall.down.map (z.2.obj 0).hom)⟩,
        fun ⟨s, y⟩ => congrArg (Sigma.mk _) (overString_proj _ ?_),
        fun ⟨c, x⟩ => congrArg (Sigma.mk _) (underString_forget _ ?_)⟩)
    · exact congrArg AsSmall.down.map ((congrArg (AsSmall.up.map (y.obj (Fin.last _)).hom ≫ ·)
        (s.map_id 0)).trans (Category.comp_id _))
    · exact congrArg AsSmall.up.map ((congrArg (· ≫ AsSmall.down.map (x.obj 0).hom)
        ((congrArg q.map (c.map_id _)).trans (q.map_id _))).trans (Category.id_comp _))
  exact NatIso.isIso_of_isIso_app _

/-- The objects under an object form a contractible category. -/
theorem isWeakEquivalence_toUnit_nerve_under {D : Type u} [SmallCategory D] (g : D) :
    IsWeakEquivalence (toUnit (nerve (Under g))) :=
  isWeakEquivalence_of_homotopyInverse _
    { app := fun _ => ↾fun _ => (Functor.const _).obj (Under.mk (𝟙 g)) }
    (homotopyClass_nerveMap_eq (F := (Functor.const _).obj (Under.mk (𝟙 g))) (G := 𝟭 _)
      { app := fun x => Under.homMk x.hom }) (congrArg _ (toUnit_unique _ _))

/-- The projection to the strings of `C` is a weak equivalence of diagonals. -/
theorem isWeakEquivalence_slicesProj : IsWeakEquivalence (diag.map (slicesProj.{v, u} q)) := by
  refine SatakeTheory.AnimatedEquivalence.isWeakEquivalence_diag_map_of_flip _ fun l => ?_
  let e : sigmaSSet (fun _ : ComposableArrows C l.unop.len => 𝟙_ SSet.{max u v u' v'}) ≅
      ((Functor.const SimplexCategoryᵒᵖ).obj (nerve C)).flip.obj l :=
    { hom := { app := fun _ => ↾fun z => z.1 }
      inv := { app := fun _ => ↾fun c => ⟨c, PUnit.unit⟩ } }
  have h := isWeakEquivalence_sigmaMap (fun c : ComposableArrows C l.unop.len =>
    toUnit (nerve (Under (AsSmall.up.{v', u', max u v}.obj (q.obj (c.obj (Fin.last _)))))))
    fun _ => isWeakEquivalence_toUnit_nerve_under _
  exact (isWeakEquivalence_of_isIso (toCoslices.{v, u} q l)).comp
    (h.comp (@isWeakEquivalence_of_isIso _ _ e.hom e.isIso_hom))

/-- **Relative Theorem A.** A functor over a category that is a weak equivalence on all slices is a
weak equivalence of nerves. -/
theorem isWeakEquivalence_nerveMap_of_slices {A B : Type (max u u')} [Category.{max v v'} A]
    [Category.{max v v'} B] {G : Type u'} [Category.{v'} G] (F : A ⥤ B) (p : B ⥤ G)
    (h : ∀ g : G, IsWeakEquivalence (nerveMap (CostructuredArrow.pre F p g))) :
    IsWeakEquivalence (nerveMap F) := by
  let f (m : SimplexCategoryᵒᵖ) (s : ComposableArrows (AsSmall.{max u v} G) m.unop.len) :=
    nerveMap (CostructuredArrow.pre F p (AsSmall.down.obj (s.obj 0)))
  let α : slices.{v, u} (F ⋙ p) ⟶ slices.{v, u} p :=
    { app := fun m => sigmaMap (f m)
      naturality := fun m m' θ => by
        ext l ⟨s, x⟩
        rfl }
  have hα : IsWeakEquivalence (diag.map α) :=
    isWeakEquivalence_diag_map α fun m => isWeakEquivalence_sigmaMap (f m) fun s => h _
  have key : IsWeakEquivalence (diag.map (slicesProj.{v, u} (F ⋙ p)) ≫ nerveMap F) :=
    hα.comp (isWeakEquivalence_slicesProj.{v, u} p)
  exact (isWeakEquivalence_slicesProj.{v, u} (F ⋙ p)).of_comp_left key

end FurtherProofs.MultifusionClassification
