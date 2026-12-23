import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.HigherCat.SigmaWeakEquivalence
import Canon.Lemmas.HigherCat.SimplicialUnder

/-!
# The homotopy fibres over a set of objects

Let `F : C ⟶ D` be a map of simplicial groupoids, and let `S` be a set of objects of `D` over the
point.  If every object of `D` over a simplex is isomorphic to a constant one, and isomorphisms from
the constant objects in `S` lift along `F`, then the homotopy fibre product of the classifying space
of `F` with the discrete set `S` is the coproduct of the classifying spaces of the strict fibres.

For the proof the set `S` is replaced by the arrows from its elements, which lie over `D` by a sharp
map; and by the lifts the strict fibres are equivalent to the objects of `C` with an arrow from an
element of `S` to their image.

## Main definitions and results

* `HigherCat.isSharp_sigmaDesc`: a map from a coproduct is sharp if it is so on the summands.
* `HigherCat.constantObjects`: a set of objects as chains of identities of constant objects.
* `HigherCat.isHomotopyPullback_constantObjects`: the homotopy fibres.
-/

universe u

open CategoryTheory Opposite Simplicial Limits Published2.SharpMap AdditionalLemmas.PBordSegal
open MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

section Coproduct

variable {ι : Type u} {T X : ι → SSet.{u}} {A B : SSet.{u}} {t : ∀ i, T i ⟶ X i} {ρ : ∀ i, T i ⟶ A}
  {q : ∀ i, X i ⟶ B} {b : A ⟶ B}

/-- Coproducts keep fibre products with a map. -/
theorem isPullback_sigmaMap (h : ∀ i, IsPullback (t i) (ρ i) (q i) b) :
    IsPullback (sigmaMap t) (sigmaDesc ρ) (sigmaDesc q) b := by
  refine IsPullback.of_forall_isPullback_app fun n => ?_
  have h' i := (Types.isPullback_iff _ _ _ _).1 ((h i).map ((evaluation _ _).obj n))
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext ⟨i, x⟩
    exact ConcreteCategory.congr_hom (h' i).1 x
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨h₁, h₂⟩
    obtain ⟨rfl, h₁⟩ := Sigma.mk.inj h₁
    exact congrArg (Sigma.mk i) ((h' i).2.1 _ _ ⟨eq_of_heq h₁, h₂⟩)
  · rintro ⟨i, x⟩ a h₁
    obtain ⟨z, rfl, rfl⟩ := (h' i).2.2 x a h₁
    exact ⟨⟨i, z⟩, rfl, rfl⟩

/-- A map from a coproduct is sharp if it is sharp on every summand. -/
theorem isSharp_sigmaDesc (h : ∀ i, IsSharp (q i)) : IsSharp (sigmaDesc q) := by
  intro A' A w hw
  have sq i := IsPullback.of_hasPullback (q i) A.hom
  have sq' i := IsPullback.of_hasPullback (pullback.snd (q i) A.hom) w.left
  exact (isWeakEquivalence_baseChange_iff w (isPullback_sigmaMap sq) (isPullback_sigmaMap sq')).2
    (isWeakEquivalence_sigmaMap _ fun i => isWeakEquivalence_of_isSharp (h i) hw (sq i) (sq' i))

/-- The projection of a coproduct to its index set. -/
def sigmaToDiscrete (X : ι → SSet.{u}) : sigmaSSet X ⟶ discrete.obj ι where
  app _ := TypeCat.ofHom Sigma.fst
  naturality _ _ _ := rfl

/-- A coproduct of weakly contractible simplicial sets is weakly equivalent to its index set. -/
theorem isWeakEquivalence_sigmaToDiscrete (h : ∀ i, IsWeakEquivalence (toUnit (X i))) :
    IsWeakEquivalence (sigmaToDiscrete X) := by
  let e : sigmaSSet (fun _ : ι => 𝟙_ SSet.{u}) ≅ discrete.obj ι :=
    { hom := sigmaToDiscrete _
      inv := { app := fun _ => ↾fun c => ⟨c, PUnit.unit⟩ } }
  exact (isWeakEquivalence_sigmaMap _ h).comp (@isWeakEquivalence_of_isIso _ _ e.hom e.isIso_hom)

end Coproduct

section Functors

variable {K E L : Type*} [Category* K] [Category* E] [Category* L]

/-- A functor with an initial object as its only value is constant. -/
theorem functor_eq_const_of_isInitial {t : E} (ht : IsInitial t) {p : K ⥤ E}
    (h : ∀ i, p.obj i = t) : p = (Functor.const K).obj t :=
  CategoryTheory.Functor.ext h fun i _ _ =>
    (cancel_epi (eqToHom (h i).symm)).1 (ht.hom_ext _ _)

/-- The image of a constant functor is constant. -/
theorem const_eq_const_comp (G : E ⥤ L) {y : E} {z : L} (h : G.obj y = z) :
    (Functor.const K).obj z = (Functor.const K).obj y ⋙ G := by
  subst h
  exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp

end Functors

variable {C D : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}} {F : C ⟶ D}

section Fibre

variable {x : D.obj (op ⦋0⦌)}

variable (x) in
/-- The identity of a constant object, among the arrows from this object. -/
def constId (l : SimplexCategoryᵒᵖ) : (simplicialUnder (𝟙 D) x).obj l :=
  StructuredArrow.mk (𝟙 (constObj x l))

theorem map_constId {l m : SimplexCategoryᵒᵖ} (e : l ⟶ m) :
    ((simplicialUnder (𝟙 D) x).map e).toFunctor.obj (constId x l) = constId x m := by
  refine structuredArrow_ext (map_constObj x e) ((simplicialUnderMap_obj_hom (𝟙 D) x e _).trans ?_)
  exact (heq_of_eq ((D.map e).toFunctor.map_id _)).trans
    (congr_arg_heq (fun y => 𝟙 y) (map_constObj x e))

variable {R : SimplexCategoryᵒᵖ ⥤ Cat.{u, u}} {H : R ⟶ C}
  (hx : ∀ l, (H.app l).toFunctor ⋙ (F.app l).toFunctor =
    (Functor.const (R.obj l)).obj (constObj x l))

include hx in
theorem constObj_eq (l : SimplexCategoryᵒᵖ) (a : R.obj l) :
    constObj x l = (F.app l).toFunctor.obj ((H.app l).toFunctor.obj a) :=
  (Functor.congr_obj (hx l) a).symm

/-- Objects with the image `x`, as objects with an arrow from `x` to their image. -/
def fibreToUnder : R ⟶ simplicialUnder F x where
  app l := Functor.toCatHom
    { obj a := StructuredArrow.mk (Y := (H.app l).toFunctor.obj a) (eqToHom (constObj_eq hx l a))
      map {a b} f := StructuredArrow.homMk ((H.app l).toFunctor.map f) (by
        have h : (F.app l).toFunctor.map ((H.app l).toFunctor.map f) = _ :=
          Functor.congr_hom (hx l) f
        change eqToHom (constObj_eq hx l a) ≫ _ = eqToHom (constObj_eq hx l b)
        rw [h]
        simp)
      map_id a := StructuredArrow.ext _ _ ((H.app l).toFunctor.map_id a)
      map_comp f g := StructuredArrow.ext _ _ ((H.app l).toFunctor.map_comp f g) }
  naturality l m e := by
    refine congrArg Functor.toCatHom (structuredArrow_functor_ext
      (congrArg Cat.Hom.toFunctor (H.naturality e)) fun a => ?_)
    refine HEq.trans ?_ (simplicialUnderMap_obj_hom F x e _).symm
    refine HEq.trans ?_ (heq_of_eq (eqToHom_map (D.map e).toFunctor (constObj_eq hx l a)).symm)
    exact (eqToHom_heq_id_dom _ _ (constObj_eq hx m _)).trans
      ((congr_arg_heq (fun y => 𝟙 y) (map_constObj x e).symm).trans
        (eqToHom_heq_id_dom _ _ _).symm)

/-- If isomorphisms from `x` lift, every object of `C` with an arrow from `x` to its image is
isomorphic to an object with the image `x`. -/
theorem isWeakEquivalence_fibreToUnder
    (hfull : ∀ l (a b : R.obj l) (f : (H.app l).toFunctor.obj a ⟶ (H.app l).toFunctor.obj b),
      (F.app l).toFunctor.map f = eqToHom ((Functor.congr_obj (hx l) a).trans
        (Functor.congr_obj (hx l) b).symm) → ∃! g : a ⟶ b, (H.app l).toFunctor.map g = f)
    (hlift : ∀ l (c : C.obj l) (e : constObj x l ⟶ (F.app l).toFunctor.obj c),
      ∃ (a : R.obj l) (f : (H.app l).toFunctor.obj a ≅ c),
        (F.app l).toFunctor.map f.hom = eqToHom (Functor.congr_obj (hx l) a) ≫ e) :
    IsWeakEquivalence (diagNerve.map (fibreToUnder hx)) := by
  refine CobordismProgram.Bisimplicial.isWeakEquivalence_diag_map _ fun l => ?_
  let G := ((fibreToUnder hx).app l).toFunctor
  have h₁ {a b} (f : G.obj a ⟶ G.obj b) : (F.app l).toFunctor.map f.right =
      eqToHom ((Functor.congr_obj (hx l) a).trans (Functor.congr_obj (hx l) b).symm) := by
    have h : eqToHom (constObj_eq hx l a) ≫ (F.app l).toFunctor.map f.right =
        eqToHom (constObj_eq hx l b) := StructuredArrow.w f
    exact ((eqToHom_comp_iff _ _ _).1 h).trans (eqToHom_trans _ _)
  have : G.Faithful := ⟨fun {a b f g} h => (hfull l a b _ (h₁ (G.map f))).unique rfl
    (congrArg (fun φ => φ.right) h.symm)⟩
  have : G.Full := ⟨fun {a b} f => by
    obtain ⟨g, hg, -⟩ := hfull l a b _ (h₁ f)
    exact ⟨g, StructuredArrow.ext _ _ hg⟩⟩
  have : G.EssSurj := ⟨fun c => by
    obtain ⟨a, f, hf⟩ := hlift l c.right c.hom
    exact ⟨a, ⟨StructuredArrow.isoMk f
      ((congrArg (eqToHom (constObj_eq hx l a) ≫ ·) hf).trans (by simp))⟩⟩⟩
  have : G.IsEquivalence := { }
  exact isWeakEquivalence_nerveMap_of_isEquivalence G

end Fibre

variable (F) {S : Type u}

/-- Objects over the point, as chains of identities of constant objects. -/
def constantObjects (x : S → D.obj (op ⦋0⦌)) : discrete.obj S ⟶ diagNerve.obj D where
  app l := TypeCat.ofHom fun s => (Functor.const (Fin (l.unop.len + 1))).obj (constObj (x s) l)
  naturality l m e := by
    ext s : 3
    exact const_eq_const_comp (D.map e).toFunctor (map_constObj (x s) e)

/-- Objects over the point, as chains of identities among the arrows from these objects. -/
def constantArrows (x : S → D.obj (op ⦋0⦌)) :
    discrete.obj S ⟶ sigmaSSet fun s => diagNerve.obj (simplicialUnder (𝟙 D) (x s)) where
  app l := ↾fun s => ⟨s, (Functor.const (Fin (l.unop.len + 1))).obj (constId (x s) l)⟩
  naturality l m e := by
    ext s : 3
    exact congrArg (Sigma.mk s) (functor_eq_const_of_isInitial
      (StructuredArrow.mkIdInitial (Y := constObj (x s) m) (T := 𝟭 (D.obj m)))
        fun _ => map_constId e).symm

/-- **Theorem B for the fibres over a set of objects.**  Let every object of `D` over a simplex be
isomorphic to a constant one.  For every object `x s` let `R s` have a functor to `C` with the
constant value `x s` in `D`, which is bijective on the morphisms over the identity of `x s`, and let
every isomorphism from `x s` to the image of an object of `C` lift to one from an object of `R s`.
Then the classifying spaces of the `R s` are the homotopy fibres of the one of `F`. -/
theorem isHomotopyPullback_constantObjects (hD : ∀ l, IsGroupoid (D.obj l))
    (hc : ∀ l (a : D.obj l), ∃ y, Nonempty (a ⟶ constObj y l)) (x : S → D.obj (op ⦋0⦌))
    {R : S → SimplexCategoryᵒᵖ ⥤ Cat.{u, u}} (H : ∀ s, R s ⟶ C)
    (hx : ∀ s l, ((H s).app l).toFunctor ⋙ (F.app l).toFunctor =
      (Functor.const ((R s).obj l)).obj (constObj (x s) l))
    (hfull : ∀ s l (a b : (R s).obj l)
      (f : ((H s).app l).toFunctor.obj a ⟶ ((H s).app l).toFunctor.obj b),
      (F.app l).toFunctor.map f = eqToHom ((Functor.congr_obj (hx s l) a).trans
        (Functor.congr_obj (hx s l) b).symm) →
      ∃! g : a ⟶ b, ((H s).app l).toFunctor.map g = f)
    (hlift : ∀ s l (c : C.obj l) (e : constObj (x s) l ⟶ (F.app l).toFunctor.obj c),
      ∃ (a : (R s).obj l) (f : ((H s).app l).toFunctor.obj a ≅ c),
        (F.app l).toFunctor.map f.hom = eqToHom (Functor.congr_obj (hx s l) a) ≫ e) :
    IsHomotopyPullback (sigmaDesc fun s => diagNerve.map (H s))
      (sigmaToDiscrete fun s => diagNerve.obj (R s)) (diagNerve.map F) (constantObjects x) := by
  have sq := (isPullback_sigmaMap fun s => (isPullback_simplicialUnder F (x s)).flip).flip
  have h := isHomotopyPullback_of_isSharp (isSharp_sigmaDesc fun s =>
    isSharp_simplicialUnderProj (x s) hD hc) sq
  have hS : IsWeakEquivalence (constantArrows x) := (isWeakEquivalence_sigmaToDiscrete fun s =>
    isWeakEquivalence_toUnit_simplicialUnder (x s)).of_comp_right (isWeakEquivalence_id _)
  have hR := isWeakEquivalence_sigmaMap _ fun s =>
    isWeakEquivalence_fibreToUnder (hx s) (hfull s) (hlift s)
  have w : (sigmaToDiscrete fun s => diagNerve.obj (R s)) ≫ constantArrows x =
      (sigmaMap fun s => diagNerve.map (fibreToUnder (hx s))) ≫
        sigmaMap fun s => diagNerve.map (simplicialUnderArrow F (x s)) := by
    ext l ⟨s, p⟩
    refine congrArg (Sigma.mk s) (functor_eq_const_of_isInitial
      (StructuredArrow.mkIdInitial (Y := constObj (x s) l) (T := 𝟭 (D.obj l))) fun i => ?_).symm
    exact structuredArrow_ext (Functor.congr_obj (hx s l) _) (eqToHom_heq_id_dom _ _
      (constObj_eq (hx s) l _))
  refine (isHomotopyPullback_iff_of_isWeakEquivalence hR (isWeakEquivalence_id _) hS
    (isWeakEquivalence_id _) ?_ w ?_ ?_ ?_ sq.w).2 h
  · exact Category.comp_id _
  · rw [Category.comp_id, Category.id_comp]
  · exact Category.comp_id _
  · exact (congrArg ((sigmaMap fun s => diagNerve.map (fibreToUnder (hx s))) ≫ ·) sq.w).trans
      (congrArg (· ≫ sigmaDesc fun s => diagNerve.map (simplicialUnderProj (𝟙 D) (x s))) w).symm

end HigherCat
