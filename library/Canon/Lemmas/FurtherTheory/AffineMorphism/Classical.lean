import Canon.Lemmas.FurtherTheory.AffineMorphism.Categories
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.Category.Ring.Under.Limits
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Classical affine and non-affine morphisms

A prestack in sets on commutative algebras is the nerve of its category of elements, one in
groupoids that of a category over algebras.

* Maps of affine schemes and principal open embeddings are affine.
* Affine schemes and their subfunctors have affine diagonal.
* The classifying prestack of the additive group has affine diagonal and is not affine.

## Main definitions

* `FurtherTheory.AffineMorphism.points R`: the functor of points of an algebra.
* `FurtherTheory.AffineMorphism.principalOpen R r`: the points at which `r` is invertible.
* `FurtherTheory.AffineMorphism.AddClassifying k`: the category of trivial torsors of the
  additive group over algebras.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FurtherTheory.AffineMorphism

open DerivedGeometry InfinityCat

variable {k : Type u} [CommRing k]

/-- Commutative algebras have pushouts. -/
theorem hasPushouts_commAlgCat : HasPushouts (CommAlgCat.{u} k) :=
  Adjunction.hasColimitsOfShape_of_equivalence
    (commAlgCatEquivUnder (CommRingCat.of k)).functor

/-- The functor of points of an algebra. -/
def points (R : CommAlgCat.{u} k) : CommAlgCat.{u} k ⥤ Type (u + 1) :=
  coyoneda.obj (op R) ⋙ uliftFunctor.{u + 1}

/-- The map on points of a map of algebras. -/
def pointsMap {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') : points R' ⟶ points R where
  app _ := ↾fun x => ULift.up (φ ≫ x.down)
  naturality _ _ f := by
    ext x
    exact congrArg ULift.up (Category.assoc φ _ f).symm

/-- A map of affine schemes is affine: its fibres are pushouts of algebras. -/
theorem isAffineMorphism_pointsMap {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') :
    IsAffineMorphism (nerveMap (CategoryOfElements.map (pointsMap φ))) := by
  rw [isAffineMorphism_nerveMap_map_iff]
  intro b y
  have := hasPushouts_commAlgCat (k := k)
  refine ⟨pushout y.down φ, ULift.up (pushout.inr _ _), pushout.inl _ _,
    congrArg ULift.up (pushout.condition (f := y.down) (g := φ)), fun d x h hh => ?_⟩
  let χ : pushout y.down φ ⟶ d := pushout.desc h x.down (congrArg ULift.down hh)
  have h₁ : pushout.inl y.down φ ≫ χ = h := pushout.inl_desc _ _ _
  have h₂ : pushout.inr y.down φ ≫ χ = x.down := pushout.inr_desc _ _ _
  refine ⟨χ, ⟨congrArg ULift.up h₂, h₁⟩, fun χ' hχ => pushout.hom_ext ?_ ?_⟩
  · exact hχ.2.trans h₁.symm
  · exact (congrArg ULift.down hχ.1).trans h₂.symm

/-- An affine scheme has affine diagonal: two points of it over `b` are equalised universally by
the quotient of `b` by the differences of their values. -/
theorem hasAffineDiagonal_points (R : CommAlgCat.{u} k) :
    HasAffineDiagonal (nerveMap (CategoryOfElements.π (points R))) := by
  rw [hasAffineDiagonal_nerveMap_π_iff]
  intro b x y
  let I : Ideal b := Ideal.span (Set.range fun r : R => x.down.hom r - y.down.hom r)
  refine ⟨CommAlgCat.of k (b ⧸ I), CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I),
    congrArg ULift.up (CommAlgCat.hom_ext (AlgHom.ext fun r =>
      Ideal.Quotient.eq.2 (Ideal.subset_span ⟨r, rfl⟩))), fun d h hh => ?_⟩
  have hI : ∀ a : b, a ∈ I → h.hom a = 0 := fun a ha =>
    (Ideal.span_le (I := RingHom.ker h.hom.toRingHom)).2 (by
      rintro _ ⟨r, rfl⟩
      change h.hom (x.down.hom r - y.down.hom r) = 0
      rw [map_sub]
      exact sub_eq_zero.2 (congrArg (fun z => z.down.hom r) hh)) ha
  exact ⟨CommAlgCat.ofHom (Ideal.Quotient.liftₐ I h.hom hI),
    CommAlgCat.hom_ext (AlgHom.ext fun a => Ideal.Quotient.lift_mk I _ hI),
    fun χ hχ => CommAlgCat.hom_ext (Ideal.Quotient.algHom_ext k ((congrArg CommAlgCat.Hom.hom
      hχ).trans (AlgHom.ext fun a => (Ideal.Quotient.lift_mk I _ hI).symm)))⟩

/-- A subfunctor of a presheaf with affine diagonal has affine diagonal. -/
theorem hasAffineDiagonal_of_injective {B : Type (u + 1)} [Category.{u} B]
    {F G : B ⥤ Type (u + 1)} (α : F ⟶ G) (hα : ∀ b, Function.Injective (α.app b))
    (h : HasAffineDiagonal (nerveMap (CategoryOfElements.π G))) :
    HasAffineDiagonal (nerveMap (CategoryOfElements.π F)) := by
  rw [hasAffineDiagonal_nerveMap_π_iff] at h ⊢
  intro b x y
  have key : ∀ {d : B} (f : b ⟶ d),
      G.map f (α.app b x) = G.map f (α.app b y) ↔ F.map f x = F.map f y := fun f => by
    rw [← NatTrans.naturality_apply α f, ← NatTrans.naturality_apply α f]
    exact ⟨fun e => hα _ e, congrArg _⟩
  obtain ⟨c, g, hg, huniv⟩ := h b (α.app b x) (α.app b y)
  exact ⟨c, g, (key g).1 hg, fun d f hf => huniv d f ((key f).2 hf)⟩

/-- The points of an algebra at which an element is invertible. -/
def principalOpen (R : CommAlgCat.{u} k) (r : R) : CommAlgCat.{u} k ⥤ Type (u + 1) where
  obj A := ULift.{u + 1} {φ : R ⟶ A // IsUnit (φ.hom r)}
  map f := ↾fun x => ULift.up ⟨x.down.1 ≫ f, x.down.2.map f.hom⟩

/-- The embedding of a principal open. -/
def principalOpenι (R : CommAlgCat.{u} k) (r : R) : principalOpen R r ⟶ points R where
  app _ := ↾fun x => ULift.up x.down.1

/-- A principal open embedding is affine: its fibres are localisations. -/
theorem isAffineMorphism_principalOpenι (R : CommAlgCat.{u} k) (r : R) :
    IsAffineMorphism (nerveMap (CategoryOfElements.map (principalOpenι R r))) := by
  rw [isAffineMorphism_nerveMap_map_iff]
  intro b y
  let L := Localization.Away (y.down.hom r : b)
  let g : b ⟶ CommAlgCat.of k L := CommAlgCat.ofHom (IsScalarTower.toAlgHom k b L)
  refine ⟨CommAlgCat.of k L, ULift.up ⟨y.down ≫ g,
    IsLocalization.Away.algebraMap_isUnit (S := L) (y.down.hom r)⟩, g, rfl, fun d x h hh => ?_⟩
  have hhx : y.down ≫ h = x.down.1 := congrArg ULift.down hh
  have hu : IsUnit (h.hom (y.down.hom r)) := by
    have hx := x.down.2
    rwa [← hhx] at hx
  let χ : CommAlgCat.of k L ⟶ d := CommAlgCat.ofHom
    (IsLocalization.liftAlgHom (M := Submonoid.powers (y.down.hom r)) (S := L) (f := h.hom)
      fun ⟨_, n, hn⟩ => by subst hn; rw [map_pow]; exact hu.pow n)
  have hχ : g ≫ χ = h := CommAlgCat.hom_ext (AlgHom.ext fun a => IsLocalization.lift_eq _ a)
  refine ⟨χ, ⟨congrArg ULift.up (Subtype.ext ?_), hχ⟩, fun χ' hχ' => CommAlgCat.hom_ext
    (IsLocalization.algHom_ext (Submonoid.powers (y.down.hom r))
      (congrArg CommAlgCat.Hom.hom (hχ'.2.trans hχ.symm)))⟩
  change (y.down ≫ g) ≫ χ = x.down.1
  rw [Category.assoc, hχ, hhx]

/-! ### The classifying prestack of the additive group -/

/-- An object of the classifying prestack of the additive group: an algebra, with the trivial
torsor over it. -/
structure AddClassifying (k : Type u) [CommRing k] where
  /-- The algebra. -/
  alg : CommAlgCat.{u} k

namespace AddClassifying

/-- A map is a map of algebras and an element of the target, the automorphism of its torsor. -/
instance : Category.{u} (AddClassifying k) where
  Hom X Y := (X.alg ⟶ Y.alg) × Y.alg
  id X := (𝟙 X.alg, 0)
  comp f g := (f.1 ≫ g.1, g.1.hom f.2 + g.2)
  id_comp f := Prod.ext (Category.id_comp f.1) (by simp)
  comp_id f := Prod.ext (Category.comp_id f.1) (by simp)
  assoc f g h := Prod.ext (Category.assoc f.1 g.1 h.1) (by simp [add_assoc])

variable (k) in
/-- The projection to algebras. -/
def forget : AddClassifying k ⥤ CommAlgCat.{u} k where
  obj X := X.alg
  map f := f.1

/-- An object of the pairs of torsors over one algebra. -/
structure Pair (k : Type u) [CommRing k] where
  /-- The algebra. -/
  alg : CommAlgCat.{u} k

/-- A map of pairs carries two elements of the target. -/
instance : Category.{u} (Pair k) where
  Hom X Y := (X.alg ⟶ Y.alg) × Y.alg × Y.alg
  id X := (𝟙 X.alg, 0, 0)
  comp f g := (f.1 ≫ g.1, g.1.hom f.2.1 + g.2.1, g.1.hom f.2.2 + g.2.2)
  id_comp f := Prod.ext (Category.id_comp f.1) (Prod.ext (by simp) (by simp))
  comp_id f := Prod.ext (Category.comp_id f.1) (Prod.ext (by simp) (by simp))
  assoc f g h := Prod.ext (Category.assoc f.1 g.1 h.1)
    (Prod.ext (by simp [add_assoc]) (by simp [add_assoc]))

/-- The first torsor of a pair. -/
def Pair.fst : Pair k ⥤ AddClassifying k where
  obj X := ⟨X.alg⟩
  map f := (f.1, f.2.1)

/-- The second torsor of a pair. -/
def Pair.snd : Pair k ⥤ AddClassifying k where
  obj X := ⟨X.alg⟩
  map f := (f.1, f.2.2)

/-- A torsor, as a pair. -/
def Pair.diag : AddClassifying k ⥤ Pair k where
  obj X := ⟨X.alg⟩
  map f := (f.1, f.2, f.2)

/-- The nerve of pairs maps to the fibre product over algebras. -/
def toFibreProduct (k : Type u) [CommRing k] : nerve (Pair k) ⟶
    (fibreProduct (nerveMap (forget k)) (nerveMap (forget k)) : SSet.{u + 1}) where
  app _ := ↾fun t => ⟨((nerveMap Pair.fst).app _ t, (nerveMap Pair.snd).app _ t), rfl⟩
  naturality _ _ _ := rfl

/-- A chain of torsors over a chain of algebras is given by a cocycle. -/
theorem exists_cocycle {n : ℕ} (C : ComposableArrows (AddClassifying k) n)
    {τ : ComposableArrows (CommAlgCat.{u} k) n} (h : C ⋙ forget k = τ) :
    ∃ (c : ∀ {i j : Fin (n + 1)}, (i ⟶ j) → τ.obj j)
      (hid : ∀ i, c (𝟙 i) = 0)
      (hcomp : ∀ {i j l : Fin (n + 1)} (f : i ⟶ j) (g : j ⟶ l),
        c (f ≫ g) = (τ.map g).hom (c f) + c g),
      C = { obj i := ⟨τ.obj i⟩
            map f := (τ.map f, c f)
            map_id i := Prod.ext (τ.map_id i) (hid i)
            map_comp f g := Prod.ext (τ.map_comp f g) (hcomp f g) } := by
  subst h
  exact ⟨fun f => (C.map f).2, fun i => congrArg Prod.snd (C.map_id i),
    fun f g => congrArg Prod.snd (C.map_comp f g), rfl⟩

/-- The pairs of simplices with one image are the simplices of pairs. -/
theorem bijective_toFibreProduct (n : SimplexCategoryᵒᵖ) :
    Function.Bijective ((toFibreProduct k).app n) := by
  obtain ⟨⟨n⟩⟩ := n
  refine ⟨fun t t' h => ?_, fun s => ?_⟩
  · have h₁ : (show ComposableArrows (Pair k) n from t) ⋙ Pair.fst =
        (show ComposableArrows (Pair k) n from t') ⋙ Pair.fst := congrArg (fun r => r.1.1) h
    have h₂ : (show ComposableArrows (Pair k) n from t) ⋙ Pair.snd =
        (show ComposableArrows (Pair k) n from t') ⋙ Pair.snd := congrArg (fun r => r.1.2) h
    obtain ⟨O, M, hid, hco⟩ := t
    obtain ⟨O', M', hid', hco'⟩ := t'
    have hO : O = O' := funext fun i =>
      congrArg Pair.mk (congrArg AddClassifying.alg (Functor.congr_obj h₁ i))
    subst hO
    have hM : @M = @M' := by
      funext i j f
      have e₁ := Functor.congr_hom h₁ f
      have e₂ := Functor.congr_hom h₂ f
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e₁ e₂
      exact Prod.ext (congrArg Prod.fst e₁ :)
        (Prod.ext (congrArg Prod.snd e₁ :) (congrArg Prod.snd e₂ :))
    subst hM
    rfl
  · obtain ⟨⟨a, c⟩, h⟩ := s
    obtain ⟨c₁, hid₁, hco₁, ha⟩ := exists_cocycle a (τ := a ⋙ forget k) rfl
    obtain ⟨c₂, hid₂, hco₂, hc⟩ := exists_cocycle c (τ := a ⋙ forget k) h.symm
    let t : ComposableArrows (Pair k) n :=
      { obj i := ⟨(a.obj i).alg⟩
        map f := ((a ⋙ forget k).map f, c₁ f, c₂ f)
        map_id i := Prod.ext ((a ⋙ forget k).map_id i) (Prod.ext (hid₁ i) (hid₂ i))
        map_comp f g := Prod.ext ((a ⋙ forget k).map_comp f g)
          (Prod.ext (hco₁ f g) (hco₂ f g)) }
    exact ⟨t, Subtype.ext (Prod.ext ha.symm hc.symm)⟩

/-- The diagonal of the classifying prestack of the additive group is affine: two torsors over
`b` are identified universally over the polynomial algebra of `b` in one variable. -/
theorem isAffineMorphism_diag :
    IsAffineMorphism (nerveMap (Pair.diag (k := k))) := by
  rw [isAffineMorphism_nerveMap_iff]
  intro x
  let P := Polynomial x.alg
  let i : x.alg ⟶ CommAlgCat.of k P := CommAlgCat.ofHom (IsScalarTower.toAlgHom k x.alg P)
  let η : x ⟶ Pair.diag.obj (⟨CommAlgCat.of k P⟩ : AddClassifying k) :=
    (i, (Polynomial.X : P), (0 : P))
  refine ⟨⟨CommAlgCat.of k P⟩, η, fun w => ⟨fun m m' hm => ?_, fun t => ?_⟩⟩
  · obtain ⟨χ, g⟩ := m
    obtain ⟨χ', g'⟩ := m'
    have h₀ : i ≫ χ = i ≫ χ' := congrArg Prod.fst hm
    have h₁ : χ.hom Polynomial.X + g = χ'.hom Polynomial.X + g' :=
      congrArg (fun z => z.2.1) hm
    have h₂ : χ.hom (0 : P) + g = χ'.hom (0 : P) + g' := congrArg (fun z => z.2.2) hm
    rw [map_zero, map_zero, zero_add, zero_add] at h₂
    subst h₂
    have hX := add_right_cancel h₁
    refine Prod.ext (CommAlgCat.hom_ext (AlgHom.coe_ringHom_injective
      (Polynomial.ringHom_ext (fun a => ?_) hX))) rfl
    exact congrArg (fun z : x.alg ⟶ w.alg => z.hom a) h₀
  · obtain ⟨ψ, p, q⟩ := t
    let χ : CommAlgCat.of k P ⟶ w.alg := CommAlgCat.ofHom
      { Polynomial.eval₂RingHom ψ.hom.toRingHom (p - q) with
        commutes' := fun r => by
          change Polynomial.eval₂ ψ.hom.toRingHom (p - q) (Polynomial.C (algebraMap k x.alg r)) = _
          rw [Polynomial.eval₂_C]
          exact ψ.hom.commutes r }
    refine ⟨(χ, q), Prod.ext (CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)) (Prod.ext ?_ ?_)⟩
    · exact Polynomial.eval₂_C _ _
    · exact (congrArg (· + q) (Polynomial.eval₂_X _ _)).trans (sub_add_cancel p q)
    · exact (congrArg (· + q) (map_zero χ.hom)).trans (zero_add q)

/-- The classifying prestack of the additive group has affine diagonal. -/
theorem hasAffineDiagonal_forget :
    HasAffineDiagonal (nerveMap (forget k)) := by
  have : ∀ n, IsIso ((toFibreProduct k).app n) := fun n =>
    (isIso_iff_bijective _).2 (bijective_toFibreProduct n)
  have := NatIso.isIso_of_isIso_app (toFibreProduct k)
  let e := asIso (toFibreProduct k)
  have : Quasicategory (fibreProduct (nerveMap (forget k)) (nerveMap (forget k)) :
      SSet.{u + 1}) := quasicategory_of_iso e
  have he : nerveMap Pair.diag ≫ e.hom = diagonal (nerveMap (forget k)) := rfl
  unfold HasAffineDiagonal
  rw [← he]
  exact (isAffineMorphism_diag (k := k)).comp (isAffineMorphism_of_iso e)

/-- The classifying prestack of the additive group is not affine over a nonzero ring: the
torsors over an algebra have non-trivial automorphisms. -/
theorem not_isAffineMorphism_forget [Nontrivial k] :
    ¬ IsAffineMorphism (nerveMap (forget k)) := by
  rw [isAffineMorphism_nerveMap_iff]
  intro h
  obtain ⟨z, η, hη⟩ := h (CommAlgCat.of k k)
  have hz : Nontrivial z.alg → False := fun _ => by
    have h₀ : ((𝟙 z.alg, (0 : z.alg)) : z ⟶ z) = ((𝟙 z.alg, (1 : z.alg)) : z ⟶ z) :=
      (hη z).1 rfl
    exact zero_ne_one (congrArg Prod.snd h₀)
  obtain ⟨m, -⟩ := (hη ⟨CommAlgCat.of k k⟩).2 (𝟙 _)
  exact hz m.1.hom.toRingHom.domain_nontrivial

end AddClassifying

end FurtherTheory.AffineMorphism
