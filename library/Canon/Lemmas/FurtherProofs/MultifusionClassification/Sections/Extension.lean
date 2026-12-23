import Canon.Lemmas.FurtherProofs.MultifusionClassification.Parity
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Slice
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Small

/-!
# Extension of equivariant functors

Let `p` be an equivariant functor whose positive slices are contractible, to a category with a sign.
Equivariant functors on its source are extended to its target by their sections over the slices: a
morphism `u` carries a positive morphism `f` to the positive one of `u ≫ f` and its partner, and the
values by the involution if `u ≫ f` is not positive.

## Main definitions

* `FurtherProofs.MultifusionClassification.PositiveSlice.precompose`: the functor between slices.
* `FurtherProofs.MultifusionClassification.EquivariantFunctor.extend`: the extension.
-/

universe u v w v' w' t

open CategoryTheory HigherFusion

noncomputable section

namespace HigherFusion

namespace IdInvolution

variable {C : Type w'} [Category.{v'} C] {θ : IdInvolution C}

/-- An equivariant functor out of a small category carries the action to the action. -/
theorem map_pow_small {P : Type max w' v'} [SmallCategory P] {σ : IdInvolution P} {p : P ⥤ C}
    (hp : ∀ x, p.map (σ.app x) = θ.app (p.obj x)) (z : Parity.{max w' v'}) (x : P) :
    p.map (σ.pow z x) = θ.pow z (p.obj x) := by
  unfold IdInvolution.pow
  split
  · exact p.map_id x
  · exact hp x

end IdInvolution

end HigherFusion

namespace FurtherProofs.MultifusionClassification

section

variable {Q : Type w'} [Category.{v'} Q] {τ : IdInvolution Q} (s : Sign τ)

/-- The positive one of a morphism and its partner. -/
def Sign.abs {x y : Q} (f : x ⟶ y) : x ⟶ y := f ≫ τ.pow (s.sign f) y

/-- It is positive. -/
theorem Sign.sign_abs {x y : Q} (f : x ⟶ y) : s.sign (s.abs f) = 1 :=
  (s.sign_pow f _).trans (Parity.mul_self _)

/-- A morphism from its positive partner. -/
theorem Sign.abs_comp_pow {x y : Q} (f : x ⟶ y) : s.abs f ≫ τ.pow (s.sign f) y = f := by
  rw [abs, Category.assoc, τ.pow_comp_pow, Parity.mul_self, τ.pow_one, Category.comp_id]

/-- A positive morphism is the positive one of its pair. -/
theorem Sign.abs_of_sign {x y : Q} {f : x ⟶ y} (hf : s.sign f = 1) : s.abs f = f := by
  rw [abs, hf, τ.pow_one, Category.comp_id]

/-- Partners have the same positive partner. -/
theorem Sign.abs_pow {x y : Q} (f : x ⟶ y) (z : Parity.{max w' v'}) :
    s.abs (f ≫ τ.pow z y) = s.abs f := by
  rw [abs, abs, s.sign_pow, Category.assoc, τ.pow_comp_pow, mul_left_comm, Parity.mul_self, mul_one]

/-- The positive partner of a composite only depends on that of a factor. -/
theorem Sign.abs_comp_abs {x y t : Q} (f : x ⟶ y) (g : y ⟶ t) :
    s.abs (f ≫ s.abs g) = s.abs (f ≫ g) := by
  rw [abs.eq_def s g, ← Category.assoc, s.abs_pow]

/-- The sign of a composite with a positive partner. -/
theorem Sign.sign_comp_abs {x y t : Q} (f : x ⟶ y) (g : y ⟶ t) :
    s.sign (f ≫ s.abs g) = s.sign (f ≫ g) * s.sign g := by
  rw [abs.eq_def s g, ← Category.assoc, s.sign_pow]

/-- The partner of a positive morphism is not positive. -/
theorem Sign.sign_app_comp {x y : Q} {f : x ⟶ y} (hf : s.sign f = 1) :
    s.sign (τ.app x ≫ f) = Parity.odd := by
  rw [← τ.naturality, ← τ.pow_odd, s.sign_pow, hf, one_mul]

/-- The positive partner of the partner of a positive morphism. -/
theorem Sign.abs_app_comp {x y : Q} {f : x ⟶ y} (hf : s.sign f = 1) : s.abs (τ.app x ≫ f) = f := by
  rw [← τ.naturality, ← τ.pow_odd, s.abs_pow, s.abs_of_sign hf]

variable {P : Type max w' v'} [SmallCategory P] {σ : IdInvolution P} {p : P ⥤ Q}
  (hp : ∀ x, p.map (σ.app x) = τ.app (p.obj x))

namespace PositiveSlice

variable {s} {a a' a'' : Q}

/-- The morphism of the source of an equality of objects. -/
theorem eqToHom_val {x y : PositiveSlice s p a} (h : x = y) :
    (eqToHom h).1 = eqToHom (congrArg right h) := by
  subst h; rfl

variable (s p) in
/-- The functor to the source. -/
def source (a : Q) : PositiveSlice s p a ⥤ P where
  obj x := x.right
  map f := f.1

/-- Precomposition with a morphism, made positive. -/
def precompose (u : a ⟶ a') : PositiveSlice s p a' ⥤ PositiveSlice s p a where
  obj x := ⟨x.right, s.abs (u ≫ x.hom), s.sign_abs _⟩
  map {x y} g := ⟨g.1 ≫ σ.pow (s.sign (u ≫ x.hom) * s.sign (u ≫ y.hom)) y.right, by
    simp only [Sign.abs]
    rw [p.map_comp, IdInvolution.map_pow_small hp, Category.assoc, ← τ.pow_naturality_assoc,
      τ.pow_comp_pow, Parity.mul_mul_self, Category.assoc, reassoc_of% g.2, Category.assoc]⟩
  map_id x := Subtype.ext (by
    change 𝟙 x.right ≫ σ.pow _ _ = 𝟙 x.right
    rw [Parity.mul_self, σ.pow_one, Category.comp_id])
  map_comp {x y z} f g := Subtype.ext (by
    change (f.1 ≫ g.1) ≫ σ.pow _ _ = (f.1 ≫ σ.pow _ _) ≫ g.1 ≫ σ.pow _ _
    rw [Category.assoc, Category.assoc, ← σ.pow_naturality_assoc, σ.pow_comp_pow, mul_assoc,
      Parity.mul_mul_self])

/-- Functors to a slice are equal if their values are. -/
theorem functor_ext {R : Type*} [Category* R] {F G : R ⥤ PositiveSlice s p a}
    (h : ∀ r, F.obj r = G.obj r)
    (h' : ∀ {r r' : R} (f : r ⟶ r'), (F.map f).1 = eqToHom (congrArg right (h r)) ≫ (G.map f).1 ≫
      eqToHom (congrArg right (h r')).symm) : F = G :=
  CategoryTheory.Functor.ext h fun r r' f => Subtype.ext (by
    rw [h', ← eqToHom_val, ← eqToHom_val]; rfl)

/-- Objects with equal morphisms are equal. -/
theorem mk_eq {x : P} {f f' : a ⟶ p.obj x} (h : f = f') (hf : s.sign f = 1) (hf' : s.sign f' = 1) :
    (⟨x, f, hf⟩ : PositiveSlice s p a) = ⟨x, f', hf'⟩ := by
  subst h; rfl

/-- Precomposition with an identity. -/
theorem precompose_id (a : Q) : precompose (s := s) hp (𝟙 a) = 𝟭 _ :=
  functor_ext (fun x => mk_eq (by rw [Category.id_comp, s.abs_of_sign x.sign_hom]) _ _)
    fun {x y} f => by
      change f.1 ≫ σ.pow _ _ = 𝟙 _ ≫ f.1 ≫ 𝟙 _
      rw [Category.id_comp x.hom, Category.id_comp y.hom, x.sign_hom, y.sign_hom, one_mul,
        σ.pow_one, Category.id_comp]

/-- Precomposition with a composite. -/
theorem precompose_comp (u : a ⟶ a') (u' : a' ⟶ a'') :
    precompose (s := s) hp (u ≫ u') = precompose hp u' ⋙ precompose hp u :=
  functor_ext (fun x => mk_eq (by rw [Category.assoc]; exact (s.abs_comp_abs _ _).symm) _ _)
    fun {x y} f => by
      change f.1 ≫ σ.pow _ _ = 𝟙 _ ≫ ((f.1 ≫ σ.pow _ _) ≫ σ.pow (s.sign (u ≫ s.abs (u' ≫ x.hom)) *
        s.sign (u ≫ s.abs (u' ≫ y.hom))) _) ≫ 𝟙 _
      rw [s.sign_comp_abs, s.sign_comp_abs, Category.id_comp, Category.comp_id, Category.assoc,
        Category.assoc, Category.assoc, σ.pow_comp_pow, mul_mul_mul_comm (s.sign (u ≫ u' ≫ x.hom)),
        mul_left_comm, Parity.mul_self, mul_one]

/-- Precomposition with the involution. -/
theorem precompose_app (a : Q) : precompose (s := s) hp (τ.app a) = 𝟭 _ :=
  functor_ext (fun x => mk_eq (s.abs_app_comp x.sign_hom) _ _)
    fun {x y} f => by
      change f.1 ≫ σ.pow _ _ = 𝟙 _ ≫ f.1 ≫ 𝟙 _
      rw [s.sign_app_comp x.sign_hom, s.sign_app_comp y.sign_hom, Parity.mul_self, σ.pow_one,
        Category.id_comp]

instance [Small.{u} P] [LocallySmall.{u} Q] (a : Q) : Small.{u} (PositiveSlice s p a) :=
  small_of_injective (β := Σ x : P, (a ⟶ p.obj x)) (f := fun x => ⟨x.right, x.hom⟩)
    fun ⟨x, f, hf⟩ ⟨y, g, hg⟩ h => by
      obtain ⟨rfl, h⟩ := Sigma.mk.inj h
      exact mk_eq (eq_of_heq h) hf hg

instance [LocallySmall.{u} P] (a : Q) : LocallySmall.{u} (PositiveSlice s p a) :=
  ⟨fun x y => inferInstanceAs (Small.{u} {f : x.right ⟶ y.right // x.hom ≫ p.map f = y.hom})⟩

variable {V : Type w} [Category.{v} V]

/-- The values of a functor are acted on by the sign of the composites. -/
def precomposeHom (F : P ⥤ V) (u : a ⟶ a') :
    precompose (s := s) hp u ⋙ source s p a ⋙ F ⟶ source s p a' ⋙ F where
  app x := F.map (σ.pow (s.sign (u ≫ x.hom)) x.right)
  naturality x y g := by
    change F.map (g.1 ≫ σ.pow _ _) ≫ F.map (σ.pow _ _) = F.map (σ.pow _ _) ≫ F.map g.1
    rw [← F.map_comp, ← F.map_comp, Category.assoc, σ.pow_comp_pow, mul_assoc, Parity.mul_self,
      mul_one, σ.pow_naturality]

end PositiveSlice

variable {V : Type w} [Category.{v} V] {θ : IdInvolution V}

/-- Sections are restricted in the same way along equal functors. -/
theorem SmallSections.map_congr (S : SmallSections.{u, v, w, t} θ) {P Q : Type t}
    [SmallCategory P] [SmallCategory Q] [Small.{u} P] [LocallySmall.{u} P] [Small.{u} Q]
    [LocallySmall.{u} Q] (hP : Contracts P) (hQ : Contracts Q)
    {F : P ⥤ V} {G : Q ⥤ V} {r r' : Q ⥤ P} {η : r ⋙ F ⟶ G} {η' : r' ⋙ F ⟶ G} (h : r = r')
    (hη : ∀ q, η.app q = eqToHom (congrArg F.obj (Functor.congr_obj h q)) ≫ η'.app q) :
    S.map hP hQ r η = S.map hP hQ r' η' := by
  subst h
  congr 1
  ext q
  simpa using hη q

open PositiveSlice

variable (S : SmallSections.{u, v, w, max w' v'} θ) [Small.{u} P] [LocallySmall.{u} P]
  [LocallySmall.{u} Q] (h : ∀ a, Contracts (PositiveSlice s p a))

/-- The sections of a functor over the slices. -/
def EquivariantFunctor.extendObj (F : P ⥤ V) : Q ⥤ V where
  obj a := S.obj (h a) (source s p a ⋙ F)
  map u := S.map (h _) (h _) (precompose hp u) (precomposeHom hp F u)
  map_id a := (S.map_congr _ _ (precompose_id hp a) fun x => by
    change F.map (σ.pow (s.sign (𝟙 a ≫ x.hom)) x.right) = 𝟙 _ ≫ 𝟙 _
    rw [Category.id_comp, x.sign_hom, σ.pow_one, F.map_id, Category.id_comp]).trans (S.map_id _ _)
  map_comp u u' := (S.map_congr _ _ (precompose_comp hp u u') fun x => by
    change F.map (σ.pow (s.sign ((u ≫ u') ≫ x.hom)) x.right) = 𝟙 _ ≫ 𝟙 _ ≫
      F.map (σ.pow (s.sign (u ≫ s.abs (u' ≫ x.hom))) x.right) ≫
        F.map (σ.pow (s.sign (u' ≫ x.hom)) x.right)
    rw [Category.id_comp, Category.id_comp, ← F.map_comp, σ.pow_comp_pow, s.sign_comp_abs,
      mul_assoc, Parity.mul_self, mul_one, Category.assoc]).trans (S.map_comp _ _ _ _ _ _ _).symm

/-- **Extension of equivariant functors** along a functor with contractible slices. -/
def EquivariantFunctor.extend : EquivariantFunctor σ θ ⥤ EquivariantFunctor τ θ where
  obj F := ⟨extendObj s hp S h F.obj, fun a => (S.map_congr _ _ (precompose_app hp a) fun x => by
    change F.obj.map (σ.pow (s.sign (τ.app a ≫ x.hom)) x.right) = 𝟙 _ ≫ 𝟙 _ ≫ θ.app _
    rw [Category.id_comp, Category.id_comp, s.sign_app_comp x.sign_hom, σ.pow_odd]
    exact F.property x.right).trans (S.map_onFunctor _ _)⟩
  map {F G} φ := ⟨{
    app a := S.map (h a) (h a) (𝟭 _) (Functor.whiskerLeft (source s p a) φ.hom)
    naturality a a' u := (S.map_comp _ _ _ _ _ _ _).trans <| (S.map_congr _ _
        (show 𝟭 _ ⋙ precompose hp u = precompose hp u ⋙ 𝟭 _ from rfl) fun x => by
      change 𝟙 _ ≫ F.obj.map (σ.pow (s.sign (u ≫ x.hom)) x.right) ≫ φ.hom.app x.right =
        𝟙 _ ≫ 𝟙 _ ≫ φ.hom.app x.right ≫ G.obj.map (σ.pow (s.sign (u ≫ x.hom)) x.right)
      rw [φ.hom.naturality, Category.id_comp, Category.id_comp]).trans
        (S.map_comp _ _ _ _ _ _ _).symm }⟩
  map_id F := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun a =>
    (congrArg (S.map (h a) (h a) (𝟭 _)) (by ext; rfl)).trans (S.map_id _ _)
  map_comp {F G H} φ ψ := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun a =>
    Eq.symm <| (S.map_comp (h a) (h a) (h a) (F := source s p a ⋙ F.obj)
      (G := source s p a ⋙ G.obj) (H := source s p a ⋙ H.obj) (𝟭 _)
      (Functor.whiskerLeft (source s p a) φ.hom) (𝟭 _)
      (Functor.whiskerLeft (source s p a) ψ.hom)).trans <|
        congrArg (S.map (h a) (h a) (𝟭 _)) (by ext x; exact Category.id_comp _)

end

end FurtherProofs.MultifusionClassification
