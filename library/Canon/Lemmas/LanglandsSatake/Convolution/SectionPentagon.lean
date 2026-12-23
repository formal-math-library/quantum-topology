import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesPentagon

/-!
# The pentagon from what maps do to sections

Let the modules of an external system have sections, let sections multiply, and let a relation, `α` carries
`s` to `s'` along `f`, be compatible with identities, composites, products and associators of the
system. If maps out of an inverse image of a fourfold product are determined by what they carry
the products of four sections to, then the associativity satisfies the pentagon: both ways round
carry `m ⊠ (n ⊠ (r ⊠ l))` to `((m ⊠ n) ⊠ r) ⊠ l`.

## Main results

* `LanglandsSatake.AssociatorSystem.pentagon_of_sections`
-/

noncomputable section

universe t t' w v v' u u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LanglandsSatake

namespace AssociatorSystem

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M} {E : ExternalSystem Φ} (N : AssociatorSystem E)

/-- **The pentagon holds if both ways round carry products of four sections alike.** -/
theorem pentagon_of_sections {Opn : V → Type t} {Sec : ∀ {P : V}, M P → Opn P → Type t'}
    (car : ∀ {Q P : V} (f : Q ⟶ P) {A : M P} {B : M Q}, ((Φ.pull f).obj A ⟶ B) →
      ∀ {U : Opn P}, Sec A U → ∀ {U' : Opn Q}, Sec B U' → Prop)
    {box : ∀ (P Q : V), Opn P → Opn Q → Opn ((E.tensor.obj P).obj Q)}
    (mul : ∀ {P Q : V} {A : M P} {B : M Q} {U : Opn P} {U' : Opn Q}, Sec A U → Sec B U' →
      Sec (((E.ext P Q).obj A).obj B) (box P Q U U'))
    (hid : ∀ {P : V} {A : M P} {U : Opn P} (m : Sec A U), car (𝟙 P) ((Φ.idMap P).app A) m m)
    (hcomp : ∀ {R Q P : V} (ν : R ⟶ Q) (μ : Q ⟶ P) {A : M P} {B : M Q} {C : M R}
      {β : (Φ.pull μ).obj A ⟶ B} {α : (Φ.pull ν).obj B ⟶ C} {U : Opn P} {a : Sec A U}
      {U' : Opn Q} {b : Sec B U'} {U'' : Opn R} {c : Sec C U''},
      car μ β a b → car ν α b c →
        car (ν ≫ μ) ((Φ.compMap ν μ _ rfl).app A ≫ (Φ.pull ν).map β ≫ α) a c)
    (hmul : ∀ {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) {A : M U} {B : M W} {A' : M P} {B' : M Q}
      {ρ : (Φ.pull f).obj A ⟶ A'} {σ : (Φ.pull g).obj B ⟶ B'} {O₁ : Opn U} {m : Sec A O₁}
      {O₁' : Opn P} {m' : Sec A' O₁'} {O₂ : Opn W} {n : Sec B O₂} {O₂' : Opn Q}
      {n' : Sec B' O₂'}, car f ρ m m' → car g σ n n' →
        car (E.tmap f g) (E.theta f g A B ≫ E.emap ρ σ) (mul m n) (mul m' n'))
    (hassoc : ∀ {P Q R : V} {A : M P} {B : M Q} {C : M R} {U : Opn P} (m : Sec A U) {U' : Opn Q}
      (n : Sec B U') {U'' : Opn R} (l : Sec C U''),
      car (N.assocV P Q R) (N.assocM A B C) (mul m (mul n l)) (mul (mul m n) l))
    (hext : ∀ {O P Q R S : V} (F : O ⟶ (E.tensor.obj P).obj ((E.tensor.obj Q).obj
        ((E.tensor.obj R).obj S))) {A : M P} {B : M Q} {C : M R} {D : M S} {L : M O}
      {α β : (Φ.pull F).obj (((E.ext P _).obj A).obj (((E.ext Q _).obj B).obj
        (((E.ext R S).obj C).obj D))) ⟶ L},
      (∀ (U₁ : Opn P) (m : Sec A U₁) (U₂ : Opn Q) (n : Sec B U₂) (U₃ : Opn R) (r : Sec C U₃)
          (U₄ : Opn S) (l : Sec D U₄), ∃ (U : Opn O) (s : Sec L U),
        car F α (mul m (mul n (mul r l))) s ∧ car F β (mul m (mul n (mul r l))) s) → α = β)
    (hV : ∀ P Q R S : V,
      (E.tmap (N.assocV P Q R) (𝟙 S) ≫ N.assocV P _ S) ≫ E.tmap (𝟙 P) (N.assocV Q R S) =
        N.assocV _ R S ≫ N.assocV P Q _)
    (X Y Z T : Φ.Classes) :
    E.prodHom (𝟙 X) (N.assoc Y Z T) ≫ N.assoc X (E.prodObj Y Z) T ≫
        E.prodHom (N.assoc X Y Z) (𝟙 T) =
      N.assoc X Y (E.prodObj Z T) ≫ N.assoc (E.prodObj X Y) Z T := by
  have congr : ∀ {Q P : V} {f f' : Q ⟶ P} (e : f = f') {A : M P} {B : M Q}
      {α : (Φ.pull f').obj A ⟶ B} {U : Opn P} {a : Sec A U} {U' : Opn Q} {b : Sec B U'},
      car f' α a b → car f (eqToHom (by rw [e]) ≫ α) a b := by
    rintro Q P f f' rfl A B α U a U' b h
    simpa using h
  refine N.pentagon_of hV (fun {P Q R S} A B C D => hext _ fun _ m _ n _ r _ l =>
    ⟨_, mul (mul (mul m n) r) l, ?_, ?_⟩) X Y Z T
  · exact hcomp _ _ (hmul _ _ (hid m) (hassoc n r l))
      (hcomp _ _ (hassoc m (mul n r) l) (hmul _ _ (hassoc m n r) (hid l)))
  · exact congr (hV P Q R S) (hcomp _ _ (hassoc m n (mul r l)) (hassoc (mul m n) r l))

end AssociatorSystem

end LanglandsSatake

end
