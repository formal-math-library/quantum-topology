import Canon.HigherFusion.FusionTwo.Classification.Multifusion.Central
import Canon.Lemmas.HigherFusion.FusionTwo.Resolution.Equivalence
import Canon.Lemmas.HigherFusion.FusionTwo.ZeroGrayCat

/-!
# The resolution of the zero Gray category

The zero linear Gray category has a strict functor to its standard resolution, which carries
everything to the empty word.

## Main definitions

* `HigherFusion.ZeroModel.central k`: the zero linear Gray category, with the central functor from
  the endomorphisms of its unit.
* `HigherFusion.ZeroModel.collapse k`: the endomorphism of its resolution that carries everything to
  the empty word.
-/

universe w

open CategoryTheory Bicategory

namespace HigherFusion.ZeroModel

open LinearGrayCat

variable (k : Type w) [Field k]

theorem eq_obj {i j : Fin 1} (x y : (grayCat k).hom i j) : x = y :=
  let h : ∀ a b : LocallyDiscrete (Discrete PUnit.{1}), a = b := fun ⟨⟨⟨⟩⟩⟩ ⟨⟨⟨⟩⟩⟩ => rfl
  h x y

theorem subsingleton_hom {i j : Fin 1} (x y : (grayCat k).hom i j) : Subsingleton (x ⟶ y) :=
  let h : ∀ a b : LocallyDiscrete (Discrete PUnit.{1}), Subsingleton (a ⟶ b) := fun _ _ =>
    ⟨fun f g => Discrete.ext (Subsingleton.elim f.as g.as)⟩
  h x y

theorem subsingleton_hom₂ {i j : Fin 1} {x y : (grayCat k).hom i j} (f g : x ⟶ y) :
    Subsingleton (f ⟶ g) :=
  let h : ∀ {a b : LocallyDiscrete (Discrete PUnit.{1})} (p q : a ⟶ b), Subsingleton (p ⟶ q) :=
    fun _ _ => inferInstance
  h f g

theorem heq_functor {A : Type*} [Category* A] {i j : Fin 1}
    {x y x' y' : (grayCat k).resolution.left.hom i j}
    {P : A ⥤ (x ⟶ y)} {Q : A ⥤ (x' ⟶ y')} (hx : x = x') (hy : y = y')
    (h : ∀ a, (P.obj a).2.1 = (Q.obj a).2.1) : HEq P Q := by
  subst hx hy
  exact heq_of_eq (CategoryTheory.Functor.ext (fun a => Word.Hom.ext (h a)) fun _ _ _ =>
    (subsingleton_hom₂ k _ _).elim _ _)

theorem heq_hom {i j : Fin 1} {x y x' y' : (grayCat k).resolution.left.hom i j} {f g : x ⟶ y}
    {f' g' : x' ⟶ y'} {θ : f ⟶ g} {θ' : f' ⟶ g'} (hx : x = x') (hy : y = y') (hf : f.2.1 = f'.2.1)
    (hg : g.2.1 = g'.2.1) : HEq θ θ' := by
  subst hx hy
  obtain rfl : f = f' := Word.Hom.ext hf
  obtain rfl : g = g' := Word.Hom.ext hg
  exact heq_of_eq ((subsingleton_hom₂ k _ _).elim _ _)

/-- The empty word. -/
def emptyWord (i j : Fin 1) : (grayCat k).resolution.left.hom i j :=
  (⟨_, (Subsingleton.elim i j) ▸ .nil, rfl⟩ : (grayCat k).Word i j)

theorem append_emptyWord {i j l : Fin 1} :
    (grayCat k).resolution.left.tensor (emptyWord k i j) (emptyWord k j l) = emptyWord k i l := by
  obtain rfl := Subsingleton.elim i j
  obtain rfl := Subsingleton.elim i l
  rfl

/-- The functor that carries everything to the empty word. -/
def toEmptyWord : grayCat k ⟶ (grayCat k).resolution.left where
  obj i j _ := emptyWord k i j
  fn i j :=
    { map := fun _ _ => (CategoryTheory.Functor.const _).obj (𝟙 (emptyWord k i j))
      linear := fun _ _ => ⟨⟨(subsingleton_hom₂ k _ _).elim _ _⟩,
        ⟨fun _ _ => (subsingleton_hom₂ k _ _).elim _ _⟩⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map_whiskerLeft := fun _ _ _ _ => (subsingleton_hom₂ k _ _).elim _ _
      map_whiskerRight := fun _ _ => (subsingleton_hom₂ k _ _).elim _ _ }
  obj_unit _ := rfl
  obj_tensor _ _ := (append_emptyWord k).symm
  fn_left _ _ _ := heq_functor k (append_emptyWord k).symm (append_emptyWord k).symm fun _ => rfl
  fn_right _ _ _ := heq_functor k (append_emptyWord k).symm (append_emptyWord k).symm fun _ => rfl
  fn_interchange _ _ := heq_hom k (append_emptyWord k).symm (append_emptyWord k).symm rfl rfl

/-- The endomorphisms of the unit. -/
abbrev UnitEnd : Type := (grayCat k).EndUnit 0

instance (a b : UnitEnd k) : Subsingleton (a ⟶ b) := subsingleton_hom₂ k a b

instance : Subsingleton (UnitEnd k) := subsingleton_hom k _ _

/-- The zero linear Gray category, with the central functor from the endomorphisms of its unit. -/
noncomputable abbrev central : CentralCat.{w, 0} k (Fin 1) (UnitEnd k) where
  toGrayCat := grayCat k
  central :=
    { fn := fun i => (Fin.fin_one_eq_zero i) ▸ 𝟭 (UnitEnd k)
      braided := fun i => by
        obtain rfl := Fin.fin_one_eq_zero i
        exact inferInstanceAs (𝟭 (UnitEnd k)).Braided
      linear := fun i => by
        obtain rfl := Fin.fin_one_eq_zero i
        exact ⟨inferInstanceAs (𝟭 (UnitEnd k)).Additive,
          inferInstanceAs ((𝟭 (UnitEnd k)).Linear k)⟩
      halfBraiding := fun e i j x => eqToIso ((subsingleton_hom k _ _).elim _ _)
      natural := fun _ _ _ _ _ _ => (subsingleton_hom₂ k _ _).elim _ _
      tensor := fun _ _ _ _ _ _ => (subsingleton_hom₂ k _ _).elim _ _
      natural_hom := fun _ _ _ _ => (subsingleton_hom₂ k _ _).elim _ _
      monoidal := fun _ _ _ _ _ => (subsingleton_hom₂ k _ _).elim _ _ }

/-- Every central endomorphism is isomorphic to the unit. -/
theorem isEquivalence_lift : (central k).central.lift.IsEquivalence where
  faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  full := ⟨fun _ => ⟨0, CentralEnd.Hom.ext (funext fun _ =>
    (subsingleton_hom₂ k _ _).elim _ _)⟩⟩
  essSurj := ⟨fun _ => ⟨MonoidalCategory.tensorUnit (UnitEnd k),
    ⟨{ hom := { app := fun _ => eqToHom ((subsingleton_hom k _ _).elim _ _)
                comm := fun _ => (subsingleton_hom₂ k _ _).elim _ _ }
       inv := { app := fun _ => eqToHom ((subsingleton_hom k _ _).elim _ _)
                comm := fun _ => (subsingleton_hom₂ k _ _).elim _ _ }
       hom_inv_id := CentralEnd.Hom.ext (funext fun _ => (subsingleton_hom₂ k _ _).elim _ _)
       inv_hom_id := CentralEnd.Hom.ext (funext fun _ =>
         (subsingleton_hom₂ k _ _).elim _ _) }⟩⟩⟩

/-- There is one strict functor to the zero linear Gray category. -/
instance (D : LinearGrayCat.{w, 0} k (Fin 1)) : Subsingleton (D ⟶ grayCat k) where
  allEq F G := by
    obtain ⟨F, Φ, _⟩ := F
    obtain ⟨G, Ψ, _⟩ := G
    obtain rfl : F = G := funext fun _ => funext fun _ => funext fun _ => eq_obj k _ _
    obtain rfl : Φ = Ψ := funext fun _ => funext fun _ => LinearTwoFun.ext_map <|
      funext fun _ => funext fun _ => CategoryTheory.Functor.ext
        (fun _ => (subsingleton_hom k _ _).elim _ _) fun _ _ _ => (subsingleton_hom₂ k _ _).elim _ _
    rfl

/-- The endomorphism of the resolution that carries everything to the empty word. -/
noncomputable def collapse : (central k).resolution ⟶ (central k).resolution where
  functor := (grayCat k).counit ≫ toEmptyWord k
  compat :=
    { iso := fun _ => NatIso.ofComponents
        (fun _ => isoMk (eqToIso ((subsingleton_hom k _ _).elim _ _)))
        fun _ => (subsingleton_hom₂ k _ _).elim _ _
      isMonoidal := fun _ => ⟨(subsingleton_hom₂ k _ _).elim _ _,
        fun _ _ => (subsingleton_hom₂ k _ _).elim _ _⟩
      halfBraiding := fun _ _ _ _ => (subsingleton_hom₂ k _ _).elim _ _ }

theorem isEquivalence_collapse : ((collapse k).functor.fn 0 0).IsEquivalence :=
  ⟨fun _ _ =>
    { faithful := ⟨fun _ => (subsingleton_hom₂ k _ _).elim _ _⟩
      full := ⟨fun _ => ⟨0, (subsingleton_hom₂ k _ _).elim _ _⟩⟩
      essSurj := ⟨fun _ => ⟨gen (eqToHom (eq_obj k _ _)),
        ⟨isoMk (eqToIso ((subsingleton_hom k _ _).elim _ _))⟩⟩⟩ },
    fun y => ⟨y, ⟨Word.equivalence (y := y) (.id _)⟩⟩⟩

end HigherFusion.ZeroModel
