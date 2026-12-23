import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Groupoid
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.FullLocalization
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Homotopy
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Path
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Strictification

/-!
# The compatible monoidal equivalences are the weak ones

A weak compatible monoidal equivalence of identified multifusion 2-categories is a monoidal
2-functor that respects composites and tensor products up to coherent equivalence, with its
compatibilities.  Each `Hom X Y` induces one, through the equivalence from the standard resolution
of `X`.  Every weak one arises in this way, and two `Hom`s induce equivalent ones exactly when they
are homotopic.  So the classes of `Hom`s up to homotopy are those of the weak ones up to
equivalence.  The comparison does not speak of the 2- and 3-morphisms.

## Main definitions

* `HigherFusion.IdentifiedMultifusion.Hom.Induces f H`: `f` induces the weak equivalence `H`.
* `HigherFusion.IdentifiedMultifusion.toWeakIdentified`: the compatible monoidal equivalences as
  weak ones.

## Main results

* `HigherFusion.IdentifiedMultifusion.Hom.exists_induces`, `Hom.Induces.equiv`, `Hom.induces_id` and
  `Hom.Induces.comp`: each `Hom` induces one weak equivalence, compatibly with composition.
* `HigherFusion.IdentifiedMultifusion.WeakHom.exists_induces`: every weak equivalence is induced.
* `HigherFusion.IdentifiedMultifusion.equiv_iff_of_induces`: equivalence is homotopy.
* `HigherFusion.IdentifiedMultifusion.isLocalization_toWeakIdentified`: the weak equivalences up to
  equivalence are the localisation.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory

noncomputable section

namespace HigherFusion

open LinearGrayCat

variable {k : Type w} [Field k]

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]

section Category

variable {C : Type*} [Category C] {a b a' b' a'' b'' : C}

private theorem inv_comp_self (i : a ⟶ b) [IsIso i] {g : a ⟶ b} (h : g = i) : inv i ≫ g = 𝟙 b := by
  rw [h, IsIso.inv_hom_id]

private theorem inv_comp_comp (i : a ⟶ b) [IsIso i] (j : a' ⟶ b') [IsIso j] {s : a ⟶ a'}
    {s' : a' ⟶ a''} {k : a'' ⟶ b''} {v : a ⟶ b'} {v' : a' ⟶ b''} {v'' : a ⟶ b''} (h : v = s ≫ j)
    (h' : v' = s' ≫ k) (h'' : v'' = (s ≫ s') ≫ k) :
    inv i ≫ v'' = (inv i ≫ v) ≫ inv j ≫ v' := by
  rw [h, h', h'']
  simp

private theorem eq_of_inv_comp (i : a ⟶ b) [IsIso i] {g g' : a ⟶ a'} (h : inv i ≫ g = inv i ≫ g') :
    g = g' :=
  (cancel_epi _).1 h

end Category

namespace IdentifiedMultifusion

open FurtherNotions.PathGray

variable {X Y Z : IdentifiedMultifusion.{w, u} (k := k) π}

/-- The strict equivalence from the resolution, as a weak one. -/
abbrev weakCounit (X : IdentifiedMultifusion.{w, u} (k := k) π) : WeakHom X.res X :=
  StrictIdentified.toWeakHom (counitHom X)

/-- The strict equivalence out of the resolution that is the value of a compatible monoidal
equivalence. -/
abbrev Hom.value (f : Hom X Y) : StrictIdentified.Hom X.res Y :=
  StrictIdentified.Hom.comp (toStrict.map f) (counitHom Y)

/-- A weak compatible monoidal equivalence is *induced* by `f : Hom X Y` when its composite with the
equivalence from the standard resolution of `X` is equivalent to the value of `f`. -/
def Hom.Induces (f : Hom X Y) (H : WeakHom X Y) : Prop :=
  (weakCounit X).comp H ≈ StrictIdentified.toWeakHom f.value

/-- The compatible monoidal equivalences as weak ones. -/
def toWeakIdentified :
    IdentifiedMultifusion.{w, u} (k := k) π ⥤ WeakIdentified.{w, u} (k := k) π where
  obj X := X
  map {X _} f := inv (WeakIdentified.mk (weakCounit X)) ≫
    WeakIdentified.mk (StrictIdentified.toWeakHom f.value)
  map_id X := inv_comp_self (WeakIdentified.mk (weakCounit X)) <|
    congrArg (fun t => WeakIdentified.mk (StrictIdentified.toWeakHom t))
      (Category.id_comp (counitHom X))
  map_comp {X Y Z} f g :=
    inv_comp_comp (WeakIdentified.mk (weakCounit X)) (WeakIdentified.mk (weakCounit Y))
      (StrictIdentified.toWeakIdentified.map_comp (toStrict.map f) (counitHom Y))
      (StrictIdentified.toWeakIdentified.map_comp (toStrict.map g) (counitHom Z)) <|
      (StrictIdentified.toWeakIdentified.map_comp (toStrict.map (f ≫ g)) (counitHom Z)).trans <|
        congrArg (· ≫ StrictIdentified.toWeakIdentified.map (counitHom Z)) <|
          (congrArg StrictIdentified.toWeakIdentified.map (toStrict.map_comp f g)).trans <|
            StrictIdentified.toWeakIdentified.map_comp _ _

theorem toWeakIdentified_map_eq_iff {f : Hom X Y} {H : WeakHom X Y} :
    toWeakIdentified.map f = WeakIdentified.mk H ↔ f.Induces H :=
  (IsIso.inv_comp_eq (WeakIdentified.mk (weakCounit X))).trans
    (eq_comm.trans (WeakIdentified.mk_eq_iff (H := (weakCounit X).comp H)))

/-- Each compatible monoidal equivalence induces a weak one. -/
theorem Hom.exists_induces (f : Hom X Y) : ∃ H : WeakHom X Y, f.Induces H := by
  obtain ⟨H, h⟩ := WeakIdentified.exists_mk_eq (toWeakIdentified.map f)
  exact ⟨H, toWeakIdentified_map_eq_iff.1 h.symm⟩

/-- The weak compatible monoidal equivalences that one induces are equivalent. -/
theorem Hom.Induces.equiv {f : Hom X Y} {H K : WeakHom X Y} (h : f.Induces H) (h' : f.Induces K) :
    H ≈ K :=
  WeakIdentified.mk_eq_iff.1 ((toWeakIdentified_map_eq_iff.2 h).symm.trans
    (toWeakIdentified_map_eq_iff.2 h'))

variable (X) in
/-- The identity induces the identity. -/
theorem Hom.induces_id : (Hom.id X).Induces (WeakHom.id X) :=
  toWeakIdentified_map_eq_iff.1 (toWeakIdentified.map_id X)

/-- Composites induce composites. -/
theorem Hom.Induces.comp {f : Hom X Y} {g : Hom Y Z} {H : WeakHom X Y} {K : WeakHom Y Z}
    (hf : f.Induces H) (hg : g.Induces K) : (f.comp g).Induces (H.comp K) :=
  toWeakIdentified_map_eq_iff.1 ((toWeakIdentified.map_comp f g).trans
    (congrArg₂ (· ≫ ·) (toWeakIdentified_map_eq_iff.2 hf) (toWeakIdentified_map_eq_iff.2 hg)))

/-- **Every weak compatible monoidal equivalence is induced** by a compatible monoidal
equivalence. -/
theorem WeakHom.exists_induces (H : WeakHom X Y) : ∃ f : Hom X Y, f.Induces H := by
  obtain ⟨Φ, θ, hθ⟩ := exists_strictification H.hom H.isLinearBiequivalence
  obtain ⟨g, -, hg⟩ := StrictIdentified.exists_toWeakHom_eq
    (((weakCounit X).comp H).transport θ hθ) (Φ := Φ) rfl
  obtain ⟨f, hf, -⟩ := Hom.existsUnique_value (X := X) (Y := Y) g
  refine ⟨f, Setoid.symm ?_⟩
  have : StrictIdentified.toWeakHom f.value = ((weakCounit X).comp H).transport θ hθ :=
    (congrArg StrictIdentified.toWeakHom hf).trans hg
  rw [this]
  exact ⟨((weakCounit X).comp H).transportEquivalence θ hθ⟩

instance : (toWeakIdentified.{w, u} (k := k) (π := π)).Full where
  map_surjective g := by
    obtain ⟨H, rfl⟩ := WeakIdentified.exists_mk_eq g
    obtain ⟨f, hf⟩ := WeakHom.exists_induces H
    exact ⟨f, toWeakIdentified_map_eq_iff.2 hf⟩

theorem eq_unitHom_comp (f : X ⟶ Y) :
    f = unitHom X ≫ StrictIdentified.toIdentified.map (toStrict.map f ≫ counitHom Y) := by
  have h := unit.naturality f
  refine Eq.trans ?_ (congrArg (unitHom X ≫ ·)
    (StrictIdentified.toIdentified.map_comp (toStrict.map f) (counitHom Y))).symm
  refine (Category.comp_id f).symm.trans ((congrArg (f ≫ ·) (unitHom_comp_toWeak Y).symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))

/-- Compatible monoidal equivalences that induce the same weak ones have the same image under each
functor that inverts all of them. -/
theorem map_eq_of_toWeakIdentified {f g : X ⟶ Y}
    (h : toWeakIdentified.map f = toWeakIdentified.map g) {H : Type*} [Groupoid H]
    (G : IdentifiedMultifusion.{w, u} (k := k) π ⥤ H) : G.map f = G.map g := by
  have h' : StrictIdentified.toWeakHom (Hom.value f) ≈ StrictIdentified.toWeakHom (Hom.value g) :=
    WeakIdentified.mk_eq_iff.1 (eq_of_inv_comp (WeakIdentified.mk (weakCounit X)) h)
  obtain ⟨θ⟩ := h'
  obtain ⟨η, hη⟩ := exists_homotopy θ.trans θ.isEquivalence
  obtain ⟨t, hf, hg⟩ := StrictIdentified.exists_path (Hom.value f) (Hom.value g) η
    (fun e => hη _ _ _ _ (θ.central e)) fun z => hη _ _ _ _ (θ.centre z)
  have ht : (StrictIdentified.toIdentified ⋙ G).map (toStrict.map f ≫ counitHom Y) =
      (StrictIdentified.toIdentified ⋙ G).map (toStrict.map g ≫ counitHom Y) := by
    refine (congrArg _ hf.symm).trans (Eq.trans ?_ (congrArg _ hg))
    exact ((StrictIdentified.toIdentified ⋙ G).map_comp t (pathObjectSource Y)).trans
      ((congrArg (_ ≫ ·) (map_source_eq_map_target (X := Y) _)).trans
        ((StrictIdentified.toIdentified ⋙ G).map_comp t (pathObjectTarget Y)).symm)
  refine (congrArg G.map (eq_unitHom_comp f)).trans ((G.map_comp _ _).trans ?_)
  exact (congrArg (_ ≫ ·) ht).trans
    ((congrArg G.map (eq_unitHom_comp g)).trans (G.map_comp _ _)).symm

/-- **The homotopy classes of compatible monoidal equivalences are the weak ones up to
equivalence**: the weak compatible monoidal equivalences up to equivalence form the localisation of
the category of compatible monoidal equivalences at all its morphisms. -/
instance isLocalization_toWeakIdentified :
    (toWeakIdentified.{w, u} (k := k) (π := π)).IsLocalization
      (⊤ : MorphismProperty (IdentifiedMultifusion.{w, u} (k := k) π)) :=
  CategoryTheory.Functor.isLocalization_top _ (fun _ => WeakIdentified.isIso_hom _)
    (fun X => ⟨X, rfl⟩) fun h _ _ G => map_eq_of_toWeakIdentified h G

/-- **Two compatible monoidal equivalences induce equivalent weak ones exactly when they are
homotopic**, that is, equal once all compatible monoidal equivalences are inverted. -/
theorem equiv_iff_of_induces {f g : X ⟶ Y} {H K : WeakHom X Y} (hf : Hom.Induces f H)
    (hg : Hom.Induces g K) : H ≈ K ↔
      (⊤ : MorphismProperty (IdentifiedMultifusion.{w, u} (k := k) π)).Q.map f =
        (⊤ : MorphismProperty (IdentifiedMultifusion.{w, u} (k := k) π)).Q.map g := by
  have hf' := toWeakIdentified_map_eq_iff.2 hf
  have hg' := toWeakIdentified_map_eq_iff.2 hg
  refine WeakIdentified.mk_eq_iff.symm.trans ⟨fun h => ?_, fun h => ?_⟩
  · exact CategoryTheory.Functor.map_eq_of_isLocalization ⊤ toWeakIdentified _
      (hf'.trans (h.trans hg'.symm))
  · exact hf'.symm.trans ((CategoryTheory.Functor.map_eq_of_isLocalization ⊤
      (MorphismProperty.Q _) toWeakIdentified h).trans hg')

end IdentifiedMultifusion

end HigherFusion
