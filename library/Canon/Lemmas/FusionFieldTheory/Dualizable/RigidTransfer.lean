/-
Adjoints in a bicategory whose categories of morphisms are those of a semisimple bicategory.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.RigidBicategory
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Transfer

/-!
# Adjoints carried along equivalences of categories of morphisms

Let `q` be finitely many objects of a bicategory with semisimple linear categories of
1-morphisms, and `p` objects of a second bicategory with equivalences of the categories of
1-morphisms that take composites to composites, naturally and up to isomorphism, and identities
to identities.  Nothing is asked of the associators.  If the 1-morphisms between the `q` have left
adjoints, an adjunction between the `q` gives one between the images.

## Main definitions and results

* `FusionFieldTheory.Dualizable.HomTransfer`: the equivalences.
* `FusionFieldTheory.Dualizable.HomTransfer.nonempty_adjunction`: the adjunction of the images.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits

universe w w₂ v₂ u₂ w₁ v₁ u₁

variable {T : Type u₁} [Bicategory.{w₁, v₁} T] {B : Type u₂} [Bicategory.{w₂, v₂} B] {ι : Type}

/-- Equivalences of the categories of 1-morphisms between objects of two bicategories that take
composites to composites, naturally, and identities to identities. -/
structure HomTransfer (q : ι → T) (p : ι → B) where
  /-- The equivalences. -/
  equiv : ∀ i j, (q i ⟶ q j) ≌ (p i ⟶ p j)
  /-- Composites go to composites. -/
  compIso : ∀ {i j l : ι} (f : q i ⟶ q j) (g : q j ⟶ q l),
    (equiv i j).functor.obj f ≫ (equiv j l).functor.obj g ≅ (equiv i l).functor.obj (f ≫ g)
  /-- Identities go to identities. -/
  idIso : ∀ i, 𝟙 (p i) ≅ (equiv i i).functor.obj (𝟙 (q i))
  compIso_natural_left : ∀ {i j l : ι} {f f' : q i ⟶ q j} (φ : f ⟶ f') (g : q j ⟶ q l),
    (equiv i j).functor.map φ ▷ (equiv j l).functor.obj g ≫ (compIso f' g).hom =
      (compIso f g).hom ≫ (equiv i l).functor.map (φ ▷ g)
  compIso_natural_right : ∀ {i j l : ι} (f : q i ⟶ q j) {g g' : q j ⟶ q l} (ψ : g ⟶ g'),
    (equiv i j).functor.obj f ◁ (equiv j l).functor.map ψ ≫ (compIso f g').hom =
      (compIso f g).hom ≫ (equiv i l).functor.map (f ◁ ψ)

section Postcomp

variable {a b c : T} {f : b ⟶ c} {g : c ⟶ b}

/-- An adjunction in a bicategory gives one between the functors of composition. -/
def postcompAdjunction (adj : Bicategory.Adjunction f g) (a : T) :
    postcomp a f ⊣ postcomp a g :=
  CategoryTheory.Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ => adj.homEquiv₂
      homEquiv_naturality_left_symm := fun {r' r h} φ γ => by
        change (φ ≫ γ) ▷ f ≫ (α_ _ _ _).hom ≫ h ◁ adj.counit ≫ (ρ_ h).hom =
          φ ▷ f ≫ γ ▷ f ≫ (α_ _ _ _).hom ≫ h ◁ adj.counit ≫ (ρ_ h).hom
        rw [comp_whiskerRight, Category.assoc]
      homEquiv_naturality_right := fun {r h h'} (β : r ≫ f ⟶ h) θ => by
        change (ρ_ r).inv ≫ r ◁ adj.unit ≫ (α_ _ _ _).inv ≫ (β ≫ θ) ▷ g =
          ((ρ_ r).inv ≫ r ◁ adj.unit ≫ (α_ _ _ _).inv ≫ β ▷ g) ≫ θ ▷ g
        simp [comp_whiskerRight] }

end Postcomp

namespace HomTransfer

variable {q : ι → T} {p : ι → B} (Φ : HomTransfer q p)

/-- The image of a 1-morphism. -/
abbrev obj {i j : ι} (f : q i ⟶ q j) : p i ⟶ p j :=
  (Φ.equiv i j).functor.obj f

/-- Composition with an image is the composition carried over. -/
def postcompIso {i j : ι} (l : ι) (f : q i ⟶ q j) :
    (Φ.equiv l i).inverse ⋙ postcomp (q l) f ⋙ (Φ.equiv l j).functor ≅
      postcomp (p l) (Φ.obj f) :=
  NatIso.ofComponents
    (fun x => (Φ.compIso _ f).symm ≪≫ whiskerRightIso ((Φ.equiv l i).counitIso.app x) (Φ.obj f))
    fun {x y} φ => by
      change (Φ.equiv l j).functor.map ((Φ.equiv l i).inverse.map φ ▷ f) ≫
          (Φ.compIso _ f).inv ≫ (Φ.equiv l i).counit.app y ▷ Φ.obj f =
        ((Φ.compIso _ f).inv ≫ (Φ.equiv l i).counit.app x ▷ Φ.obj f) ≫ φ ▷ Φ.obj f
      rw [Category.assoc, ← cancel_epi (Φ.compIso _ f).hom, ← Category.assoc,
        ← Φ.compIso_natural_left, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc,
        ← comp_whiskerRight, ← comp_whiskerRight]
      exact congrArg (· ▷ Φ.obj f) ((Φ.equiv l i).counit.naturality φ)

/-- Left composition with a 1-morphism is the composition with its preimage, carried over. -/
def precompIso {i j : ι} (l : ι) (a : p i ⟶ p j) :
    (Φ.equiv j l).inverse ⋙ precomp (q l) ((Φ.equiv i j).inverse.obj a) ⋙ (Φ.equiv i l).functor ≅
      precomp (p l) a :=
  NatIso.ofComponents
    (fun x => (Φ.compIso _ _).symm ≪≫ whiskerRightIso ((Φ.equiv i j).counitIso.app a) _ ≪≫
      whiskerLeftIso a ((Φ.equiv j l).counitIso.app x))
    fun {x y} φ => by
      change (Φ.equiv i l).functor.map ((Φ.equiv i j).inverse.obj a ◁ (Φ.equiv j l).inverse.map φ) ≫
          (Φ.compIso _ _).inv ≫ (Φ.equiv i j).counit.app a ▷ _ ≫
            a ◁ (Φ.equiv j l).counit.app y =
        ((Φ.compIso _ _).inv ≫ (Φ.equiv i j).counit.app a ▷ _ ≫
          a ◁ (Φ.equiv j l).counit.app x) ≫ a ◁ φ
      rw [Category.assoc, Category.assoc, ← cancel_epi (Φ.compIso _ _).hom, ← Category.assoc,
        ← Φ.compIso_natural_right, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc,
        whisker_exchange_assoc]
      simp only [Functor.id_obj, ← whiskerLeft_comp]
      exact congrArg (fun t => _ ≫ a ◁ t) ((Φ.equiv j l).counit.naturality φ)

variable {k : Type w} [Field k] [∀ i j, Preadditive (q i ⟶ q j)] [∀ i j, Linear k (q i ⟶ q j)]
  [∀ i j, HasKernels (q i ⟶ q j)] [∀ i j, SplitMonoCategory (q i ⟶ q j)]
  [∀ i j l (a : q i ⟶ q j), (precomp (q l) a).Additive]
  [∀ i j l (f : q j ⟶ q l), (postcomp (q i) f).Additive]

/-- **Adjoints carried along equivalences of categories of morphisms.**  An adjunction between
finitely many objects with semisimple linear categories of 1-morphisms, in which the simple
1-morphisms into the target of the left adjoint have left adjoints, gives an adjunction of the
images, whatever the coherence of the second bicategory is. -/
theorem nonempty_adjunction [Fintype ι] (S : ∀ i j, SimpleBasis k (q i ⟶ q j)) {i₀ j₀ : ι}
    (hleft : ∀ (y : ι) (a : (S y j₀).Index),
      ∃ l : q j₀ ⟶ q y, Nonempty (Bicategory.Adjunction l ((S y j₀).obj a)))
    {f : q i₀ ⟶ q j₀} {g : q j₀ ⟶ q i₀} (adj : Bicategory.Adjunction f g) :
    Nonempty (Bicategory.Adjunction (Φ.obj f) (Φ.obj g)) := by
  let E := Φ.equiv
  -- the linear structures carried over
  let _ : ∀ i j, Preadditive (p i ⟶ p j) := fun i j =>
    Preadditive.ofFullyFaithful (E i j).fullyFaithfulInverse
  have aI : ∀ i j, (E i j).inverse.Additive := fun i j =>
    (E i j).fullyFaithfulInverse.additive_ofFullyFaithful
  have aF : ∀ i j, (E i j).functor.Additive := fun i j =>
    Equivalence.additive_inverse_of_FullyFaithful (E i j).symm
  let _ : ∀ i j, Linear k (p i ⟶ p j) := fun i j =>
    { homModule := fun _ _ => ((E i j).fullyFaithfulInverse.homEquiv).module k
      smul_comp := fun _ _ _ _ _ _ => (E i j).fullyFaithfulInverse.map_injective (by
        simp only [Equiv.smul_def, Functor.map_comp, Functor.FullyFaithful.homEquiv_apply,
          Functor.FullyFaithful.homEquiv_symm_apply, Functor.FullyFaithful.map_preimage,
          Linear.smul_comp])
      comp_smul := fun _ _ _ _ _ _ => (E i j).fullyFaithfulInverse.map_injective (by
        simp only [Equiv.smul_def, Functor.map_comp, Functor.FullyFaithful.homEquiv_apply,
          Functor.FullyFaithful.homEquiv_symm_apply, Functor.FullyFaithful.map_preimage,
          Linear.comp_smul]) }
  have : ∀ i j, HasKernels (p i ⟶ p j) := fun i j => ⟨fun {x y} φ => by
    have h₁ := Adjunction.hasLimit_comp_equivalence
      (parallelPair ((E i j).inverse.map φ) 0) (E i j).functor
    have h₂ : HasLimit (parallelPair φ 0 ⋙ (E i j).inverse ⋙ (E i j).functor) :=
      hasLimit_of_iso (F := parallelPair ((E i j).inverse.map φ) 0 ⋙ (E i j).functor)
        (Functor.isoWhiskerRight (show parallelPair ((E i j).inverse.map φ) 0 ≅
            parallelPair φ 0 ⋙ (E i j).inverse from
          parallelPair.ext (Iso.refl _) (Iso.refl _) (by simp) (by simp)) (E i j).functor)
    exact hasLimit_of_iso ((Functor.isoWhiskerLeft _ (E i j).counitIso) ≪≫ Functor.rightUnitor _)⟩
  have : ∀ i j, SplitMonoCategory (p i ⟶ p j) := fun i j => ⟨fun {x y} φ _ => by
    have := isSplitMono_of_mono ((E i j).inverse.map φ)
    exact IsSplitMono.mk' ⟨(E i j).inverse.preimage (retraction ((E i j).inverse.map φ)),
      (E i j).inverse.map_injective (by simp)⟩⟩
  have : ∀ i j l (a : p i ⟶ p j), (precomp (p l) a).Additive := fun i j l a =>
    Functor.additive_of_iso (Φ.precompIso l a)
  have : ∀ i j l (f : p j ⟶ p l), (postcomp (p i) f).Additive := fun i j l f => by
    have : (postcomp (p i) (((E j l).inverse ⋙ (E j l).functor).obj f)).Additive :=
      Functor.additive_of_iso (Φ.postcompIso i ((E j l).inverse.obj f))
    exact @Functor.additive_of_iso _ _ _ _ _ _ _ this _
      ((postcomposing (p i) (p j) (p l)).mapIso ((E j l).counitIso.app f))
  -- the simple objects carried over
  let S' : ∀ i j, SimpleBasis k (p i ⟶ p j) := fun i j =>
    { Index := (S i j).Index
      obj := fun s => (E i j).functor.obj ((S i j).obj s)
      hom_finite := fun x y =>
        have := (S i j).hom_finite ((E i j).inverse.obj x) ((E i j).inverse.obj y)
        Module.Finite.equiv (Equiv.linearEquiv k (E i j).fullyFaithfulInverse.homEquiv).symm
      id_ne_zero := fun s h => (S i j).id_ne_zero s ((E i j).functor.map_injective
        (by rw [(E i j).functor.map_id, (E i j).functor.map_zero]; exact h))
      eq_zero := fun {s t} hst φ => by
        obtain ⟨φ₀, rfl⟩ := (E i j).functor.map_surjective φ
        rw [(S i j).eq_zero hst φ₀, Functor.map_zero]
      exists_decomposition := fun x => by
        obtain ⟨n, σ, ι', π, h₁, h₂, h₃⟩ := (S i j).exists_decomposition ((E i j).inverse.obj x)
        refine ⟨n, σ, fun r => (E i j).functor.map (ι' r) ≫ (E i j).counit.app x,
          fun r => (E i j).counitInv.app x ≫ (E i j).functor.map (π r), fun r => ?_,
          fun r r' hr => ?_, ?_⟩
        · simp [← Functor.map_comp, h₁]
        · simp [← Functor.map_comp, h₂ r r' hr]
        · simp only [Category.assoc, ← Functor.map_comp_assoc]
          rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← Functor.map_sum, h₃]
          simp }
  -- the universal arrows
  let A : ∀ l, postcomp (p l) (Φ.obj f) ⊣ postcomp (p l) (Φ.obj g) := fun l =>
    ((((E l i₀).symm.toAdjunction.comp ((postcompAdjunction adj (q l)).comp
      (E l j₀).toAdjunction)).ofNatIsoLeft (Φ.postcompIso l f)).ofNatIsoRight
        ((Functor.associator _ _ _) ≪≫ Φ.postcompIso l g))
  let U : CompUniversal p (Φ.obj f) (Φ.obj g) :=
    { arrow := fun l h => (A l).counit.app h
      bijective := fun l h r => by
        have e : (fun φ : r ⟶ h ≫ Φ.obj g => φ ▷ Φ.obj f ≫ (A l).counit.app h) =
            ((A l).homEquiv r h).symm :=
          funext fun φ => ((A l).homEquiv_counit r h φ).symm
        rw [e]
        exact Equiv.bijective _ }
  refine nonempty_adjunction_of_simpleBasis U S' fun y a => ?_
  -- the units of the left adjoints downstairs
  obtain ⟨l, ⟨adjl⟩⟩ := hleft y a
  refine ⟨Φ.obj l, (Φ.idIso j₀).hom ≫ (E j₀ j₀).functor.map adjl.unit ≫
    (Φ.compIso l ((S y j₀).obj a)).inv, fun h => (S y j₀).id_ne_zero a ?_⟩
  have hu : adjl.unit = 0 := (E j₀ j₀).functor.map_injective (by
    rw [Functor.map_zero, ← cancel_epi (Φ.idIso j₀).hom,
      ← cancel_mono (Φ.compIso l ((S y j₀).obj a)).inv, Category.assoc]
    exact h.trans (by simp))
  have hz : rightZigzag adjl.unit adjl.counit = 0 := by
    have h₀ : (S y j₀).obj a ◁ (0 : 𝟙 (q j₀) ⟶ l ≫ (S y j₀).obj a) = 0 :=
      (precomp (q j₀) ((S y j₀).obj a)).map_zero _ _
    rw [hu]
    simp [rightZigzag, bicategoricalComp, h₀]
  have ht := adjl.right_triangle
  rw [hz] at ht
  calc 𝟙 ((S y j₀).obj a)
      = (ρ_ _).inv ≫ ((ρ_ _).hom ≫ (λ_ _).inv) ≫ (λ_ _).hom := by simp
    _ = 0 := by rw [← ht]; simp

end HomTransfer

end FusionFieldTheory.Dualizable
