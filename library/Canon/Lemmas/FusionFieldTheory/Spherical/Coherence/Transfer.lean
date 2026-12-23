/-
Monoidal categories of endomorphisms under a transfer of categories of 1-morphisms.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.RigidTransfer
import Canon.Lemmas.FusionFieldTheory.Spherical.Coherence.Mixed

/-!
# Endomorphism categories under a transfer

A transfer of categories of 1-morphisms, `FusionFieldTheory.Dualizable.HomTransfer`, asks nothing
of associators. If the source bicategory has two free 1-morphisms `P, Q` out of an object and a
2-morphism `u : P ⟶ A ≫ Q` that separates, with `A` cogenerating, then the equivalence of
endomorphism categories of the object is monoidal.
-/

namespace FusionFieldTheory.Coherence

open CategoryTheory Bicategory Dualizable

universe w₂ v₂ u₂ w₁ v₁ u₁

variable {T : Type u₁} [Bicategory.{w₁, v₁} T] {B : Type u₂} [Bicategory.{w₂, v₂} B] {ι : Type}
  {q : ι → T} {p : ι → B} (Φ : HomTransfer q p) {i j : ι}

/-- Whiskering by the image of a free 1-morphism is bijective. -/
theorem bijective_whiskerRight_obj (P : q i ⟶ q j)
    (hP : ∀ a b : q i ⟶ q i, Function.Bijective fun f : a ⟶ b => f ▷ P) (c d : p i ⟶ p i) :
    Function.Bijective fun f : c ⟶ d => f ▷ Φ.obj P := by
  let G := (Φ.equiv i j).functor
  let F := (Φ.equiv i i).functor
  let ec := F.objObjPreimageIso c
  let ed := F.objObjPreimageIso d
  constructor
  · intro f f' h
    obtain ⟨g, hg⟩ := F.map_surjective (ec.hom ≫ f ≫ ed.inv)
    obtain ⟨g', hg'⟩ := F.map_surjective (ec.hom ≫ f' ≫ ed.inv)
    have e : G.map (g ▷ P) = G.map (g' ▷ P) := by
      rw [← cancel_epi (Φ.compIso _ _).hom, ← Φ.compIso_natural_left, ← Φ.compIso_natural_left,
        hg, hg']
      simp only [comp_whiskerRight]
      dsimp only at h
      rw [h]
    rw [← cancel_epi ec.hom, ← cancel_mono ed.inv, Category.assoc, Category.assoc, ← hg, ← hg',
      (hP _ _).1 (G.map_injective e)]
  · intro m
    obtain ⟨n, hn⟩ := G.map_surjective
      ((Φ.compIso _ _).inv ≫ ec.hom ▷ _ ≫ m ≫ ed.inv ▷ _ ≫ (Φ.compIso _ _).hom)
    obtain ⟨g, rfl⟩ := (hP _ _).2 n
    refine ⟨ec.inv ≫ F.map g ≫ ed.hom, ?_⟩
    have h := Φ.compIso_natural_left g P
    dsimp only at hn ⊢
    rw [hn, Iso.hom_inv_id_assoc] at h
    simp only [← Category.assoc, cancel_mono] at h
    simp only [comp_whiskerRight, F, h, Category.assoc, inv_hom_whiskerRight_assoc,
      inv_hom_whiskerRight, Category.comp_id]

/-- The equivalence of endomorphism categories of a transfer is monoidal when the source has a
free pair `P, Q` with a separating 2-morphism into the composite of `Q` after a cogenerator. -/
theorem nonempty_monoidal_of_freePair (P Q : q i ⟶ q j) (A : q i ⟶ q i) (u : P ⟶ A ≫ Q)
    (hP : ∀ a b : q i ⟶ q i, Function.Bijective fun f : a ⟶ b => f ▷ P)
    (hQ : ∀ a b : q i ⟶ q i, Function.Bijective fun f : a ⟶ b => f ▷ Q)
    (hu : ∀ a b : q i ⟶ q i, Function.Injective fun f : a ≫ A ⟶ b =>
      a ◁ u ≫ (α_ a A Q).inv ≫ f ▷ Q)
    (hA : ∀ (a b c z : q i ⟶ q i) (g h : z ⟶ a ≫ b ≫ c),
      (∀ s : c ⟶ A, g ≫ a ◁ b ◁ s = h ≫ a ◁ b ◁ s) → g = h) :
    Nonempty (Functor.Monoidal
      ((Φ.equiv i i).functor : EndMonoidal (q i) ⥤ EndMonoidal (p i))) := by
  let F := (Φ.equiv i i).functor
  let G := (Φ.equiv i j).functor
  let κ : ∀ (a : q i ⟶ q i) (m : q i ⟶ q j), F.obj a ≫ G.obj m ≅ G.obj (a ≫ m) :=
    fun a m => Φ.compIso a m
  have hκl : ∀ {a a' : q i ⟶ q i} (f : a ⟶ a') (m : q i ⟶ q j),
      F.map f ▷ G.obj m ≫ (κ a' m).hom = (κ a m).hom ≫ G.map (f ▷ m) :=
    fun f m => Φ.compIso_natural_left f m
  have hκr : ∀ (a : q i ⟶ q i) {m m' : q i ⟶ q j} (g : m ⟶ m'),
      F.obj a ◁ G.map g ≫ (κ a m').hom = (κ a m).hom ≫ G.map (a ◁ g) :=
    fun a _ _ g => Φ.compIso_natural_right a g
  refine exists_monoidal κ (bijective_whiskerRight_obj Φ P hP) hκl hκr
    (bijective_whiskerRight_obj Φ Q hQ) u ?_ ?_ (Φ.idIso i)
  · intro c z f f' h
    let ec := F.objObjPreimageIso c
    let ez := F.objObjPreimageIso z
    let μ := tensorator κ (bijective_whiskerRight_obj Φ Q hQ) (F.objPreimage c) A
    obtain ⟨g, hg⟩ := F.map_surjective (μ.inv ≫ ec.hom ▷ F.obj A ≫ f ≫ ez.inv)
    obtain ⟨g', hg'⟩ := F.map_surjective (μ.inv ≫ ec.hom ▷ F.obj A ≫ f' ≫ ez.inv)
    -- the test composite at images, computed downstairs
    have key : ∀ g : F.objPreimage c ≫ A ⟶ F.objPreimage z,
        F.obj (F.objPreimage c) ◁ (G.map u ≫ (κ A Q).inv) ≫
            (α_ _ (F.obj A) (G.obj Q)).inv ≫ (μ.hom ≫ F.map g) ▷ G.obj Q ≫ (κ _ Q).hom =
          (κ _ P).hom ≫ G.map (F.objPreimage c ◁ u ≫ (α_ _ A Q).inv ≫ g ▷ Q) := by
      intro g
      rw [comp_whiskerRight_assoc, hκl,
        reassoc_of% (tensorator_whiskerRight κ (bijective_whiskerRight_obj Φ Q hQ) _ A),
        whiskerLeft_comp_assoc]
      simp only [tripleComparison, Iso.trans_hom, whiskerLeftIso_hom, Functor.mapIso_hom,
        Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc]
      rw [reassoc_of% (hκr (F.objPreimage c) u)]
      simp only [G.map_comp]
    have h' := congrArg (fun m => ec.hom ▷ G.obj P ≫ m ≫ ez.inv ▷ G.obj Q ≫ (κ _ Q).hom) h
    have hrw : ∀ f : c ≫ F.obj A ⟶ z,
        ec.hom ▷ G.obj P ≫ (c ◁ (G.map u ≫ (κ A Q).inv) ≫
            (α_ c (F.obj A) (G.obj Q)).inv ≫ f ▷ G.obj Q) ≫ ez.inv ▷ G.obj Q ≫ (κ _ Q).hom =
          F.obj (F.objPreimage c) ◁ (G.map u ≫ (κ A Q).inv) ≫
            (α_ _ (F.obj A) (G.obj Q)).inv ≫
              (μ.hom ≫ μ.inv ≫ ec.hom ▷ F.obj A ≫ f ≫ ez.inv) ▷ G.obj Q ≫ (κ _ Q).hom := by
      intro f
      simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
      rw [← whisker_exchange_assoc, ← associator_inv_naturality_left_assoc]
    replace h' := (hrw f).symm.trans (h'.trans (hrw f'))
    rw [← hg, ← hg', key, key] at h'
    have e := hu _ _ (G.map_injective ((cancel_epi _).1 h'))
    rw [e, hg', cancel_epi, cancel_epi, cancel_mono] at hg
    exact hg.symm
  · intro a b c z g h H
    let ez := F.objObjPreimageIso z
    obtain ⟨g₀, hg⟩ := F.map_surjective (ez.hom ≫ g)
    obtain ⟨h₀, hh⟩ := F.map_surjective (ez.hom ≫ h)
    have e : g₀ = h₀ := hA a b c _ g₀ h₀ fun s => F.map_injective (by
      rw [F.map_comp, F.map_comp, hg, hh, Category.assoc, Category.assoc, H s])
    rw [e, hh, cancel_epi] at hg
    exact hg.symm

end FusionFieldTheory.Coherence
