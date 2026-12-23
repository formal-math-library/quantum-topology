/-
The category of Kirby tangles is that of the Kirby tangles in the cube.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Comparison
import Canon.Lemmas.Kirby.EmbeddedTangle.CubeTangleCat

/-!
# The category of Kirby tangles and the Kirby tangles in the cube

The morphisms of `KirbyTangleCat` are classes of diagrams.  Sending a diagram to the Kirby tangle
that it draws is an isomorphism of monoidal categories from `KirbyTangleCat` to the category of
Kirby tangles in the cube, up to 2-equivalence.

## Main definitions

* `Kirby.drawFunctor`: this functor, which is strict monoidal.

## Main results

* `Kirby.drawFunctor_map_homMk`: it sends a diagram to what the diagram draws.
* `Kirby.bijective_drawFunctor`: it is an isomorphism of categories.
* `Kirby.isEquivalence_drawFunctor`: the category structures agree.
-/

open CategoryTheory MonoidalCategory StatementNotions Function

noncomputable section

namespace Kirby

/-- Sending a diagram to the Kirby tangle that it draws is bijective on morphisms, and it respects
composition and tensor product. -/
theorem exists_bijective_draws :
    ∃ map : ∀ {k l : ℕ}, (KirbyTangleCat.mk k ⟶ .mk l) → ((⟨k⟩ : CubeTangleCat) ⟶ ⟨l⟩),
      (∀ k l, Bijective (@map k l)) ∧
      (∀ {k l : ℕ} {D : KirbyDiagram k l} {K : EmbeddedTangle k l}, Draws D K.toKirbyTangle →
        map (KirbyTangleCat.homMk D) = CubeTangleCat.homMk K) ∧
      (∀ {k l m : ℕ} (f : KirbyTangleCat.mk k ⟶ .mk l) (g : KirbyTangleCat.mk l ⟶ .mk m),
        map (f ≫ g) = map f ≫ map g) ∧
      ∀ {k l k' l' : ℕ} (f : KirbyTangleCat.mk k ⟶ .mk l) (g : KirbyTangleCat.mk k' ⟶ .mk l'),
        map (k := k + k') (l := l + l') (f ⊗ₘ g) = (map f ⊗ₘ map g) := by
  obtain ⟨hom, h₁, h₂, h₃, h₄⟩ := EmbeddedTangle.exists_hom_eq_iff_twoEquivalent
  have surj {k l : ℕ} (f : KirbyTangleCat.mk k ⟶ .mk l) : ∃ K, hom K = f := by
    obtain ⟨D, rfl⟩ := KirbyTangleCat.homMk_surjective f
    obtain ⟨⟨K, hK⟩, h⟩ := h₂ D
    exact ⟨K, h K hK⟩
  choose inv hinv using @surj
  have key {k l : ℕ} {K : EmbeddedTangle k l} {f} (h : hom K = f) :
      CubeTangleCat.homMk (inv f) = CubeTangleCat.homMk K :=
    CubeTangleCat.homMk_eq_iff.2 ((h₁ _ _).1 ((hinv f).trans h.symm))
  refine ⟨fun f => CubeTangleCat.homMk (inv f), fun k l => ⟨fun f g h => ?_, fun g => ?_⟩,
    fun {k l D K} h => key ((h₂ D).2 K h), fun f g => ?_, fun f g => ?_⟩
  · rw [← hinv f, ← hinv g]
    exact (h₁ _ _).2 (CubeTangleCat.homMk_eq_iff.1 h)
  · obtain ⟨K, rfl⟩ := CubeTangleCat.exists_homMk_eq g
    exact ⟨hom K, key rfl⟩
  · obtain ⟨⟨K, hK⟩, h⟩ := h₃ (inv f) (inv g)
    have h := h K hK
    rw [hinv, hinv] at h
    exact (key h).trans (CubeTangleCat.homMk_eq_comp hK)
  · obtain ⟨⟨K, hK⟩, h⟩ := h₄ (inv f) (inv g)
    have h := h K hK
    rw [hinv, hinv] at h
    exact (key h).trans (CubeTangleCat.homMk_eq_tensorHom hK)

/-- **The functor that sends a diagram to the Kirby tangle that it draws**, from the category of
Kirby tangles to the Kirby tangles in the cube, up to 2-equivalence. -/
def drawFunctor : KirbyTangleCat ⥤ CubeTangleCat where
  obj X := ⟨X.ends⟩
  map f := exists_bijective_draws.choose f
  map_id X := by
    obtain ⟨h, -, h', -⟩ := exists_bijective_draws.choose_spec
    obtain ⟨f, hf⟩ := (h X.ends X.ends).2 (𝟙 _)
    have := h' (𝟙 (KirbyTangleCat.mk X.ends)) f
    rw [Category.id_comp, hf, Category.comp_id] at this
    exact this.symm
  map_comp f g := exists_bijective_draws.choose_spec.2.2.1 f g

/-- The functor sends a diagram to the class of each Kirby tangle that the diagram draws. -/
theorem drawFunctor_map_homMk {k l : ℕ} {D : KirbyDiagram k l} {K : EmbeddedTangle k l}
    (h : Draws D K.toKirbyTangle) :
    drawFunctor.map (KirbyTangleCat.homMk D) = CubeTangleCat.homMk K :=
  exists_bijective_draws.choose_spec.2.1 h

/-- **The category of Kirby tangles is isomorphic to the category of Kirby tangles in the cube, up
to 2-equivalence**: the functor is bijective on objects and on morphisms. -/
theorem bijective_drawFunctor : Bijective (drawFunctor.obj : KirbyTangleCat → CubeTangleCat) ∧
    ∀ X Y : KirbyTangleCat,
      Bijective (drawFunctor.map : (X ⟶ Y) → (drawFunctor.obj X ⟶ drawFunctor.obj Y)) :=
  ⟨⟨fun _ _ h => ULift.ext _ _ (congrArg CubeTangleCat.ends h), fun X => ⟨.mk X.ends, rfl⟩⟩,
    fun X Y => exists_bijective_draws.choose_spec.1 X.ends Y.ends⟩

/-- **The category structure of `KirbyTangleCat` is that of the Kirby tangles in the cube**, up to
2-equivalence: sending a diagram to each Kirby tangle that it draws is an equivalence. -/
theorem isEquivalence_drawFunctor :
    @Functor.IsEquivalence KirbyTangleCat KirbyTangleCat.category CubeTangleCat _ drawFunctor ∧
      ∀ {k l : ℕ} {D : KirbyDiagram k l} {K : EmbeddedTangle k l}, Draws D K.toKirbyTangle →
        drawFunctor.map (KirbyTangleCat.homMk D) = CubeTangleCat.homMk K :=
  have ⟨h, h'⟩ := bijective_drawFunctor
  have : drawFunctor.Full := ⟨fun f => (h' _ _).2 f⟩
  have : drawFunctor.Faithful := ⟨fun e => (h' _ _).1 e⟩
  have : drawFunctor.EssSurj := ⟨fun X => (h.2 X).imp fun _ e => ⟨eqToIso e⟩⟩
  ⟨{ }, drawFunctor_map_homMk⟩

theorem drawFunctor_map_tensorHom {X X' Y Y' : KirbyTangleCat} (f : X ⟶ X') (g : Y ⟶ Y') :
    drawFunctor.map (f ⊗ₘ g) = (drawFunctor.map f ⊗ₘ drawFunctor.map g) :=
  exists_bijective_draws.choose_spec.2.2.2 f g

/-- The functor is strict monoidal: its tensorator and its unit isomorphism are identities. -/
instance : drawFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {X Y} f Z => by
        have h := drawFunctor_map_tensorHom f (𝟙 Z)
        rw [drawFunctor.map_id, tensorHom_id, tensorHom_id] at h
        exact (Category.comp_id _).trans (h.symm.trans (Category.id_comp _).symm)
      μIso_hom_natural_right := fun {X Y} Z f => by
        have h := drawFunctor_map_tensorHom (𝟙 Z) f
        rw [drawFunctor.map_id, id_tensorHom, id_tensorHom] at h
        exact (Category.comp_id _).trans (h.symm.trans (Category.id_comp _).symm)
      associativity := fun X Y Z => by
        rw [KirbyTangleCat.associator_eq, eqToIso.hom, eqToHom_map]
        change 𝟙 (drawFunctor.obj X ⊗ drawFunctor.obj Y) ▷ drawFunctor.obj Z ≫ 𝟙 _ ≫
          (α_ (drawFunctor.obj X) (drawFunctor.obj Y) (drawFunctor.obj Z)).hom =
          _ ≫ _ ◁ 𝟙 (drawFunctor.obj Y ⊗ drawFunctor.obj Z) ≫ 𝟙 _
        simp
      left_unitality := fun X => by
        rw [KirbyTangleCat.leftUnitor_eq, eqToIso.hom, eqToHom_map]
        change _ = 𝟙 (𝟙_ CubeTangleCat) ▷ drawFunctor.obj X ≫ 𝟙 _ ≫ (λ_ (drawFunctor.obj X)).hom
        simp
      right_unitality := fun X => by
        rw [KirbyTangleCat.rightUnitor_eq, eqToIso.hom, eqToHom_map]
        change _ = drawFunctor.obj X ◁ 𝟙 (𝟙_ CubeTangleCat) ≫ 𝟙 _ ≫ (ρ_ (drawFunctor.obj X)).hom
        simp }

end Kirby

end
