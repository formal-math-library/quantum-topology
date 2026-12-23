/-
The evaluation functor of a BP Hopf algebra of handles is full.
-/
import Canon.Kirby.HandlebodyGenerators
import Canon.CategoryTheory.Monoidal.BPHopf.StructureMaps
import Canon.Lemmas.HandleCalculus.BPHopf.Copairing
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Fullness.States
import Canon.Lemmas.HandleCalculus.FreeBPHopf.HandleFunctor
import Canon.Lemmas.Kirby.Handlebody.HandleRibbon

/-!
# Fullness of the evaluation functor

Every morphism of handlebodies is the value of a word in the operations of a BP Hopf algebra:
those to genus zero by the reading of diagrams as states, all others as these bent by the
self-duality that the integrals give the genus one handlebody.

## Main results

* `HandleCalculus.Strands.of_selfDual`: a property of the handles that contains a self-duality of
  the genus one handlebody holds for all morphisms.
* `HandleCalculus.FreeBP.handleFunctor_full`: the evaluation functor is full.
-/

open CategoryTheory MonoidalCategory Kirby Kirby.HandlebodyCat
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.Strands

variable {W : MorphismProperty HandlebodyCat}

theorem ContainsHandles.whiskerLeft (hW : ContainsHandles W) (X : HandlebodyCat)
    {Y Z : HandlebodyCat} {f : Y ⟶ Z} (hf : W f) : W (X ◁ f) := by
  rw [← id_tensorHom]
  exact hW.tensor (hW.id X) hf

theorem ContainsHandles.whiskerRight (hW : ContainsHandles W) (X : HandlebodyCat)
    {Y Z : HandlebodyCat} {f : Y ⟶ Z} (hf : W f) : W (f ▷ X) := by
  rw [← tensorHom_id]
  exact hW.tensor hf (hW.id X)

/-- A morphism to `Y ⊗ P` is its bent morphism bent back, when `P` is its own dual. -/
theorem eq_bent {C : Type*} [Category C] [MonoidalCategory C] {P : C} {c : 𝟙_ C ⟶ P ⊗ P}
    {e : P ⊗ P ⟶ 𝟙_ C}
    (zigzag : (ρ_ P).inv ≫ P ◁ c ≫ (α_ P P P).inv ≫ e ▷ P ≫ (λ_ P).hom = 𝟙 P) {X Y : C}
    (f : X ⟶ Y ⊗ P) :
    f = (ρ_ X).inv ≫ X ◁ c ≫ (α_ X P P).inv ≫
      (f ▷ P ≫ (α_ Y P P).hom ≫ Y ◁ e ≫ (ρ_ Y).hom) ▷ P := by
  calc f = f ≫ Y ◁ ((ρ_ P).inv ≫ P ◁ c ≫ (α_ P P P).inv ≫ e ▷ P ≫ (λ_ P).hom) := by
        rw [zigzag, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    _ = 𝟙 _ ⊗≫ (f ▷ 𝟙_ C ≫ (Y ⊗ P) ◁ c) ⊗≫ (Y ◁ e) ▷ P ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
        rw [← whisker_exchange]
        monoidal

/-- A property of the handles that holds for a self-duality of the genus one handlebody holds
for all morphisms. -/
theorem of_selfDual (hW : ContainsHandles W) {c : 𝟙_ HandlebodyCat ⟶ one ⊗ one}
    {e : one ⊗ one ⟶ 𝟙_ HandlebodyCat} (hc : W c) (he : W e)
    (zigzag : (ρ_ one).inv ≫ one ◁ c ≫ (α_ one one one).inv ≫ e ▷ one ≫ (λ_ one).hom = 𝟙 one) :
    ∀ (k : ℕ) {X : HandlebodyCat} (f : X ⟶ ⟨k⟩), W f
  | 0, _, f => of_target_zero hW f
  | k + 1, X, f => by
    let Y : HandlebodyCat := ⟨k⟩
    change X ⟶ Y ⊗ one at f
    change W f
    have hbent : W (f ▷ one ≫ (α_ Y one one).hom ≫ Y ◁ e ≫ (ρ_ Y).hom) :=
      of_selfDual hW hc he zigzag k _
    have eq : f = (ρ_ X).inv ≫ X ◁ c ≫ (α_ X one one).inv ≫
        (f ▷ one ≫ (α_ Y one one).hom ≫ Y ◁ e ≫ (ρ_ Y).hom) ▷ one :=
      eq_bent zigzag f
    rw [eq]
    refine hW.comp ?_ (hW.comp (hW.whiskerLeft X hc) (hW.comp ?_ (hW.whiskerRight one hbent)))
    · rw [HandlebodyCat.rightUnitor_eq, eqToIso.inv]
      exact hW.of_eq _
    · rw [HandlebodyCat.associator_eq, eqToIso.inv]
      exact hW.of_eq _

end HandleCalculus.Strands

namespace HandleCalculus.FreeBP

open PROB FreeBPHopfCat

variable (H : BPHopfObj one)

/-- The morphisms of handlebodies that are values of words. -/
def wordValues : MorphismProperty HandlebodyCat :=
  fun X Y f => ∃ w : Word Op X.genus Y.genus, evalWord (opValue H) w = f

variable {H}

/-- The values of words contain the handles. -/
theorem containsHandles_wordValues (hH : H.HasStructureMaps mulHandle unitHandle comulHandle
    counitHandle antipodeHandle ribbonHandle integralHandle cointegralHandle) :
    Strands.ContainsHandles (wordValues H) := by
  let := H.hopf
  obtain ⟨hmul, hunit, hcomul, hcounit, hS, hv, hint, hLam⟩ := hH
  refine
    { comp := ?_, tensor := ?_, of_eq := ?_, braiding := ?_, braidingInv := ?_,
      mul := ⟨.op .mul, hmul⟩, unit := ⟨.op .unit, hunit⟩, comul := ⟨.op .comul, hcomul⟩,
      counit := ⟨.op .counit, hcounit⟩, antipode := ⟨.op .antipode, hS⟩,
      antipodeInv := ⟨.op .antipodeInv, ?_⟩, ribbon := ?_,
      integral := ⟨.op .integral, hint⟩, cointegral := ⟨.op .cointegral, hLam⟩ }
  · rintro X Y Z f g ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨w.comp w', rfl⟩
  · rintro X Y X' Y' f g ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨w.tensor w', rfl⟩
  · intro X Y h
    subst h
    exact ⟨.id _, rfl⟩
  · exact fun X Y => ⟨.braid X.genus Y.genus, rfl⟩
  · exact fun X Y => ⟨.braidInv X.genus Y.genus, rfl⟩
  · change H.antipodeInv = _
    rw [← Category.comp_id H.antipodeInv, ← antipodeHandle_comp_inv.1, ← Category.assoc, ← hS,
      H.antipodeInv_antipode, Category.id_comp]
  · rintro (_ | _)
    · refine ⟨.op .ribbonInv, ?_⟩
      change H.ribbon.inv = _
      rw [← Category.comp_id H.ribbon.inv, ← show ribbonHandleSigned true ≫ ribbonHandleSigned false
          = 𝟙 one from ribbonHandleSigned_comp true, ← ribbonHandle_eq, ← hv,
        ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    · exact ⟨.op .ribbon, hv.trans ribbonHandle_eq⟩

/-- The evaluation functor of a BP Hopf algebra with the structure morphisms of the handles is
full: every morphism of handlebodies is a composite of handles and crossings. -/
theorem handleFunctor_full (hH : H.HasStructureMaps mulHandle unitHandle comulHandle
    counitHandle antipodeHandle ribbonHandle integralHandle cointegralHandle) :
    (handleFunctor H).Full := by
  let := H.hopf
  have hW := containsHandles_wordValues hH
  let I := BP.integrals H
  obtain ⟨hmul, -, hcomul, -, hS, -, hint, hLam⟩ := hH
  have hc : wordValues H I.coev := by
    change wordValues H (H.cointegral ≫ Δ[one])
    rw [hLam, hcomul]
    exact hW.comp hW.cointegral hW.comul
  have he : wordValues H I.ev := by
    change wordValues H (one ◁ 𝒮[one] ≫ μ[one] ≫ H.integral)
    rw [hS, hmul, hint]
    exact hW.comp (hW.whiskerLeft one hW.antipode) (hW.comp hW.mul hW.integral)
  refine ⟨fun {X Y} f => ?_⟩
  obtain ⟨w, hw⟩ := Strands.of_selfDual hW hc he I.zigzag_left Y.rank f
  exact ⟨Presented.homMk w, hw⟩

end HandleCalculus.FreeBP
