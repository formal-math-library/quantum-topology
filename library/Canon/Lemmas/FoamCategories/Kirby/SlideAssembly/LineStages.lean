/-
The stages of a line of a satellite functor as towers identified with cables.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkedAgreement
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandSlides
import Canon.Lemmas.FoamCategories.Kirby.Windows.SoloTurn
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.HomClasses
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.InsertTuples

/-!
# Stages of a line

A functor with the cables of a marking as values gives, at a tuple of the other components, the
cables of the slid over component with its parallels, and a tower identified with such a cable is
identified with that stage of the line.  A generator at another component is then the map of the
cables, so its squares with the identifications are squares on the line.

## Main definitions

* `FoamCat.TangleMarking.lineCable`: a value of the line and the cable.
* `FoamCat.TangleMarking.stageIso`: a tower identified with the cable and the stage.

## Main results

* `FoamCat.TangleMarking.exists_otherStage`: generators at the other components on the stages.
-/

open CategoryTheory CategoryTheory.Limits BarNatan

attribute [local instance] FoamCat.Indization.preadditive FoamCat.Indization.linear

noncomputable section

namespace FoamCat.TangleMarking

variable {k : Type} [Field k] {n : ℕ} {u v : List Bool} {T : FramedTangle (n + 1) u v}
  (M : TangleMarking T)
  {Φ : (Fin (n + 1) → ShiftedDottedTL k) ⥤ TangleHomotopyCategory k (u.length + v.length)}
  (e : ∀ t m, Φ.obj (powerTuple k t m) ≅ M.cableObj k t m)
  (i : Fin (n + 1)) (t : Fin n → ℤ) (μ : Fin n → ℕ)

/-- **A value of the line is a cable.** -/
def lineCable (x : ℤ) (N : ℕ) :
    ((insertPowers i Φ).obj (ShiftedDottedTL.obj k x N)).obj
        ((otherPlaces _ i).obj (powerTuple k t μ)) ≅
      M.cableObj k (i.insertNth x t) (i.insertNth N μ) :=
  eqToIso (insertPowers_obj_obj i Φ t μ x N) ≪≫ e (i.insertNth x t) (i.insertNth N μ)

/-- **A tower identified with the cable is the stage of the line.** -/
def stageIso {x : ℤ} {N : ℕ} {X : (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩}
    (θ : M.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅ X) :
    (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙ Ind.yoneda).obj X ≅
      (indLine i Φ t μ).obj (ShiftedDottedTL.obj k x N) :=
  Ind.yoneda.mapIso (((TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩).mapIso θ.symm) ≪≫
    (M.lineCable e i t μ x N).symm)

/-- **A generator at another component on the stages**: a square of its cable map with the
identifications is a square on the line, with the same unit for dots. -/
theorem exists_otherStage
    (he : ∀ (g : DottedTLGen) (t : Fin (n + 1) → ℤ) (m : Fin (n + 1) → ℕ) (c : Fin (n + 1))
      (a b : ℕ) (hn : a + g.dom + b = m c),
      ∃ f, M.IsGenMap g c a t (Function.update t c (t c - g.degree)) m
          (Function.update m c (a + g.cod + b)) f ∧
        Φ.map (tupleGen g t m c a b hn) = (e t m).hom ≫ f ≫ (e _ _).inv)
    (g : DottedTLGen) (j : Fin n) (a b : ℕ) (hn : a + g.dom + b = μ j) (x : ℤ) (N : ℕ) :
    ∀ {X : (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩}
      {X' : (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩}
      (θ : M.colourArrow k (i.insertNth x t) (i.insertNth N μ) ≅ X)
      (θ' : M.colourArrow k (i.insertNth x (Function.update t j (t j - g.degree)))
        (i.insertNth N (Function.update μ j (a + g.cod + b))) ≅ X')
      (Γ : X ⟶ X') (d : kˣ),
      (∀ f, M.IsGenMap g (i.succAbove j) a (i.insertNth x t)
          (i.insertNth x (Function.update t j (t j - g.degree))) (i.insertNth N μ)
          (i.insertNth N (Function.update μ j (a + g.cod + b))) f →
        ∃ c : kˣ, (g = .dot → c = d) ∧ f ≫ θ'.hom = (c : k) • (θ.hom ≫ Γ)) →
      ∃ c : kˣ, (g = .dot → c = d) ∧
        Ind.yoneda.map (((insertPowers i Φ).obj (ShiftedDottedTL.obj k x N)).map
            ((otherPlaces _ i).map (tupleGen g t μ j a b hn))) ≫
          (M.stageIso e i _ _ θ').inv =
        (c : k) • ((M.stageIso e i t μ θ).inv ≫
          (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩ ⋙ Ind.yoneda).map Γ) := by
  intro X X' θ θ' Γ d hΓ
  have hyl := Indization.yoneda_linear (k := k)
    (A := TangleHomotopyCategory k (u.length + v.length))
  have et : i.insertNth (α := fun _ => ℤ) x (Function.update t j (t j - g.degree)) =
      Function.update (i.insertNth (α := fun _ => ℤ) x t) (i.succAbove j)
        (i.insertNth (α := fun _ => ℤ) x t (i.succAbove j) - g.degree) := by simp
  have em : i.insertNth (α := fun _ => ℕ) N (Function.update μ j (a + g.cod + b)) =
      Function.update (i.insertNth (α := fun _ => ℕ) N μ) (i.succAbove j) (a + g.cod + b) := by
    simp
  have gen : ∀ (t' : Fin (n + 1) → ℤ) (m' : Fin (n + 1) → ℕ)
      (_ : t' = Function.update (i.insertNth x t) (i.succAbove j)
        (i.insertNth (α := fun _ => ℤ) x t (i.succAbove j) - g.degree))
      (_ : m' = Function.update (i.insertNth N μ) (i.succAbove j) (a + g.cod + b))
      (hn' : a + g.dom + b = i.insertNth (α := fun _ => ℕ) N μ (i.succAbove j))
      (hm' : a + g.cod + b = m' (i.succAbove j))
      (hd' : g.degree = i.insertNth (α := fun _ => ℤ) x t (i.succAbove j) - t' (i.succAbove j))
      (ho : ∀ l, l ≠ i.succAbove j → i.insertNth (α := fun _ => ℤ) x t l = t' l ∧
        i.insertNth (α := fun _ => ℕ) N μ l = m' l),
      ∃ f, M.IsGenMap g (i.succAbove j) a (i.insertNth x t) t' (i.insertNth N μ) m' f ∧
        Φ.map (ShiftedDottedTL.genAt (i.succAbove j) g a b hn' hm' hd' ho) =
          (e _ _).hom ≫ f ≫ (e t' m').inv := by
    rintro _ _ rfl rfl hn' _ _ _
    obtain ⟨f, hf, e₀⟩ := he g _ _ _ a b hn'
    exact ⟨f, hf, by rw [ShiftedDottedTL.genAt_eq_tupleGen]; exact e₀⟩
  obtain ⟨f, hf, e₀⟩ := gen _ _ et em (by simpa using hn) (by simp) (by simp) fun l hl => by
    rw [et, em, Function.update_of_ne hl, Function.update_of_ne hl]
    exact ⟨rfl, rfl⟩
  obtain ⟨c, hc, hsq⟩ := hΓ f hf
  refine ⟨c, hc, ?_⟩
  have key : ((insertPowers i Φ).obj (ShiftedDottedTL.obj k x N)).map
        ((otherPlaces _ i).map (tupleGen g t μ j a b hn)) ≫
      (M.lineCable e i _ _ x N).hom ≫ (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩).map θ'.hom =
      (c : k) • ((M.lineCable e i t μ x N).hom ≫
        (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩).map θ.hom ≫
          (TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩).map Γ) := by
    have alg : ∀ {A A' B C C' Z Y W : TangleHomotopyCategory k (u.length + v.length)} (p : A ⟶ B)
        (E : B ≅ C) (f : C ⟶ C') (E' : A' ≅ C') (q : A' ⟶ W) (q' : W ⟶ A') (r : C' ⟶ Z)
        (s₁ : C ⟶ Y) (s₂ : Y ⟶ Z) (c : k), q ≫ q' = 𝟙 A' → f ≫ r = c • (s₁ ≫ s₂) →
        (p ≫ (E.hom ≫ f ≫ E'.inv) ≫ q) ≫ (q' ≫ E'.hom) ≫ r =
          c • ((p ≫ E.hom) ≫ s₁ ≫ s₂) := fun p E f E' q q' r s₁ s₂ c hq hf => by
      simp [reassoc_of% hq, hf]
    rw [insertPowers_obj_map_tupleGen, e₀]
    exact alg (eqToHom _) (e _ _) f (e _ _) (eqToHom _)
      (eqToHom (insertPowers_obj_obj i Φ _ _ x N))
      ((TangleBicat.homClasses k ⟨u.length⟩ ⟨v.length⟩).map θ'.hom) _ _ (c : k)
      ((eqToHom_trans _ _).trans (eqToHom_refl _ _)) hsq
  simp only [stageIso, Functor.mapIso_inv, Functor.comp_map, ← Functor.map_comp,
    ← Functor.map_smul]
  exact congrArg Ind.yoneda.map (key.trans (congrArg ((c : k) • ·) (Category.assoc _ _ _).symm))

end FoamCat.TangleMarking

end
