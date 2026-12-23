import Canon.Lemmas.Links2.FunctionSpectrum.Functor

/-!
# Maps to a function spectrum

A map of spectra from `E` to the function spectrum `F^L` is a family of maps `L × Eₙ ⟶ Fₙ` that keep
the base points and commute with the structure maps.

## Main definitions

* `Published2.functionSpectrum.value f n`: the map `L × Eₙ ⟶ Fₙ` of a map of spectra `f`.
* `Published2.functionSpectrum.ofValue`: the map of spectra of a family.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace Published2.functionSpectrum

variable {E E' F F' : SSet.Spectrum.{u}} {L L' : SSet.{u}}

/-- The map `L × Eₙ ⟶ Fₙ` of a map of spectra from `E` to `F^L`. -/
def value (f : E ⟶ functionSpectrum F L) (n : ℕ) : L ⊗ E.X n ⟶ F.X n :=
  MonoidalClosed.uncurry (f.app n)

/-- Maps of spectra with the same values are equal. -/
theorem ext_value {f g : E ⟶ functionSpectrum F L} (h : ∀ n, value f n = value g n) : f = g :=
  SSet.Spectrum.Hom.ext (funext fun n => MonoidalClosed.uncurry_injective (h n))

private theorem uncurry_σ {Y Z Z' D : SSet.{u}} (g : Y ⟶ (ihom L).obj Z) (s : Z ⊗ D ⟶ Z') :
    MonoidalClosed.uncurry
        ((g ▷ D) ≫ MonoidalClosed.curry ((α_ _ _ _).inv ≫ ((ihom.ev L).app Z ▷ D) ≫ s)) =
      (α_ _ _ _).inv ≫ (MonoidalClosed.uncurry g ▷ D) ≫ s := by
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← MonoidalClosed.uncurry_eq]

/-- The values keep the base points. -/
theorem base_value (f : E ⟶ functionSpectrum F L) (n : ℕ) :
    L ◁ E.base n ≫ value f n = toUnit _ ≫ F.base n :=
  (MonoidalClosed.uncurry_natural_left _ _).symm.trans
    ((congrArg MonoidalClosed.uncurry (f.base n)).trans (MonoidalClosed.uncurry_curry _))

/-- The values commute with the structure maps. -/
theorem σ_value (f : E ⟶ functionSpectrum F L) (n : ℕ) :
    L ◁ E.σ n ≫ value f (n + 1) = (α_ _ _ _).inv ≫ (value f n ▷ Δ[1]) ≫ F.σ n :=
  (MonoidalClosed.uncurry_natural_left _ _).symm.trans
    ((congrArg MonoidalClosed.uncurry (f.σ n)).trans (uncurry_σ _ _))

/-- The map of spectra from `E` to `F^L` of a family of maps that keep the base points and commute
with the structure maps. -/
def ofValue (h : ∀ n, L ⊗ E.X n ⟶ F.X n) (hb : ∀ n, L ◁ E.base n ≫ h n = toUnit _ ≫ F.base n)
    (hσ : ∀ n, L ◁ E.σ n ≫ h (n + 1) = (α_ _ _ _).inv ≫ (h n ▷ Δ[1]) ≫ F.σ n) :
    E ⟶ functionSpectrum F L where
  app n := MonoidalClosed.curry (h n)
  base n := (MonoidalClosed.curry_natural_left _ _).symm.trans (congrArg _ (hb n))
  σ n := (MonoidalClosed.curry_natural_left _ _).symm.trans <|
    (congrArg MonoidalClosed.curry (hσ n)).trans <| (MonoidalClosed.curry_eq_iff _ _).2 <|
      (congrArg (fun t => (α_ _ _ _).inv ≫ (t ▷ Δ[1]) ≫ F.σ n)
        (MonoidalClosed.uncurry_curry (h n)).symm).trans (uncurry_σ _ _).symm

/-- The map of spectra of a family has this family as values. -/
theorem value_ofValue (h : ∀ n, L ⊗ E.X n ⟶ F.X n)
    (hb : ∀ n, L ◁ E.base n ≫ h n = toUnit _ ≫ F.base n)
    (hσ : ∀ n, L ◁ E.σ n ≫ h (n + 1) = (α_ _ _ _).inv ≫ (h n ▷ Δ[1]) ≫ F.σ n) (n : ℕ) :
    value (ofValue h hb hσ) n = h n :=
  MonoidalClosed.uncurry_curry _

/-- Composition with a map of `L`. -/
theorem value_comp_map (f : E ⟶ functionSpectrum F L) (g : L' ⟶ L) (n : ℕ) :
    value (f ≫ (functionSpectrumFunctor.obj F).map g.op) n = (g ▷ E.X n) ≫ value f n :=
  MonoidalClosed.uncurry_pre_app _ _ g

/-- Composition with a map of the target. -/
theorem value_comp_app (f : E ⟶ functionSpectrum F L) (g : F ⟶ F') (n : ℕ) :
    value (f ≫ (functionSpectrumFunctor.map g).app (op L)) n = value f n ≫ g.app n :=
  MonoidalClosed.uncurry_natural_right _ _

/-- Composition with a map of the source. -/
theorem value_comp (g : E' ⟶ E) (f : E ⟶ functionSpectrum F L) (n : ℕ) :
    value (g ≫ f) n = (L ◁ g.app n) ≫ value f n :=
  MonoidalClosed.uncurry_natural_left _ _

/-- The values on simplices are natural. -/
theorem value_map (f : E ⟶ functionSpectrum F L) (n : ℕ) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (κ : L.obj k) (x : (E.X n).obj k) :
    (value f n).app l (L.map θ κ, (E.X n).map θ x) = (F.X n).map θ ((value f n).app k (κ, x)) :=
  NatTrans.naturality_apply (value f n) θ ((κ, x) : (L ⊗ E.X n : SSet.{u}).obj k)

/-- The value at a base point is the base point. -/
theorem value_base_apply (f : E ⟶ functionSpectrum F L) (n : ℕ) (l : SimplexCategoryᵒᵖ)
    (κ : L.obj l) :
    (value f n).app l (κ, (E.base n).app l PUnit.unit) = (F.base n).app l PUnit.unit :=
  ConcreteCategory.congr_hom (congr_app (base_value f n) l)
    ((κ, PUnit.unit) : (L ⊗ 𝟙_ SSet.{u} : SSet.{u}).obj l)

/-- The value at the image of the structure map. -/
theorem value_σ_apply (f : E ⟶ functionSpectrum F L) (n : ℕ) (l : SimplexCategoryᵒᵖ)
    (κ : L.obj l) (x : (E.X n).obj l) (e : (Δ[1] : SSet.{u}).obj l) :
    (value f (n + 1)).app l (κ, (E.σ n).app l (x, e)) =
      (F.σ n).app l ((value f n).app l (κ, x), e) :=
  ConcreteCategory.congr_hom (congr_app (σ_value f n) l)
    ((κ, (x, e)) : (L ⊗ (E.X n ⊗ Δ[1]) : SSet.{u}).obj l)

end Published2.functionSpectrum
