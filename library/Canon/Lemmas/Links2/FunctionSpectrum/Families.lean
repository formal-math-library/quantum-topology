import Canon.Lemmas.CobordismProgram.SpectrumMaps.Restriction
import Canon.Published2.FunctionSpectrum

/-!
# Families of maps to a function spectrum

A family of coherent maps from a spectrum `E` to the function spectrum `F^L` with parameters in `K`
is a family of coherent maps from `E` to `F` with parameters in `K ⊗ L`.

## Main definitions

* `Published2.functionSpectrum.evalFamily`: the family of maps to `F` of a family of maps to `F^L`.

## Main statements

* `Published2.functionSpectrum.bijective_evalFamily`: it is a bijection.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial CobordismProgram

namespace Published2.functionSpectrum

variable {E F : SSet.Spectrum.{u}} {K L : SSet.{u}}

/-- The evaluation of maps from `L`. -/
private noncomputable abbrev value {X : SSet.{u}} {k : SimplexCategoryᵒᵖ}
    (y : ((ihom L).obj X).obj k) (l : L.obj k) : X.obj k :=
  ((ihom.ev L).app X).app k (l, y)

private theorem value_curry {A X : SSet.{u}} (g : L ⊗ A ⟶ X) {k : SimplexCategoryᵒᵖ} (a : A.obj k)
    (l : L.obj k) : value ((MonoidalClosed.curry g).app k a) l = g.app k (l, a) :=
  congrArg (fun t => t.app k (l, a)) (MonoidalClosed.uncurry_curry g)

private theorem hom_ext_value {A X : SSet.{u}} {f g : A ⟶ (ihom L).obj X}
    (h : ∀ k (a : A.obj k) (l : L.obj k), value (f.app k a) l = value (g.app k a) l) : f = g := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
  ext k ⟨l, a⟩
  exact h k a l

private theorem value_base (n : ℕ) (k : SimplexCategoryᵒᵖ) (l : L.obj k) :
    value (X := F.X n) (CoherentSpectrumMap.baseAt (functionSpectrum F L) n k) l =
      CoherentSpectrumMap.baseAt F n k :=
  value_curry (toUnit (L ⊗ 𝟙_ SSet.{u}) ≫ F.base n) PUnit.unit l

private theorem value_σ (n : ℕ) (k : SimplexCategoryᵒᵖ) (y : ((ihom L).obj (F.X n)).obj k)
    (e : (Δ[1] : SSet.{u}).obj k) (l : L.obj k) :
    value (X := F.X (n + 1)) (((functionSpectrum F L).σ n).app k (y, e)) l =
      (F.σ n).app k (value y l, e) :=
  value_curry ((α_ L ((ihom L).obj (F.X n)) Δ[1]).inv ≫ ((ihom.ev L).app (F.X n) ▷ Δ[1]) ≫ F.σ n)
    (A := (ihom L).obj (F.X n) ⊗ Δ[1]) (y, e) l

/-- The **values** of a family of maps from `E` to `F^L`, with parameters in `K`: a family of maps
from `E` to `F` with parameters in `K` and in `L`. -/
noncomputable def evalFamily (c : CoherentSpectrumMap E (functionSpectrum F L) K) :
    CoherentSpectrumMap E F (K ⊗ L) :=
  .ofApply
    (fun n => lift (snd _ _ ≫ snd _ _) (E.X n ◁ fst _ _ ≫ c.app n) ≫ (ihom.ev L).app (F.X n))
    (fun n => lift (fst _ _ ≫ fst _ _ ≫ snd _ _ ≫ snd _ _)
      ((E.X n ◁ fst _ _) ▷ _ ▷ _ ≫ c.homotopy n) ≫ (ihom.ev L).app (F.X (n + 1)))
    (fun n k κ => (congrArg (value · κ.2) (c.app_base_apply n k κ.1)).trans (value_base n k κ.2))
    (fun n k x κ e => congrArg (value (X := F.X (n + 1)) · κ.2) (c.homotopy_zero_apply n k x κ.1 e))
    (fun n k x κ e => (congrArg (value · κ.2) (c.homotopy_one_apply n k x κ.1 e)).trans
      (value_σ n k _ e κ.2))
    (fun n k κ e h => (congrArg (value · κ.2) (c.homotopy_base_apply n k κ.1 e h)).trans
      (value_base (n + 1) k κ.2))
    fun n k x κ _ h he => (congrArg (value · κ.2) (c.homotopy_boundary_apply n k x κ.1 he h)).trans
      (value_base (n + 1) k κ.2)

private noncomputable abbrev curryApp (d : CoherentSpectrumMap E F (K ⊗ L)) (n : ℕ) :
    L ⊗ (E.X n ⊗ K) ⟶ F.X n :=
  lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _)) ≫ d.app n

private noncomputable abbrev curryHomotopy (d : CoherentSpectrumMap E F (K ⊗ L)) (n : ℕ) :
    L ⊗ (((E.X n ⊗ K) ⊗ Δ[1]) ⊗ Δ[1]) ⟶ F.X (n + 1) :=
  lift (lift (lift (snd _ _ ≫ fst _ _ ≫ fst _ _ ≫ fst _ _)
    (lift (snd _ _ ≫ fst _ _ ≫ fst _ _ ≫ snd _ _) (fst _ _))) (snd _ _ ≫ fst _ _ ≫ snd _ _))
      (snd _ _ ≫ snd _ _) ≫ d.homotopy n

/-- The family of maps to `F^L` of a family of maps to `F` with more parameters. -/
private noncomputable def curryFamily (d : CoherentSpectrumMap E F (K ⊗ L)) :
    CoherentSpectrumMap E (functionSpectrum F L) K where
  app n := MonoidalClosed.curry (curryApp d n)
  app_base n := hom_ext_value (X := F.X n) fun k a l =>
    (value_curry (curryApp d n) _ l).trans
      ((d.app_base_apply n k (a.2, l)).trans (value_base n k l).symm)
  homotopy n := MonoidalClosed.curry (curryHomotopy d n)
  homotopy_zero n := hom_ext_value (X := F.X (n + 1)) fun k a l =>
    (value_curry (curryHomotopy d n) _ l).trans
      ((d.homotopy_zero_apply n k a.1.1 (a.1.2, l) a.2).trans
        (value_curry (curryApp d (n + 1)) ((E.σ n).app k (a.1.1, a.2), a.1.2) l).symm)
  homotopy_one n := hom_ext_value (X := F.X (n + 1)) fun k a l =>
    (value_curry (curryHomotopy d n) _ l).trans
      ((d.homotopy_one_apply n k a.1.1 (a.1.2, l) a.2).trans
        ((congrArg (fun y => (F.σ n).app k (y, a.2)) (value_curry (curryApp d n) a.1 l).symm).trans
          (value_σ n k _ a.2 l).symm))
  homotopy_base n := hom_ext_value (X := F.X (n + 1)) fun k a l =>
    (value_curry (curryHomotopy d n) _ l).trans
      ((d.homotopy_base_apply n k (a.1.1.2, l) a.1.2 a.2).trans (value_base (n + 1) k l).symm)
  homotopy_boundary n := hom_ext_value (X := F.X (n + 1)) fun k a l =>
    (value_curry (curryHomotopy d n) _ l).trans
      ((d.homotopy_boundary_apply n k a.1.1.1 (a.1.1.2, l) a.1.2.2 a.2).trans
        (value_base (n + 1) k l).symm)

/-- **Families of maps to `F^L` are the families of maps to `F` with parameters in `L` more.** -/
theorem bijective_evalFamily :
    Function.Bijective (evalFamily : CoherentSpectrumMap E (functionSpectrum F L) K → _) :=
  Function.bijective_iff_has_inverse.2 ⟨curryFamily, fun _ => CoherentSpectrumMap.ext
      (funext fun n => hom_ext_value (X := F.X n) fun _ => value_curry _)
      (funext fun n => hom_ext_value (X := F.X (n + 1)) fun _ => value_curry _),
    fun d => CoherentSpectrumMap.ext_apply
      (fun n _ x κ => value_curry (curryApp d n) (x, κ.1) κ.2)
      fun n _ x κ e h => value_curry (curryHomotopy d n) (((x, κ.1), e), h) κ.2⟩

end Published2.functionSpectrum
