import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.HigherCat.GammaNerve
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Lemmas.InfinityCat.LocalizationProducts
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison

/-!
# The Segal condition for fibrewise localisations

Let `q : E ⟶ N(Fin_*)` be a coCartesian fibration whose fibre over `{*, 1, …, n}` is a
localisation of a category `F n`, let functors `t n a : F n ⥤ F 1` present the transport along
`ρ^a`, and let them identify `F n` with the `n`-fold power of `F 1`, the classes corresponding.
As powers of localisations are localisations, `q` is then symmetric monoidal.

## Main results

* `InfinityCat.isSymmetricMonoidal_of_fibre_localizations`.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

open CobordismGeneral.Localisation

variable {F : ℕ → Type u} [∀ n, Category.{v} (F n)]

/-- The nerve of a power of a category as the power of its nerve. -/
def nerveProdPowerIso (C : Type u) [Category.{v} C] (n : ℕ) :
    nerve (Fin n → C) ≅ ∏ᶜ fun _ : Fin n => nerve C :=
  (HigherCat.nervePiIsLimit fun _ : Fin n => C).conePointUniqueUpToIso (limit.isLimit _)

theorem nerveProdPowerIso_hom_π (C : Type u) [Category.{v} C] (n : ℕ) (a : Fin n) :
    (nerveProdPowerIso C n).hom ≫ Pi.π (fun _ : Fin n => nerve C) a =
      nerveMap (Pi.eval (fun _ : Fin n => C) a) :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ _

/-- **Fibrewise localisations with the Segal condition give a symmetric monoidal
infinity-category.** -/
theorem isSymmetricMonoidal_of_fibre_localizations {E : SSet.{max u v}}
    {q : E ⟶ NFin.{max u v}} (hq : IsCoCartesianFibration q)
    (W : ∀ n, MorphismProperty (F n)) [∀ n, (W n).RespectsIso] [(W 1).ContainsIdentities]
    (l : ∀ n, nerve (F n) ⟶ (fibre q (NFin.pt n) : SSet.{max u v}))
    (hl : ∀ n, IsLocalizationAt (nerveEdges (W n)) (l n))
    (t : ∀ n, Fin n → (F n ⥤ F 1)) (ht : ∀ n, (Functor.pi' (t n)).IsEquivalence)
    (hW : ∀ n ⦃X Y : F n⦄ (f : X ⟶ Y), W n f ↔ ∀ a, W 1 ((t n a).map f))
    (htrans : ∀ n a, ∃ h : nerve (F n) ⊗ Δ[1] ⟶ E,
      IsCoCartesianTransformation q (NFin.rho.{max u v} n a).edge h ∧
        ι₀ ≫ h = l n ≫ (fibre q (NFin.pt n)).ι ∧
        ι₁ ≫ h = nerveMap (t n a) ≫ l 1 ≫ (fibre q (NFin.pt 1)).ι) :
    IsSymmetricMonoidal q := by
  have hfib : ∀ s, Quasicategory (fibre q s : SSet.{max u v}) := fun s =>
    have := hq.1
    inferInstance
  refine ⟨hq, fun n => ?_⟩
  choose G hG using fun a => hq.exists_isAssociatedFunctor (NFin.rho.{max u v} n a)
  refine ⟨G, hG, ?_⟩
  have hcomp : ∀ a, AreNaturallyEquivalent (l n ≫ G a) (nerveMap (t n a) ≫ l 1) := fun a => by
    obtain ⟨h, ⟨hhq, hhc⟩, h₀, h₁⟩ := hG a
    obtain ⟨h', hh', h₀', h₁'⟩ := htrans n a
    refine hq.areNaturallyEquivalent_transport (NFin.rho.{max u v} n a) (h := l n ▷ Δ[1] ≫ h)
      (h' := h') ⟨(Category.assoc (l n ▷ Δ[1]) h q).trans ((congrArg (l n ▷ Δ[1] ≫ ·) hhq).trans
        (whiskerRight_snd_assoc (l n) _ _)), fun x => ?_⟩ hh' ?_ ?_ ?_
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hhc _
    · rw [ι₀_comp_assoc, h₀, h₀']
    · rw [ι₁_comp_assoc, h₁]
      exact (Category.assoc _ _ _).symm
    · rw [h₁']
      exact (Category.assoc _ _ _).symm
  let T := Functor.pi' (t n)
  have hT : T.IsEquivalence := ht n
  let C : MorphismProperty (Fin n → F 1) := fun x y f => ∀ a, W 1 (f a)
  have hpow : IsLocalizationAt (nerveEdges C)
      ((nerveProdPowerIso (F 1) n).hom ≫ Limits.Pi.map fun _ : Fin n => l 1) := by
    refine isLocalizationAt_iso_comp (nerveProdPowerIso (F 1) n) (fun x => ?_)
      (isLocalizationAt_piMap (fun _ : Fin n => hl 1) fun _ x => ?_)
    · refine forall_congr' fun a => iff_of_eq ?_
      exact congrArg (fun φ : nerve (Fin n → F 1) ⟶ nerve (F 1) =>
        nerveEdges (W 1) (φ.app (op ⦋1⦌) x)) (nerveProdPowerIso_hom_π (F 1) n a)
    · obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective x
      exact (W 1).id_mem c
  have hloc := isLocalizationAt_nerveMap_comp_of_deformation (T := W n) hpow T T.inv
    (fun X Y f hf a => (hW n f).1 hf a) (fun X Y f hf => (hW n _).2 fun a => ?_)
    T.asEquivalence.unit (fun X => ?_) T.asEquivalence.counitInv (fun X a => ?_)
  · have e : nerveMap T ≫ (nerveProdPowerIso (F 1) n).hom ≫ (Limits.Pi.map fun _ : Fin n => l 1) =
        Pi.lift fun a => nerveMap (t n a) ≫ l 1 := Pi.hom_ext _ _ fun a => by
      simp only [Category.assoc, Limits.Pi.map_π, Pi.lift_π]
      rw [← Category.assoc (nerveProdPowerIso (F 1) n).hom, nerveProdPowerIso_hom_π, ← Category.assoc]
      rfl
    rw [e] at hloc
    obtain ⟨S, hS, hlS⟩ := exists_isEquivalence_of_isLocalizationAt (hl n) hloc
    refine hS.of_areNaturallyEquivalent (areNaturallyEquivalent_of_natEquiv
      (natEquiv_of_comp (hl n) hS.2.1 (natEquiv_trans hlS ?_)))
    refine natEquiv_symm (natEquiv_of_areNaturallyEquivalent ?_)
    rw [show l n ≫ Pi.lift G = Pi.lift fun a => l n ≫ G a from
      Pi.hom_ext _ _ fun a => by simp]
    exact AreNaturallyEquivalent.pi_lift hcomp
  · let u : T.inv ⋙ T ≅ 𝟭 _ := T.asEquivalence.counitIso
    refine ((W 1).arrow_mk_iso_iff (Arrow.isoMk ((Pi.eval _ a).mapIso (u.app X))
      ((Pi.eval _ a).mapIso (u.app Y)) ?_)).2 (hf a)
    exact congrArg (fun φ => φ a) (u.hom.naturality f).symm
  · refine (hW n _).2 fun a => ?_
    exact @MorphismProperty.of_isIso _ _ (W 1) _ _ _ _ _
      ((t n a).mapIso (T.asEquivalence.unitIso.app X)).isIso_hom
  · exact @MorphismProperty.of_isIso _ _ (W 1) _ _ _ _ _
      ((Pi.eval _ a).mapIso (T.asEquivalence.counitIso.app X).symm).isIso_hom

end InfinityCat
