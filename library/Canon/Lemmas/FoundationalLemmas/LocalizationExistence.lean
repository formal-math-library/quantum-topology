import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic.Localization
import Canon.Lemmas.InfinityCat.FinPointedQuasicategory
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.LocalizationEquivalence
import Canon.Lemmas.InfinityCat.PrLLimits.InvertiblePart
import Canon.Lemmas.InfinityCat.RelativeLocalization.Comparison
import Canon.Lemmas.InfinityCat.SectionLocalization
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.SSet.IsofibrationExamples

/-!
# Existence of symmetric monoidal localizations

For every map `p : C^⊗ ⟶ N(Fin∗)` and every class `W` of edges of the underlying simplicial
set, the total space has a localization at `W^⊗` through which `p` factors by an isofibration.
The edges of `W^⊗` lie over identities, so `p` extends strictly along a localization of `C^⊗`;
the extension is then replaced by the invertible arrows out of its values, which lie over the
localization by a trivial fibration and over `N(Fin∗)` by an isofibration.

## Main results

* `FoundationalLemmas.nonempty_symmetricMonoidalLocalization`: localizations exist.
* `FoundationalLemmas.exists_isEquivalence_over_of_symmetricMonoidalLocalizations`: any two
  localizations are equivalent over `N(Fin∗)`, compatibly with the maps from `C^⊗`.
* `FoundationalLemmas.exists_isofibration_factorization`: every functor of quasicategories is an
  equivalence followed by an isofibration.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

noncomputable section

namespace FoundationalLemmas

variable {C D : SSet.{u}}

/-- The nerve of the category of finite pointed sets is a quasicategory. -/
theorem quasicategory_finPointedNerve : Quasicategory finPointedNerve.{u} :=
  SSet.quasicategory_of_innerFibrations_finPointedNerve (𝟙 _) (MorphismProperty.id_mem _ _)

/-- Every functor of quasicategories is an equivalence followed by an isofibration: the identity
arrows at its values, followed by the targets of invertible arrows. -/
theorem exists_isofibration_factorization [Quasicategory C] [Quasicategory D] (F : C ⟶ D) :
    ∃ (T : SSet.{u}) (j : C ⟶ T) (q : T ⟶ D),
      j ≫ q = F ∧ InfinityCat.IsEquivalence j ∧ SSet.IsIsofibration q := by
  have hq := InfinityCat.arrowsFrom.isIsofibration_invertiblePart_π (F := F)
  have : Quasicategory (InfinityCat.arrowsFrom.invertiblePart F : SSet.{u}) := hq.1
  have hb : InfinityCat.IsEquivalence
      ((InfinityCat.arrowsFrom.invertiblePart F).ι ≫ InfinityCat.arrowsFrom.base F) := by
    have h := InfinityCat.arrowsFrom.trivialFibrations_invertiblePart_base (F := F)
    unfold trivialFibrations at h
    rw [rlp_monomorphisms] at h
    exact InfinityCat.isEquivalence_of_trivialFibration _ fun n => h _ ⟨n⟩
  refine ⟨_, InfinityCat.arrowsFrom.idArrowPart F,
    (InfinityCat.arrowsFrom.invertiblePart F).ι ≫ InfinityCat.arrowsFrom.π F,
    InfinityCat.arrowsFrom.idArrowPart_π, hb.of_comp_right ?_,
    (SSet.isIsofibration_iff_infinityCat _).2 hq⟩
  rw [InfinityCat.arrowsFrom.idArrowPart_base]
  exact InfinityCat.isEquivalence_of_isIso (𝟙 C)

open InfinityCat InfinityCat.LocalizationExistence in
/-- A map into a quasicategory that inverts a class of edges extends strictly along some
localization at the class. -/
theorem exists_localization_extension {X : SSet.{u}} {S : X _⦋1⦌ → Prop} [Quasicategory D]
    (f : X ⟶ D) (hf : ∀ e, S e → D.IsInvertibleEdge (f.app _ e)) :
    ∃ (L : SSet.{u}) (i : X ⟶ L) (g : L ⟶ D),
      Quasicategory L ∧ i ≫ g = f ∧ IsLocalizationAt S i := by
  obtain ⟨L, i, hL, hS, hi⟩ := exists_liftsInverting S
  have hv : homOfVertex (diagramVertex f) = f := homOfVertex_diagramVertex_eq f
  have hempty : IsEmpty ((∂Δ[0] : SSet.{u}) _⦋0⦌) :=
    ⟨fun z => z.2 fun i => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩⟩
  obtain ⟨b⟩ := nonempty_hom_of_isEmpty (X := (∂Δ[0] : SSet.{u})) ((ihom L).obj D)
  obtain ⟨w, -, hw⟩ := hi D 0 b (SSet.yonedaEquiv.symm (diagramVertex f)) (by ext) fun k => by
    rw [SSet.yonedaEquiv_symm_zero, SSet.const_app_vertex, hv]
    exact hf
  refine ⟨L, i, homOfVertex (SSet.yonedaEquiv w), hL, ?_,
    isLocalizationAt_of_liftsInverting i hS hi⟩
  rw [← homOfVertex_pre_app_vertex, ← SSet.yonedaEquiv_comp, hw, Equiv.apply_symm_apply, hv]

/-- **Symmetric monoidal localizations exist**: for every `p : C^⊗ ⟶ N(Fin∗)` and every class
`W` there is an isofibration `C[W⁻¹]^⊗ ⟶ N(Fin∗)` with a map from `C^⊗` over `N(Fin∗)` that
is a localization at `W^⊗`. -/
theorem nonempty_symmetricMonoidalLocalization {O : SSet.{u}} (p : O ⟶ finPointedNerve.{u})
    (W : (underlyingCategory p) _⦋1⦌ → Prop) :
    Nonempty (SymmetricMonoidalLocalization p W) := by
  have := quasicategory_finPointedNerve.{u}
  obtain ⟨L, i, g, hL, hig, hi⟩ := exists_localization_extension p fun e he =>
    SSet.isInvertibleEdge_app_of_isTensorWeakEquivalence _ (W := W) he
  obtain ⟨T, j, q, hjq, hj, hq⟩ := exists_isofibration_factorization g
  exact ⟨⟨T, q, i ≫ j, by rw [Category.assoc, hjq, hig], hq,
    InfinityCat.isLocalizationAt_comp_of_isEquivalence hi hj⟩⟩

open CobordismGeneral.Localisation in
/-- **Symmetric monoidal localizations are unique**: for any two of them there is an equivalence
of the total spaces that commutes strictly with the maps to `N(Fin∗)` and up to natural
equivalence with the maps from `C^⊗`. -/
theorem exists_isEquivalence_over_of_symmetricMonoidalLocalizations {O : SSet.{u}}
    {p : O ⟶ finPointedNerve.{u}} {W : (underlyingCategory p) _⦋1⦌ → Prop}
    (L L' : SymmetricMonoidalLocalization p W) :
    ∃ T : L.total ⟶ L'.total,
      InfinityCat.IsEquivalence T ∧ T ≫ L'.proj = L.proj ∧ NatEquiv (L.loc ≫ T) L'.loc := by
  have := quasicategory_finPointedNerve.{u}
  have := SSet.quasicategory_of_innerFibrations_finPointedNerve L.proj L.isIsofibration.1
  have := SSet.quasicategory_of_innerFibrations_finPointedNerve L'.proj L'.isIsofibration.1
  obtain ⟨T, hT, hlT⟩ :=
    InfinityCat.exists_isEquivalence_of_isLocalizationAt L.isLocalization L'.isLocalization
  have hproj : NatEquiv (T ≫ L'.proj) L.proj :=
    natEquiv_of_comp L.isLocalization inferInstance (by
      rw [← Category.assoc]
      exact (congrArg (NatEquiv _) (L'.loc_proj.trans L.loc_proj.symm)).mp
        (natEquiv_comp_right hlT L'.proj))
  obtain ⟨v, hv₀, hv₁, hv⟩ := areNaturallyEquivalent_of_natEquiv hproj
  obtain ⟨H, hH₀, hHr, hH⟩ := ((SSet.isIsofibration_iff_infinityCat _).1
    L'.isIsofibration).exists_lift_transformation T v hv₀.symm hv
  have hT' : InfinityCat.AreNaturallyEquivalent T (ι₁ ≫ H) := ⟨H, hH₀, rfl, hH⟩
  refine ⟨ι₁ ≫ H, hT.of_areNaturallyEquivalent hT', by rw [Category.assoc, hHr, hv₁],
    natEquiv_trans ?_ hlT⟩
  exact natEquiv_comp_left L.loc (natEquiv_symm (natEquiv_of_areNaturallyEquivalent hT'))

end FoundationalLemmas
