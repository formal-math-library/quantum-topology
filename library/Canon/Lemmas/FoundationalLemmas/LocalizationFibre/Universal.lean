import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic.Localization
import Canon.Lemmas.FoundationalLemmas.LocalizationExistence
import Canon.Lemmas.FoundationalLemmas.LocalizationFibre.Underlying
import Canon.Lemmas.InfinityCat.FinPointedArrowsFibration
import Canon.Lemmas.InfinityCat.LocalizationRestriction

/-!
# Properties of every symmetric monoidal localization

Let `i : C^⊗ ⟶ C[W⁻¹]^⊗` be a localization over `N(Fin∗)`. It inverts the edges of `W` in the
fibre over `⟨1⟩`, it inverts no edge over a map of `Fin∗` that is not an isomorphism, it is
essentially surjective, and functors over `N(Fin∗)` that invert `W^⊗` extend along it over
`N(Fin∗)`.

## Main results

* `FoundationalLemmas.LocalizationFibre.isInvertibleEdge_loc_underlyingι`.
* `FoundationalLemmas.LocalizationFibre.isIso_of_isInvertibleEdge_loc`.
* `FoundationalLemmas.LocalizationFibre.exists_vertexIso_loc`.
* `FoundationalLemmas.LocalizationFibre.exists_extension_over`.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet CobordismGeneral.Localisation

noncomputable section

namespace FoundationalLemmas.LocalizationFibre

variable {O : SSet.{u}} {p : O ⟶ finPointedNerve.{u}}
  {W : (underlyingCategory p) _⦋1⦌ → Prop}

/-- A localization inverts the weak equivalences of the underlying ∞-category. -/
theorem isInvertibleEdge_loc_underlyingι (hp : IsSymmetricMonoidalInfinityCategory p)
    (L : SymmetricMonoidalLocalization p W) {w} (hw : W w) :
    L.total.IsInvertibleEdge (L.loc.app _ ((underlyingι p).app _ w)) := by
  have := FoundationalLemmas.quasicategory_finPointedNerve.{u}
  exact L.isLocalization.1 _
    (isTensorWeakEquivalence_underlyingι hp.2.1 hw)

/-- A localization inverts only edges over isomorphisms of finite pointed sets. -/
theorem isIso_of_isInvertibleEdge_loc (L : SymmetricMonoidalLocalization p W) {e : O _⦋1⦌}
    (he : L.total.IsInvertibleEdge (L.loc.app _ e)) :
    IsIso (p.app _ e).down.hom := by
  refine isIso_of_isInvertibleEdge_finPointedNerve _ ?_
  rw [← L.loc_proj]
  exact InfinityCat.LocalizationExistence.isInvertibleEdge_app L.proj he

/-- A localization is essentially surjective. -/
theorem exists_vertexIso_loc (L : SymmetricMonoidalLocalization p W) (x : L.total _⦋0⦌) :
    ∃ v, L.total.VertexIso (L.loc.app _ v) x := by
  have := quasicategory_of_innerFibrations_finPointedNerve L.proj L.isIsofibration.1
  let P : Set (L.total _⦋0⦌) := {x | ∃ v, L.total.VertexIso (L.loc.app _ v) x}
  have hle : Subcomplex.range L.loc ≤ InfinityCat.fullSubcomplex L.total P :=
    InfinityCat.range_le_fullSubcomplex _ fun v => ⟨v, ⟨Iso.refl _⟩⟩
  let l := Subcomplex.lift L.loc hle
  obtain ⟨r, hr⟩ := exists_extension L.isLocalization inferInstance l fun e he => by
    obtain ⟨g, k, ⟨s⟩, ⟨t⟩⟩ := InfinityCat.isInvertibleEdge_fullSubcomplex (l.app _ e)
      (isInvertibleEdge_mk' (L.isLocalization.1 e he))
    exact isInvertibleEdge_of_left_right (Edge.mk' (l.app _ e)) s t
  have h : NatEquiv (r ≫ (InfinityCat.fullSubcomplex L.total P).ι) (𝟙 _) :=
    natEquiv_of_comp L.isLocalization inferInstance (by
      rw [← Category.assoc, Category.comp_id]
      have := natEquiv_comp_right hr (InfinityCat.fullSubcomplex L.total P).ι
      rwa [Subcomplex.lift_ι] at this)
  obtain ⟨v, ⟨i⟩⟩ := (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (r.app _ x).2
  obtain ⟨j⟩ := InfinityCat.vertexIso_app_of_areNaturallyEquivalent
    (areNaturallyEquivalent_of_natEquiv h) x
  exact ⟨v, ⟨i ≪≫ j⟩⟩

/-- A functor over `N(Fin∗)` into an isofibration that inverts `W^⊗` extends along a
localization to a functor over `N(Fin∗)`. -/
theorem exists_extension_over (L : SymmetricMonoidalLocalization p W) {D : SSet.{u}}
    {q : D ⟶ finPointedNerve.{u}} (hq : IsIsofibration q) (F : O ⟶ D) (hF : F ≫ q = p)
    (hW : ∀ e, IsTensorWeakEquivalence p W e → D.IsInvertibleEdge (F.app _ e)) :
    ∃ G : L.total ⟶ D, G ≫ q = L.proj ∧ NatEquiv (L.loc ≫ G) F := by
  have := FoundationalLemmas.quasicategory_finPointedNerve.{u}
  have := quasicategory_of_innerFibrations_finPointedNerve L.proj L.isIsofibration.1
  have := quasicategory_of_innerFibrations_finPointedNerve q hq.1
  obtain ⟨T, hT⟩ := exists_extension L.isLocalization inferInstance F hW
  have hproj : NatEquiv (T ≫ q) L.proj := natEquiv_of_comp L.isLocalization inferInstance (by
    rw [← Category.assoc]
    exact (congrArg (NatEquiv _) (hF.trans L.loc_proj.symm)).mp (natEquiv_comp_right hT q))
  obtain ⟨v, hv₀, hv₁, hv⟩ := areNaturallyEquivalent_of_natEquiv hproj
  obtain ⟨H, hH₀, hHr, hH⟩ := ((SSet.isIsofibration_iff_infinityCat _).1
    hq).exists_lift_transformation T v hv₀.symm hv
  have hT' : InfinityCat.AreNaturallyEquivalent T (SSet.ι₁ ≫ H) := ⟨H, hH₀, rfl, hH⟩
  exact ⟨SSet.ι₁ ≫ H, by rw [Category.assoc, hHr, hv₁], natEquiv_trans
    (natEquiv_comp_left L.loc (natEquiv_symm (natEquiv_of_areNaturallyEquivalent hT'))) hT⟩

end FoundationalLemmas.LocalizationFibre
