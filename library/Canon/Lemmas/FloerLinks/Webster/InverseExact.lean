/-
The inverse of an exact graded equivalence is exact and graded.
-/
import Canon.Lemmas.FloerLinks.Webster.DiagramFunctor
import Canon.Lemmas.FloerLinks.Webster.TriangleIso
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# The inverse of an exact graded equivalence

A functor right adjoint to an exact graded equivalence of the categories `𝒱^λ` is exact and
graded. So, where the functor of every positive crossing is an equivalence, every negative
crossing has an exact graded functor, and the functors of all diagrams exist.

## Main results

* `FloerLinks.Webster.isExactGraded_rightAdjoint`
* `FloerLinks.Webster.hasDiagramFunctors_of_equivalences`
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

section Adjoint

variable {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ] {Φ : 𝒜 ⥤ ℬ} {Ψ : ℬ ⥤ 𝒜} (adj : Φ ⊣ Ψ)
  [Φ.Full] [Φ.Faithful] [IsIso adj.counit] {S : 𝒜 ⥤ 𝒜} {S' : ℬ ⥤ ℬ} (e : S ⋙ Φ ≅ Φ ⋙ S')

/-- A functor that commutes with `Φ` commutes with its inverse. -/
def shiftPastInverse : S' ⋙ Ψ ≅ Ψ ⋙ S :=
  NatIso.ofComponents (fun X => Φ.preimageIso ((asIso adj.counit).app (S'.obj X) ≪≫
      S'.mapIso ((asIso adj.counit).app X).symm ≪≫ (e.app (Ψ.obj X)).symm))
    fun {X Y} g => Φ.map_injective (by
      have h1 := e.inv.naturality (Ψ.map g)
      have h2 : S'.map g ≫ CategoryTheory.inv (S'.map (adj.counit.app Y)) =
          CategoryTheory.inv (S'.map (adj.counit.app X)) ≫ S'.map (Φ.map (Ψ.map g)) := by
        rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← Functor.map_comp,
          ← Functor.map_comp]
        exact congrArg _ (adj.counit.naturality g).symm
      simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at h1 h2
      simp [← h1]
      exact congrArg _ ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans (Category.assoc _ _ _))))

/-- It is the unique one over the counit. -/
theorem map_shiftPastInverse_hom_app (X : ℬ) :
    Φ.map ((shiftPastInverse adj e).hom.app X) ≫ e.hom.app (Ψ.obj X) ≫
        S'.map (adj.counit.app X) = adj.counit.app (S'.obj X) := by
  simp [shiftPastInverse]

end Adjoint

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l l' : ℕ} {ls : Fin l → I → ℕ} {ls' : Fin l' → I → ℕ}

/-- A functor right adjoint to an exact graded equivalence is exact and graded. -/
theorem isExactGraded_rightAdjoint (hres : ∀ ν, HasUpperResolutions C Q D ls ν)
    (hres' : ∀ ν, HasUpperResolutions C Q D ls' ν) {Φ : Cat C Q D ls ⥤ Cat C Q D ls'}
    {Ψ : Cat C Q D ls' ⥤ Cat C Q D ls} (adj : Φ ⊣ Ψ) [Φ.IsEquivalence]
    (h : IsExactGraded C Q D Φ) : IsExactGraded C Q D Ψ := by
  have := adj.isEquivalence_right_of_isEquivalence_left
  obtain ⟨⟨e, he⟩, hg⟩ := h
  refine ⟨⟨shiftPastInverse adj e, fun X Y Z u v w hT => ?_⟩,
    fun a => ⟨shiftPastInverse adj (hg a).some⟩⟩
  rw [isExactTriangle_iff] at hT
  choose Z₀ v₀ w₀ h₀ using fun ν => exists_isBlockTriangle (hres ν) (Ψ.map u ν)
  let V : Ψ.obj Y ⟶ Z₀ := v₀
  let W : Z₀ ⟶ (shiftAll C Q D ls 0 1).obj (Ψ.obj X) := w₀
  have hT₀ : IsExactTriangle C Q D (Ψ.map u) V W :=
    (isExactTriangle_iff C Q D _ _ _).2 h₀
  have hT₁ := (isExactTriangle_iff C Q D _ _ _).1 (he _ _ _ _ _ _ hT₀)
  let a : Φ.obj (Ψ.obj X) ≅ X := (asIso adj.counit).app X
  let b : Φ.obj (Ψ.obj Y) ≅ Y := (asIso adj.counit).app Y
  choose c hv hw using fun μ => exists_iso_of_isBlockTriangle (hres' μ) (hT₁ μ) (hT μ)
    (Pi.isoApp a μ) (Pi.isoApp b μ) (congrFun (adj.counit.naturality u) μ)
  let c' : Φ.obj Z₀ ≅ Z := Pi.isoMk c
  let d : Ψ.obj Z ≅ Z₀ := Φ.preimageIso ((asIso adj.counit).app Z ≪≫ c'.symm)
  have hvc : Φ.map V ≫ c'.hom = b.hom ≫ v := funext hv
  have hwc : (Φ.map W ≫
      e.hom.app (Ψ.obj X)) ≫ (shiftAll C Q D ls' 0 1).map a.hom = c'.hom ≫ w := funext hw
  have hvd : Ψ.map v ≫ d.hom = V := by
    refine Φ.map_injective ?_
    rw [Functor.map_comp, ← cancel_mono c'.hom, hvc]
    simp [d, b]
  have hwd : Ψ.map w ≫ (shiftPastInverse adj e).hom.app X =
      d.hom ≫ W := by
    refine Φ.map_injective ?_
    rw [Functor.map_comp, Functor.map_comp,
      ← cancel_mono (e.hom.app (Ψ.obj X) ≫ (shiftAll C Q D ls' 0 1).map a.hom)]
    have hp := map_shiftPastInverse_hom_app adj e X
    simp only [Category.assoc] at hwc ⊢
    rw [hwc]
    refine (congrArg (Φ.map (Ψ.map w) ≫ ·) hp).trans ?_
    simp [d]
  rw [isExactTriangle_iff]
  intro ν
  refine isBlockTriangle_of_iso C Q D (Iso.refl _) (Iso.refl _) (Pi.isoApp d ν) ?_ ?_ ?_ (h₀ ν)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (congrFun hvd ν).trans (Category.id_comp _).symm
  · exact ((congrArg (_ ≫ ·) ((shift C Q D ls ν 0 1).map_id _)).trans (Category.comp_id _)).trans
      (congrFun hwd ν)

variable [Fintype I] [DecidableEq I] [NeZero D] {w : List I}

/-- Where positive crossings are equivalences, negative crossings have exact graded functors. -/
theorem hasNegativeCrossings_of_equivalences (hK : HasExactDerivedTensors C Q D)
    (hres : ∀ {n : ℕ} (ls : Fin n → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (hequiv : HasCrossingEquivalences C k Q w D) : HasNegativeCrossings C Q D w := by
  intro n r i
  have hpos := fun ν => hK _ _ _ _ _
    (FoamCat.Webster.finite_carrier_crossingBimodule Q C D (labels C w r) i ν)
  obtain ⟨Φ, hΦ⟩ := exists_isPositiveCrossing fun ν => (hpos ν).imp fun _ h => h.1
  have : Φ.IsEquivalence := hequiv r i Φ hΦ
  exact ⟨Φ.inv, ⟨Φ, hΦ, ⟨Φ.asEquivalence.toAdjunction⟩⟩,
    isExactGraded_rightAdjoint (fun ν => hres _ ν) (fun ν => hres _ ν)
      Φ.asEquivalence.toAdjunction (isExactGraded_isPositiveCrossing hpos hΦ)⟩

/-- Where positive crossings are equivalences, the functor of every diagram exists and is exact
and graded. -/
theorem hasDiagramFunctors_of_equivalences (hK : HasExactDerivedTensors C Q D)
    (hres : ∀ {n : ℕ} (ls : Fin n → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (hequiv : HasCrossingEquivalences C k Q w D) : HasDiagramFunctors C k Q w D :=
  hasDiagramFunctors_of_derivedTensors hK (hasNegativeCrossings_of_equivalences hK hres hequiv)

end FloerLinks.Webster
