import Canon.Lemmas.InfinityCat.Descent.TransportUniversal
import Canon.Lemmas.InfinityCat.Stable.UniversalOfHomotopyBijective
import Canon.Lemmas.LanglandsTheory.Family.PushedArrows
import Canon.Lemmas.LanglandsSpectral.HK.Family.UniversalOver

/-!
# Arrows universal in homotopy categories over a nerve are strongly initial

In a coCartesian fibration over a nerve, let an arrow to a value of a map over the nerve be
universal in the homotopy categories over an arrow of the base.  Pushed to the fibre at the end it
is universal among arrows of the fibre; when the fibres are stable and the map is exact between
them it is strongly initial there, hence among all arrows over the same edge of the base.

See more: Nguyen, Raptis and Schrade, *Adjoint functor theorems for ∞-categories*, Theorem 3.3.1.

## Main results

* `LanglandsTheory.SquareCompletion.isStronglyInitial_arrowVertex_of_isUniversalOver`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.underObjects LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsTheory.SquareCompletion

/-- An arrow of a fibre that gives a universal arrow after a cocartesian one is universal in the
fibre. -/
theorem universal_in_fibre {X Y X₀ Y₀ B : Type*} [Category* X] [Category* Y] [Category* X₀]
    [Category* Y₀] [Category* B] {P : X ⥤ B} {P' : Y ⥤ B} {T : Y ⥤ X} {a b : B} {i : X₀ ⥤ X}
    {j : Y₀ ⥤ Y} (hi : P.IsFibreModel b i) (hj : P'.IsFibreModel b j) (T₀ : Y₀ ⥤ X₀)
    (hT : T₀ ⋙ i = j ⋙ T) {φ : a ⟶ b} {c : X} {x₁ : X₀} (χ : c ⟶ i.obj x₁)
    (hχ : P.IsStronglyCocartesian φ χ) {d : Y₀} (η : x₁ ⟶ T₀.obj d)
    (hu : IsUniversalOver P P' T φ (𝟙 b)
      (χ ≫ i.map η ≫ eqToHom (Functor.congr_obj hT d))) :
    (∀ (x : Y₀) (δ : x₁ ⟶ T₀.obj x), ∃ f : d ⟶ x, η ≫ T₀.map f = δ) ∧
      ∀ f : d ⟶ d, η ≫ T₀.map f = η → IsIso f := by
  have hmap : ∀ {x : Y₀} (f : d ⟶ x), T.map (j.map f) =
      eqToHom (Functor.congr_obj hT d).symm ≫ i.map (T₀.map f) ≫
        eqToHom (Functor.congr_obj hT x) := fun f => by
    rw [show i.map (T₀.map f) = _ from Functor.congr_hom hT f]
    simp
  have hlift : ∀ {x : Y₀} (δ : x₁ ⟶ T₀.obj x), P.IsHomLift (φ ≫ 𝟙 b)
      (χ ≫ i.map δ ≫ eqToHom (Functor.congr_obj hT x)) := fun δ => by
    have := hi.isHomLift δ
    infer_instance
  refine ⟨fun x δ => ?_, fun f hf => ?_⟩
  · obtain ⟨u, ⟨hu₁, hu₂⟩, -⟩ := hu (W := j.obj x) _ (hlift δ)
    obtain ⟨f, rfl⟩ := hj.exists_map_eq u hu₁
    refine ⟨f, hi.map_injective ?_⟩
    have := hi.isHomLift δ
    have := hi.isHomLift (η ≫ T₀.map f)
    refine Functor.IsStronglyCocartesian.ext P φ χ (𝟙 b) ?_
    rw [← cancel_mono (eqToHom (Functor.congr_obj hT x)), Category.assoc, Category.assoc,
      ← hu₂, hmap, i.map_comp]
    simp
  · obtain ⟨u, -, huniq⟩ := hu (W := j.obj d) _ (hlift η)
    have e₁ : j.map f = u := huniq _ ⟨hj.isHomLift f, by
      rw [hmap]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (i.map η), ← i.map_comp, hf]⟩
    have e₂ : j.map (𝟙 d) = u := huniq _ ⟨hj.isHomLift (𝟙 d), by simp⟩
    rw [hj.map_injective (e₁.trans e₂.symm)]
    infer_instance

variable {P : Type u} [Category.{v} P] {C D : SSet.{max u v}} {π : C ⟶ nerve P} {R : D ⟶ C}
  [Quasicategory C]

/-- **An arrow universal in the homotopy categories over an arrow of the base is strongly initial
among the arrows over its edge**, when the fibres at the end are stable and the map is exact
between them. -/
theorem isStronglyInitial_arrowVertex_of_isUniversalOver (hπ : IsCoCartesianFibration π)
    {π' : D ⟶ nerve P} (hR : R ≫ π = π') (hπ' : InnerFibration π') {a b : P} {φ : a ⟶ b}
    (hC : IsStableCategory (InfinityCat.fibre π (nerveEquiv.symm b) : SSet))
    (hD : IsStableCategory (InfinityCat.fibre (R ≫ π) (nerveEquiv.symm b) : SSet))
    (hG₀ : ∀ z, IsZeroVertex (InfinityCat.fibre (R ≫ π) (nerveEquiv.symm b) : SSet) z →
      IsZeroVertex (InfinityCat.fibre π (nerveEquiv.symm b) : SSet)
        ((fibreRestriction π R (nerveEquiv.symm b)).app _ z))
    (hG : ∀ w : (Δ[1] : SSet) ⊗ Δ[1] ⟶ (InfinityCat.fibre (R ≫ π) (nerveEquiv.symm b) : SSet),
      IsPushoutSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) →
        IsPushoutSquare
          ((unitSquareTriangle 0 1).map (w ≫ fibreRestriction π R (nerveEquiv.symm b)))
          ((unitSquareTriangle 1 0).map (w ≫ fibreRestriction π R (nerveEquiv.symm b))))
    {c : C _⦋0⦌} {d : D _⦋0⦌} (θ : Edge c (R.app _ d))
    (hθ : π.app _ θ.edge = ComposableArrows.mk₁ φ)
    (hu : IsUniversalOver (indexFunctor π) (indexFunctor π')
      (mapHomotopyCategory ((truncation 2).map R)) φ (𝟙 b) (y := HomotopyCategory.mk d)
      (HomotopyCategory.homMk θ.toTruncated)) :
    IsStronglyInitial (arrowVertex π θ) := by
  subst hR
  have := hπ.1
  have := hπ'
  have := isHomLift_homMk π θ φ hθ
  obtain rfl : nerveEquiv (π.app _ c) = a :=
    IsHomLift.domain_eq (indexFunctor π) φ (HomotopyCategory.homMk θ.toTruncated)
  obtain ⟨x, χ, hχe, hχ⟩ := hπ.exists_edge c φ
  have hd : d ∈ (InfinityCat.fibre (R ≫ π) (nerveEquiv.symm b)).obj _ :=
    (vertex_mem_fibre_iff _ _ _).2 (nerveEquiv.injective ((IsHomLift.codomain_eq (indexFunctor π) φ
      (HomotopyCategory.homMk θ.toTruncated)).trans (Equiv.apply_symm_apply _ _).symm))
  have := isHomLift_homMk π χ φ hχe
  have hx : x ∈ (InfinityCat.fibre π (nerveEquiv.symm b)).obj _ :=
    (vertex_mem_fibre_iff _ _ _).2 (nerveEquiv.injective ((IsHomLift.codomain_eq (indexFunctor π) φ
      (HomotopyCategory.homMk χ.toTruncated)).trans (Equiv.apply_symm_apply _ _).symm))
  have hst := hχ.isStronglyCocartesian_homMk φ hχe
  obtain ⟨m, hm, hmθ⟩ : ∃ m : HomotopyCategory.mk x ⟶
      (HomotopyCategory.mk (R.app _ d) : ((truncation 2).obj C).HomotopyCategory),
      (indexFunctor π).IsHomLift (𝟙 b) m ∧
        HomotopyCategory.homMk χ.toTruncated ≫ m = HomotopyCategory.homMk θ.toTruncated :=
    ⟨_, Functor.IsStronglyCocartesian.map_isHomLift (indexFunctor π) φ
      (HomotopyCategory.homMk χ.toTruncated) (Category.comp_id φ).symm
      (HomotopyCategory.homMk θ.toTruncated),
    Functor.IsStronglyCocartesian.fac (indexFunctor π) φ (HomotopyCategory.homMk χ.toTruncated)
      (Category.comp_id φ).symm (HomotopyCategory.homMk θ.toTruncated)⟩
  obtain ⟨η₀, rfl⟩ := (isFibreModel_fibreHo (p := π) b).exists_map_eq
    (x := HomotopyCategory.mk ⟨x, hx⟩)
    (y := HomotopyCategory.mk ((fibreRestriction π R (nerveEquiv.symm b)).app _ ⟨d, hd⟩)) m hm
  have := quasicategory_fibre π (nerveEquiv.symm b)
  have := quasicategory_fibre (R ≫ π) (nerveEquiv.symm b)
  have : Quasicategory (fibreQCat π b).obj := (fibreQCat π b).property
  obtain ⟨η, rfl⟩ := TwoCells.exists_homMk_eq η₀
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff χ
    (η.map (InfinityCat.fibre π (nerveEquiv.symm b)).ι) θ).2 hmθ
  have hT : mapHomotopyCategory ((truncation 2).map (fibreRestriction π R (nerveEquiv.symm b))) ⋙
      fibreHo π b = fibreHo (R ≫ π) b ⋙ mapHomotopyCategory ((truncation 2).map R) := by
    refine ((congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)).symm).trans (Eq.trans ?_
      (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp _ _)))
    exact congrArg (fun r => mapHomotopyCategory ((truncation 2).map r)) (Subcomplex.lift_ι _ _)
  have key := universal_in_fibre (isFibreModel_fibreHo (p := π) b)
    (isFibreModel_fibreHo (p := R ≫ π) b) _ hT (φ := φ)
    (x₁ := HomotopyCategory.mk ⟨x, hx⟩) (HomotopyCategory.homMk χ.toTruncated)
    hst (d := HomotopyCategory.mk ⟨d, hd⟩) (HomotopyCategory.homMk η.toTruncated)
    ((congrArg (fun ζ => IsUniversalOver (indexFunctor π) (indexFunctor (R ≫ π))
      (mapHomotopyCategory ((truncation 2).map R)) φ (𝟙 b) (y := HomotopyCategory.mk d) ζ)
      (hmθ.symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm))).mp hu)
  have : Quasicategory (fibreQCat (R ≫ π) b).obj := (fibreQCat (R ≫ π) b).property
  let d₀ : (InfinityCat.fibre (R ≫ π) (nerveEquiv.symm b) : SSet) _⦋0⦌ := ⟨d, hd⟩
  let x₀ : (InfinityCat.fibre π (nerveEquiv.symm b) : SSet) _⦋0⦌ := ⟨x, hx⟩
  have hsurj : ∀ (z : (InfinityCat.fibre (R ≫ π) (nerveEquiv.symm b) : SSet) _⦋0⦌)
      (δ : Edge x₀ ((fibreRestriction π R (nerveEquiv.symm b)).app _ z)), ∃ f : Edge d₀ z,
        HomotopyCategory.homMk η.toTruncated ≫
          HomotopyCategory.homMk (f.map (fibreRestriction π R (nerveEquiv.symm b))).toTruncated =
            HomotopyCategory.homMk δ.toTruncated := fun z δ => by
    obtain ⟨f, hf⟩ := key.1 (HomotopyCategory.mk z) (HomotopyCategory.homMk δ.toTruncated)
    obtain ⟨f', rfl⟩ := TwoCells.exists_homMk_eq f
    exact ⟨f', hf⟩
  have hend : ∀ f : Edge d₀ d₀, HomotopyCategory.homMk η.toTruncated ≫
          HomotopyCategory.homMk (f.map (fibreRestriction π R (nerveEquiv.symm b))).toTruncated =
            HomotopyCategory.homMk η.toTruncated →
        IsIso (HomotopyCategory.homMk f.toTruncated) := fun f hf => key.2 _ hf
  refine isStronglyInitial_arrowVertex_of_pushed (t := t.simplex) hd η t.d₀ t.d₁ ?_
    (t.d₂.symm ▸ hχ) ?_
  · refine nerve_ext_two ?_ ?_
    · rw [← δ_naturality_apply, t.d₂, hχe]
      exact (hθ.symm.trans (δ_comp_σ_succ_apply (1 : Fin 2) _).symm)
    · rw [← δ_naturality_apply, t.d₀]
      refine (app_fibre_edge π _ η.edge).trans ?_
      refine Eq.trans ?_ (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _).symm
      refine congrArg ((nerve P).σ 0) ?_
      rw [← δ_naturality_apply, θ.tgt_eq]
      exact ((vertex_mem_fibre_iff _ _ _).1 hd).symm
  · exact isStronglyInitial_underObjects_of_homMk hD hC _ hG₀ hG η hsurj hend (base_ofEdge η)
      ((congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet)) ≫ homotopy ·)
        (SSet.yonedaEquiv_symm_zero _)).trans
        ((congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet)) ≫ ·)
          (homotopy_const_ofEdge η _)).trans ((lift_snd_assoc _ _ _).trans (Category.id_comp _))))

end LanglandsTheory.SquareCompletion

end
