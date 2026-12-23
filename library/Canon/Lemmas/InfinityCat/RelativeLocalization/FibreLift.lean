import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.InfinityCat.LocalizationTwoCells
import Canon.Lemmas.InfinityCat.RelativeLocalization.Fibre

/-!
# The strict restriction of a localization to a fibre

Let `p : D ⥤ I` be an opfibration and `L : nerve D ⟶ E` a localization at a stable class of
vertical morphisms, strictly over the nerve of `I`.  Then `L` restricts to a map from the nerve of
each fibre to the fibre of `E`, this map is a localization, and `L` carries strongly cocartesian
morphisms to coCartesian edges: `L` is equivalent over the nerve of `I` to the relative
localization, as every transformation of maps to a nerve on the source of a localization extends
uniquely (HTT 5.2.7.12).

## Main results

* `InfinityCat.exists_homotopy_extension_nerve`: extension of transformations of maps to a nerve.
* `InfinityCat.exists_extension_over_of_isLocalizationAt`: extension over a nerve;
* `InfinityCat.exists_equivalence_over_of_isLocalizationAt`: localizations over a nerve are
  equivalent over it.
* `InfinityCat.RelativeLocalization.fibreLift`: the restriction to a fibre, with
  `isLocalizationAt_fibreLift` and `isCoCartesianEdge_app_mk₁`.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat

open CobordismGeneral.Localisation

section Over

variable {I : Type u} [Category.{v} I] {X B B' : SSet.{max u v}} [Quasicategory X]
  [Quasicategory B] {S : X _⦋1⦌ → Prop} {L : X ⟶ B} {L' : X ⟶ B'}

/-- A transformation between maps to a nerve that is given on the source of a localization
extends to the localization. -/
theorem exists_homotopy_extension_nerve (hL : IsLocalizationAt S L) {f g : B ⟶ nerve I}
    (H : X ⊗ Δ[1] ⟶ nerve I) (h₀ : ι₀ ≫ H = L ≫ f) (h₁ : ι₁ ≫ H = L ≫ g) :
    ∃ K : B ⊗ Δ[1] ⟶ nerve I, ι₀ ≫ K = f ∧ ι₁ ≫ K = g ∧ L ▷ Δ[1] ≫ K = H := by
  let A' : SSet.QCat.{max u v} := ⟨X, inferInstance⟩
  let B₁ : SSet.QCat.{max u v} := ⟨B, inferInstance⟩
  let N : SSet.QCat.{max u v} := ⟨nerve I, inferInstance⟩
  let i : A' ⟶ B₁ := ObjectProperty.homMk L
  let f' : B₁ ⟶ N := ObjectProperty.homMk f
  let g' : B₁ ⟶ N := ObjectProperty.homMk g
  obtain ⟨m, hm⟩ := (TwoCells.whiskerLeft_bijective_of_isLocalizationAt (i := i) hL f' g').2
    (TwoCells.twoCell (f := i ≫ f') (g := i ≫ g') H h₀ h₁)
  obtain ⟨K, K₀, K₁, rfl⟩ := TwoCells.exists_twoCell_eq m
  refine ⟨K, K₀, K₁, ?_⟩
  have e₀ : ι₀ ≫ L ▷ Δ[1] ≫ K = L ≫ f := (ι₀_comp_assoc _ _).trans (congrArg (L ≫ ·) K₀)
  have e₁ : ι₁ ≫ L ▷ Δ[1] ≫ K = L ≫ g := (ι₁_comp_assoc _ _).trans (congrArg (L ≫ ·) K₁)
  refine cylinder_hom_ext (e₀.trans h₀.symm) (e₁.trans h₁.symm) fun x => ?_
  have key := TwoCells.component_eq_of_twoCell_eq
    ((TwoCells.whiskerLeft_twoCell K K₀ K₁ i e₀ e₁).symm.trans hm) x
  rw [← component_eq_app_σ, ← component_eq_app_σ]
  have hedge : ∀ {y z : (nerve I) _⦋0⦌} {e e' : Edge y z},
      Truncated.HomotopyCategory.homMk e.toTruncated =
        Truncated.HomotopyCategory.homMk e'.toTruncated → e.edge = e'.edge := fun {y z e e'} h => by
    refine ((mk₁_arrowBelow (𝟙 (nerve I)) e).symm.trans ?_).trans (mk₁_arrowBelow (𝟙 _) e')
    rw [← indexFunctor_map, ← indexFunctor_map, h]
  exact hedge key

/-- A map over the nerve of a category into a coCartesian fibration that inverts a class extends
over the base along a localization at that class, up to a natural equivalence over it. -/
theorem exists_extension_over_of_isLocalizationAt {q : B ⟶ nerve I} {q' : B' ⟶ nerve I}
    (hq' : IsCoCartesianFibration q') (hL : IsLocalizationAt S L)
    (hL' : ∀ e, S e → B'.IsInvertibleEdge (L'.app _ e)) (h : L ≫ q = L' ≫ q') :
    ∃ T : B ⟶ B', T ≫ q' = q ∧ AreNaturallyEquivalentOver q' (L ≫ T) L' := by
  have := hq'.1
  have : Quasicategory B' := quasicategory_of_innerFibration q'
  obtain ⟨T, hLT⟩ := exists_extension hL inferInstance L' hL'
  obtain ⟨T', hT'q, hTT'⟩ := exists_over_of_areNaturallyEquivalent hq' T (r := q)
    (areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hL inferInstance (by
      rw [← Category.assoc, h]
      exact natEquiv_comp_right hLT q')))
  obtain ⟨H, H₀, H₁, hH⟩ := (hTT'.symm.comp_left L).trans (areNaturallyEquivalent_of_natEquiv hLT)
  obtain ⟨K, K₀, K₁, hK⟩ := exists_homotopy_extension_nerve hL (f := q) (g := q) (H ≫ q')
    (by rw [← Category.assoc, H₀, Category.assoc, hT'q])
    (by rw [← Category.assoc, H₁, ← h])
  obtain ⟨G, hGq, hG₀, hGc⟩ := hq'.exists_coCartesian_homotopy T' K (by rw [K₀, hT'q])
  obtain ⟨c, c₀, c₁, cq, hc⟩ := hq'.exists_invertible_between_ends (L ▷ Δ[1] ≫ G) H
    (by rw [Category.assoc, hGq, hK])
    (by rw [H₀, ι₀_comp_assoc, hG₀])
    (fun k => by rw [lift_whiskerRight_assoc, const_comp]; exact hGc _)
    (isCoCartesianEdge_component_of_isInvertibleTransformation hq' hH)
  have hT''q : (ι₁ ≫ G) ≫ q' = q := by rw [Category.assoc, hGq, K₁]
  exact ⟨ι₁ ≫ G, hT''q, areNaturallyEquivalentOver_of_transformation c
    (c₀.trans (ι₁_comp_assoc _ _)) (c₁.trans H₁)
    (cq.trans (congrArg (fst _ _ ≫ ·) (by simp [ι₁_comp_assoc]))) hc⟩

/-- Two localizations at one class over the nerve of a category that are coCartesian fibrations
are equivalent over it, compatibly with the maps from their source up to a natural equivalence
over it. -/
theorem exists_equivalence_over_of_isLocalizationAt [Quasicategory B'] {q : B ⟶ nerve I}
    {q' : B' ⟶ nerve I} (hq' : IsCoCartesianFibration q') (hL : IsLocalizationAt S L)
    (hL' : IsLocalizationAt S L') (h : L ≫ q = L' ≫ q') :
    ∃ T : B ⟶ B', IsEquivalence T ∧ T ≫ q' = q ∧
      AreNaturallyEquivalentOver q' (L ≫ T) L' := by
  obtain ⟨T₀, hT₀, hLT⟩ := exists_isEquivalence_of_isLocalizationAt hL hL'
  obtain ⟨T, hTq, hover⟩ := exists_extension_over_of_isLocalizationAt hq' hL hL'.1 h
  refine ⟨T, hT₀.of_areNaturallyEquivalent (areNaturallyEquivalent_of_natEquiv
    (natEquiv_symm (natEquiv_of_comp hL inferInstance ?_))), hTq, hover⟩
  exact natEquiv_trans (natEquiv_of_areNaturallyEquivalent hover.areNaturallyEquivalent)
    (natEquiv_symm hLT)

end Over

namespace RelativeLocalization

section Lift

variable {D I : Type u} [Category.{v} D] [Category.{v} I] {p : D ⥤ I}

/-- The nerve of a fibre, in the fibre of the nerve. -/
noncomputable def nerveFiberLift (p : D ⥤ I) (i : I) :
    nerve (p.Fiber i) ⟶ (fibre (nerveMap p) (nerveEquiv.symm i) : SSet.{max u v}) :=
  Subcomplex.lift (nerveMap Functor.Fiber.fiberInclusion) (range_le_fibre _ _ _
    ((congrArg nerveMap Functor.Fiber.fiberInclusion_comp_eq_const).trans (nerveMap_const i)))

/-- The nerve of a fibre in the fibre of the nerve is the nerve of the inclusion. -/
@[reassoc (attr := simp)]
theorem nerveFiberLift_ι (i : I) :
    nerveFiberLift p i ≫ (fibre (nerveMap p) (nerveEquiv.symm i)).ι =
      nerveMap Functor.Fiber.fiberInclusion :=
  Subcomplex.lift_ι _ _

variable {E : SSet.{max u v}} {L : nerve D ⟶ E} {q : E ⟶ nerve I}

/-- The restriction of a map over the nerve of the base to the fibre over an object. -/
noncomputable def fibreLift (hLq : L ≫ q = nerveMap p) (i : I) :
    nerve (p.Fiber i) ⟶ (fibre q (nerveEquiv.symm i) : SSet.{max u v}) :=
  nerveFiberLift p i ≫ fibreMap L hLq _

/-- The restriction to a fibre is the restriction along the inclusion of the fibre. -/
@[reassoc (attr := simp)]
theorem fibreLift_ι (hLq : L ≫ q = nerveMap p) (i : I) :
    fibreLift hLq i ≫ (fibre q (nerveEquiv.symm i)).ι =
      nerveMap Functor.Fiber.fiberInclusion ≫ L := by
  refine (Category.assoc _ _ _).trans ((congrArg (nerveFiberLift p i ≫ ·)
    (Straightening.fibreMap_ι L hLq _)).trans ((Category.assoc _ _ _).symm.trans ?_))
  exact congrArg (· ≫ L) (nerveFiberLift_ι i)

end Lift

variable {D I : Type (u + 1)} [Category.{u} D] [Category.{u} I] {p : D ⥤ I}
  {W : MorphismProperty D} {E : SSet.{u + 1}} [Quasicategory E] {L : nerve D ⟶ E} {q : E ⟶ nerve I}

/-- **The strict restriction of a localization to a fibre is a localization.** -/
theorem isLocalizationAt_fibreLift (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
    (hW : IsStableVertical p W) (hLq : L ≫ q = nerveMap p)
    (hL : IsLocalizationAt (nerveEdges W) L) (i : I) :
    IsLocalizationAt (nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion))
      (fibreLift hLq i) := by
  obtain ⟨E₀, L₀, q₀, hE₀, hq₀, hL₀q, hL₀, -, hfib⟩ :=
    exists_localization_over_large_fibres hp hW (𝟙 (nerve I))
  rw [Category.comp_id] at hL₀q
  have hq : IsCoCartesianFibration q := (exists_fibre_localization hp hW hLq hL).1
  obtain ⟨T, hT, hTq, hover⟩ := exists_equivalence_over_of_isLocalizationAt hq hL₀ hL
    (hL₀q.trans hLq.symm)
  have := hq₀.1
  have := hq.1
  have := quasicategory_fibre q (nerveEquiv.symm i)
  obtain ⟨l₀, hl₀, hloc⟩ : ∃ l : nerve (p.Fiber i) ⟶ (fibre q₀ (nerveEquiv.symm i) : SSet.{u + 1}),
      l ≫ (fibre q₀ (nerveEquiv.symm i)).ι =
          nerveMap (Functor.Fiber.fiberInclusion : p.Fiber i ⥤ D) ≫ L₀ ∧
        IsLocalizationAt (nerveEdges (W.inverseImage Functor.Fiber.fiberInclusion)) l := hfib i
  have hT₀ : (L₀ ≫ T) ≫ q = nerveMap p :=
    (Category.assoc _ _ _).trans ((congrArg (L₀ ≫ ·) hTq).trans hL₀q)
  have key := (AreNaturallyEquivalentOver.fibreMap (hF := hT₀) (hG := hLq) hover
    (nerveEquiv.symm i)).comp_left (nerveFiberLift p i)
  have e : l₀ ≫ fibreMap T hTq (nerveEquiv.symm i) =
      nerveFiberLift p i ≫ fibreMap (L₀ ≫ T) hT₀ (nerveEquiv.symm i) := by
    apply (cancel_mono (fibre q (nerveEquiv.symm i)).ι).1
    calc (l₀ ≫ fibreMap T hTq (nerveEquiv.symm i)) ≫ (fibre q (nerveEquiv.symm i)).ι
        = l₀ ≫ (fibre q₀ (nerveEquiv.symm i)).ι ≫ T :=
          (Category.assoc _ _ _).trans (congrArg (l₀ ≫ ·) (Straightening.fibreMap_ι T hTq _))
      _ = nerveMap (Functor.Fiber.fiberInclusion : p.Fiber i ⥤ D) ≫ L₀ ≫ T :=
          (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T) hl₀).trans (Category.assoc _ _ _))
      _ = nerveFiberLift p i ≫ (fibre (nerveMap p) (nerveEquiv.symm i)).ι ≫ L₀ ≫ T :=
          ((congrArg (· ≫ L₀ ≫ T) (nerveFiberLift_ι i)).symm.trans (Category.assoc _ _ _))
      _ = _ := ((Category.assoc _ _ _).trans (congrArg (nerveFiberLift p i ≫ ·)
          (Straightening.fibreMap_ι _ hT₀ _))).symm
  exact isLocalizationAt_of_natEquiv inferInstance inferInstance
    (isLocalizationAt_comp_of_isEquivalence hloc
      ((hT.isEquivalenceOver hq₀ hq hTq).isEquivalence_fibreMap _))
    (natEquiv_of_areNaturallyEquivalent (e ▸ key))

/-- **Localizations carry strongly cocartesian morphisms to coCartesian edges.** -/
theorem isCoCartesianEdge_app_mk₁ (hp : ∀ (d : D) {i : I} (f : p.obj d ⟶ i),
      ∃ (d' : D) (φ : d ⟶ d'), p.IsStronglyCocartesian f φ)
    (hW : IsStableVertical p W) (hLq : L ≫ q = nerveMap p)
    (hL : IsLocalizationAt (nerveEdges W) L) {a b : D} (φ : a ⟶ b)
    (hφ : p.IsStronglyCocartesian (p.map φ) φ) :
    IsCoCartesianEdge q (L.app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) := by
  obtain ⟨E₀, L₀, q₀, hE₀, hq₀, hL₀q, hL₀, hcc, -⟩ :=
    exists_localization_over_large_fibres hp hW (𝟙 (nerve I))
  rw [Category.comp_id] at hL₀q
  have hq : IsCoCartesianFibration q := (exists_fibre_localization hp hW hLq hL).1
  obtain ⟨T, hT, hTq, hover⟩ := exists_equivalence_over_of_isLocalizationAt hq hL₀ hL
    (hL₀q.trans hLq.symm)
  obtain ⟨H, h₀, h₁, -, hH⟩ := hover.exists_invertibleTransformation
  rw [← h₁]
  refine isCoCartesianEdge_app_end hq.1 H _ ?_
    (isCoCartesianEdge_component_of_isInvertibleTransformation hq hH)
  rw [h₀]
  refine IsEquivalence.isCoCartesianEdge_app.{u + 1, u} hT (fun x => eqToIso ?_)
    (fun e => ?_) (hcc φ hφ)
  · exact congrArg (fun ψ : E₀ ⟶ nerve I => nerveEquiv (ψ.app _ x)) hTq.symm
  · subst hTq
    exact (Category.comp_id _).trans (Category.id_comp _).symm

end RelativeLocalization

end InfinityCat
