/-
Homotopies of the maps of nerves built from equivalent extensions.
-/
import Canon.Lemmas.FurtherNotions.GradedExtension.IsClassifyingClass
import Canon.Lemmas.TensorCat.GradedExtension.Equivalence

/-!
# The maps of nerves of equivalent extensions

* `FurtherNotions.GradedExtension.exists_homotopy_of_isCharted`: two maps of nerves over whose data one
  extension has charts are homotopic, along an edge that carries `C`.
* `FurtherNotions.GradedExtension.isEquivalent_iff_exists_homotopy`: two extensions are equivalent
  exactly when the maps of nerves built from their homogeneous components are homotopic in this way.
-/

noncomputable section

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite SSet TensorCat TensorCat.BimodClass
  TensorCat.GradedExtension FurtherTheorems

namespace FurtherNotions.GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type (w + 2)} [Group G]

/-- Maps of nerves over whose data one extension has charts are homotopic, along an edge that
carries `C`. -/
theorem exists_homotopy_of_isCharted {E : GradedExtension C G}
    {φ : Fin 2 → (nerve (SingleObj G) ⟶ brauerPicardSSet C)} (h : ∀ i, IsCharted E (φ i)) :
    ∃ (K : nerve (SingleObj G) ⊗ Δ[1] ⟶ brauerPicardSSet C) (e : (brauerPicardSSet C) _⦋1⦌),
      ι₀ ≫ K = φ 0 ∧ ι₁ ≫ K = φ 1 ∧
        K.app (op ⦋1⦌) (verticalEdge (ComposableArrows.mk₀ (SingleObj.star G))) = e ∧
          (e.edge 0 1 (Fin.zero_le 1)).1.IsEquivalent (FinBimodCat.regular C) := by
  classical
  let D : Fin 2 → (brauerPicardClass k C).NerveData (SingleObj G) := fun i => .ofMap (φ i)
  let K : ∀ i, E.Chart (J := SingleObj G) (fun f => (f : G)⁻¹) (D i) := fun i => (h i).some
  have hex : ∀ (i i' : Fin 2) {a b d : SingleObj G} {f : a ⟶ b} {g : b ⟶ d} {l : a ⟶ d}
      (p : f ≫ g = l), ∃ (c : FinBimodCat.Composite ((brauerPicardClass k C).toBimod ((D i).obj f))
          ((brauerPicardClass k C).toBimod ((D i').obj g))
          ((brauerPicardClass k C).toBimod ((D i).obj l)))
        (κ : Comparison c ((K i).map f) ((K i').map g) ((K i).map l)),
        i = i' → HEq c ((D i).comp p) ∧ HEq κ ((K i).cmp p) := by
    intro i i' a b d f g l p
    by_cases hi : i = i'
    · subst hi
      exact ⟨(D i).comp p, (K i).cmp p, fun _ => ⟨HEq.rfl, HEq.rfl⟩⟩
    · obtain ⟨c, ⟨κ⟩⟩ := exists_composite_comparison_of_essImage
        (show (f : G)⁻¹ * (g : G)⁻¹ = (l : G)⁻¹ by rw [← p]; exact (mul_inv_rev (g : G) f).symm)
        ((K i).map f) ((K i').map g) ((K i).map l) ((K i).essImage f) ((K i').essImage g)
        ((K i).essImage l)
      exact ⟨c, κ, fun h => absurd h hi⟩
  choose c κ hends using @hex
  let deg : ∀ {a b : SingleObj G × Fin 2}, (a ⟶ b) → G := fun f => (f.1 : G)⁻¹
  let L : E.Comparisons (J := SingleObj G × Fin 2) deg :=
    { obj := fun {a _} f => (D a.2).obj f.1
      map := fun {a _} f => (K a.2).map f.1
      full := fun {a _} f => (K a.2).full f.1
      faithful := fun {a _} f => (K a.2).faithful f.1
      essImage := fun {a _} f => (K a.2).essImage f.1
      comp := fun {a b _ _ _ _} p => c a.2 b.2 (congrArg Prod.fst p)
      cmp := fun {a b _ _ _ _} p => κ a.2 b.2 (congrArg Prod.fst p) }
  have hL : ∀ i, (L.data.comap (Prod.sectL (SingleObj G) i)).toMap = φ i := fun i => by
    refine Eq.trans (congrArg _ ?_) (NerveData.toMap_ofMap (φ i))
    refine NerveData.ext' (D := L.data.comap (Prod.sectL (SingleObj G) i)) (D' := D i)
      (fun _ => rfl) (fun p => (hends i i p rfl).1)
      fun {_ _ _ _ _ _ _ _ _ m} p q p' q' => ?_
    have := (K i).full m
    have := (K i).faithful m
    exact (Comparison.assocIso_congr (eq_of_heq (hends i i p rfl).1)
      (eq_of_heq (hends i i p' rfl).1) (eq_of_heq (hends i i q rfl).1)
      (eq_of_heq (hends i i q' rfl).1) (hends i i p rfl).2 (hends i i p' rfl).2
      (hends i i q rfl).2 (hends i i q' rfl).2).trans
      (heq_of_eq ((K i).assoc_eq p q p' q'))
  refine ⟨nerve.ofCylinder (SingleObj G) ≫ L.data.toMap, _, hL 0, hL 1, rfl, ?_⟩
  obtain ⟨U, hU, -⟩ := (L.data.simplex ((nerve.ofCylinder (SingleObj G)).app (op ⦋1⦌)
    (verticalEdge (ComposableArrows.mk₀ (SingleObj.star G))))).exists_unit 0
  exact ⟨U, hU⟩

/-- **The map of nerves determines the extension**: for a finite group, two extensions of a fusion
category `C` are equivalent exactly when the maps of nerves built from their homogeneous components
are homotopic along an edge that carries `C`. -/
theorem isEquivalent_iff_exists_homotopy [IsAlgClosed k] [Finite G] (hC : IsFusion k C.carrier)
    (E E' : GradedExtension C G) :
    E.IsEquivalent E' ↔ ∃ (K : nerve (SingleObj G) ⊗ Δ[1] ⟶ brauerPicardSSet C)
      (e : (brauerPicardSSet C) _⦋1⦌), ι₀ ≫ K = extensionMap E ∧ ι₁ ≫ K = extensionMap E' ∧
        K.app (op ⦋1⦌) (verticalEdge (ComposableArrows.mk₀ (SingleObj.star G))) = e ∧
          (e.edge 0 1 (Fin.zero_le 1)).1.IsEquivalent (FinBimodCat.regular C) := by
  constructor
  · intro h
    obtain ⟨K⟩ := isCharted_extensionMap E
    exact exists_homotopy_of_isCharted (E := E') (φ := ![extensionMap E, extensionMap E'])
      (Fin.forall_fin_two.2 ⟨exists_chart_of_isEquivalent h K, isCharted_extensionMap E'⟩)
  · rintro ⟨K, _, h₀, h₁, rfl, hK⟩
    have : Simple (𝟙_ C.carrier) := hC.simple_unit
    obtain ⟨e, he⟩ := exists_equiv_isCharted (G := G) hC
    have h : IsCharted E (extensionMap E') :=
      h₁ ▸ IsCharted.of_homotopy (h₀ ▸ isCharted_extensionMap E) hK
    have hr : Equivalence (GradedExtension.IsEquivalent (C := C) (G := G)) :=
      ⟨fun E => ⟨𝟭 _, inferInstance, IsTensorFunctor.id k _, inferInstance, fun _ _ h => h,
        E.incl.rightUnitor, inferInstance⟩, fun h => h.symm, fun h h' => h.trans h'⟩
    exact hr.eqvGen_iff.1 (Quot.eqvGen_exact (e.injective
      ((he E E' h _).2 ((he E' E' (isCharted_extensionMap E') _).1 rfl))))

end FurtherNotions.GradedExtension

end
