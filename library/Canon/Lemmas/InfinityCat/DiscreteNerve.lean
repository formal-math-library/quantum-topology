import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Quasicategories with discrete mapping spaces

If every boundary of dimension at least three in a quasicategory `C` fills, which says that the
mapping spaces of `C` are discrete, then the map from `C` to the nerve of its homotopy category
is a trivial fibration, hence an equivalence (Lurie, *Higher topos theory*, Proposition
2.3.4.18 for `n = 1`). Coherent data in such a quasicategory is therefore data in an ordinary
category; this is what makes the coherences between perverse objects strict diagrams.

## Main results

* `InfinityCat.exists_boundary_lifting_toNerve_homotopyCategory`.
* `InfinityCat.exists_isEquivalence_toNerve_homotopyCategory`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- A triangle of the nerve of a category is determined by its boundary. -/
theorem nerve_hom_ext_of_boundary_two {D : Type u} [Category.{u} D]
    {τ τ' : (Δ[2] : SSet.{u}) ⟶ nerve D} (h : ∂Δ[2].ι ≫ τ = ∂Δ[2].ι ≫ τ') : τ = τ' := by
  refine SSet.yonedaEquiv.injective ?_
  have hδ : ∀ i : Fin 3, (nerve D).δ i (SSet.yonedaEquiv τ) = (nerve D).δ i (SSet.yonedaEquiv τ') :=
    fun i => ((boundary_ι_comp_eq_iff _ τ).1 rfl i).trans
      ((congrArg (fun φ => SSet.yonedaEquiv (boundary.ι i ≫ φ)) h).trans
        ((boundary_ι_comp_eq_iff _ τ').1 rfl i).symm)
  have h₂ := hδ 2
  have h₀ := hδ 0
  generalize SSet.yonedaEquiv τ = a at h₂ h₀ ⊢
  generalize SSet.yonedaEquiv τ' = b at h₂ h₀ ⊢
  obtain ⟨x₀, x₁, x₂, p, q, rfl⟩ := ComposableArrows.mk₂_surjective a
  obtain ⟨y₀, y₁, y₂, p', q', rfl⟩ := ComposableArrows.mk₂_surjective b
  rw [nerve.δ₂_mk₂_eq, nerve.δ₂_mk₂_eq] at h₂
  rw [nerve.δ₀_mk₂_eq, nerve.δ₀_mk₂_eq] at h₀
  exact ComposableArrows.ext₂_of_arrow (congrArg ComposableArrows.arrowEquiv h₂)
    (congrArg ComposableArrows.arrowEquiv h₀)

variable {C : SSet.{u}}

/-- Composites are carried along equalities of arrows. -/
theorem comp_eq_of_arrowMk_eq {E : Type*} [Category E] {a b c a' b' c' : E} {p : a ⟶ b}
    {q : b ⟶ c} {r : a ⟶ c} {p' : a' ⟶ b'} {q' : b' ⟶ c'} {r' : a' ⟶ c'}
    (hp : Arrow.mk p = Arrow.mk p') (hq : Arrow.mk q = Arrow.mk q')
    (hr : Arrow.mk r = Arrow.mk r') (h : p ≫ q = r) : p' ≫ q' = r' := by
  obtain rfl : a = a' := congrArg Arrow.leftFunc.obj hp
  obtain rfl : b = b' := congrArg Arrow.rightFunc.obj hp
  obtain rfl : c = c' := congrArg Arrow.rightFunc.obj hq
  obtain rfl : p = p' := by simpa using (Arrow.mk_eq_mk_iff p p').1 hp
  obtain rfl : q = q' := by simpa using (Arrow.mk_eq_mk_iff q q').1 hq
  obtain rfl : r = r' := by simpa using (Arrow.mk_eq_mk_iff r r').1 hr
  exact h

/-- The map of a quasicategory in which boundaries of dimension at least three fill to the nerve
of its homotopy category has the lifting property against all boundary inclusions, so every map
into that nerve lifts and coherent data is data in the homotopy category. -/
theorem exists_boundary_lifting_toNerve_homotopyCategory [Quasicategory C]
    (hC : ∀ (n : ℕ) (β : (∂Δ[n + 3] : SSet.{u}) ⟶ C), ∃ τ : Δ[n + 3] ⟶ C, ∂Δ[n + 3].ι ≫ τ = β) :
    ∃ η : C ⟶ nerve ((truncation 2).obj C).HomotopyCategory,
      (∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι η) ∧
      ∀ {x y : C _⦋0⦌} (e : Edge x y), Arrow.mk (nerve.homEquiv (e.map η)) =
        Arrow.mk (Truncated.HomotopyCategory.homMk e.toTruncated) := by
  obtain ⟨η, hη⟩ := exists_toNerve_homotopyCategory C
  refine ⟨η, ?_, hη⟩
  have hedge : ∀ {x y : C _⦋0⦌} (e : Edge x y), η.app (op ⦋1⦌) e.edge =
      ComposableArrows.mk₁ (Truncated.HomotopyCategory.homMk e.toTruncated) := fun e => by
    have h₁ : ComposableArrows.mk₁ (nerve.homEquiv (e.map η)) = η.app (op ⦋1⦌) e.edge :=
      (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)
    exact h₁.symm.trans (ComposableArrows.arrowEquiv.injective (hη e))
  have hvertex : ∀ x : C _⦋0⦌, nerveEquiv (η.app (op ⦋0⦌) x) =
      Truncated.HomotopyCategory.mk x := fun x =>
    congrArg Arrow.leftFunc.obj (hη (Edge.id x))
  intro n
  refine ⟨fun {f τ} sq => ?_⟩
  suffices ∃ g : Δ[n] ⟶ C, ∂Δ[n].ι ≫ g = f ∧ g ≫ η = τ from
    ⟨⟨⟨this.choose, this.choose_spec.1, this.choose_spec.2⟩⟩⟩
  match n with
  | 0 =>
    obtain ⟨x, hx⟩ := Truncated.HomotopyCategory.mk_surjective (nerveEquiv (SSet.yonedaEquiv τ))
    refine ⟨SSet.yonedaEquiv.symm x, boundary.hom_ext₀, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp]
    erw [Equiv.apply_symm_apply]
    exact nerveEquiv.injective ((hvertex x).trans hx)
  | 1 =>
    let x := f.app _ (boundaryVertex 0 0)
    let y := f.app _ (boundaryVertex 0 1)
    let ε : Edge (η.app (op ⦋0⦌) x) (η.app (op ⦋0⦌) y) :=
      Edge.mk (SSet.yonedaEquiv τ)
        ((δ_one_yonedaEquiv τ).trans
          (congrArg (fun φ => φ.app (op ⦋0⦌) (boundaryVertex 0 0)) sq.w).symm)
        ((δ_zero_yonedaEquiv τ).trans
          (congrArg (fun φ => φ.app (op ⦋0⦌) (boundaryVertex 0 1)) sq.w).symm)
    obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (eqToHom (hvertex x).symm ≫ nerve.homEquiv ε ≫
      eqToHom (hvertex y))
    have heη : η.app (op ⦋1⦌) e.edge = SSet.yonedaEquiv τ := by
      rw [hedge e, he]
      refine ((ComposableArrows.mk₁_eqToHom_comp _ _).trans
        (ComposableArrows.mk₁_comp_eqToHom _ _)).trans ?_
      exact (nerve.mk₁_homEquiv_apply ε).trans (ComposableArrows.mk₁_hom _)
    refine ⟨SSet.yonedaEquiv.symm e.edge, (boundary_ι_comp_eq_iff _ _).2 fun i ↦ ?_, ?_⟩
    · rw [Equiv.apply_symm_apply, yonedaEquiv_zero, comp_app, ConcreteCategory.comp_apply,
        boundary_ι_app_vertex]
      fin_cases i
      · exact e.tgt_eq
      · exact e.src_eq
    · refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact heη
  | 2 =>
    have hτ := (boundary_ι_comp_eq_iff (f ≫ η) τ).1 sq.w.symm
    have hface : ∀ i, (nerve _).δ i (SSet.yonedaEquiv τ) =
        η.app (op ⦋1⦌) (SSet.yonedaEquiv (boundary.ι i ≫ f)) := fun i =>
      (hτ i).trans (by rw [← Category.assoc, SSet.yonedaEquiv_comp])
    have hs : Nonempty (Edge.CompStruct ((boundaryTwoEdge₀₁ f).map η)
        ((boundaryTwoEdge₁₂ f).map η) ((boundaryTwoEdge₀₂ f).map η)) :=
      ⟨Edge.CompStruct.mk (SSet.yonedaEquiv τ) (hface 2) (hface 0) (hface 1)⟩
    have hcomp := comp_eq_of_arrowMk_eq (hη (boundaryTwoEdge₀₁ f)) (hη (boundaryTwoEdge₁₂ f))
      (hη (boundaryTwoEdge₀₂ f)) ((nerve_nonempty_compStruct_iff _ _ _).1 hs)
    obtain ⟨g, hg⟩ := (boundary_two_extension_iff f).2
      ((TwoCells.nonempty_compStruct_iff _ _ _).2 hcomp)
    exact ⟨g, hg, nerve_hom_ext_of_boundary_two (by rw [← Category.assoc, hg, sq.w])⟩
  | n + 3 =>
    obtain ⟨g, hg⟩ := hC n f
    refine ⟨g, hg, (existsUnique_boundary_extension_of_isCoskeletal (by omega) (f ≫ η)).unique
      ?_ sq.w.symm⟩
    rw [← Category.assoc, hg]

/-- **A quasicategory in which boundaries of dimension at least three fill is the nerve of its
homotopy category.** -/
theorem exists_isEquivalence_toNerve_homotopyCategory [Quasicategory C]
    (hC : ∀ (n : ℕ) (β : (∂Δ[n + 3] : SSet.{u}) ⟶ C), ∃ τ : Δ[n + 3] ⟶ C, ∂Δ[n + 3].ι ≫ τ = β) :
    ∃ η : C ⟶ nerve ((truncation 2).obj C).HomotopyCategory, IsEquivalence η ∧
      ∀ {x y : C _⦋0⦌} (e : Edge x y), Arrow.mk (nerve.homEquiv (e.map η)) =
        Arrow.mk (Truncated.HomotopyCategory.homMk e.toTruncated) := by
  obtain ⟨η, hlift, hη⟩ := exists_boundary_lifting_toNerve_homotopyCategory hC
  exact ⟨η, isEquivalence_of_trivialFibration η hlift, hη⟩

end InfinityCat
