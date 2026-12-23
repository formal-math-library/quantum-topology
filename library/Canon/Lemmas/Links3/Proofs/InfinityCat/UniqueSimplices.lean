import Canon.Lemmas.InfinityCat.Monadicity.VertexReplacement
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Maps of quasicategories that are bijective over vertices

Let a map of quasicategories have exactly one simplex over each simplex of the target with given
vertices over its vertices. Then it is a trivial fibration onto the full part on its values. So it
is an equivalence as soon as every vertex of the target is equivalent to a value.

## Main results

* `Published3.Links.UniqueSimplices.isEquivalence`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace Published3.Links.UniqueSimplices

variable {X Y : SSet.{u}}

/-- **Maps bijective over vertices.** A map of quasicategories is an equivalence if a simplex is
determined by its image and its vertices, every simplex of the target with vertices that come from
the source comes from a simplex with these vertices, and every vertex of the target is equivalent
to one that comes from the source. -/
theorem isEquivalence [Quasicategory X] [Quasicategory Y] (f : X ⟶ Y)
    (hinj : ∀ (d : SimplexCategoryᵒᵖ) (σ σ' : X.obj d), f.app _ σ = f.app _ σ' →
      (∀ v : ⦋0⦌ ⟶ d.unop, X.map v.op σ = X.map v.op σ') → σ = σ')
    (hlift : ∀ (m : ℕ) (τ : Y _⦋m⦌) (x : (⦋0⦌ ⟶ ⦋m⦌) → X _⦋0⦌),
      (∀ v, f.app _ (x v) = Y.map v.op τ) →
        ∃ σ : X _⦋m⦌, f.app _ σ = τ ∧ ∀ v : ⦋0⦌ ⟶ ⦋m⦌, X.map v.op σ = x v)
    (hsurj : ∀ y : Y _⦋0⦌, ∃ (x : X _⦋0⦌) (e : Edge (f.app _ x) y), IsInvertibleEdge e) :
    IsEquivalence f := by
  let P : Set (Y _⦋0⦌) := Set.range (f.app _)
  have hP : IsEquivalence (InfinityCat.fullSubcomplex Y P).ι := by
    refine isEquivalence_fullSubcomplex_ι fun y => ?_
    obtain ⟨x, e, he⟩ := hsurj y
    exact ⟨_, ⟨x, rfl⟩, e, he⟩
  let f' : X ⟶ (InfinityCat.fullSubcomplex Y P : SSet.{u}) :=
    Subcomplex.lift f (range_le_fullSubcomplex _ fun x => ⟨x, rfl⟩)
  have hf' : f' ≫ (InfinityCat.fullSubcomplex Y P).ι = f := Subcomplex.lift_ι _ _
  rw [← hf']
  refine (isEquivalence_of_trivialFibration f' fun n => ⟨fun {b τ} sq => ?_⟩).comp hP
  have hsq : ∀ {d : SimplexCategoryᵒᵖ} (s : (∂Δ[n] : SSet.{u}).obj d),
      f.app _ (b.app _ s) = (τ.app _ s.1).1 := fun s =>
    congrArg (fun g => (g.app _ s).1) sq.w
  have hx : ∀ v : ⦋0⦌ ⟶ ⦋n⦌, ∃ x : X _⦋0⦌,
      f.app _ x = (τ.app _ (stdSimplex.objEquiv.symm v)).1 ∧
      ∀ hv : stdSimplex.objEquiv.symm v ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋0⦌),
        x = b.app _ ⟨_, hv⟩ := fun v => by
    by_cases hv : stdSimplex.objEquiv.symm v ∈ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋0⦌)
    · exact ⟨b.app _ ⟨_, hv⟩, hsq _, fun _ => rfl⟩
    · obtain ⟨x, hx⟩ := (vertex_mem_fullSubcomplex_iff _).1 (τ.app _ (stdSimplex.objEquiv.symm v)).2
      exact ⟨x, hx, fun h => absurd h hv⟩
  choose x hx hx' using hx
  have hmap : ∀ {d : SimplexCategoryᵒᵖ} (g : d.unop ⟶ ⦋n⦌),
      Y.map g.op (yonedaEquiv τ).1 = (τ.app d (stdSimplex.objEquiv.symm g)).1 := fun {d} g => by
    have h := NatTrans.naturality_apply τ g.op (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
    rw [stdSimplex.map_objEquiv_symm, Quiver.Hom.unop_op, Category.comp_id] at h
    exact (congrArg Subtype.val h).symm
  obtain ⟨σ, hσ, hσ'⟩ := hlift n (yonedaEquiv τ).1 x fun v => (hx v).trans (hmap v).symm
  refine ⟨⟨{ l := yonedaEquiv.symm σ, fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun s => ?_
    obtain ⟨s, hs⟩ := s
    obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective s
    have hg : (∂Δ[n].ι ≫ yonedaEquiv.symm σ).app d ⟨stdSimplex.objEquiv.symm g, hs⟩ =
        X.map g.op σ := yonedaEquiv_symm_app_objEquiv_symm σ g
    refine hg.trans (hinj d _ _ ?_ fun v => ?_)
    · exact (NatTrans.naturality_apply f g.op σ).trans
        ((congrArg (Y.map g.op) hσ).trans ((hmap g).trans (hsq ⟨_, hs⟩).symm))
    · exact (X.map_comp_apply g.op v.op σ).symm.trans ((hσ' (v ≫ g)).trans
        ((hx' (v ≫ g) (∂Δ[n].map v.op hs)).trans (NatTrans.naturality_apply b v.op ⟨_, hs⟩)))
  · refine (cancel_mono (InfinityCat.fullSubcomplex Y P).ι).1 ?_
    rw [Category.assoc, hf', yonedaEquiv_symm_comp, hσ]
    exact yonedaEquiv.symm_apply_eq.2 rfl

end Published3.Links.UniqueSimplices
