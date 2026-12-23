/-
Pullbacks of right fibrations with a final vertex.
-/
import Canon.Lemmas.InfinityCat.CommaFinal
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.InfinityCat.StrictFinalColimit
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Pullbacks of right fibrations with a final vertex

A right fibration `p : E ⟶ B` with a strongly final vertex `x` of `E` is the over-category of `B`
at `p x` up to equivalence, and its pullback along `i : A ⟶ B` is the category of the objects of
`A` whose images lie over `p x` (compare Lurie, *Higher topos theory*, Proposition 4.4.4.5).

## Main results

* `InfinityCat.IsStronglyFinal.trivialFibrations_base`: the objects over a strongly final vertex
  are all objects, up to a trivial fibration.
* `InfinityCat.exists_isEquivalence_overObjects`: the pullback of a right fibration with a strongly
  final vertex.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {X A B E : SSet.{u}}

/-- A homotopy to a strongly final vertex, given on a simplicial subset, extends. -/
theorem IsStronglyFinal.exists_homotopy {x : E _⦋0⦌} (hx : IsStronglyFinal x) {T : SSet.{u}}
    (S : T.Subcomplex) (G : (S : SSet.{u}) ⊗ Δ[1] ⟶ E) (w : T ⟶ E) (h₀ : ι₀ ≫ G = S.ι ≫ w)
    (h₁ : ι₁ ≫ G = SSet.const x) :
    ∃ K : T ⊗ Δ[1] ⟶ E, (S.ι ▷ Δ[1]) ≫ K = G ∧ ι₀ ≫ K = w ∧ ι₁ ≫ K = SSet.const x := by
  obtain ⟨f, hf₀, hf₁, hfS⟩ := exists_glueEnds S G w (SSet.const x) h₀
    (by rw [h₁, comp_const])
  let W : (T ⊗ Δ[1]).Subcomplex := S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  obtain ⟨K, hK, -⟩ := IsFinalOver.exists_extension W
    (fun b => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [boundary_obj_eq_univ]))) f
    (stdSimplex.isTerminalObj₀.from _) (π := stdSimplex.isTerminalObj₀.from E)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) fun m b _ hb k σ τ hσ hlast => by
      have hb' : b.2 ∉ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋m + 1⦌) := fun h =>
        hb ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h))
      obtain ⟨j, hj⟩ := not_not.1 hb' 1
      have h1 : b.2 (Fin.last (m + 1)) = 1 := le_antisymm (Fin.le_last _)
        (hj ▸ stdSimplex.monotone_apply b.2 (Fin.le_last j))
      refine hx.isFinalOver_point k σ τ hσ (hlast.trans ((hf₁ _ _ ?_).trans
        (SSet.const_app_vertex x _)))
      exact SSet.stdSimplex.ext _ _ fun i => by
        fin_cases i
        exact h1
  have hend : ∀ (d : SimplexCategoryᵒᵖ) (t : T.obj d) (i : Fin 2),
      (t, endSimplex d i) ∈ W.obj d := fun d t i =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  refine ⟨K, ?_, ?_, ?_⟩
  · ext d ⟨s, t⟩
    exact (congrArg (fun φ => φ.app d ⟨(s.1, t),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr s.2)⟩) hK).trans (hfS d _ s.2)
  · ext d t
    exact (congrArg (fun φ => φ.app d ⟨(t, endSimplex d 0), hend d t 0⟩) hK).trans (hf₀ d _ rfl)
  · ext d t
    exact (congrArg (fun φ => φ.app d ⟨(t, endSimplex d 1), hend d t 1⟩) hK).trans (hf₁ d _ rfl)

/-- The projection from the objects over a strongly final vertex is a trivial fibration. -/
theorem IsStronglyFinal.trivialFibrations_base {x : E _⦋0⦌} (hx : IsStronglyFinal x)
    (j : X ⟶ E) : trivialFibrations (overObjects.base j x) := by
  unfold SSet.trivialFibrations
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {σ w} sq => ?_⟩
  obtain ⟨K, hK, hK₀, hK₁⟩ := hx.exists_homotopy (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex)
    (overObjects.homotopy σ) (w ≫ j)
    (by rw [overObjects.ι₀_homotopy, sq.w, Category.assoc]) (overObjects.ι₁_homotopy σ)
  exact ⟨⟨⟨overObjects.mk w K hK₀ hK₁, overObjects.hom_ext
    (by rw [Category.assoc, overObjects.mk_base, sq.w])
    (by rw [overObjects.homotopy_comp, overObjects.homotopy_mk, hK]), overObjects.mk_base _ _ _ _⟩⟩⟩

variable {p' : X ⟶ A} {j : X ⟶ E} {i : A ⟶ B} {p : E ⟶ B}

/-- The images of the objects of a pullback over a vertex. -/
def overObjectsMap (w : p' ≫ i = j ≫ p) (x : E _⦋0⦌) :
    overObjects j x ⟶ overObjects i (p.app _ x) :=
  overObjects.mk (overObjects.base j x ≫ p') (overObjects.homotopy (𝟙 _) ≫ p)
    (by rw [← Category.assoc, overObjects.ι₀_homotopy, Category.id_comp, Category.assoc,
      Category.assoc, w])
    (by rw [← Category.assoc, overObjects.ι₁_homotopy, const_comp])

/-- The map lies over the projection of the pullback. -/
theorem overObjectsMap_base (w : p' ≫ i = j ≫ p) (x : E _⦋0⦌) :
    overObjectsMap w x ≫ overObjects.base i (p.app _ x) = overObjects.base j x ≫ p' :=
  overObjects.mk_base _ _ _ _

/-- The objects of a pullback of a right fibration over a vertex are the objects over its image. -/
theorem trivialFibrations_overObjectsMap (h : IsPullback p' j i p) (hp : IsRightFibration p)
    (x : E _⦋0⦌) : trivialFibrations (overObjectsMap h.w x) := by
  unfold SSet.trivialFibrations
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {σ w} sq => ?_⟩
  have hσ : overObjects.homotopy σ ≫ p = (∂Δ[m].ι ▷ Δ[1]) ≫ overObjects.homotopy w := by
    rw [← overObjects.homotopy_comp, ← sq.w, overObjects.homotopy_comp, overObjectsMap,
      overObjects.homotopy_mk, ← Category.assoc, ← overObjects.homotopy_comp, Category.comp_id]
  obtain ⟨L, hL, hLσ, hL₁⟩ := exists_homotopy_lift hp ∂Δ[m].ι (overObjects.homotopy w)
    (overObjects.homotopy σ) (SSet.const x) hσ
    (by rw [const_comp, overObjects.ι₁_homotopy]) (by rw [comp_const, overObjects.ι₁_homotopy])
  let a := h.lift (w ≫ overObjects.base i _) (ι₀ ≫ L)
    (by rw [Category.assoc ι₀, hL, overObjects.ι₀_homotopy])
  have ha : a ≫ p' = w ≫ overObjects.base i _ := h.lift_fst _ _ _
  have haj : a ≫ j = ι₀ ≫ L := h.lift_snd _ _ _
  refine ⟨⟨⟨overObjects.mk a L haj.symm hL₁, overObjects.hom_ext ?_ ?_,
    overObjects.hom_ext ?_ ?_⟩⟩⟩
  · rw [Category.assoc, overObjects.mk_base]
    refine h.hom_ext ?_ ?_
    · rw [Category.assoc, ha, ← Category.assoc, ← sq.w, Category.assoc, overObjectsMap_base,
        Category.assoc]
    · rw [Category.assoc, haj, ← ι₀_comp_assoc, hLσ, overObjects.ι₀_homotopy]
  · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, hLσ]
  · rw [Category.assoc, overObjectsMap_base, ← Category.assoc, overObjects.mk_base, ha]
  · rw [overObjects.homotopy_comp, overObjectsMap, overObjects.homotopy_mk, ← Category.assoc,
      ← overObjects.homotopy_comp, Category.comp_id, overObjects.homotopy_mk, hL]

/-- The pullback of a right fibration with a strongly final vertex is equivalent to the category of
objects over the image of that vertex. -/
theorem exists_isEquivalence_overObjects [Quasicategory X] (h : IsPullback p' j i p)
    (hp : IsRightFibration p) {x : E _⦋0⦌} (hx : IsStronglyFinal x) :
    ∃ T : X ⟶ overObjects i (p.app _ x),
      IsEquivalence T ∧ T ≫ overObjects.base i (p.app _ x) = p' :=
  ⟨spanMap (hx.trivialFibrations_base j) (overObjectsMap h.w x),
    isEquivalence_spanMap _ (trivialFibrations_overObjectsMap h hp x), by
      rw [spanMap, Category.assoc, overObjectsMap_base, trivialFibrationSection_comp_assoc]⟩

end InfinityCat
