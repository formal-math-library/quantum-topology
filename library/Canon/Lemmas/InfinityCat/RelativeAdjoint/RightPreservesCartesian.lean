import Canon.Lemmas.InfinityCat.CartesianEdgeOp
import Canon.Lemmas.InfinityCat.CartesianOpposite
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.RelativeAdjoint.LeftAdjunctionOver
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FibreRestriction
import Canon.Lemmas.InfinityCat.RelativeAdjoint.RightAdjunction
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Transport

/-!
# Relative right adjoints preserve Cartesian edges

Let `F : M ⟶ N` be a map over `S` and `σ` a section of the vertical arrows out of values of `F`
with final values, so that `σ ≫ π₀` is a right adjoint of `F` relative to `S`.  It carries
Cartesian edges to Cartesian edges (Lurie, *Higher algebra*, Proposition 7.3.2.6): the opposite
of the vertical arrows out of values of `F` are the vertical arrows into values of the opposite
map, and final vertices become initial ones, so this is the statement for left adjoints.

## Main results

* `InfinityCat.vertArrows.exists_iso_op`: the opposite of the vertical arrows.
* `InfinityCat.IsFinalOver.isInitialOver_op`: final vertices become initial.
* `InfinityCat.vertArrows.isCoCartesianEdge_op_source`: Cartesian edges go to Cartesian edges.
* `InfinityCat.exists_adjunction_preserving_cartesian`: right adjoints from the fibres.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The opposite of the end `0` is the end `1`. -/
theorem endIncl_one_opEndCylinder (K : SSet.{u}) :
    endIncl 1 K.op ≫ opEndCylinder K = opFunctor.map (endIncl 0 K) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_
  refine congrArg opObjEquiv.symm (Prod.ext ?_ rfl)
  exact asOrderHom_injective fun l => rfl

/-- The opposite cylinder forgets to the opposite of the base. -/
theorem opEndCylinder_snd (K : SSet.{u}) :
    opEndCylinder K ≫ opFunctor.map (snd Δ[1] K) = snd Δ[1] K.op := rfl

/-- A vertex that is final over a map is initial over its opposite. -/
theorem IsFinalOver.isInitialOver_op {Z Y : SSet.{u}} {π : Z ⟶ Y} {z : Z _⦋0⦌}
    (hz : IsFinalOver π z) :
    IsInitialOver (opFunctor.map π) (opObjEquiv.symm z) := by
  intro n σ τ hστ hσ
  obtain ⟨L, hL, hLπ⟩ := hz n (boundaryReverse σ ≫ opFunctorCompOpFunctorIso.hom.app Z)
    (simplexReverse τ ≫ opFunctorCompOpFunctorIso.hom.app Y)
    (by
      rw [← Category.assoc (∂Δ[n + 1].ι), boundary_ι_comp_simplexReverse, ← hστ]
      rfl)
    (by
      change opObjEquiv (opObjEquiv ((boundaryReverse σ).app _ (boundaryVertex n _))) = z
      rw [boundaryReverse_app_vertex, Fin.rev_last, hσ]
      rfl)
  refine ⟨simplexReverse L, ?_, ?_⟩
  · rw [boundary_ι_comp_simplexReverse, hL]
    ext m x
    refine congrArg (σ.app m) (Subtype.ext ?_)
    exact (congrArg stdSimplex.objEquiv.symm (SimplexCategory.rev_map_rev_map _)).trans
      (stdSimplex.objEquiv.symm_apply_apply _)
  · have e : simplexReverse L ≫ opFunctor.map π = simplexReverse (L ≫ π) := rfl
    rw [e, hLπ]
    ext m x
    refine congrArg (τ.app m) ?_
    exact (congrArg stdSimplex.objEquiv.symm (SimplexCategory.rev_map_rev_map _)).trans
      (stdSimplex.objEquiv.symm_apply_apply _)

namespace vertArrows

variable {M N S : SSet.{u}} {q : N ⟶ S} {F : M ⟶ N}

/-- The opposite of the vertical arrows out of values of `F` are the vertical arrows into
values of its opposite. -/
theorem exists_iso_op :
    ∃ Φ : (vertArrows q F (𝟙 N)).op ≅
        vertArrows (opFunctor.map q) (𝟙 N.op) (opFunctor.map F),
      Φ.hom ≫ π₀ (opFunctor.map q) (𝟙 N.op) (opFunctor.map F) =
        opFunctor.map (π₁ q F (𝟙 N)) ∧
      Φ.hom ≫ π₁ (opFunctor.map q) (𝟙 N.op) (opFunctor.map F) =
        opFunctor.map (π₀ q F (𝟙 N)) := by
  have : opFunctor.{u}.Full := opEquivalence.full_functor
  have : opFunctor.{u}.Faithful := opEquivalence.faithful_functor
  obtain ⟨φ, hφ₀, hφ₁, hφa⟩ := exists_lift (q := opFunctor.map q) (f₀ := 𝟙 N.op)
    (f₁ := opFunctor.map F) (opFunctor.map (π₁ q F (𝟙 N))) (opFunctor.map (π₀ q F (𝟙 N)))
    (opEndCylinder _ ≫ opFunctor.map (arrow (𝟙 (vertArrows q F (𝟙 N)))))
    (by
      rw [reassoc_of% endIncl_zero_opEndCylinder, ← Functor.map_comp, endIncl_one_arrow,
        Category.id_comp, Category.comp_id, Category.comp_id])
    (by
      rw [reassoc_of% endIncl_one_opEndCylinder, ← Functor.map_comp, endIncl_zero_arrow,
        Category.id_comp, Functor.map_comp])
    (by
      rw [Category.assoc, ← Functor.map_comp, arrow_comp_proj, Category.id_comp,
        Functor.map_comp, reassoc_of% opEndCylinder_snd, Category.id_comp, ← Functor.map_comp,
        show π₁ q F (𝟙 N) ≫ q = π₀ q F (𝟙 N) ≫ F ≫ q by
          simpa using π₁_comp_eq (q := q) (f₀ := F) (f₁ := 𝟙 N)])
  -- maps into the vertical arrows and their opposites
  have harr : ∀ {A : SSet.{u}} (m : A ⟶ vertArrows q F (𝟙 N)),
      arrow (opFunctor.map m ≫ φ) = opEndCylinder A ≫ opFunctor.map (arrow m) := fun m => by
    rw [arrow_comp, hφa, reassoc_of% opEndCylinder_naturality, ← Functor.map_comp, ← arrow_comp,
      Category.comp_id]
  have hinj : ∀ {A : SSet.{u}} {m m' : A ⟶ vertArrows q F (𝟙 N)},
      opFunctor.map m ≫ φ = opFunctor.map m' ≫ φ → m = m' := fun {A m m'} h => by
    refine hom_ext (opFunctor.map_injective ?_) (opFunctor.map_injective ?_)
      (opFunctor.map_injective ((cancel_epi (opEndCylinder A)).1 ?_))
    · rw [Functor.map_comp, Functor.map_comp, ← hφ₁, reassoc_of% h]
    · rw [Functor.map_comp, Functor.map_comp, ← hφ₀, reassoc_of% h]
    · rw [← harr, ← harr, h]
  let Z' := vertArrows (opFunctor.map q) (𝟙 N.op) (opFunctor.map F)
  let ω : Z'.op.op ≅ Z' := opFunctorCompOpFunctorIso.app Z'
  obtain ⟨x₀, hx₀⟩ := opFunctor.map_surjective
    (ω.hom ≫ π₁ (opFunctor.map q) (𝟙 N.op) (opFunctor.map F))
  obtain ⟨x₁, hx₁⟩ := opFunctor.map_surjective
    (ω.hom ≫ π₀ (opFunctor.map q) (𝟙 N.op) (opFunctor.map F))
  obtain ⟨H, hH⟩ := opFunctor.map_surjective
    (inv (opEndCylinder Z'.op) ≫ arrow ω.hom)
  obtain ⟨m, hm₀, hm₁, hma⟩ := exists_lift (q := q) (f₀ := F) (f₁ := 𝟙 N) x₀ x₁ H
    (opFunctor.map_injective (by
      rw [Functor.map_comp, ← endIncl_one_opEndCylinder, Category.assoc, hH,
        IsIso.hom_inv_id_assoc, endIncl_one_arrow, Functor.map_comp, hx₀, Category.assoc]))
    (opFunctor.map_injective (by
      rw [Functor.map_comp, ← endIncl_zero_opEndCylinder, Category.assoc, hH,
        IsIso.hom_inv_id_assoc, endIncl_zero_arrow, Functor.map_comp, hx₁, Category.assoc,
        CategoryTheory.Functor.map_id]))
    (opFunctor.map_injective (by
      rw [← cancel_epi (opEndCylinder Z'.op), Functor.map_comp, hH, Category.assoc,
        IsIso.hom_inv_id_assoc, arrow_comp_proj, Functor.map_comp, reassoc_of% opEndCylinder_snd,
        Functor.map_comp, hx₀, ← π₁_comp_proj, Functor.map_comp]
      simp only [Category.assoc]))
  have hmω : opFunctor.map m ≫ φ = ω.hom := by
    refine hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hφ₀, ← Functor.map_comp, hm₁, hx₁]
    · rw [Category.assoc, hφ₁, ← Functor.map_comp, hm₀, hx₀]
    · rw [harr, hma, hH, IsIso.hom_inv_id_assoc]
  refine ⟨⟨φ, ω.inv ≫ opFunctor.map m, ?_, ?_⟩, hφ₀, hφ₁⟩
  · obtain ⟨e, he⟩ := opFunctor.map_surjective (φ ≫ ω.inv ≫ opFunctor.map m)
    have he₁ : e = 𝟙 _ := hinj (by
      rw [he, Category.assoc, Category.assoc, hmω, Iso.inv_hom_id, Category.comp_id,
        CategoryTheory.Functor.map_id]
      exact (Category.id_comp φ).symm)
    rw [← he, he₁, CategoryTheory.Functor.map_id]
  · rw [Category.assoc, hmω, Iso.inv_hom_id]

/-- **A right adjoint over the base preserves Cartesian edges**: the source of a section of the
vertical arrows out of values of `F` with final values carries them to Cartesian edges. -/
theorem isCoCartesianEdge_op_source [Quasicategory S] [InnerFibration q]
    (σ : N ⟶ vertArrows q F (𝟙 N)) (hσ : σ ≫ π₁ q F (𝟙 N) = 𝟙 N)
    (hfin : ∀ n, IsFinalOver (π₁ q F (𝟙 N)) (σ.app _ n)) {e : N _⦋1⦌}
    (he : IsCoCartesianEdge (opFunctor.map q) (opObjEquiv.symm e)) :
    IsCoCartesianEdge (opFunctor.map (F ≫ q))
      (opObjEquiv.symm ((σ ≫ π₀ q F (𝟙 N)).app _ e)) := by
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  have : InnerFibration (opFunctor.map q) := SSet.JoyalHorn.innerFibration_op
  obtain ⟨Φ, hΦ₀, hΦ₁⟩ := exists_iso_op (q := q) (F := F)
  have hinit : ∀ n : N.op _⦋0⦌, IsInitialOver (π₀ (opFunctor.map q) (𝟙 N.op) (opFunctor.map F))
      ((opFunctor.map σ ≫ Φ.hom).app _ n) := fun n => by
    obtain ⟨n, rfl⟩ := opObjEquiv.symm.surjective n
    intro k σ' τ hστ h0
    have hinv : Φ.inv ≫ opFunctor.map (π₁ q F (𝟙 N)) =
        π₀ (opFunctor.map q) (𝟙 N.op) (opFunctor.map F) := by rw [← hΦ₀, Iso.inv_hom_id_assoc]
    obtain ⟨l, hl, hlπ⟩ := (hfin n).isInitialOver_op k (σ' ≫ Φ.inv) τ
      (by rw [Category.assoc, hinv, hστ])
      (by
        rw [NatTrans.comp_app_apply, h0, ← NatTrans.comp_app_apply, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]
        rfl)
    exact ⟨l ≫ Φ.hom, by rw [reassoc_of% hl, Iso.inv_hom_id, Category.comp_id],
      by rw [Category.assoc, hΦ₀, hlπ]⟩
  have h := isCoCartesianEdge_target (opFunctor.map σ ≫ Φ.hom)
    (by rw [Category.assoc, hΦ₀, ← Functor.map_comp, hσ, CategoryTheory.Functor.map_id])
    hinit he
  rwa [Category.assoc, hΦ₁, ← Functor.map_comp, ← Functor.map_comp] at h

end vertArrows

open vertArrows in
/-- **A right adjoint from the fibres preserves Cartesian edges**; it restricts to right adjoints
on the fibres. -/
theorem exists_adjunction_preserving_cartesian {M N : SSet.QCat.{u}} {S : SSet.{u}}
    [Quasicategory S] (F : M ⟶ N) {p : M.obj ⟶ S} {q : N.obj ⟶ S} (hFq : F.hom ≫ q = p)
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (hF : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge q (F.hom.app _ e))
    (hfib : ∀ s, ∃ (_ : Quasicategory (fibre p s : SSet.{u}))
      (_ : Quasicategory (fibre q s : SSet.{u}))
      (G : (⟨(fibre q s : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(fibre p s : SSet.{u}), inferInstance⟩),
      Nonempty (Adjunction (ObjectProperty.homMk (fibreMap F.hom hFq s)) G)) :
    ∃ (G : N ⟶ M) (hG : G.hom ≫ p = q) (adj : InfinityCat.Adjunction F G),
      adj.unit ≫ p = fst _ _ ≫ p ∧ adj.counit ≫ q = fst _ _ ≫ q ∧
      (∀ e, SSet.IsCartesianEdge q e → SSet.IsCartesianEdge p (G.hom.app _ e)) ∧
      ∀ s (_ : Quasicategory (fibre p s : SSet.{u})) (_ : Quasicategory (fibre q s : SSet.{u})),
        Nonempty (Adjunction
          (ObjectProperty.homMk (fibreMap F.hom hFq s) :
            (⟨(fibre p s : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
              ⟨(fibre q s : SSet.{u}), inferInstance⟩)
          (ObjectProperty.homMk (fibreMap G.hom hG s))) := by
  subst hFq
  have := hq.1
  obtain ⟨σ, hσ, hfin⟩ := exists_section_of_fibres hq hp hF hfib
  obtain ⟨η, η₀, η₁, ηp, ⟨t, tq, t₂, t₀, t₁⟩, τ, τq, τ₂, τ₀, τ₁⟩ :=
    exists_unit_of_isFinalOver σ hσ hfin
  let adj : InfinityCat.Adjunction F (ObjectProperty.homMk (σ ≫ π₀ q F.hom (𝟙 N.obj))) :=
    { unit := η
      counit := counit σ
      ι₀_unit := η₀
      ι₁_unit := η₁
      ι₀_counit := ι₀_counit σ
      ι₁_counit := ι₁_counit hσ
      left_triangle := ⟨t, t₂, t₀, t₁⟩
      right_triangle := ⟨τ, τ₂, τ₀, τ₁⟩ }
  exact ⟨_, source_comp_proj hσ, adj, ηp, counit_comp_proj hσ,
    fun e he => isCartesianEdge_of_isCoCartesianEdge_op
      (isCoCartesianEdge_op_source σ hσ hfin (isCoCartesianEdge_op_of_isCartesianEdge he)),
    fun s _ _ => nonempty_adjunction_fibreMap rfl (source_comp_proj hσ) adj ηp
      (counit_comp_proj hσ) ⟨t, tq, t₂, t₀, t₁⟩ ⟨τ, τq, τ₂, τ₀, τ₁⟩ s⟩

end InfinityCat
