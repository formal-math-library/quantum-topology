import Canon.Lemmas.Alexander.FoxCrowell
import Canon.Published.Alexander.FoxCrowellPresentation

/-!
# Two forms of the Fox–Crowell presentation

The Fox–Crowell presentation of the Alexander module of a group `G`, with a homomorphism `φ` onto
the infinite cyclic group, starts from a presentation `⟨x | r⟩` of `G` with finitely many
generators. It is in the library twice.

* `Alexander.Module.presentationEquiv` has the presentation as a surjection `π` of the free group
  onto `G` whose kernel is the normal closure of the relators. The free module consists of the
  functions on the set of generators.
* `Published.Alexander.foxCrowellPresentation` has the presentation as an isomorphism `e` of the
  presented group with `G`. The free module consists of the finitely supported functions, its
  quotient is taken in two steps, with the derived module between them, and the isomorphism goes
  from the quotient to the Alexander module.

## Main definitions

* `Published.Links.FoxCrowell.presentedEquiv`: the isomorphism `e` that belongs to `π`.
* `Published.Links.FoxCrowell.quotientEquiv`: the isomorphism of the two quotients of the free
  modules that is the identity on rows.

## Main results

* `Published.Links.FoxCrowell.presentedEquiv_comp`: every isomorphism `e` belongs to one `π`.
* `Published.Links.FoxCrowell.presentationEquiv`: the two isomorphisms are inverse to each other.
-/

noncomputable section

open LaurentPolynomial

namespace Published.Links.FoxCrowell

variable {α ι G : Type*} [Group G] (r : ι → FreeGroup α) (π : FreeGroup α →* G)
  (hπ : Function.Surjective π) (hker : π.ker = Subgroup.normalClosure (Set.range r))

/-- The isomorphism of the presented group with `G` that a surjection `π` of the free group onto `G`
induces, when the kernel of `π` is the normal closure of the relators. -/
def presentedEquiv : PresentedGroup (Set.range r) ≃* G :=
  (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective π hπ)

/-- The isomorphism `presentedEquiv` sends the class of a word to the value of the word in `G`. -/
theorem presentedEquiv_mk (v : FreeGroup α) :
    presentedEquiv r π hπ hker (PresentedGroup.mk (Set.range r) v) = π v :=
  rfl

/-- Every isomorphism of the presented group with `G` is the isomorphism `presentedEquiv` of a
surjection of the free group onto `G`, which is its composite with the projection. -/
theorem presentedEquiv_comp (e : PresentedGroup (Set.range r) ≃* G) :
    presentedEquiv r (e.toMonoidHom.comp (PresentedGroup.mk (Set.range r)))
      (Alexander.surjective_comp_presentedGroup_mk _ e)
      (Alexander.ker_comp_presentedGroup_mk _ e) = e := by
  ext x
  obtain ⟨v, rfl⟩ := PresentedGroup.mk_surjective _ x
  exact presentedEquiv_mk _ _ _ _ v

variable [DecidableEq α] [Fintype α] (φ : G →* Multiplicative ℤ) (w : FreeGroup α)

/-- The rows of the Alexander matrix and the row of `w` generate the relations
`Alexander.relSubmodule`, when finitely supported functions on the finite set of generators are read
as functions. -/
theorem map_span_row_sup : (Submodule.span ℤ[T;T⁻¹]
      (Set.range fun i => Alexander.wordRow r (presentedEquiv r π hπ hker) φ (r i)) ⊔
        Submodule.span ℤ[T;T⁻¹] {Alexander.wordRow r (presentedEquiv r π hπ hker) φ w}).map
      (Finsupp.linearEquivFunOnFinite ℤ[T;T⁻¹] ℤ[T;T⁻¹] α).toLinearMap =
      _root_.Alexander.relSubmodule r π φ w := by
  rw [← Submodule.span_union, Set.union_singleton, Submodule.map_span, Set.image_insert_eq,
    ← Set.range_comp, _root_.Alexander.relSubmodule]
  congr 1
  ext c
  rw [Set.mem_insert_iff, Set.mem_range, Set.mem_range, Option.exists]
  refine or_congr eq_comm (exists_congr fun i => ?_)
  rfl

/-- The isomorphism of the quotient of the derived module by `d w` with the quotient of the free
module on the generators, which reads finitely supported functions as functions. -/
def quotientEquiv :
    (Alexander.DerivedModule r (presentedEquiv r π hπ hker) φ ⧸ Submodule.span ℤ[T;T⁻¹]
      {Alexander.DerivedModule.d r (presentedEquiv r π hπ hker) φ w}) ≃ₗ[ℤ[T;T⁻¹]]
        (α → ℤ[T;T⁻¹]) ⧸ _root_.Alexander.relSubmodule r π φ w :=
  (Submodule.quotEquivOfEq _ ((Submodule.span ℤ[T;T⁻¹]
      {Alexander.wordRow r (presentedEquiv r π hπ hker) φ w}).map (Submodule.mkQ _)) <| by
    rw [Submodule.map_span, Set.image_singleton]
    rfl).trans <| (Submodule.quotientQuotientEquivQuotientSup _ _).trans <|
  Submodule.Quotient.equiv _ _ (Finsupp.linearEquivFunOnFinite ℤ[T;T⁻¹] ℤ[T;T⁻¹] α) <| by
    rw [← map_span_row_sup r π hπ hker φ w,
      funext (Alexander.matrix_row r (presentedEquiv r π hπ hker) φ)]

/-- The isomorphism `quotientEquiv` sends the class of a row to the class of the same row. -/
theorem quotientEquiv_mk (c : α →₀ ℤ[T;T⁻¹]) :
    quotientEquiv r π hπ hker φ w (Submodule.Quotient.mk (Submodule.Quotient.mk c)) =
      Submodule.Quotient.mk ⇑c :=
  rfl

/-- **The two forms of the Fox–Crowell presentation are inverse to each other.** The isomorphism
`Alexander.Module.presentationEquiv` of the Alexander module with the quotient of the free module
by the relations is the inverse of the isomorphism `Published.Alexander.foxCrowellPresentation`. -/
theorem presentationEquiv (hφ : Function.Surjective φ) (hw : φ (π w) = Multiplicative.ofAdd 1) :
    _root_.Alexander.Module.presentationEquiv r π φ w hπ hker hφ hw =
      (Alexander.foxCrowellPresentation r (presentedEquiv r π hπ hker) φ hφ w hw).symm.trans
        (quotientEquiv r π hπ hker φ w) := by
  refine LinearEquiv.toLinearMap_injective (_root_.Alexander.Module.linearMap_ext φ hφ fun k => ?_)
  obtain ⟨k, hk⟩ := k
  obtain ⟨v, rfl⟩ := hπ k
  have hv : Alexander.kernelWord r (presentedEquiv r π hπ hker) φ w hw v = ⟨π v, hk⟩ := by
    ext
    simp only [Alexander.kernelWord, presentedEquiv_mk, MonoidHom.mem_ker.1 hk, toAdd_one, neg_zero,
      zpow_zero, mul_one]
  have h : (Alexander.foxCrowellPresentation r (presentedEquiv r π hπ hker) φ hφ w hw).symm
      (_root_.Alexander.Module.mk φ hφ ⟨π v, hk⟩) =
        Submodule.Quotient.mk (Alexander.DerivedModule.d r (presentedEquiv r π hπ hker) φ v) := by
    rw [LinearEquiv.symm_apply_eq, ← hv]
    exact (Alexander.foxCrowellMap_d r (presentedEquiv r π hπ hker) φ hφ w hw v).symm
  exact (_root_.Alexander.moduleToQuot_mk r π φ w hπ hker hφ v hk).trans
    (congrArg (quotientEquiv r π hπ hker φ w) h).symm

end Published.Links.FoxCrowell
