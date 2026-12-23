/-
The spaces of a disjoint union in the universal construction with linked bordisms.
-/
import Canon.Lemmas.Links2.Proofs.TQFT.LinkedBordismCategory
import Canon.Lemmas.Links2.Proofs.TQFT.UniversalSpace
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FieldTheory.Tensor
import Canon.Published2.UniversalConstruction.Tensor

/-!
# Linked bordisms side by side

For an invariant `θ` of closed linked bordisms the proofs attach a space to every surface. They put
the vectors of two surfaces side by side, and identify the space of the disjoint union with the
tensor product. These are the official maps of the universal construction for `θ` on the monoidal
category of linked bordisms.

* `Published2.Links.LinkedBordismJoin.spaceEquiv`: the spaces agree.
* `Published2.Links.LinkedBordismJoin.union_spaceEquiv`: the bilinear maps agree.
* `Published2.Links.LinkedBordismJoin.tensorEquiv_spaceEquiv`: the isomorphisms agree.
-/

open scoped Manifold ContDiff TensorProduct
open CategoryTheory MonoidalCategory

namespace Published2.Links.LinkedBordismJoin

open Canon UniversalConstruction LinkedSurface

section Classes

variable {k X Y X' Y' : Type*} [CommRing k] {z : X → Y → k} {z' : X' → Y' → k} {p : X → X'}
  {q : Y → Y'}

/-- If the values of states and tests only depend on classes of states and tests, then a vector of
the state space gives one of the state space of the classes. -/
noncomputable def classMap (hq : Function.Surjective q) (h : ∀ x y, z' (p x) (q y) = z x y) :
    Space z →ₗ[k] Space z' :=
  (kernel z).liftQ (Finsupp.linearCombination k fun x => vector z' (p x)) fun f hf => by
    refine eq_zero_of_forall_evaluate fun y' => ?_
    obtain ⟨y, rfl⟩ := hq y'
    refine Eq.trans ?_ ((Submodule.mem_iInf _).1 hf y)
    simp [Finsupp.linearCombination_apply, Finsupp.sum, h]

theorem classMap_vector (hq : Function.Surjective q) (h : ∀ x y, z' (p x) (q y) = z x y) (x : X) :
    classMap hq h (vector z x) = vector z' (p x) :=
  ((kernel z).liftQ_apply ..).trans (by simp)

/-- This map is an isomorphism. -/
theorem bijective_classMap (hp : Function.Surjective p) (hq : Function.Surjective q)
    (h : ∀ x y, z' (p x) (q y) = z x y) : Function.Bijective (classMap hq h) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun v hv => eq_zero_of_forall_evaluate fun y => ?_, ?_⟩
  · rw [show evaluate z y = evaluate z' (q y) ∘ₗ classMap hq h from
      hom_ext fun x => by simp [classMap_vector, h], LinearMap.comp_apply, hv, map_zero]
  · rw [← LinearMap.range_eq_top, ← Submodule.ker_mkQ (LinearMap.range _), LinearMap.ker_eq_top]
    refine hom_ext fun x' => (Submodule.Quotient.mk_eq_zero _).2 ?_
    obtain ⟨x, rfl⟩ := hp x'
    exact ⟨_, classMap_vector hq h x⟩

end Classes

variable {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}
  (hθ : ∀ {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty},
    W.IsEquivalent W' → θ W = θ W') {S S' : ExtendedSurface}

/-- The invariant of closed linked bordisms as a function on the endomorphisms of the unit. -/
noncomputable def closedInvariant : (𝟙_ LinkedSurface ⟶ 𝟙_ LinkedSurface) → ℂ :=
  Quotient.lift θ fun _ _ h => hθ h

/-- The state of a linked bordism from the empty surface. -/
noncomputable def stateMk (x : LinkedBordism ExtendedSurface.empty S) : 𝟙_ LinkedSurface ⟶ of S :=
  homMk x

/-- The test of a linked bordism to the empty surface. -/
noncomputable def testMk (y : LinkedBordism S ExtendedSurface.empty) : of S ⟶ 𝟙_ LinkedSurface :=
  homMk y

theorem stateMk_surjective : Function.Surjective (stateMk (S := S)) := homMk_surjective

theorem testMk_surjective : Function.Surjective (testMk (S := S)) := homMk_surjective

/-- The value of a state closed by a test is that of the composite of the linked bordisms. -/
theorem closedValue_stateMk (x : LinkedBordism ExtendedSurface.empty S)
    (y : LinkedBordism S ExtendedSurface.empty) :
    closedValue (closedInvariant hθ) (of S) (stateMk x) (testMk y) = θ (x.comp y) :=
  rfl

variable (S) in
/-- The space of a surface in the proofs is the official one. -/
noncomputable def spaceEquiv :
    bhmvSpace θ S ≃ₗ[ℂ] Space (closedValue (closedInvariant hθ) (of S)) :=
  (UniversalSpace.spaceEquiv (fun (y : LinkedBordism S ExtendedSurface.empty)
      (x : LinkedBordism ExtendedSurface.empty S) => θ (x.comp y))).trans
    (.ofBijective (classMap testMk_surjective (closedValue_stateMk hθ))
      (bijective_classMap stateMk_surjective testMk_surjective (closedValue_stateMk hθ)))

/-- The vectors of a bordism correspond. -/
theorem spaceEquiv_vector (x : LinkedBordism ExtendedSurface.empty S) :
    spaceEquiv hθ S (bhmvSpace.vector θ x) =
      vector (closedValue (closedInvariant hθ) (of S)) (stateMk x) :=
  classMap_vector testMk_surjective (closedValue_stateMk hθ) x

variable (S S') in
/-- The space of a disjoint union in the proofs is the official one. -/
noncomputable def sumEquiv : bhmvSpace θ (S.disjointUnion S') ≃ₗ[ℂ]
    Space (closedValue (closedInvariant hθ) (of S ⊗ of S')) :=
  spaceEquiv hθ (S.disjointUnion S')

/-- Two linked bordisms side by side in the proofs are two states side by side. -/
theorem sumEquiv_vector (x : LinkedBordism ExtendedSurface.empty S)
    (x' : LinkedBordism ExtendedSurface.empty S') :
    sumEquiv hθ S S' (bhmvSpace.vector θ (x.join x')) =
      vector (closedValue (closedInvariant hθ) (of S ⊗ of S'))
        (sideBySide (stateMk x) (stateMk x')) :=
  (spaceEquiv_vector hθ (x.join x')).trans (congrArg _ (Quotient.sound
    ((LinkedBordism.isEquivalent_cylinder_of_isEmpty
      (inferInstanceAs (IsEmpty ExtendedSurface.empty.surface.carrier))).comp (.refl _))))

/-- **The bilinear maps agree**: vectors put side by side in the proofs are the official disjoint
union of vectors, for all vectors of two surfaces. -/
theorem union_spaceEquiv (v : bhmvSpace θ S) (w : bhmvSpace θ S') :
    union (closedInvariant hθ) (of S) (of S') (spaceEquiv hθ S v ⊗ₜ spaceEquiv hθ S' w) =
      sumEquiv hθ S S' (bhmvSpace.joinMap hθ S S' v w) := by
  have h : ((TensorProduct.mk ℂ _ _).compl₁₂ (spaceEquiv hθ S).toLinearMap
      (spaceEquiv hθ S').toLinearMap).compr₂ (union (closedInvariant hθ) (of S) (of S')) =
      (bhmvSpace.joinMap hθ S S').compr₂ (sumEquiv hθ S S').toLinearMap := by
    refine bhmvSpace.hom_ext fun x => bhmvSpace.hom_ext fun x' => ?_
    simp only [LinearMap.compl₁₂_apply, LinearMap.compr₂_apply, bhmvSpace.joinMap_vector,
      LinearEquiv.coe_coe, spaceEquiv_vector, sumEquiv_vector, TensorProduct.mk_apply, union_tmul]
  exact LinearMap.congr_fun (LinearMap.congr_fun h v) w

variable (hmul : ∀ W V : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
  θ (W.comp V) = θ W * θ V)

include hmul in
/-- The invariant is multiplicative on the endomorphisms of the unit. -/
theorem closedInvariant_comp (f g : 𝟙_ LinkedSurface ⟶ 𝟙_ LinkedSurface) :
    closedInvariant hθ (f ≫ g) = closedInvariant hθ f * closedInvariant hθ g := by
  obtain ⟨W, rfl⟩ := Quotient.mk_surjective f
  obtain ⟨V, rfl⟩ := Quotient.mk_surjective g
  exact hmul W V

variable (hspan : ∀ P Q : ExtendedSurface,
  Submodule.span ℂ (Set.range fun z :
      LinkedBordism ExtendedSurface.empty P × LinkedBordism ExtendedSurface.empty Q =>
    bhmvSpace.vector θ (z.1.join z.2)) = ⊤)

include hspan in
/-- The vectors of bordisms side by side span the official space of a disjoint union. -/
theorem vector_mem_span (x'' : 𝟙_ LinkedSurface ⟶ of S ⊗ of S') :
    vector (closedValue (closedInvariant hθ) (of S ⊗ of S')) x'' ∈ Submodule.span ℂ
      {v | ∃ x x', vector (closedValue (closedInvariant hθ) (of S ⊗ of S')) (sideBySide x x') =
        v} := by
  have h := Submodule.mem_map_of_mem (f := (sumEquiv hθ S S').toLinearMap)
    ((hspan S S').ge (Submodule.mem_top (x := (sumEquiv hθ S S').symm (vector _ x''))))
  rw [Submodule.map_span, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨⟨x, x'⟩, rfl⟩, rfl⟩
  exact ⟨stateMk x, stateMk x', (sumEquiv_vector hθ x x').symm⟩

/-- **The isomorphisms agree**: the proofs identify the tensor product of the spaces of two surfaces
with the space of their disjoint union by the official isomorphism. -/
theorem tensorEquiv_spaceEquiv (t : bhmvSpace θ S ⊗[ℂ] bhmvSpace θ S') :
    tensorEquiv (closedInvariant_comp hθ hmul) (vector_mem_span hθ hspan)
        (TensorProduct.congr (spaceEquiv hθ S) (spaceEquiv hθ S') t) =
      sumEquiv hθ S S' (bhmvSpace.tensorEquiv hθ hmul hspan S S' t) := by
  induction t with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul v w => exact union_spaceEquiv hθ v w

end Published2.Links.LinkedBordismJoin
