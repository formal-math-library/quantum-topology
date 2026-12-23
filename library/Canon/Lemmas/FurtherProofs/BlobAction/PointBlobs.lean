/-
Blob complexes of manifolds of dimension 0.
-/
import Canon.Lemmas.StatementNotions.PLFields.Operations
import Canon.Lemmas.StatementNotions.PLTopology.DecompositionParts
import Canon.StatementNotions.FinsetFunctor
import Canon.StatementNotions.SignedTuples
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The blob complex in dimension 0

A compact manifold `X` of dimension `0` is a finite set of points, and a ball is one point.  So a
blob diagram consists of some points of `X`, the blobs, a field on the other points, and a local
relation on each blob.  Forgetting a blob glues its local relation to the field.

## Main definitions

* `FurtherProofs.BlobAction.PointRelations S K`: local relations for `0`-dimensional fields.
* `FurtherProofs.BlobAction.PointRelations.Labels U Q`: the diagrams with set `Q` of blobs.
* `FurtherProofs.BlobAction.PointRelations.forget U ha hQ`: forgetting a blob.
* `FurtherProofs.BlobAction.PointRelations.blobComplex U X`: the blob complex of `X`.
-/

open Set Function PLBlob Opposite
open scoped TensorProduct

universe w

noncomputable section

namespace FurtherProofs.BlobAction

/-! ### Tensor products over finite sets -/

section Tensor

variable {K : Type w} [CommRing K] {β : Type} {M : β → Type w} [∀ b, AddCommMonoid (M b)]
  [∀ b, Module K (M b)] {P Q : Finset β} {a : β} (ha : a ∉ P) (hQ : ∀ b, b ∈ Q ↔ b = a ∨ b ∈ P)

/-- The factor at `a` of a tensor product over `Q` is split off; the others form the set `P`. -/
def splitTensor : (⨂[K] q : Q, M q) →ₗ[K] M a ⊗[K] (⨂[K] p : P, M p) := by
  classical
  let f (p : P) : Q := ⟨p, (hQ p).2 (.inr p.2)⟩
  have hf : Injective f := fun p p' h => Subtype.ext congr(($h).1)
  have hfa (p : P) : f p ≠ ⟨a, (hQ a).2 (.inl rfl)⟩ := fun h => ha ((Subtype.mk.inj h) ▸ p.2)
  exact PiTensorProduct.lift
    { toFun u := u ⟨a, (hQ a).2 (.inl rfl)⟩ ⊗ₜ[K] PiTensorProduct.tprod K fun p : P => u (f p)
      map_update_add' u q x y := by
        obtain ⟨q, hq⟩ := q
        obtain rfl | hqP := (hQ q).1 hq
        · have h (z) := update_comp_eq_of_forall_ne' u z hfa
          simp only [update_self]
          rw [h, h, h, TensorProduct.add_tmul]
        · have h (z) := update_comp_eq_of_injective' u hf ⟨q, hqP⟩ z
          have h' (z) := update_of_ne (hfa ⟨q, hqP⟩).symm z u
          rw [h', h', h', h, h, h, MultilinearMap.map_update_add, TensorProduct.tmul_add]
      map_update_smul' u q c x := by
        obtain ⟨q, hq⟩ := q
        obtain rfl | hqP := (hQ q).1 hq
        · have h (z) := update_comp_eq_of_forall_ne' u z hfa
          simp only [update_self]
          rw [h, h, TensorProduct.smul_tmul']
        · have h (z) := update_comp_eq_of_injective' u hf ⟨q, hqP⟩ z
          have h' (z) := update_of_ne (hfa ⟨q, hqP⟩).symm z u
          rw [h', h', h, h, MultilinearMap.map_update_smul, TensorProduct.tmul_smul] }

theorem splitTensor_tprod (u : ∀ q : Q, M q) :
    splitTensor (K := K) ha hQ (PiTensorProduct.tprod K u) = u ⟨a, (hQ a).2 (.inl rfl)⟩ ⊗ₜ[K]
      PiTensorProduct.tprod K fun p : P => u ⟨p, (hQ p).2 (.inr p.2)⟩ :=
  PiTensorProduct.lift.tprod _

end Tensor

/-! ### Sets of points of a manifold of dimension 0 -/

section Points

variable {X Z : Manifold 0}

/-- The points of `X` in the set `A`, as a manifold. -/
def points (A : Set X) : Manifold 0 where
  ambientDim := X.ambientDim
  carrier := Subtype.val '' A
  isCompact := by
    have := PLTopology.discreteTopology_zero X
    exact (isClosed_discrete A).isCompact.image continuous_subtype_val
  isLocallyCube := by
    have := PLTopology.discreteTopology_zero X
    rintro _ ⟨x, hx, rfl⟩
    refine PLTopology.isLocallyCube_of_sameGerm (PLTopology.sameGerm_of_eventually
      (mem_image_of_mem _ hx) ?_) (X.isLocallyCube x x.2)
    filter_upwards [eventually_nhdsWithin_iff.1 (mem_nhds_subtype_iff_nhdsWithin.1
      ((isOpen_discrete A).mem_nhds hx))] with z hz
    exact ⟨fun h => hz h, fun ⟨h, _, e⟩ => e ▸ h.2⟩

theorem mem_points {A : Set X} (x : X) : x.1 ∈ (points A).carrier ↔ x ∈ A :=
  Subtype.val_injective.mem_set_image

/-- The inclusion of a set of points in a larger one. -/
def pointsIncl {A B : Set X} (h : A ⊆ B) : points A → points B := fun x => ⟨x.1, image_mono h x.2⟩

theorem isPL_pointsIncl {A B : Set X} (h : A ⊆ B) : IsPL (pointsIncl h) :=
  isPL_inclusion (P := (points A).carrier) (Q := (points B).carrier) (image_mono h)

theorem pointsIncl_injective {A B : Set X} (h : A ⊆ B) : Injective (pointsIncl h) :=
  fun _ _ h => Subtype.ext congr(($h).1)

/-- The restriction of a homeomorphism to corresponding sets of points. -/
def pointsHomeo (e : X.Homeo Z) {A : Set X} {B : Set Z} (h : ∀ x, x ∈ A ↔ e x ∈ B) :
    (points A).Homeo (points B) :=
  e.restrict (Subtype.coe_image_subset _ _) (Subtype.coe_image_subset _ _) fun x =>
    (mem_points x).trans ((h x).trans (mem_points _).symm)

/-- A point is a ball. -/
theorem isBall_points_singleton (x : X) : (points {x}).IsBall :=
  ⟨.ofAffine (AffineMap.const ℝ _ 0) (AffineMap.const ℝ _ x.1) continuous_const continuous_const
    (fun _ _ => ⟨le_rfl, zero_le_one⟩) (fun _ _ => ⟨x, rfl, rfl⟩)
    (by rintro _ ⟨y, rfl, rfl⟩; rfl) fun y _ => Subsingleton.elim _ _⟩

variable {P Q : Finset X} {a : X} (ha : a ∉ P) (hQ : ∀ b, b ∈ Q ↔ b = a ∨ b ∈ P)

/-- The points outside `Q` are points outside the smaller set `P`. -/
abbrev outsideIncl : points (Q : Set X)ᶜ → points (P : Set X)ᶜ :=
  pointsIncl fun b hb hbP => hb ((hQ b).2 (.inr hbP))

/-- The point `a` is a point outside `P`. -/
abbrev blobIncl : points {a} → points (P : Set X)ᶜ := pointsIncl (singleton_subset_iff.2 ha)

/-- The points outside `P` are those outside `Q` and the point `a`. -/
theorem isSum_outside : Manifold.IsSum (outsideIncl hQ) (blobIncl ha) where
  isPL_left := isPL_pointsIncl _
  isPL_right := isPL_pointsIncl _
  injective_left := pointsIncl_injective _
  injective_right := pointsIncl_injective _
  isCompl_range := by
    refine ⟨disjoint_left.2 ?_, codisjoint_iff_le_sup.2 ?_⟩
    · rintro _ ⟨⟨_, x, hx, rfl⟩, rfl⟩ ⟨⟨_, y, rfl, rfl⟩, e⟩
      exact hx ((hQ x).2 (.inl (Subtype.ext congr(($e).1).symm)))
    · rintro ⟨_, x, hx, rfl⟩ -
      by_cases h : x = a
      · exact .inr ⟨⟨_, x, h, rfl⟩, rfl⟩
      · exact .inl ⟨⟨_, x, fun hxQ => ((hQ x).1 hxQ).elim h hx, rfl⟩, rfl⟩

end Points

/-! ### Local relations and diagrams -/

/-- A **local relation** for a `0`-dimensional system of fields: for every `0`-ball a submodule of
the linear combinations of fields, preserved by homeomorphisms.  A point has no boundary, no isotopy
other than the identity and no gluing decomposition, so nothing else is asked. -/
structure PointRelations (S : SystemOfFields 0) (K : Type w) [CommRing K] where
  /-- The relations on a ball. -/
  rel : ∀ B : Manifold 0, B.IsBall → Submodule K (S.Field B →₀ K)
  map_rel : ∀ {B B' : Manifold 0} (hB hB') (e : B.Homeo B'),
    (rel B hB).map (Finsupp.lmapDomain K K (S.map e)) = rel B' hB'

namespace PointRelations

variable {S : SystemOfFields 0} {K : Type w} [CommRing K] (U : PointRelations S K) {X : Manifold 0}

/-- The local relations at a point of `X`. -/
abbrev relAt (x : X) : Submodule K (S.Field (points {x}) →₀ K) :=
  U.rel _ (isBall_points_singleton x)

/-- The **labelled diagrams** with set `Q` of blobs: the sum, over the fields on the points outside
`Q`, of the tensor product of the modules of local relations at the points of `Q`. -/
abbrev Labels (Q : Finset X) : Type w :=
  S.Field (points (Q : Set X)ᶜ) →₀ ⨂[K] q : Q, U.relAt q.1

section

variable {P Q : Finset X} {a : X} (ha : a ∉ P) (hQ : ∀ b, b ∈ Q ↔ b = a ∨ b ∈ P)

variable (S) in
/-- The field on the points outside `P` that is `s` outside `Q` and `e` at `a`. -/
def glueField (s : S.Field (points (Q : Set X)ᶜ)) (e : S.Field (points {a})) :
    S.Field (points (P : Set X)ᶜ) :=
  (S.sumEquiv (isSum_outside ha hQ)).symm (s, e)

theorem restricts_glueField (s : S.Field (points (Q : Set X)ᶜ)) (e : S.Field (points {a})) :
    S.Restricts (outsideIncl hQ) (glueField S ha hQ s e) s ∧
      S.Restricts (blobIncl ha) (glueField S ha hQ s e) e :=
  S.restricts_sumEquiv_symm (isSum_outside ha hQ) (s, e)

theorem eq_glueField {s : S.Field (points (Q : Set X)ᶜ)} {e : S.Field (points {a})}
    {z : S.Field (points (P : Set X)ᶜ)} (hs : S.Restricts (outsideIncl hQ) z s)
    (he : S.Restricts (blobIncl ha) z e) : z = glueField S ha hQ s e :=
  S.eq_of_restricts_summands (isSum_outside ha hQ) hs he (restricts_glueField ha hQ s e).1
    (restricts_glueField ha hQ s e).2

/-- The linear map that **forgets the blob** `a` of the diagrams with set `Q` of blobs, where `P`
consists of the other blobs: the local relation at `a` is glued to the field outside `Q`. -/
def forget : U.Labels Q →ₗ[K] U.Labels P :=
  Finsupp.lsum K fun s => TensorProduct.lift
    (Finsupp.linearCombination K (fun e => Finsupp.lsingle (glueField S ha hQ s e)) ∘ₗ
      (U.relAt a).subtype) ∘ₗ splitTensor (K := K) (M := fun x : X => U.relAt x) ha hQ

/-- Forgetting a blob with label `∑ c • e` gives the sum of `c` times the diagram with the glued
field and the other labels. -/
theorem forget_single (s) (u : ∀ q : Q, U.relAt q.1) :
    U.forget ha hQ (Finsupp.single s (PiTensorProduct.tprod K u)) =
      (u ⟨a, (hQ a).2 (.inl rfl)⟩).1.sum fun e c => c • Finsupp.single (glueField S ha hQ s e)
        (PiTensorProduct.tprod K fun p : P => u ⟨p, (hQ p).2 (.inr p.2)⟩) := by
  rw [forget, Finsupp.lsum_single, LinearMap.comp_apply, splitTensor_tprod, TensorProduct.lift.tmul,
    LinearMap.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  rfl

end

section

variable {P₁ P₂ Q R : Finset X} {a b : X} (ha₁ : a ∉ P₁) (h₁ : ∀ c, c ∈ Q ↔ c = a ∨ c ∈ P₁)
  (hb : b ∉ R) (k₁ : ∀ c, c ∈ P₁ ↔ c = b ∨ c ∈ R) (hb₂ : b ∉ P₂)
  (h₂ : ∀ c, c ∈ Q ↔ c = b ∨ c ∈ P₂) (ha : a ∉ R) (k₂ : ∀ c, c ∈ P₂ ↔ c = a ∨ c ∈ R)

theorem glueField_comm (s : S.Field (points (Q : Set X)ᶜ)) (e : S.Field (points {a}))
    (f : S.Field (points {b})) : glueField S hb k₁ (glueField S ha₁ h₁ s e) f =
      glueField S ha k₂ (glueField S hb₂ h₂ s f) e := by
  obtain ⟨hs, he⟩ := restricts_glueField ha₁ h₁ s e
  obtain ⟨hs', hf⟩ := restricts_glueField hb k₁ (glueField S ha₁ h₁ s e) f
  have hs := S.restricts_comp hs' hs
  have he := S.restricts_comp hs' he
  obtain ⟨t, ht⟩ := S.exists_restricts_summand (isSum_outside ha k₂)
    (glueField S hb k₁ (glueField S ha₁ h₁ s e) f)
  have h := isSum_outside hb₂ h₂
  have ht₁ : S.Restricts (outsideIncl h₂) t s := S.restricts_of_comp h.isPL_left ht hs
  have ht₂ : S.Restricts (blobIncl hb₂) t f := S.restricts_of_comp h.isPL_right ht hf
  obtain rfl := eq_glueField hb₂ h₂ ht₁ ht₂
  exact eq_glueField ha k₂ ht he

/-- Two blobs may be forgotten in any order. -/
theorem forget_comm : U.forget hb k₁ ∘ₗ U.forget ha₁ h₁ = U.forget ha k₂ ∘ₗ U.forget hb₂ h₂ := by
  refine Finsupp.lhom_ext' fun s => PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    forget_single, map_finsuppSum, map_smul]
  simp only [Finsupp.smul_sum]
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr fun f _ => Finsupp.sum_congr fun e _ => ?_
  rw [smul_comm, glueField_comm ha₁ h₁ hb k₁ hb₂ h₂ ha k₂]

end

/-! ### The blob complex -/

/-- The labelled diagrams as an object of the category of modules. -/
def labelModule (Q : Finset X) : ModuleCat.{w} K :=
  letI : AddCommGroup (U.Labels Q) := Module.addCommMonoidToAddCommGroup K
  .of K (U.Labels Q)

open CategoryTheory

variable (X)

/-- The labelled diagrams as a functor on the finite sets of blobs, with the maps that forget
blobs. -/
def labels : (Finset X)ᵒᵖ ⥤ ModuleCat.{w} K :=
  FinsetFunctor.functor (V := U.labelModule)
    (δ := fun P Q _ ha hQ => ConcreteCategory.ofHom (C := ModuleCat K) (X := U.labelModule Q)
      (Y := U.labelModule P) (U.forget ha hQ))
    fun _ _ _ _ _ _ ha₁ h₁ hb k₁ hb₂ h₂ ha k₂ => ModuleCat.hom_ext <|
      U.forget_comm ha₁ h₁ hb k₁ hb₂ h₂ ha k₂

/-- The **blob complex** of a manifold `X` of dimension `0`: the chains of degree `m` are the sums
of labelled diagrams with `m` blobs, where two orders of the blobs differ by the sign of the
permutation, and the differential is the alternating sum of forgetting a blob.  The blobs of a
diagram are distinct, as in positive dimension. -/
def blobComplex : ChainComplex (ModuleCat.{w} K) ℕ := SignedTuples.complex (U.labels X)

end PointRelations

end FurtherProofs.BlobAction

end
