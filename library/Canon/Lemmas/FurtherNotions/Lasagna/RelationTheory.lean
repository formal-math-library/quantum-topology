/-
Lasagna algebras from states of links and relations between them.
-/
import Canon.Lasagna.Theory
import Canon.Lemmas.Lasagna.ConstantTheory
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.BooleanRing

/-!
# Lasagna algebras of relations

Suppose that every link has a set of states, moved by diffeomorphisms, and that every lasagna
diagram says which states of its inner links and of its outer link fit together, compatibly with
isotopies, diffeomorphisms and insertions.  Then the formal combinations of sets of states, in
bidegree `0`, are a lasagna algebra for `N = 1`: a diagram takes sets of states of the inner links
to the set of the states of the outer link that fit some of them.

## Main definitions

* `FurtherNotions.StateRelations`: such states and relations.
* `FurtherNotions.StateRelations.theory`: the lasagna algebra.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Lasagna

noncomputable section

namespace FurtherNotions

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Set (EuclideanSpace ℝ (Fin 4)) := sphere 0 1

/-! ### Combinations of sets -/

section SetAlgebra

variable (R : Type) [CommRing R] {X Y Z : Type}

/-- Formal combinations of sets, multiplied by intersection. -/
abbrev SetAlgebra (X : Type) : Type := MonoidAlgebra R (AsBoolRing (Set X))

/-- The preimages of sets, extended linearly. -/
def preimageHom (f : X → Y) : SetAlgebra R Y →ₐ[R] SetAlgebra R X :=
  MonoidAlgebra.mapDomainAlgHom R R
    { toFun := fun U => toBoolRing (f ⁻¹' ofBoolRing U)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }

/-- The images of sets under a relation, extended linearly. -/
def imageMap (r : X → Y → Prop) : SetAlgebra R X →ₗ[R] SetAlgebra R Y :=
  MonoidAlgebra.mapDomainLinearMap R R fun U => toBoolRing {y | ∃ x ∈ ofBoolRing U, r x y}

variable {R}

/-- The preimage of a multiple of one set is this multiple of the preimage of the set. -/
theorem preimageHom_single (f : X → Y) (U : AsBoolRing (Set Y)) (c : R) :
    preimageHom R f (.single U c) = .single (toBoolRing (f ⁻¹' ofBoolRing U)) c :=
  MonoidAlgebra.mapDomain_single

/-- The image of a multiple of one set is this multiple of the image of the set. -/
theorem imageMap_single (r : X → Y → Prop) (U : AsBoolRing (Set X)) (c : R) :
    imageMap R r (.single U c) = .single (toBoolRing {y | ∃ x ∈ ofBoolRing U, r x y}) c :=
  MonoidAlgebra.mapDomain_single

/-- Linear maps that agree on single sets are equal. -/
theorem setAlgebra_ext {M : Type*} [AddCommMonoid M] [Module R M] {f g : SetAlgebra R X →ₗ[R] M}
    (h : ∀ (U : Set X) (c : R), f (.single (toBoolRing U) c) = g (.single (toBoolRing U) c)) (a) :
    f a = g a := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single U c => exact h (ofBoolRing U) c

/-- Taking preimages in two steps is taking them under the composite map. -/
theorem preimageHom_preimageHom (f : X → Y) (g : Y → Z) (a : SetAlgebra R Z) :
    preimageHom R f (preimageHom R g a) = preimageHom R (g ∘ f) a :=
  setAlgebra_ext (f := (preimageHom R f).toLinearMap ∘ₗ (preimageHom R g).toLinearMap)
    (g := (preimageHom R (g ∘ f)).toLinearMap) (fun U c => by simp [preimageHom_single]; rfl) a

/-- Preimages under the identity change nothing. -/
theorem preimageHom_id (a : SetAlgebra R X) : preimageHom R id a = a :=
  setAlgebra_ext (f := (preimageHom R id).toLinearMap) (g := LinearMap.id)
    (fun U c => by simp [preimageHom_single]) a

/-- The image of a preimage under compatible relations. -/
theorem imageMap_preimageHom {X' Y' : Type} {r : X → Y → Prop} {r' : X' → Y' → Prop} {f : X' → X}
    {g : Y' → Y} (hf : Function.Surjective f) (h : ∀ x y, r' x y ↔ r (f x) (g y))
    (a : SetAlgebra R X) : imageMap R r' (preimageHom R f a) = preimageHom R g (imageMap R r a) :=
  setAlgebra_ext (f := imageMap R r' ∘ₗ (preimageHom R f).toLinearMap)
    (g := (preimageHom R g).toLinearMap ∘ₗ imageMap R r) (fun U c => by
      show imageMap R r' (preimageHom R f _) = preimageHom R g (imageMap R r _)
      rw [preimageHom_single, imageMap_single, imageMap_single, preimageHom_single]
      congr 2
      ext y
      simp only [ofBoolRing_toBoolRing, mem_preimage, mem_ofPred_eq, h]
      exact ⟨fun ⟨x, hx, e⟩ => ⟨f x, hx, e⟩, fun ⟨x, hx, e⟩ => by
        obtain ⟨x, rfl⟩ := hf x
        exact ⟨x, hx, e⟩⟩) a

/-- The image of an intersection of two preimages, where the first factor is an image. -/
theorem imageMap_mul {X₁ X₂ C : Type} {r : X → C → Prop} {r₁ : X₁ → Z → Prop} {r₂ : Y → C → Prop}
    {p₁ : X → X₁} {p₂ : X → X₂} {q₁ : Y → Z} {q₂ : Y → X₂}
    (h : ∀ (U : Set X₁) (V : Set X₂) c, (∃ x, p₁ x ∈ U ∧ p₂ x ∈ V ∧ r x c) ↔
      ∃ y, (∃ x ∈ U, r₁ x (q₁ y)) ∧ q₂ y ∈ V ∧ r₂ y c) (a : SetAlgebra R X₁)
    (b : SetAlgebra R X₂) : imageMap R r (preimageHom R p₁ a * preimageHom R p₂ b) =
      imageMap R r₂ (preimageHom R q₁ (imageMap R r₁ a) * preimageHom R q₂ b) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' => simp only [map_add, add_mul, ha, ha']
  | single U c =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b b' hb hb' => simp only [map_add, mul_add, hb, hb']
    | single V d =>
      simp only [imageMap_single, preimageHom_single, MonoidAlgebra.single_mul_single,
        ofBoolRing_mul, ofBoolRing_toBoolRing]
      congr 2
      ext y
      simpa only [inf_eq_inter, mem_inter_iff, mem_preimage, mem_ofPred_eq, and_assoc] using
        h (ofBoolRing U) (ofBoolRing V) y

end SetAlgebra

/-! ### States and relations -/

/-- **States of links and relations between them**, a lasagna algebra in sets and relations.

* `State K` is the set of states of the link `K`.
* A diffeomorphism that carries `K` to `K'` moves the states of `K` to those of `K'`.
* `Fits D x c` says that the states `x i` of the inner links and `c` of the outer link fit the
  diagram `D`.
* This depends on the surface up to isotopy rel boundary, and diffeomorphisms keep it.
* For a radial diagram it is equality, and for an insertion it is the composite relation. -/
structure StateRelations where
  /-- The states of a link. -/
  State : SphereLink → Type
  /-- The bijection of a diffeomorphism. -/
  move : ∀ (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) {K K' : SphereLink}, K.IsMappedTo g K' → (State K ≃ State K')
  /-- The identity moves nothing. -/
  move_refl' : ∀ {K : SphereLink} (h) (x : State K),
    move (Diffeomorph.refl (𝓡 3) S3 ∞) (K := K) (K' := K) h x = x
  /-- A composite moves states in two steps. -/
  move_trans' : ∀ {g g' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {K K' K'' : SphereLink} (h : K.IsMappedTo g K')
    (h' : K'.IsMappedTo g' K'') (h'' : K.IsMappedTo (g.trans g') K'') (x : State K),
    move (g.trans g') h'' x = move g' h' (move g h x)
  /-- States that fit a diagram. -/
  Fits : ∀ {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}, Diagram L T →
    (∀ i, State (L i)) → State T → Prop
  /-- Surfaces isotopic rel boundary have the same relation. -/
  fits_isotopic' : ∀ {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}
    {D D' : Diagram L T}, D.IsIsotopicRel D' → ∀ x c, Fits D' x c ↔ Fits D x c
  /-- Diffeomorphisms of diagrams keep the relation. -/
  fits_natural' : ∀ {ι ι' : Type} [Finite ι] [Finite ι'] {L : ι → SphereLink}
    {L' : ι' → SphereLink} {T T' : SphereLink} {D : Diagram L T} {D' : Diagram L' T'}
    {f : EuclideanSpace ℝ (Fin 4) ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ EuclideanSpace ℝ (Fin 4)} {e : ι ≃ ι'}
    {g : ι → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {g₀ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hG : IsCarriedTo f e g D.ball L D.surface D'.ball L' D'.surface)
    (_ : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f)
    (_ : f '' closedBall 0 1 = closedBall 0 1) (_ : ∀ p : S3, f p = g₀ p)
    (_ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g₀)
    (hT : T.IsMappedTo g₀ T') (x : ∀ i, State (L' i)) (c : State T),
    Fits D' x (move g₀ hT c) ↔
      Fits D (fun i => (move (g i) (hG.2.2.2.2.2.2 i)).symm (x (e i))) c
  /-- A radial diagram has the relation of equality. -/
  fits_radial' : ∀ {K : SphereLink} {D : Diagram (fun _ : Unit => K) K}, D.IsRadial →
    ∀ x c, Fits D x c ↔ x () = c
  /-- An insertion has the composite relation. -/
  fits_comp' : ∀ {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {L₁ : ι₁ → SphereLink}
    {L₂ : ι₂ → SphereLink} {K T : SphereLink} {D₁ : Diagram L₁ K}
    {D₂ : Diagram (fun i : Option ι₂ => i.elim K L₂) T} {D : Diagram (Sum.elim L₁ L₂) T},
    IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface → ∀ x c,
    Fits D x c ↔ ∃ z, Fits D₁ (fun i => x (.inl i)) z ∧
      Fits D₂ (fun i : Option ι₂ => match i with
        | none => z
        | some j => x (.inr j)) c

namespace StateRelations

variable (S : StateRelations) (R : Type) [CommRing R]

/-! ### The map of a diagram -/

/-- The formal combinations of sets of states of a link. -/
abbrev Combination (K : SphereLink) : Type := SetAlgebra R (S.State K)

variable {ι : Type} [Fintype ι] {L : ι → SphereLink} {T : SphereLink}

/-- The combination of sets of tuples of states given by combinations for the single links. -/
def tuples (L : ι → SphereLink) :
    MultilinearMap R (fun i => S.Combination R (L i)) (SetAlgebra R (∀ i, S.State (L i))) :=
  (MultilinearMap.mkPiAlgebra R ι _).compLinearMap fun i =>
    (preimageHom R fun x : ∀ i, S.State (L i) => x i).toLinearMap

/-- The map of a diagram: sets of states of the inner links go to the set of the states of the
outer link that fit some of them. -/
def value (D : Diagram L T) :
    MultilinearMap R (fun i => S.Combination R (L i)) (S.Combination R T) :=
  (imageMap R (S.Fits D)).compMultilinearMap (S.tuples R L)

variable {S R}

/-- The combination of sets of tuples is the product of the preimages of the given combinations
under the coordinates. -/
theorem tuples_apply (v : ∀ i, S.Combination R (L i)) :
    S.tuples R L v = ∏ i, preimageHom R (fun x : ∀ i, S.State (L i) => x i) (v i) := by
  simp [tuples]

/-- The preimage of a combination of sets of tuples is the product of the preimages under the
coordinates of the map. -/
theorem preimageHom_tuples {X : Type} (f : X → ∀ i, S.State (L i))
    (v : ∀ i, S.Combination R (L i)) :
    preimageHom R f (S.tuples R L v) = ∏ i, preimageHom R (fun x => f x i) (v i) := by
  rw [tuples_apply, map_prod]
  exact Finset.prod_congr rfl fun i _ => preimageHom_preimageHom _ _ _

/-- The value of a diagram is the image of the combination of sets of tuples under the relation of
the diagram. -/
theorem value_apply (D : Diagram L T) (v : ∀ i, S.Combination R (L i)) :
    S.value R D v = imageMap R (S.Fits D) (S.tuples R L v) := rfl

variable (R) in
/-- Diffeomorphisms move combinations of sets of states. -/
def moveMap (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) {K K' : SphereLink} (h : K.IsMappedTo g K') :
    S.Combination R K ≃ₗ[R] S.Combination R K' :=
  LinearEquiv.ofLinearMap (preimageHom R (S.move g h).symm).toLinearMap
    (preimageHom R (S.move g h)).toLinearMap
    (LinearMap.ext fun a => (preimageHom_preimageHom _ _ a).trans (by
      rw [Equiv.self_comp_symm, preimageHom_id]; rfl))
    (LinearMap.ext fun a => (preimageHom_preimageHom _ _ a).trans (by
      rw [Equiv.symm_comp_self, preimageHom_id]; rfl))

/-- A diffeomorphism moves a combination of sets to its preimage under the inverse bijection of
states. -/
theorem moveMap_apply (g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) {K K' : SphereLink} (h : K.IsMappedTo g K')
    (a : S.Combination R K) : moveMap R g h a = preimageHom R (S.move g h).symm a := rfl

/-- **A diffeomorphism of diagrams takes values to values.** -/
theorem value_natural {ι' : Type} [Fintype ι'] {L' : ι' → SphereLink} {T' : SphereLink}
    {D : Diagram L T} {D' : Diagram L' T'} {e : ι ≃ ι'} {g : ι → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    {g₀ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (hL : ∀ i, (L i).IsMappedTo (g i) (L' (e i)))
    (hT : T.IsMappedTo g₀ T') (h : ∀ x c, S.Fits D' x (S.move g₀ hT c) ↔
      S.Fits D (fun i => (S.move (g i) (hL i)).symm (x (e i))) c)
    (v : ∀ i, S.Combination R (L i)) (v' : ∀ i, S.Combination R (L' i))
    (hv : ∀ i, v' (e i) = moveMap R (g i) (hL i) (v i)) :
    S.value R D' v' = moveMap R g₀ hT (S.value R D v) := by
  let f : (∀ i, S.State (L' i)) → ∀ i, S.State (L i) := fun x i =>
    (S.move (g i) (hL i)).symm (x (e i))
  have hf : Function.Surjective f := fun x =>
    ⟨Equiv.piCongrLeft (fun i => S.State (L' i)) e fun i => S.move (g i) (hL i) (x i),
      funext fun i => by simp [f]⟩
  rw [value_apply, value_apply, moveMap_apply,
    ← imageMap_preimageHom (r' := S.Fits D') hf fun x c => ?_]
  · congr 1
    rw [tuples_apply, tuples_apply, map_prod, ← e.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hv, moveMap_apply, preimageHom_preimageHom, preimageHom_preimageHom]
    rfl
  · rw [← h, Equiv.apply_symm_apply]

/-- The value of a diagram with one inner link at a single state is the set of the states that fit
it. -/
theorem value_single {K : SphereLink} (D : Diagram (fun _ : Unit => K) T) (x : S.State K) (c : R) :
    S.value R D (fun _ => .single (toBoolRing {x}) c) =
      .single (toBoolRing {y | S.Fits D (fun _ => x) y}) c := by
  rw [value_apply, tuples_apply, Fintype.prod_unique, preimageHom_single, imageMap_single]
  congr 2
  ext y
  simp only [ofBoolRing_toBoolRing, mem_preimage, mem_singleton_iff, mem_ofPred_eq]
  exact ⟨fun ⟨z, hz, h⟩ => (funext fun _ => hz : z = fun _ => x) ▸ h, fun h => ⟨_, rfl, h⟩⟩

/-- A state that is kept by the value fits the diagram together with itself. -/
theorem fits_of_value_single [Nontrivial R] {K : SphereLink} {D : Diagram (fun _ : Unit => K) K}
    {x : S.State K} (h : S.value R D (fun _ => .single (toBoolRing {x}) 1) =
      .single (toBoolRing {x}) 1) : S.Fits D (fun _ => x) x :=
  (toBoolRing_inj.1 ((MonoidAlgebra.single_left_inj one_ne_zero).1
    ((value_single D x 1).symm.trans h))).symm.subset rfl

/-- **A radial diagram has the identity as value.** -/
theorem value_radial {K : SphereLink} {D : Diagram (fun _ : Unit => K) K} (hD : D.IsRadial)
    (a : S.Combination R K) : S.value R D (fun _ => a) = a := by
  rw [value_apply, tuples_apply, Fintype.prod_unique,
    imageMap_preimageHom (r := fun x y => x = y) (g := id) (fun x => ⟨fun _ => x, rfl⟩)
      (fun x c => S.fits_radial' hD x c), preimageHom_id]
  exact setAlgebra_ext (f := imageMap R _) (g := LinearMap.id)
    (fun U c => by simp [imageMap_single]) a

section Insertion

variable {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K : SphereLink}

/-- Tuples for the links of an inserted diagram and of the others. -/
theorem tuples_sum (v₁ : ∀ i, S.Combination R (L₁ i)) (v₂ : ∀ i, S.Combination R (L₂ i)) :
    S.tuples R (Sum.elim L₁ L₂) (fun i => match i with
      | .inl j => v₁ j
      | .inr j => v₂ j) =
    preimageHom R (fun (x : ∀ i, S.State (Sum.elim L₁ L₂ i)) i => (x (.inl i) : S.State (L₁ i)))
        (S.tuples R L₁ v₁) *
      preimageHom R (fun (x : ∀ i, S.State (Sum.elim L₁ L₂ i)) i => (x (.inr i) : S.State (L₂ i)))
        (S.tuples R L₂ v₂) := by
  rw [tuples_apply, Fintype.prod_sum_type]
  refine congrArg₂ _ ?_ ?_
  · exact (preimageHom_tuples (fun (x : ∀ i, S.State (Sum.elim L₁ L₂ i)) i =>
      (x (.inl i) : S.State (L₁ i))) v₁).symm
  · exact (preimageHom_tuples (fun (x : ∀ i, S.State (Sum.elim L₁ L₂ i)) i =>
      (x (.inr i) : S.State (L₂ i))) v₂).symm

/-- Tuples for a first link and the others. -/
theorem tuples_option (a : S.Combination R K) (v₂ : ∀ i, S.Combination R (L₂ i)) :
    S.tuples R (fun i : Option ι₂ => i.elim K L₂) (fun i => match i with
      | none => a
      | some j => v₂ j) =
    preimageHom R (fun x : ∀ i : Option ι₂, S.State (i.elim K L₂) => (x none : S.State K)) a *
      preimageHom R (fun (x : ∀ i : Option ι₂, S.State (i.elim K L₂)) i =>
        (x (some i) : S.State (L₂ i))) (S.tuples R L₂ v₂) := by
  rw [tuples_apply, Fintype.prod_option]
  refine congrArg₂ _ rfl ?_
  exact (preimageHom_tuples (fun (x : ∀ i : Option ι₂, S.State (i.elim K L₂)) i =>
    (x (some i) : S.State (L₂ i))) v₂).symm

/-- **An insertion has the composite as value.** -/
theorem value_comp {D₁ : Diagram L₁ K} {D₂ : Diagram (fun i : Option ι₂ => i.elim K L₂) T}
    {D : Diagram (Sum.elim L₁ L₂) T} (h : IsInsertion D₁ D₂.ball D₂.surface D.ball D.surface)
    (v₁ : ∀ i, S.Combination R (L₁ i)) (v₂ : ∀ i, S.Combination R (L₂ i)) :
    S.value R D (fun i => match i with
      | .inl j => v₁ j
      | .inr j => v₂ j) =
    S.value R D₂ fun i : Option ι₂ => match i with
      | none => S.value R D₁ v₁
      | some j => v₂ j := by
  rw [value_apply, value_apply, tuples_sum, tuples_option]
  refine imageMap_mul (fun U V c => ⟨?_, ?_⟩) _ _
  · rintro ⟨x, hU, hV, hx⟩
    obtain ⟨z, h1, h2⟩ := (S.fits_comp' h x c).1 hx
    exact ⟨_, ⟨_, hU, h1⟩, hV, h2⟩
  · rintro ⟨x, ⟨x₁, hU, h1⟩, hV, hx⟩
    refine ⟨fun i => match i with
      | .inl i => x₁ i
      | .inr j => x (some j), hU, hV, (S.fits_comp' h _ c).2 ⟨x none, h1, ?_⟩⟩
    convert hx using 1
    funext i
    rcases i with _ | i <;> rfl

end Insertion

/-! ### The lasagna algebra -/

variable (S R) in
/-- The classes of bidegree `p`: all combinations for `p = 0`, only zero elsewhere. -/
def part (K : SphereLink) (p : ℤ × ℤ) : Submodule R (S.Combination R K) := if p = 0 then ⊤ else ⊥

/-- A class of a bidegree other than `0` is zero. -/
theorem eq_zero_of_mem_part {K : SphereLink} {p : ℤ × ℤ} (hp : p ≠ 0) {a : S.Combination R K}
    (ha : a ∈ S.part R K p) : a = 0 := by
  rwa [part, if_neg hp, Submodule.mem_bot] at ha

/-- Equal combinations are equal in the sum of all bidegrees. -/
theorem of_eq_of_coe_eq {K : SphereLink} {p q : ℤ × ℤ} {x : S.part R K p} {y : S.part R K q}
    (h : (x : S.Combination R K) = y) :
    DirectSum.of (fun p => S.part R K p) p x = DirectSum.of (fun p => S.part R K p) q y := by
  rcases eq_or_ne p q with rfl | hpq
  · rw [Subtype.ext h]
  · have h0 : (x : S.Combination R K) = 0 := by
      rcases eq_or_ne p 0 with rfl | hp
      · exact h.trans (eq_zero_of_mem_part hpq.symm y.2)
      · exact eq_zero_of_mem_part hp x.2
    rw [show x = 0 from Subtype.ext h0, show y = 0 from Subtype.ext (h.symm.trans h0), map_zero,
      map_zero]

/-- Classes that are equal in the sum of all bidegrees are equal combinations. -/
theorem coe_eq_of_of_eq {K : SphereLink} {p q : ℤ × ℤ} {x : S.part R K p} {y : S.part R K q}
    (h : DirectSum.of (fun p => S.part R K p) p x = DirectSum.of (fun p => S.part R K p) q y) :
    (x : S.Combination R K) = y := by
  have e := congrArg (DirectSum.toAddMonoid fun p => (S.part R K p).subtype.toAddMonoidHom) h
  rwa [DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of] at e

variable (S R) in
/-- The map of a diagram on classes of given bidegrees. -/
def evaluation (D : Diagram L T) (d : ι → ℤ × ℤ) :
    MultilinearMap R (fun i => S.part R (L i) (d i)) (S.part R T (D.surface.degree 1 d)) :=
  ((S.value R D).compLinearMap fun i => (S.part R (L i) (d i)).subtype).codRestrict _ fun v => by
    rcases eq_or_ne (D.surface.degree 1 d) 0 with h0 | h0
    · rw [part, if_pos h0]
      trivial
    · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (ConstantTheory.degree_one D.surface d ▸ h0)
      rw [MultilinearMap.map_coord_zero _ i (Subtype.ext (eq_zero_of_mem_part hi (v i).2))]
      exact zero_mem _

/-- On classes of given bidegrees the map of a diagram has the values of the map on all
combinations. -/
theorem coe_evaluation (D : Diagram L T) (d : ι → ℤ × ℤ) (v : ∀ i, S.part R (L i) (d i)) :
    (S.evaluation R D d v : S.Combination R T) = S.value R D fun i => v i := rfl

variable (S R) in
/-- **The lasagna algebra of states and relations**, for `N = 1`. -/
def theory : Theory.{0} R 1 where
  space K p := ModuleCat.of R (S.part R K p)
  transport g _ K K' hK p := (moveMap R g hK).ofSubmodules _ _ (by
    unfold part
    split_ifs <;> simp)
  transport_refl' := by
    intro h K hK p x
    refine Subtype.ext ((moveMap_apply _ hK _).trans ?_)
    rw [show ⇑(S.move _ hK).symm = id from funext fun y =>
      (Equiv.symm_apply_eq _).2 (S.move_refl' hK y).symm, preimageHom_id]
    rfl
  transport_trans' := by
    intro g g' hg hg' hgg' K K' K'' hK hK' hK'' p x
    refine Subtype.ext ((moveMap_apply _ hK'' _).trans
      (Eq.trans ?_ (preimageHom_preimageHom _ _ _).symm))
    congr 2
    funext y
    rw [Equiv.symm_apply_eq, S.move_trans' hK hK', Function.comp_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  evaluate D d := S.evaluation R D d
  evaluate_isotopic' := by
    intro ι _ _ L T D D' h d v
    refine of_eq_of_coe_eq ?_
    rw [coe_evaluation, coe_evaluation, value_apply, value_apply,
      show S.Fits D' = S.Fits D from
        funext fun x => funext fun c => propext (S.fits_isotopic' h x c)]
  evaluate_natural' := by
    intro ι ι' _ _ _ _ L L' T T' D D' f e g g₀ hG hf hB hfg₀ hg₀ hT d d' v v' h
    have key := value_natural (S := S) (R := R) hG.2.2.2.2.2.2 hT
      (S.fits_natural' hG hf hB hfg₀ hg₀ hT) (fun i => (v i).1) (fun i => (v' i).1)
      fun i => coe_eq_of_of_eq (h i)
    by_cases hd : ∀ i, d i = 0
    · rw [koszulSign_eq_one fun i j _ _ => by simp [hd i], Units.val_one, one_smul]
      exact of_eq_of_coe_eq key
    · obtain ⟨i, hi⟩ := not_forall.1 hd
      have hz : S.evaluation R D d v = 0 := MultilinearMap.map_coord_zero _ i
        (Subtype.ext (eq_zero_of_mem_part hi (v i).2))
      have hz' : S.evaluation R D' d' v' = 0 := Subtype.ext (key.trans (by
        rw [← coe_evaluation, hz]
        exact map_zero _))
      show DirectSum.of (fun p => S.part R T' p) _ (S.evaluation R D' d' v') =
        _ • DirectSum.of (fun p => S.part R T' p) _ (LinearEquiv.ofSubmodules _ _ _ _
          (S.evaluation R D d v))
      rw [hz, hz', map_zero, map_zero, map_zero, smul_zero]
  evaluate_radial' := by
    intro K D hD p x
    exact of_eq_of_coe_eq (value_radial hD _)
  evaluate_comp' := by
    intro ι₁ ι₂ _ _ _ _ L₁ L₂ K T D₁ D₂ D hins d₁ d₂ v₁ v₂
    refine of_eq_of_coe_eq ?_
    rw [coe_evaluation, coe_evaluation]
    refine Eq.trans ?_ ((value_comp hins (fun i => (v₁ i).1) fun i => (v₂ i).1).trans ?_)
    · congr 1
      funext i
      rcases i with i | i <;> rfl
    · congr 1
      funext i
      rcases i with _ | i <;> rfl

end StateRelations

end FurtherNotions

end
