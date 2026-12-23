import Mathlib.Algebra.Algebra.Hom
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Systems of retracts and the transfer of morphism spaces

Let `Q i` be objects of a linear category, indexed by a type with a reflexive and transitive
relation `r`, such that `Q i` is a retract of `Q j` whenever `r i j`, compatibly with
composition (`KazhdanWenzl.RetractSystem`). If `N` lies above `i` and `j`, a morphism
`Q i ⟶ Q j` is the same thing as an endomorphism of `Q N` that is fixed by the two idempotents
of `Q N` belonging to `i` and `j`. Hence homomorphisms `ψ N` between the endomorphism algebras
of two such systems that are compatible with the retractions extend to all morphism spaces:

* `KazhdanWenzl.RetractSystem.transfer`: the map `(Q i ⟶ Q j) → (Q' i ⟶ Q' j)` through `ψ N`.
* `KazhdanWenzl.RetractSystem.transfer_eq`: it does not depend on `N`.
* `KazhdanWenzl.RetractSystem.exists_linearMap`: linear maps
  `(Q i ⟶ Q j) → (Q' i ⟶ Q' j)` for all `i`, `j`, compatible with composition, extending the
  `ψ i` and matching the sections and retractions of the two systems, provided that two indices
  without a common upper bound have no nonzero morphisms between their objects in the first
  system; they are bijections when the `ψ i` are and the same holds in the second.
-/

namespace KazhdanWenzl

open CategoryTheory

universe v u v' u'

/-- A system of retracts along a relation `r` on the index type: for `r i j` a morphism
`up : Q i ⟶ Q j` with a retraction `down : Q j ⟶ Q i`, both compatible with composition along
`r i j` and `r j l`. -/
structure RetractSystem {I : Type*} (r : I → I → Prop) {C : Type u} [Category.{v} C]
    (Q : I → C) where
  /-- The section `Q i ⟶ Q j`. -/
  up : ∀ {i j}, r i j → (Q i ⟶ Q j)
  /-- The retraction `Q j ⟶ Q i`. -/
  down : ∀ {i j}, r i j → (Q j ⟶ Q i)
  up_comp : ∀ {i j l} (h : r i j) (h' : r j l) (h'' : r i l), up h ≫ up h' = up h''
  down_comp : ∀ {i j l} (h : r i j) (h' : r j l) (h'' : r i l), down h' ≫ down h = down h''
  up_down : ∀ {i j} (h : r i j), up h ≫ down h = 𝟙 (Q i)

namespace RetractSystem

variable {I : Type*} {r : I → I → Prop} {C : Type u} [Category.{v} C] {Q : I → C}
  {C' : Type u'} [Category.{v'} C'] {Q' : I → C'}

attribute [reassoc (attr := simp)] up_down

/-- The section along `r i i` is the identity. -/
@[simp]
theorem up_refl (S : RetractSystem r Q) {i : I} (h : r i i) : S.up h = 𝟙 (Q i) := by
  have h1 := S.up_comp h h h
  calc S.up h = S.up h ≫ S.up h ≫ S.down h := by rw [S.up_down, Category.comp_id]
    _ = 𝟙 (Q i) := by rw [← Category.assoc, h1, S.up_down]

/-- The retraction along `r i i` is the identity. -/
@[simp]
theorem down_refl (S : RetractSystem r Q) {i : I} (h : r i i) : S.down h = 𝟙 (Q i) := by
  have h1 := S.up_down h
  rwa [S.up_refl, Category.id_comp] at h1

/-- A multiplicative map between endomorphism monoids respects composition. -/
theorem map_end_comp {A : C} {B : C'} {F : Type*} [FunLike F (End A) (End B)]
    [MulHomClass F (End A) (End B)] (ψ : F) (x y : A ⟶ A) :
    ψ (x ≫ y) = ψ x ≫ ψ y := by
  have h := map_mul ψ (show End A from y) (show End A from x)
  exact h

section Linear

variable (k : Type*) [CommRing k] [Preadditive C] [Linear k C] [Preadditive C'] [Linear k C']

/-- A morphism `Q i ⟶ Q j` as an endomorphism of `Q N`, for `N` above `i` and `j`. -/
def compress (S : RetractSystem r Q) {i j N : I} (hi : r i N) (hj : r j N) :
    (Q i ⟶ Q j) →ₗ[k] End (Q N) where
  toFun f := S.down hi ≫ f ≫ S.up hj
  map_add' f g := by
    change S.down hi ≫ (f + g) ≫ S.up hj = S.down hi ≫ f ≫ S.up hj + S.down hi ≫ g ≫ S.up hj
    rw [Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c f := by
    change S.down hi ≫ (c • f) ≫ S.up hj = c • (S.down hi ≫ f ≫ S.up hj)
    rw [Linear.smul_comp, Linear.comp_smul]

/-- An endomorphism of `Q N` cut down to a morphism `Q i ⟶ Q j`, for `N` above `i` and `j`. -/
def expand (S : RetractSystem r Q) {i j N : I} (hi : r i N) (hj : r j N) :
    End (Q N) →ₗ[k] (Q i ⟶ Q j) where
  toFun x := S.up hi ≫ x ≫ S.down hj
  map_add' x y := by
    change S.up hi ≫ ((x : Q N ⟶ Q N) + y) ≫ S.down hj =
      S.up hi ≫ x ≫ S.down hj + S.up hi ≫ y ≫ S.down hj
    rw [Preadditive.add_comp, Preadditive.comp_add]
  map_smul' c x := by
    change S.up hi ≫ (c • (x : Q N ⟶ Q N)) ≫ S.down hj = c • (S.up hi ≫ x ≫ S.down hj)
    rw [Linear.smul_comp, Linear.comp_smul]

/-- Compression to the upper object. -/
@[simp]
theorem compress_apply (S : RetractSystem r Q) {i j N : I} (hi : r i N) (hj : r j N)
    (f : Q i ⟶ Q j) : S.compress k hi hj f = S.down hi ≫ f ≫ S.up hj :=
  rfl

/-- Expansion from the upper object. -/
@[simp]
theorem expand_apply (S : RetractSystem r Q) {i j N : I} (hi : r i N) (hj : r j N)
    (x : End (Q N)) : S.expand k hi hj x = S.up hi ≫ x ≫ S.down hj :=
  rfl

/-- The transfer of a morphism `Q i ⟶ Q j` to a morphism `Q' i ⟶ Q' j` through a linear map
between the endomorphisms of `Q N` and of `Q' N`, for `N` above `i` and `j`. -/
def transfer (S : RetractSystem r Q) (S' : RetractSystem r Q') {i j N : I}
    (ψ : End (Q N) →ₗ[k] End (Q' N)) (hi : r i N) (hj : r j N) :
    (Q i ⟶ Q j) →ₗ[k] (Q' i ⟶ Q' j) :=
  S'.expand k hi hj ∘ₗ ψ ∘ₗ S.compress k hi hj

/-- The transfer is compression, the given map and expansion. -/
theorem transfer_apply (S : RetractSystem r Q) (S' : RetractSystem r Q') {i j N : I}
    (ψ : End (Q N) →ₗ[k] End (Q' N)) (hi : r i N) (hj : r j N) (f : Q i ⟶ Q j) :
    S.transfer k S' ψ hi hj f = S'.up hi ≫ ψ (S.down hi ≫ f ≫ S.up hj) ≫ S'.down hj :=
  rfl

variable {k}
variable (S : RetractSystem r Q) (S' : RetractSystem r Q') (ψ : ∀ i, End (Q i) →ₐ[k] End (Q' i))

/-- Algebra homomorphisms that are compatible with the retractions send the idempotent of
`Q N` that belongs to `i` to the idempotent of `Q' N` that belongs to `i`. -/
theorem map_down_comp_up
    (hψ : ∀ {i j} (h : r i j) (x : End (Q i)),
      ψ j (S.down h ≫ x ≫ S.up h) = S'.down h ≫ ψ i x ≫ S'.up h)
    {i N : I} (hi : r i N) : ψ N (S.down hi ≫ S.up hi) = S'.down hi ≫ S'.up hi := by
  have h := hψ hi 1
  rw [map_one, End.one_def, End.one_def, Category.id_comp, Category.id_comp] at h
  exact h

/-- The transfer of a morphism, embedded again in the endomorphisms of `Q' N`, is the image
under `ψ N` of the embedded morphism. -/
theorem compress_transfer
    (hψ : ∀ {i j} (h : r i j) (x : End (Q i)),
      ψ j (S.down h ≫ x ≫ S.up h) = S'.down h ≫ ψ i x ≫ S'.up h)
    {i j N : I} (hi : r i N) (hj : r j N) (f : Q i ⟶ Q j) :
    S'.down hi ≫ S.transfer k S' (ψ N).toLinearMap hi hj f ≫ S'.up hj =
      ψ N (S.down hi ≫ f ≫ S.up hj) := by
  rw [transfer_apply, AlgHom.toLinearMap_apply]
  have hi' := map_down_comp_up S S' ψ hψ hi
  have hj' := map_down_comp_up S S' ψ hψ hj
  have key : ψ N (S.down hi ≫ S.up hi) ≫ ψ N (S.down hi ≫ f ≫ S.up hj) ≫
      ψ N (S.down hj ≫ S.up hj) = ψ N (S.down hi ≫ f ≫ S.up hj) := by
    rw [← map_end_comp, ← map_end_comp]
    congr 1
    simp
  rw [hi', hj'] at key
  simpa only [Category.assoc] using key

/-- The transfer does not change when `N` is replaced by an index above it. -/
theorem transfer_eq
    (hψ : ∀ {i j} (h : r i j) (x : End (Q i)),
      ψ j (S.down h ≫ x ≫ S.up h) = S'.down h ≫ ψ i x ≫ S'.up h)
    {i j N M : I} (hiN : r i N) (hjN : r j N) (hNM : r N M) (hiM : r i M) (hjM : r j M)
    (f : Q i ⟶ Q j) :
    S.transfer k S' (ψ M).toLinearMap hiM hjM f =
      S.transfer k S' (ψ N).toLinearMap hiN hjN f := by
  rw [transfer_apply, transfer_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply]
  have e1 : S.down hiM ≫ f ≫ S.up hjM =
      S.down hNM ≫ (S.down hiN ≫ f ≫ S.up hjN) ≫ S.up hNM := by
    rw [← S.down_comp hiN hNM hiM, ← S.up_comp hjN hNM hjM]
    simp only [Category.assoc]
  rw [e1, hψ hNM (S.down hiN ≫ f ≫ S.up hjN), ← S'.up_comp hiN hNM hiM,
    ← S'.down_comp hjN hNM hjM]
  simp

/-- The transfer through a fixed index respects composition. -/
theorem transfer_comp
    (hψ : ∀ {i j} (h : r i j) (x : End (Q i)),
      ψ j (S.down h ≫ x ≫ S.up h) = S'.down h ≫ ψ i x ≫ S'.up h)
    {i j l N : I} (hi : r i N) (hj : r j N) (hl : r l N) (f : Q i ⟶ Q j) (g : Q j ⟶ Q l) :
    S.transfer k S' (ψ N).toLinearMap hi hl (f ≫ g) =
      S.transfer k S' (ψ N).toLinearMap hi hj f ≫ S.transfer k S' (ψ N).toLinearMap hj hl g := by
  simp only [transfer_apply, AlgHom.toLinearMap_apply]
  have hj' := map_down_comp_up S S' ψ hψ hj
  have key : ψ N (S.down hi ≫ f ≫ S.up hj) ≫ ψ N (S.down hj ≫ S.up hj) ≫
      ψ N (S.down hj ≫ g ≫ S.up hl) = ψ N (S.down hi ≫ (f ≫ g) ≫ S.up hl) := by
    rw [← map_end_comp, ← map_end_comp]
    congr 1
    simp
  rw [← key, hj']
  simp only [Category.assoc]

/-- The transfer through a bijection of the endomorphisms of `Q N` and `Q' N` is a bijection. -/
theorem transfer_bijective
    (hψ : ∀ {i j} (h : r i j) (x : End (Q i)),
      ψ j (S.down h ≫ x ≫ S.up h) = S'.down h ≫ ψ i x ≫ S'.up h)
    {i j N : I} (hi : r i N) (hj : r j N) (hN : Function.Bijective (ψ N)) :
    Function.Bijective (S.transfer k S' (ψ N).toLinearMap hi hj) := by
  refine ⟨fun f g h => ?_, fun y => ?_⟩
  · have e := hN.1 ((compress_transfer S S' ψ hψ hi hj f).symm.trans
      ((congrArg (fun t => S'.down hi ≫ t ≫ S'.up hj) h).trans
        (compress_transfer S S' ψ hψ hi hj g)))
    have e' := congrArg (fun x : Q N ⟶ Q N => S.up hi ≫ x ≫ S.down hj) e
    simpa using e'
  · obtain ⟨x, hx⟩ := hN.2 (S'.down hi ≫ y ≫ S'.up hj)
    refine ⟨S.up hi ≫ x ≫ S.down hj, ?_⟩
    have e : ψ N (S.down hi ≫ (S.up hi ≫ x ≫ S.down hj) ≫ S.up hj) =
        ψ N (S.down hi ≫ S.up hi) ≫ ψ N x ≫ ψ N (S.down hj ≫ S.up hj) := by
      rw [← map_end_comp, ← map_end_comp]
      congr 1
      simp
    rw [transfer_apply, AlgHom.toLinearMap_apply, e, map_down_comp_up S S' ψ hψ hi,
      map_down_comp_up S S' ψ hψ hj, hx]
    simp

/-- For every pair of indices there is a linear map between the morphism spaces that is the
transfer through every index above both. -/
theorem exists_linearMap_aux (htrans : ∀ {i j l : I}, r i j → r j l → r i l)
    (hdir : ∀ {i N M : I}, r i N → r i M → ∃ K, r N K ∧ r M K)
    (hψ : ∀ {i j} (h : r i j) (x : End (Q i)),
      ψ j (S.down h ≫ x ≫ S.up h) = S'.down h ≫ ψ i x ≫ S'.up h) (i j : I) :
    ∃ φ : (Q i ⟶ Q j) →ₗ[k] (Q' i ⟶ Q' j), ∀ {N : I} (hi : r i N) (hj : r j N)
      (f : Q i ⟶ Q j), φ f = S.transfer k S' (ψ N).toLinearMap hi hj f := by
  by_cases h : ∃ N, r i N ∧ r j N
  · obtain ⟨N, hi, hj⟩ := h
    refine ⟨S.transfer k S' (ψ N).toLinearMap hi hj, fun {M} hiM hjM f => ?_⟩
    obtain ⟨K, hNK, hMK⟩ := hdir hi hiM
    rw [← transfer_eq S S' ψ hψ hi hj hNK (htrans hi hNK) (htrans hj hNK) f,
      transfer_eq S S' ψ hψ hiM hjM hMK (htrans hi hNK) (htrans hj hNK) f]
  · exact ⟨0, fun hi hj _ => absurd ⟨_, hi, hj⟩ h⟩

/-- **Transfer of the morphism spaces of a system of retracts.** Let two systems of retracts
`Q`, `Q'` over the same index type and algebra homomorphisms `ψ i : End (Q i) → End (Q' i)`
compatible with the retractions be given. If two indices without a common upper bound have no
nonzero morphisms between their objects in the first system, then there are linear maps
`(Q i ⟶ Q j) → (Q' i ⟶ Q' j)` extending the `ψ i`, compatible with composition, that send
`up` to `up` and `down` to `down`. They are bijections when the `ψ i` are and the same
vanishing holds in the second system. -/
theorem exists_linearMap (hrefl : ∀ i : I, r i i) (htrans : ∀ {i j l : I}, r i j → r j l → r i l)
    (hdir : ∀ {i N M : I}, r i N → r i M → ∃ K, r N K ∧ r M K)
    (hzero : ∀ i j, (¬ ∃ N, r i N ∧ r j N) → ∀ f : Q i ⟶ Q j, f = 0)
    (hψ : ∀ {i j} (h : r i j) (x : End (Q i)),
      ψ j (S.down h ≫ x ≫ S.up h) = S'.down h ≫ ψ i x ≫ S'.up h) :
    ∃ φ : ∀ i j, (Q i ⟶ Q j) →ₗ[k] (Q' i ⟶ Q' j),
      (∀ i (x : End (Q i)), φ i i x = ψ i x) ∧
      (∀ {i j l} (f : Q i ⟶ Q j) (g : Q j ⟶ Q l), φ i l (f ≫ g) = φ i j f ≫ φ j l g) ∧
      (∀ {i j} (h : r i j), φ i j (S.up h) = S'.up h) ∧
      (∀ {i j} (h : r i j), φ j i (S.down h) = S'.down h) ∧
      ((∀ i, Function.Bijective (ψ i)) →
        (∀ i j, (¬ ∃ N, r i N ∧ r j N) → ∀ f : Q' i ⟶ Q' j, f = 0) →
        ∀ i j, Function.Bijective (φ i j)) := by
  choose φ hφ using exists_linearMap_aux S S' ψ htrans hdir hψ
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x
    rw [hφ i i (hrefl i) (hrefl i), transfer_apply]
    simp
  · intro i j l f g
    by_cases h1 : ∃ N, r i N ∧ r j N
    · by_cases h2 : ∃ N, r j N ∧ r l N
      · obtain ⟨N, hiN, hjN⟩ := h1
        obtain ⟨M, hjM, hlM⟩ := h2
        obtain ⟨K, hNK, hMK⟩ := hdir hjN hjM
        rw [hφ i l (htrans hiN hNK) (htrans hlM hMK), hφ i j (htrans hiN hNK) (htrans hjN hNK),
          hφ j l (htrans hjN hNK) (htrans hlM hMK)]
        exact transfer_comp S S' ψ hψ _ _ _ f g
      · obtain rfl : g = 0 := hzero j l h2 g
        rw [Limits.comp_zero, map_zero, map_zero, Limits.comp_zero]
    · obtain rfl : f = 0 := hzero i j h1 f
      rw [Limits.zero_comp, map_zero, map_zero, Limits.zero_comp]
  · intro i j h
    rw [hφ i j h (hrefl j), transfer_apply, AlgHom.toLinearMap_apply, S.up_refl, S'.down_refl,
      Category.comp_id, Category.comp_id, map_down_comp_up S S' ψ hψ h, S'.up_down_assoc]
  · intro i j h
    rw [hφ j i (hrefl j) h, transfer_apply, AlgHom.toLinearMap_apply, S.down_refl, S'.up_refl,
      Category.id_comp, Category.id_comp, map_down_comp_up S S' ψ hψ h, Category.assoc,
      S'.up_down, Category.comp_id]
  · intro hb hzero' i j
    by_cases h : ∃ N, r i N ∧ r j N
    · obtain ⟨N, hi, hj⟩ := h
      rw [show φ i j = S.transfer k S' (ψ N).toLinearMap hi hj from LinearMap.ext (hφ i j hi hj)]
      exact transfer_bijective S S' ψ hψ hi hj (hb N)
    · exact ⟨fun f g _ => (hzero i j h f).trans (hzero i j h g).symm,
        fun y => ⟨0, by rw [map_zero, hzero' i j h y]⟩⟩

end Linear

end RetractSystem

end KazhdanWenzl
