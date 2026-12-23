import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Classifier

/-!
# The algebra of products on roots

Let lines be given over a ring with, for some triples, the squares of their products, and with
maps into some of them known up to sign.  The choices of products and maps with these squares,
associative, symmetric and compatible, are the points of a finite algebra.

## Main definitions

* `LanglandsTheory.Hecke.RootTable`: the lines with the squares;
* `LanglandsTheory.Hecke.RootTable.Solution`: the choices over an algebra.

## Main results

* `LanglandsTheory.Hecke.RootTable.exists_universal`
-/

noncomputable section

universe u w

open CategoryTheory LanglandsSpectral
open scoped TensorProduct

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k]

/-- Lines with the squares of products, and of maps into some of them. -/
structure RootTable (A : CommAlgCat.{u} k) where
  /-- The names of the lines. -/
  Index : Type
  finite : Finite Index
  /-- The lines. -/
  line : Index → ModuleCat.{u} A
  invertible (D : Index) : Module.Invertible A (line D)
  /-- The third line is to be the product of the first two. -/
  Split : Index → Index → Index → Prop
  /-- The square of a product. -/
  mulSquare {D₁ D₂ D₃ : Index} : Split D₁ D₂ D₃ →
    (line D₁ ⊗[A] line D₂) ⊗[A] (line D₁ ⊗[A] line D₂) →ₗ[A] line D₃ ⊗[A] line D₃
  /-- The names of the maps into lines. -/
  Extra : Type
  finiteExtra : Finite Extra
  /-- The target of a map. -/
  target : Extra → Index
  /-- The source of a map. -/
  source : Extra → ModuleCat.{u} A
  invertibleSource (p : Extra) : Module.Invertible A (source p)
  /-- The square of a map. -/
  extraSquare (p : Extra) :
    source p ⊗[A] source p →ₗ[A] line (target p) ⊗[A] line (target p)
  /-- The third map is to be compatible with the products of the first two. -/
  ExtraSplit : Extra → Extra → Extra → Prop
  split_target {p q r : Extra} : ExtraSplit p q r → Split (target p) (target q) (target r)
  /-- The product of sources. -/
  sourceMul {p q r : Extra} : ExtraSplit p q r → source p ⊗[A] source q →ₗ[A] source r

namespace RootTable

variable {A : CommAlgCat.{u} k} (T : RootTable A)

/-- Products and maps with the given squares over an algebra. -/
structure Solution {S : CommAlgCat.{u} k} (τ : A ⟶ S) where
  /-- The lines over the algebra. -/
  line : T.Index → ModuleCat.{u} S
  invertible (D : T.Index) : Module.Invertible S (line D)
  /-- The base changes. -/
  base (D : T.Index) : T.line D →ₛₗ[τ.hom.toRingHom] line D
  span_base (D : T.Index) : Submodule.span S (Set.range (base D)) = ⊤
  /-- The products. -/
  mul {D₁ D₂ D₃ : T.Index} : T.Split D₁ D₂ D₃ → line D₁ ⊗[S] line D₂ →ₗ[S] line D₃
  mul_square {D₁ D₂ D₃ : T.Index} (h : T.Split D₁ D₂ D₃) (x y : T.line D₁ ⊗[A] T.line D₂) :
    mul h (TensorProduct.map (base D₁) (base D₂) x) ⊗ₜ[S]
        mul h (TensorProduct.map (base D₁) (base D₂) y) =
      TensorProduct.map (base D₃) (base D₃) (T.mulSquare h (x ⊗ₜ y))
  /-- The maps. -/
  extra (p : T.Extra) : T.source p →ₛₗ[τ.hom.toRingHom] line (T.target p)
  extra_square (p : T.Extra) (x y : T.source p) :
    extra p x ⊗ₜ[S] extra p y =
      TensorProduct.map (base (T.target p)) (base (T.target p)) (T.extraSquare p (x ⊗ₜ y))
  mul_assoc {D₁ D₂ D₃ D₁₂ D₂₃ D : T.Index} (h₁₂ : T.Split D₁ D₂ D₁₂) (h : T.Split D₁₂ D₃ D)
    (h₂₃ : T.Split D₂ D₃ D₂₃) (h' : T.Split D₁ D₂₃ D) (x : T.line D₁) (y : T.line D₂)
    (z : T.line D₃) :
    mul h (mul h₁₂ (base D₁ x ⊗ₜ base D₂ y) ⊗ₜ base D₃ z) =
      mul h' (base D₁ x ⊗ₜ mul h₂₃ (base D₂ y ⊗ₜ base D₃ z))
  mul_comm {D₁ D₂ D₃ : T.Index} (h : T.Split D₁ D₂ D₃) (h' : T.Split D₂ D₁ D₃) (x : T.line D₁)
    (y : T.line D₂) : mul h' (base D₂ y ⊗ₜ base D₁ x) = mul h (base D₁ x ⊗ₜ base D₂ y)
  extra_mul {p q r : T.Extra} (h : T.ExtraSplit p q r) (x : T.source p) (y : T.source q) :
    extra r (T.sourceMul h (x ⊗ₜ y)) = mul (T.split_target h) (extra p x ⊗ₜ extra q y)

variable {T}

/-- A map of algebras carries one solution to another. -/
def Solution.IsCarried {B S : CommAlgCat.{u} k} {σ : A ⟶ B} {τ : A ⟶ S} (s : T.Solution σ)
    (s' : T.Solution τ) (π : B ⟶ S) : Prop :=
  σ ≫ π = τ ∧ ∀ r : ∀ D, s.line D →ₛₗ[π.hom.toRingHom] s'.line D,
    (∀ D x, r D (s.base D x) = s'.base D x) →
      (∀ {D₁ D₂ D₃ : T.Index} (h : T.Split D₁ D₂ D₃) (u : s.line D₁) (v : s.line D₂),
        r D₃ (s.mul h (u ⊗ₜ v)) = s'.mul h (r D₁ u ⊗ₜ r D₂ v)) ∧
      ∀ p x, r (T.target p) (s.extra p x) = s'.extra p x

/-- Semilinear maps of lines commute with products when they do on the images of generators. -/
theorem map_product {B S : CommAlgCat.{u} k} {σ : A ⟶ B} {π : B ⟶ S}
    {M₁ M₂ : ModuleCat.{u} A} {N₁ N₂ N₃ : ModuleCat.{u} B} {L₁ L₂ L₃ : ModuleCat.{u} S}
    {i₁ : M₁ →ₛₗ[σ.hom.toRingHom] N₁} {i₂ : M₂ →ₛₗ[σ.hom.toRingHom] N₂}
    (h₁ : Submodule.span B (Set.range i₁) = ⊤) (h₂ : Submodule.span B (Set.range i₂) = ⊤)
    (μ : N₁ ⊗[B] N₂ →ₗ[B] N₃) (m : L₁ ⊗[S] L₂ →ₗ[S] L₃) (r₁ : N₁ →ₛₗ[π.hom.toRingHom] L₁)
    (r₂ : N₂ →ₛₗ[π.hom.toRingHom] L₂) (r₃ : N₃ →ₛₗ[π.hom.toRingHom] L₃)
    (h : ∀ x y, r₃ (μ (i₁ x ⊗ₜ i₂ y)) = m (r₁ (i₁ x) ⊗ₜ r₂ (i₂ y))) (u : N₁) (v : N₂) :
    r₃ (μ (u ⊗ₜ v)) = m (r₁ u ⊗ₜ r₂ v) := by
  have key : r₃.comp μ = m.comp (TensorProduct.map r₁ r₂) :=
    tensor_ext_of_span h₁ h₂ fun x y => h x y
  exact LinearMap.congr_fun key (u ⊗ₜ v)

variable (T)

/-- **The solutions form a finite algebra.** -/
theorem exists_universal :
    ∃ (B : CommAlgCat.{u} k) (σ : A ⟶ B) (s : T.Solution σ), σ.hom.toRingHom.Finite ∧
      ∀ (S : CommAlgCat.{u} k) (τ : A ⟶ S) (s' : T.Solution τ), ∃! π, s.IsCarried s' π := by
  have := T.finite
  have := T.finiteExtra
  have := T.invertible
  have := T.invertibleSource
  let J := {t : T.Index × T.Index × T.Index // T.Split t.1 t.2.1 t.2.2} ⊕ T.Extra
  let M : J → ModuleCat.{u} A :=
    Sum.elim (fun t => ModuleCat.of A (T.line t.1.1 ⊗[A] T.line t.1.2.1)) T.source
  let tgt : J → T.Index := Sum.elim (fun t => t.1.2.2) T.target
  have : ∀ j, Module.Invertible A (M j) := by
    rintro (t | p)
    · exact inferInstanceAs (Module.Invertible A (_ ⊗[A] _))
    · exact T.invertibleSource p
  let θ : ∀ j, M j ⊗[A] M j →ₗ[A] T.line (tgt j) ⊗[A] T.line (tgt j) := fun j => match j with
    | Sum.inl t => T.mulSquare t.2
    | Sum.inr p => T.extraSquare p
  obtain ⟨B, σ, N, hN, ι, φ, hfin, hι, hφ, huniv⟩ :=
    exists_finite_tensorSquareMaps M T.line tgt θ
  let φT : ∀ {D₁ D₂ D₃ : T.Index}, T.Split D₁ D₂ D₃ →
      T.line D₁ ⊗[A] T.line D₂ →ₛₗ[σ.hom.toRingHom] N D₃ :=
    fun {D₁ D₂ D₃} h => φ (Sum.inl ⟨(D₁, D₂, D₃), h⟩)
  let φP : ∀ p, T.source p →ₛₗ[σ.hom.toRingHom] N (T.target p) := fun p => φ (Sum.inr p)
  choose μ hμ _ using fun {D₁ D₂ D₃ : T.Index} (h : T.Split D₁ D₂ D₃) =>
    existsUnique_semilinear_extension (τ := RingHom.id B) (ν := σ.hom.toRingHom)
      (span_range_tensorMap (hι D₁) (hι D₂)) (fun _ => rfl) (φT h)
  -- the equations
  let K₁ := Σ q : {q : T.Index × T.Index × T.Index × T.Index × T.Index × T.Index //
    T.Split q.1 q.2.1 q.2.2.2.1 ∧ T.Split q.2.2.2.1 q.2.2.1 q.2.2.2.2.2 ∧
      T.Split q.2.1 q.2.2.1 q.2.2.2.2.1 ∧ T.Split q.1 q.2.2.2.2.1 q.2.2.2.2.2},
    T.line q.1.1 × T.line q.1.2.1 × T.line q.1.2.2.1
  let K₂ := Σ q : {q : T.Index × T.Index × T.Index //
      T.Split q.1 q.2.1 q.2.2 ∧ T.Split q.2.1 q.1 q.2.2}, T.line q.1.1 × T.line q.1.2.1
  let K₃ := Σ q : {q : T.Extra × T.Extra × T.Extra // T.ExtraSplit q.1 q.2.1 q.2.2},
    T.source q.1.1 × T.source q.1.2.1
  let K := K₁ ⊕ K₂ ⊕ K₃
  let kt : K → T.Index := fun i => match i with
    | Sum.inl ⟨q, _⟩ => q.1.2.2.2.2.2
    | Sum.inr (Sum.inl ⟨q, _⟩) => q.1.2.2
    | Sum.inr (Sum.inr ⟨q, _⟩) => T.target q.1.2.2
  let d : ∀ i : K, N (kt i) := fun i => match i with
    | Sum.inl ⟨⟨(D₁, D₂, D₃, _, _, D), h₁₂, h, h₂₃, h'⟩, x, y, z⟩ =>
      (μ h (μ h₁₂ (ι D₁ x ⊗ₜ ι D₂ y) ⊗ₜ ι D₃ z) : N D) -
        μ h' (ι D₁ x ⊗ₜ μ h₂₃ (ι D₂ y ⊗ₜ ι D₃ z))
    | Sum.inr (Sum.inl ⟨⟨(D₁, D₂, D₃), h, h'⟩, x, y⟩) =>
      (μ h' (ι D₂ y ⊗ₜ ι D₁ x) : N D₃) - μ h (ι D₁ x ⊗ₜ ι D₂ y)
    | Sum.inr (Sum.inr ⟨⟨(p, q, r), h⟩, x, y⟩) =>
      (φP r (T.sourceMul h (x ⊗ₜ y)) : N (T.target r)) -
        μ (T.split_target h) (φP p x ⊗ₜ φP q y)
  obtain ⟨Z, hZ⟩ := exists_ideal_killing (fun i => N (kt i)) d
  let qB : B ⟶ CommAlgCat.of k (B ⧸ Z) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k Z)
  let B₂ : CommAlgCat.{u} k := CommAlgCat.of k (B ⧸ Z)
  let q : B ⟶ B₂ := qB
  choose L i hL hi using fun D => exists_baseChange_line (σ ≫ q).hom.toRingHom (T.line D)
  choose r hr _ using fun D => existsUnique_semilinear_extension (τ := q.hom.toRingHom) (hι D)
    (fun _ => rfl : ∀ x, (σ ≫ q).hom.toRingHom x = q.hom.toRingHom (σ.hom x)) (i D)
  let φ₂T : ∀ {D₁ D₂ D₃ : T.Index}, T.Split D₁ D₂ D₃ →
      T.line D₁ ⊗[A] T.line D₂ →ₛₗ[(σ ≫ q).hom.toRingHom] L D₃ := fun {_ _ D₃} h =>
    { toFun := fun x => r D₃ (φT h x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun a x => by rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]; rfl }
  let φ₂P : ∀ p, T.source p →ₛₗ[(σ ≫ q).hom.toRingHom] L (T.target p) := fun p =>
    { toFun := fun x => r (T.target p) (φP p x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun a x => by rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]; rfl }
  choose m hm _ using fun {D₁ D₂ D₃ : T.Index} (h : T.Split D₁ D₂ D₃) =>
    existsUnique_semilinear_extension (τ := RingHom.id B₂) (ν := (σ ≫ q).hom.toRingHom)
      (span_range_tensorMap (hi D₁) (hi D₂)) (fun _ => rfl) (φ₂T h)
  have hlin : ∀ {D₁ D₂ D₃ : T.Index} (h : T.Split D₁ D₂ D₃) u v,
      r D₃ (μ h (u ⊗ₜ v)) = m h (r D₁ u ⊗ₜ r D₂ v) := fun {D₁ D₂ _} h =>
    map_product (hι D₁) (hι D₂) (μ h) (m h) (r D₁) (r D₂) (r _) fun x y => by
      rw [hr, hr]
      exact (congrArg (r _) (hμ h (x ⊗ₜ y))).trans (hm h (x ⊗ₜ y)).symm
  have hrspan : ∀ D, Submodule.span B₂ (Set.range (r D)) = ⊤ := fun D =>
    span_range_of_comp (hi D) (hr D)
  have hd : ∀ j : K, r (kt j) (d j) = 0 :=
    (hZ B₂ q (fun j => L (kt j)) (fun j => r (kt j)) fun j => hrspan _).1
      fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 hx
  have hrr : ∀ D (z : T.line D ⊗[A] T.line D),
      TensorProduct.map (r D) (r D) (TensorProduct.map (ι D) (ι D) z) =
        TensorProduct.map (i D) (i D) z := fun D z => by
    induction z using TensorProduct.induction_on with
    | zero => simp only [LinearMap.map_zero]
    | add a b ha hb => simp only [LinearMap.map_add, ha, hb]
    | tmul x y => rw [TensorProduct.map_tmul, TensorProduct.map_tmul, hr, hr,
      TensorProduct.map_tmul]
  let s : T.Solution (σ ≫ q) :=
    { line := L
      invertible := hL
      base := i
      span_base := hi
      mul := fun h => m h
      mul_square := fun {D₁ D₂ D₃} h x y => by
        change m h _ ⊗ₜ[B₂] m h _ = _
        rw [hm, hm, ← hrr]
        exact congrArg (TensorProduct.map (r D₃) (r D₃)) (hφ (Sum.inl ⟨(D₁, D₂, D₃), h⟩) x y)
      extra := φ₂P
      extra_square := fun p x y =>
        (congrArg (TensorProduct.map (r _) (r _)) (hφ (Sum.inr p) x y)).trans (hrr _ _)
      mul_assoc := fun {D₁ D₂ D₃ D₁₂ D₂₃ D} h₁₂ h h₂₃ h' x y z => by
        have h0 := hd (Sum.inl ⟨⟨(D₁, D₂, D₃, D₁₂, D₂₃, D), h₁₂, h, h₂₃, h'⟩, x, y, z⟩)
        change r D (μ h (μ h₁₂ (ι D₁ x ⊗ₜ ι D₂ y) ⊗ₜ ι D₃ z) -
          μ h' (ι D₁ x ⊗ₜ μ h₂₃ (ι D₂ y ⊗ₜ ι D₃ z))) = 0 at h0
        rw [map_sub, sub_eq_zero, hlin, hlin, hlin, hlin, hr, hr, hr] at h0
        exact h0
      mul_comm := fun {D₁ D₂ D₃} h h' x y => by
        have h0 := hd (Sum.inr (Sum.inl ⟨⟨(D₁, D₂, D₃), h, h'⟩, x, y⟩))
        change r D₃ (μ h' (ι D₂ y ⊗ₜ ι D₁ x) - μ h (ι D₁ x ⊗ₜ ι D₂ y)) = 0 at h0
        rw [map_sub, sub_eq_zero, hlin, hlin, hr, hr] at h0
        exact h0
      extra_mul := fun {p q r'} h x y => by
        have h0 := hd (Sum.inr (Sum.inr ⟨⟨(p, q, r'), h⟩, x, y⟩))
        change r (T.target r') (φP r' (T.sourceMul h (x ⊗ₜ y)) -
          μ (T.split_target h) (φP p x ⊗ₜ φP q y)) = 0 at h0
        rw [map_sub, sub_eq_zero, hlin] at h0
        exact h0 }
  refine ⟨B₂, σ ≫ q, s, (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hfin,
    fun S τ s' => ?_⟩
  have := s'.invertible
  let φ' : ∀ j, M j →ₛₗ[τ.hom.toRingHom] s'.line (tgt j) := fun j => match j with
    | Sum.inl t => (s'.mul t.2).comp (TensorProduct.map (s'.base t.1.1) (s'.base t.1.2.1))
    | Sum.inr p => s'.extra p
  obtain ⟨π₀, ⟨hπ₀, hπ₀'⟩, huniq⟩ := huniv S τ s'.line s'.base φ' s'.span_base (fun j => by
    rcases j with t | p
    · exact s'.mul_square t.2
    · exact s'.extra_square p)
  choose r₀ hr₀ _ using fun D => existsUnique_semilinear_extension (τ := π₀.hom.toRingHom) (hι D)
    (fun x => (congrArg (fun f : A ⟶ S => f.hom x) hπ₀).symm :
      ∀ x, τ.hom.toRingHom x = π₀.hom.toRingHom (σ.hom x)) (s'.base D)
  have hlin₀ : ∀ {D₁ D₂ D₃ : T.Index} (h : T.Split D₁ D₂ D₃) u v,
      r₀ D₃ (μ h (u ⊗ₜ v)) = s'.mul h (r₀ D₁ u ⊗ₜ r₀ D₂ v) := fun {D₁ D₂ D₃} h =>
    map_product (hι D₁) (hι D₂) (μ h) (s'.mul h) (r₀ D₁) (r₀ D₂) (r₀ _) fun x y => by
      rw [hr₀, hr₀]
      exact (congrArg (r₀ D₃) (hμ h (x ⊗ₜ y))).trans
        (hπ₀' (Sum.inl ⟨(D₁, D₂, D₃), h⟩) (r₀ D₃) (hr₀ D₃) (x ⊗ₜ y))
  have hP₀ : ∀ p x, r₀ (T.target p) (φP p x) = s'.extra p x := fun p =>
    hπ₀' (Sum.inr p) (r₀ _) (hr₀ _)
  have hd₀ : ∀ j : K, r₀ (kt j) (d j) = 0 := by
    rintro (⟨⟨⟨D₁, D₂, D₃, D₁₂, D₂₃, D⟩, h₁₂, h, h₂₃, h'⟩, x, y, z⟩ |
      ⟨⟨⟨D₁, D₂, D₃⟩, h, h'⟩, x, y⟩ | ⟨⟨⟨p, q, r'⟩, h⟩, x, y⟩)
    · change r₀ D (μ h (μ h₁₂ (ι D₁ x ⊗ₜ ι D₂ y) ⊗ₜ ι D₃ z) -
        μ h' (ι D₁ x ⊗ₜ μ h₂₃ (ι D₂ y ⊗ₜ ι D₃ z))) = 0
      rw [map_sub, sub_eq_zero, hlin₀, hlin₀, hlin₀, hlin₀, hr₀, hr₀, hr₀]
      exact s'.mul_assoc h₁₂ h h₂₃ h' x y z
    · change r₀ D₃ (μ h' (ι D₂ y ⊗ₜ ι D₁ x) - μ h (ι D₁ x ⊗ₜ ι D₂ y)) = 0
      rw [map_sub, sub_eq_zero, hlin₀, hlin₀, hr₀, hr₀]
      exact s'.mul_comm h h' x y
    · change r₀ (T.target r') (φP r' (T.sourceMul h (x ⊗ₜ y)) -
        μ (T.split_target h) (φP p x ⊗ₜ φP q y)) = 0
      rw [map_sub, sub_eq_zero, hlin₀, hP₀, hP₀, hP₀]
      exact s'.extra_mul h x y
  have hspan₀ : ∀ D, Submodule.span S (Set.range (r₀ D)) = ⊤ := fun D =>
    span_range_of_comp (s'.span_base D) (hr₀ D)
  have hker : Z ≤ RingHom.ker π₀.hom.toRingHom :=
    (hZ S π₀ (fun j => s'.line (kt j)) (fun j => r₀ (kt j)) fun j => hspan₀ _).2 hd₀
  let π : B₂ ⟶ S := CommAlgCat.ofHom (Ideal.Quotient.liftₐ Z π₀.hom fun a ha => hker ha)
  have hqπ : q ≫ π = π₀ := CommAlgCat.hom_ext (AlgHom.ext fun a => rfl)
  have hcomm : ∀ {D : T.Index} (r' : L D →ₛₗ[π.hom.toRingHom] s'.line D),
      (∀ x, r' (i D x) = s'.base D x) → ∀ u, r' (r D u) = r₀ D u := by
    intro D r' hr' u
    obtain ⟨r'', -, hu⟩ := existsUnique_semilinear_extension (τ := π₀.hom.toRingHom) (hι D)
      (fun x => (congrArg (fun f : A ⟶ S => f.hom x) hπ₀).symm :
        ∀ x, τ.hom.toRingHom x = π₀.hom.toRingHom (σ.hom x)) (s'.base D)
    let rr : N D →ₛₗ[π₀.hom.toRingHom] s'.line D :=
      { toFun := fun u => r' (r D u)
        map_add' := fun u v => by rw [map_add, map_add]
        map_smul' := fun a u => by rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]; rfl }
    have e : rr = r₀ D :=
      (hu rr fun x => (congrArg r' (hr D x)).trans (hr' x)).trans (hu _ (hr₀ D)).symm
    exact LinearMap.congr_fun e u
  refine ⟨π, ⟨by rw [Category.assoc, hqπ, hπ₀], fun r' hr' => ⟨fun {D₁ D₂ D₃} h => ?_, fun p x =>
    ?_⟩⟩, fun π' hπ' => ?_⟩
  · exact map_product (hi D₁) (hi D₂) (m h) (s'.mul h) (r' D₁) (r' D₂) (r' D₃) fun x y => by
      rw [hr', hr']
      refine (congrArg (r' D₃) (hm h (x ⊗ₜ y))).trans ((hcomm (r' D₃) (hr' D₃) _).trans ?_)
      exact hπ₀' (Sum.inl ⟨(D₁, D₂, D₃), h⟩) (r₀ D₃) (hr₀ D₃) (x ⊗ₜ y)
  · exact (hcomm (r' _) (hr' _) _).trans (hP₀ p x)
  · choose r' hr' _ using fun D => existsUnique_semilinear_extension (τ := π'.hom.toRingHom) (hi D)
      (fun x => (congrArg (fun f : A ⟶ S => f.hom x) hπ'.1).symm :
        ∀ x, τ.hom.toRingHom x = π'.hom.toRingHom ((σ ≫ q).hom x)) (s'.base D)
    obtain ⟨hmul', hextra'⟩ := hπ'.2 r' hr'
    have hq' : q ≫ π' = π₀ := huniq _ ⟨(Category.assoc _ _ _).symm.trans hπ'.1, fun j r'' hr'' => by
      let rr : ∀ D, N D →ₛₗ[(q ≫ π').hom.toRingHom] s'.line D := fun D =>
        { toFun := fun u => r' D (r D u)
          map_add' := fun u v => by rw [map_add, map_add]
          map_smul' := fun a u => by rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ]; rfl }
      obtain ⟨_, -, hu⟩ := existsUnique_semilinear_extension (τ := (q ≫ π').hom.toRingHom)
        (hι (tgt j)) (fun x => (congrArg (fun f : A ⟶ S => f.hom x) hπ'.1).symm :
          ∀ x, τ.hom.toRingHom x = (q ≫ π').hom.toRingHom (σ.hom x)) (s'.base (tgt j))
      have e : r'' = rr (tgt j) := (hu r'' hr'').trans
        (hu _ fun x => (congrArg (r' _) (hr _ x)).trans (hr' _ x)).symm
      intro x
      rw [e]
      rcases j with t | p
      · obtain ⟨⟨D₁, D₂, D₃⟩, h⟩ := t
        change r' D₃ (φ₂T h x) = (s'.mul h) (TensorProduct.map (s'.base D₁) (s'.base D₂) x)
        induction x using TensorProduct.induction_on with
        | zero => simp only [LinearMap.map_zero]
        | add a b ha hb => simp only [LinearMap.map_add, ha, hb]
        | tmul a b =>
          rw [← hm h (a ⊗ₜ b), TensorProduct.map_tmul, hmul', hr', hr', TensorProduct.map_tmul]
      · exact hextra' p x⟩
    refine CommAlgCat.hom_ext (AlgHom.ext fun b => ?_)
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact congrArg (fun f : B ⟶ S => f.hom b) (hq'.trans hqπ.symm)

end RootTable

end LanglandsTheory.Hecke
