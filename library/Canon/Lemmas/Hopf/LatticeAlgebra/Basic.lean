/-
The relations of the lattice algebra of a ciliated graph, its universal property and the normal
form of its elements.
-/
import Canon.Hopf.LatticeAlgebra

/-!
# The lattice algebra: relations, universal property, normal form

* The defining relations, as identities between the generators `gauge` and `link`.
* `Hopf.LatticeAlgebra.lift`: a homomorphism of algebras out of the lattice algebra is given by
  a homomorphism on `G` and elements for the link generators that satisfy the relations.
* `Hopf.LatticeAlgebra.span_wordProd_mul_gauge`: every element is a linear combination of
  products `U^{I₁}_{α₁}(i₁) ⋯ U^{Iₙ}_{αₙ}(iₙ) ξ`.
-/

open TensorProduct

noncomputable section

namespace Hopf.LatticeAlgebra

variable {S L ι : Type*} [Fintype S] [DecidableEq S] {G : S → Type*} [∀ x, Ring (G x)]
  [∀ x, HopfAlgebra ℂ (G x)] {n : ι → Type*} [∀ I, Fintype (n I)] [∀ I, DecidableEq (n I)]
  (Γ : Combinatorics.CiliatedLinkGraph S L)
  (hΓ : (∀ i, Γ.target (Γ.reverse i) ≠ Γ.target i) ∧
    Function.Injective fun i => (Γ.target (Γ.reverse i), Γ.target i)) (D : GaugeData G n)

/-- The relation (1). -/
theorem Rel.one : Rel Γ D (freeGauge 1) 1 :=
  .inl ⟨rfl, rfl⟩

/-- The relation (2). -/
theorem Rel.covariance (ξ : ⨂[ℂ] x, G x) (i : L) (I : ι) (α : n I × n I) :
    Rel Γ D (freeGauge ξ * freeLink i I α)
      (∑ β, freeLink i I β * freeGauge (coeffComul Γ D i I β α ξ)) :=
  .inr (.inr (.inr (.inr (.inl ⟨ξ, i, I, α, rfl, rfl⟩))))

/-- The relation (3) for the products on one link. -/
theorem Rel.fusion (i : L) (I J : ι) (α : n I × n I) (β : n J × n J) :
    Rel Γ D (freeLink i I α * freeLink i J β)
      (∑ K ∈ (D.mult I J).support, ∑ a : Fin (D.mult I J K), ∑ γ,
        D.edgeCg Γ i I J K a γ (α, β) • freeLink i K γ) :=
  .inr (.inr (.inr (.inr (.inr (.inl ⟨i, I, J, α, β, rfl, rfl⟩)))))

/-- The first relation (3) for the two orientations of a link. -/
theorem Rel.mul_reverse (i : L) (I : ι) (a c : n I) :
    Rel Γ D (∑ b, freeLink i I (a, b) * freeLink (Γ.reverse i) I (b, c))
      (if a = c then 1 else 0) :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, I, a, c, rfl, rfl⟩))))))

/-- The second relation (3) for the two orientations of a link. -/
theorem Rel.reverse_mul (i : L) (I : ι) (a c : n I) :
    Rel Γ D (∑ b, freeLink (Γ.reverse i) I (a, b) * freeLink i I (b, c))
      (if a = c then 1 else 0) :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, I, a, c, rfl, rfl⟩)))))))

/-- The relation (4) for two different links that point to one vertex. -/
theorem Rel.braid_lt (i j : L) (h : Γ.target i = Γ.target j)
    (hij : (Γ.order (Γ.target j)).lt ⟨i, h⟩ ⟨j, rfl⟩) (I J : ι) (α : n I × n I)
    (β : n J × n J) :
    Rel Γ D (freeLink i I α * freeLink j J β)
      (∑ γ, ∑ δ, braidCoeff Γ D i j I J δ α γ β •
        (freeLink j J γ * freeLink i I δ)) :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    ⟨i, j, I, J, α, β, .inl ⟨h, hij⟩, rfl, rfl⟩)))))))

/-- The relation (4) for two links without a common endpoint. -/
theorem Rel.braid_apart (i j : L) (htt : Γ.target i ≠ Γ.target j)
    (hts : Γ.target i ≠ Γ.target (Γ.reverse j)) (hst : Γ.target (Γ.reverse i) ≠ Γ.target j)
    (hss : Γ.target (Γ.reverse i) ≠ Γ.target (Γ.reverse j)) (I J : ι) (α : n I × n I)
    (β : n J × n J) :
    Rel Γ D (freeLink i I α * freeLink j J β)
      (∑ γ, ∑ δ, braidCoeff Γ D i j I J δ α γ β •
        (freeLink j J γ * freeLink i I δ)) :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
    ⟨i, j, I, J, α, β, .inr ⟨htt, hts, hst, hss⟩, rfl, rfl⟩)))))))

/-- The class of the free generator `freeGauge ξ` in the lattice algebra is `gauge Γ hΓ D ξ`. -/
theorem mkAlgHom_freeGauge (ξ : ⨂[ℂ] x, G x) :
    RingQuot.mkAlgHom ℂ (Rel Γ D) (freeGauge ξ) = gauge Γ hΓ D ξ :=
  rfl

/-- The class of the free generator `freeLink i I α` in the lattice algebra is `link Γ hΓ D i I α`.
-/
theorem mkAlgHom_freeLink (i : L) (I : ι) (α : n I × n I) :
    RingQuot.mkAlgHom ℂ (Rel Γ D) (freeLink i I α) = link Γ hΓ D i I α :=
  rfl

/-- Relation (2). -/
theorem gauge_mul_link (ξ : ⨂[ℂ] x, G x) (i : L) (I : ι) (α : n I × n I) :
    gauge Γ hΓ D ξ * link Γ hΓ D i I α =
      ∑ β, link Γ hΓ D i I β * gauge Γ hΓ D (coeffComul Γ D i I β α ξ) := by
  have h := RingQuot.mkAlgHom_rel ℂ (Rel.covariance (Γ := Γ) (D := D) ξ i I α)
  simp only [map_mul, map_sum] at h
  exact h

/-- Relation (3), products on one link. -/
theorem link_mul_link_self (i : L) (I J : ι) (α : n I × n I) (β : n J × n J) :
    link Γ hΓ D i I α * link Γ hΓ D i J β =
      ∑ K ∈ (D.mult I J).support, ∑ a : Fin (D.mult I J K), ∑ γ,
        D.edgeCg Γ i I J K a γ (α, β) • link Γ hΓ D i K γ := by
  have h := RingQuot.mkAlgHom_rel ℂ (Rel.fusion (Γ := Γ) (D := D) i I J α β)
  simp only [map_mul, map_sum, map_smul] at h
  exact h

/-- Relation (3), the first relation between the two orientations. -/
theorem sum_link_mul_link_reverse (i : L) (I : ι) (a c : n I) :
    ∑ b, link Γ hΓ D i I (a, b) * link Γ hΓ D (Γ.reverse i) I (b, c) =
      if a = c then 1 else 0 := by
  have h := RingQuot.mkAlgHom_rel ℂ (Rel.mul_reverse (Γ := Γ) (D := D) i I a c)
  simp only [map_mul, map_sum] at h
  rw [apply_ite (RingQuot.mkAlgHom ℂ (Rel Γ D)), map_one, map_zero] at h
  exact h

/-- Relation (3), the second relation between the two orientations. -/
theorem sum_link_reverse_mul_link (i : L) (I : ι) (a c : n I) :
    ∑ b, link Γ hΓ D (Γ.reverse i) I (a, b) * link Γ hΓ D i I (b, c) =
      if a = c then 1 else 0 := by
  have h := RingQuot.mkAlgHom_rel ℂ (Rel.reverse_mul (Γ := Γ) (D := D) i I a c)
  simp only [map_mul, map_sum] at h
  rw [apply_ite (RingQuot.mkAlgHom ℂ (Rel Γ D)), map_one, map_zero] at h
  exact h

/-- Relation (4) for two different links that point to one vertex. -/
theorem link_mul_link_of_lt (i j : L) (h : Γ.target i = Γ.target j)
    (hij : (Γ.order (Γ.target j)).lt ⟨i, h⟩ ⟨j, rfl⟩) (I J : ι) (α : n I × n I)
    (β : n J × n J) :
    link Γ hΓ D i I α * link Γ hΓ D j J β =
      ∑ γ, ∑ δ, braidCoeff Γ D i j I J δ α γ β •
        (link Γ hΓ D j J γ * link Γ hΓ D i I δ) := by
  have h := RingQuot.mkAlgHom_rel ℂ
    (Rel.braid_lt (Γ := Γ) (D := D) i j h hij I J α β)
  simp only [map_mul, map_sum, map_smul] at h
  exact h

/-- Relation (4) for two links without a common endpoint. -/
theorem link_mul_link_of_apart (i j : L) (htt : Γ.target i ≠ Γ.target j)
    (hts : Γ.target i ≠ Γ.target (Γ.reverse j)) (hst : Γ.target (Γ.reverse i) ≠ Γ.target j)
    (hss : Γ.target (Γ.reverse i) ≠ Γ.target (Γ.reverse j)) (I J : ι) (α : n I × n I)
    (β : n J × n J) :
    link Γ hΓ D i I α * link Γ hΓ D j J β =
      ∑ γ, ∑ δ, braidCoeff Γ D i j I J δ α γ β •
        (link Γ hΓ D j J γ * link Γ hΓ D i I δ) := by
  have h := RingQuot.mkAlgHom_rel ℂ
    (Rel.braid_apart (Γ := Γ) (D := D) i j htt hts hst hss I J α β)
  simp only [map_mul, map_sum, map_smul] at h
  exact h

section Lift

variable {A : Type*} [Ring A] [Algebra ℂ A] (φ : (⨂[ℂ] x, G x) →ₐ[ℂ] A) (u : ∀ (_ : L) (I : ι), n I × n I → A)

/-- The homomorphism of the free algebra on the generators that is `φ` on the elements of `G`
and sends `U^I_α(i)` to `u i I α`. -/
def freeLift : FreeAlgebra ℂ ((⨂[ℂ] x, G x) ⊕ L × Σ I, n I × n I) →ₐ[ℂ] A :=
  FreeAlgebra.lift ℂ (Sum.elim φ fun x => u x.1 x.2.1 x.2.2)

omit [Fintype S] [DecidableEq S] [∀ I, Fintype (n I)] [∀ I, DecidableEq (n I)] in
/-- The homomorphism `freeLift φ u` sends the free generator of an element `ξ` of `G` to `φ ξ`. -/
@[simp]
theorem freeLift_freeGauge (ξ : ⨂[ℂ] x, G x) : freeLift φ u (freeGauge ξ) = φ ξ := by
  rw [freeLift, freeGauge, FreeAlgebra.lift_ι_apply, Sum.elim_inl]

omit [Fintype S] [DecidableEq S] [∀ I, Fintype (n I)] [∀ I, DecidableEq (n I)] in
/-- The homomorphism `freeLift φ u` sends the free generator `U^I_α(i)` to `u i I α`. -/
@[simp]
theorem freeLift_freeLink (i : L) (I : ι) (α : n I × n I) :
    freeLift φ u (freeLink i I α) = u i I α := by
  rw [freeLift, freeLink, FreeAlgebra.lift_ι_apply, Sum.elim_inr]

/-- The universal property of the lattice algebra: a homomorphism `φ` of `G` into an algebra
`A` and elements `u i I α` of `A` that satisfy the relations (2), (3) and (4) define a
homomorphism of the lattice algebra into `A`. -/
def lift
    (hcov : ∀ (ξ : ⨂[ℂ] x, G x) (i : L) (I : ι) (α : n I × n I),
      φ ξ * u i I α = ∑ β, u i I β * φ (coeffComul Γ D i I β α ξ))
    (hfus : ∀ (i : L) (I J : ι) (α : n I × n I) (β : n J × n J),
      u i I α * u i J β =
        ∑ K ∈ (D.mult I J).support, ∑ a : Fin (D.mult I J K), ∑ γ, D.edgeCg Γ i I J K a γ (α, β) • u i K γ)
    (hmr : ∀ (i : L) (I : ι) (a c : n I),
      ∑ b, u i I (a, b) * u (Γ.reverse i) I (b, c) = if a = c then 1 else 0)
    (hrm : ∀ (i : L) (I : ι) (a c : n I),
      ∑ b, u (Γ.reverse i) I (a, b) * u i I (b, c) = if a = c then 1 else 0)
    (hlt : ∀ (i j : L) (h : Γ.target i = Γ.target j),
      (Γ.order (Γ.target j)).lt ⟨i, h⟩ ⟨j, rfl⟩ → ∀ (I J : ι) (α : n I × n I) (β : n J × n J),
        u i I α * u j J β =
          ∑ γ, ∑ δ, braidCoeff Γ D i j I J δ α γ β • (u j J γ * u i I δ))
    (hap : ∀ i j : L, Γ.target i ≠ Γ.target j → Γ.target i ≠ Γ.target (Γ.reverse j) →
      Γ.target (Γ.reverse i) ≠ Γ.target j → Γ.target (Γ.reverse i) ≠ Γ.target (Γ.reverse j) →
        ∀ (I J : ι) (α : n I × n I) (β : n J × n J),
          u i I α * u j J β =
            ∑ γ, ∑ δ, braidCoeff Γ D i j I J δ α γ β • (u j J γ * u i I δ)) :
    LatticeAlgebra Γ hΓ D →ₐ[ℂ] A :=
  RingQuot.liftAlgHom ℂ ⟨freeLift φ u, by
    intro x y h
    rcases h with ⟨rfl, rfl⟩ | ⟨ξ, η, rfl, rfl⟩ | ⟨c, ξ, rfl, rfl⟩ | ⟨ξ, η, rfl, rfl⟩ |
      ⟨ξ, i, I, α, rfl, rfl⟩ | ⟨i, I, J, α, β, rfl, rfl⟩ | ⟨i, I, a, c, rfl, rfl⟩ |
      ⟨i, I, a, c, rfl, rfl⟩ | ⟨i, j, I, J, α, β, hcase, rfl, rfl⟩
    · rw [freeLift_freeGauge, map_one, map_one]
    · rw [map_add, freeLift_freeGauge, freeLift_freeGauge, freeLift_freeGauge, map_add]
    · rw [map_smul, freeLift_freeGauge, freeLift_freeGauge, map_smul]
    · rw [map_mul, freeLift_freeGauge, freeLift_freeGauge, freeLift_freeGauge, map_mul]
    · simp only [map_mul, map_sum, freeLift_freeGauge, freeLift_freeLink]
      exact hcov ξ i I α
    · simp only [map_mul, map_sum, map_smul, freeLift_freeLink]
      exact hfus i I J α β
    · rw [apply_ite (freeLift φ u), map_one, map_zero, map_sum]
      simp only [map_mul, freeLift_freeLink]
      exact hmr i I a c
    · rw [apply_ite (freeLift φ u), map_one, map_zero, map_sum]
      simp only [map_mul, freeLift_freeLink]
      exact hrm i I a c
    · simp only [map_mul, map_sum, map_smul, freeLift_freeLink]
      rcases hcase with ⟨h, hij⟩ | ⟨htt, hts, hst, hss⟩
      · exact hlt i j h hij I J α β
      · exact hap i j htt hts hst hss I J α β⟩

variable {Γ hΓ D φ u}
variable {hcov : ∀ (ξ : ⨂[ℂ] x, G x) (i : L) (I : ι) (α : n I × n I),
      φ ξ * u i I α = ∑ β, u i I β * φ (coeffComul Γ D i I β α ξ)}
    {hfus : ∀ (i : L) (I J : ι) (α : n I × n I) (β : n J × n J),
      u i I α * u i J β =
        ∑ K ∈ (D.mult I J).support, ∑ a : Fin (D.mult I J K), ∑ γ, D.edgeCg Γ i I J K a γ (α, β) • u i K γ}
    {hmr : ∀ (i : L) (I : ι) (a c : n I),
      ∑ b, u i I (a, b) * u (Γ.reverse i) I (b, c) = if a = c then 1 else 0}
    {hrm : ∀ (i : L) (I : ι) (a c : n I),
      ∑ b, u (Γ.reverse i) I (a, b) * u i I (b, c) = if a = c then 1 else 0}
    {hlt : ∀ (i j : L) (h : Γ.target i = Γ.target j),
      (Γ.order (Γ.target j)).lt ⟨i, h⟩ ⟨j, rfl⟩ → ∀ (I J : ι) (α : n I × n I) (β : n J × n J),
        u i I α * u j J β =
          ∑ γ, ∑ δ, braidCoeff Γ D i j I J δ α γ β • (u j J γ * u i I δ)}
    {hap : ∀ i j : L, Γ.target i ≠ Γ.target j → Γ.target i ≠ Γ.target (Γ.reverse j) →
      Γ.target (Γ.reverse i) ≠ Γ.target j → Γ.target (Γ.reverse i) ≠ Γ.target (Γ.reverse j) →
        ∀ (I J : ι) (α : n I × n I) (β : n J × n J),
          u i I α * u j J β =
            ∑ γ, ∑ δ, braidCoeff Γ D i j I J δ α γ β • (u j J γ * u i I δ)}

/-- The homomorphism `lift` out of the lattice algebra sends the gauge transformation of `ξ` to `φ
ξ`. -/
@[simp]
theorem lift_gauge (ξ : ⨂[ℂ] x, G x) :
    lift Γ hΓ D φ u hcov hfus hmr hrm hlt hap (gauge Γ hΓ D ξ) = φ ξ := by
  rw [← mkAlgHom_freeGauge, lift, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact freeLift_freeGauge φ u ξ

/-- The homomorphism `lift` out of the lattice algebra sends the generator `U^I_α(i)` to `u i I α`.
-/
@[simp]
theorem lift_link (i : L) (I : ι) (α : n I × n I) :
    lift Γ hΓ D φ u hcov hfus hmr hrm hlt hap (link Γ hΓ D i I α) = u i I α := by
  rw [← mkAlgHom_freeLink, lift, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact freeLift_freeLink φ u i I α

end Lift

/-- Two homomorphisms out of the lattice algebra that agree on the generators are equal. -/
theorem algHom_ext {A : Type*} [Semiring A] [Algebra ℂ A] {f g : LatticeAlgebra Γ hΓ D →ₐ[ℂ] A}
    (hg : ∀ ξ, f (gauge Γ hΓ D ξ) = g (gauge Γ hΓ D ξ))
    (hl : ∀ i I α, f (link Γ hΓ D i I α) = g (link Γ hΓ D i I α)) : f = g := by
  refine RingQuot.ringQuot_ext' ℂ f g (FreeAlgebra.hom_ext (funext fun x => ?_))
  rcases x with ξ | ⟨i, I, α⟩
  · exact hg ξ
  · exact hl i I α

/-- The product `U^{I₁}_{α₁}(i₁) ⋯ U^{Iₙ}_{αₙ}(iₙ)` of the link generators along a word. -/
def wordProd (w : List (L × Σ I, n I × n I)) : LatticeAlgebra Γ hΓ D :=
  (w.map fun x => link Γ hΓ D x.1 x.2.1 x.2.2).prod

/-- The product of the link generators along the empty word is `1`. -/
theorem wordProd_nil : wordProd Γ hΓ D [] = 1 := by
  rw [wordProd, List.map_nil, List.prod_nil]

/-- The product of the link generators along a word with one more letter at its end is the product
along the word times the link generator of that letter. -/
theorem wordProd_append_singleton (w : List (L × Σ I, n I × n I)) (i : L) (I : ι)
    (α : n I × n I) :
    wordProd Γ hΓ D (w ++ [(i, ⟨I, α⟩)]) = wordProd Γ hΓ D w * link Γ hΓ D i I α := by
  rw [wordProd, wordProd, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton]

/-- Every element of the lattice algebra is a linear combination of products
`U^{I₁}_{α₁}(i₁) ⋯ U^{Iₙ}_{αₙ}(iₙ) ξ` with `n ≥ 0` and `ξ` in `G`. -/
theorem span_wordProd_mul_gauge :
    Submodule.span ℂ {x : LatticeAlgebra Γ hΓ D | ∃ (w : List (L × Σ I, n I × n I)) (ξ : ⨂[ℂ] x, G x),
      x = wordProd Γ hΓ D w * gauge Γ hΓ D ξ} = ⊤ := by
  set M := Submodule.span ℂ {x : LatticeAlgebra Γ hΓ D | ∃ (w : List (L × Σ I, n I × n I)) (ξ : ⨂[ℂ] x, G x),
    x = wordProd Γ hΓ D w * gauge Γ hΓ D ξ} with hM
  have key : ∀ (x : FreeAlgebra ℂ ((⨂[ℂ] x, G x) ⊕ L × Σ I, n I × n I)) (b : LatticeAlgebra Γ hΓ D),
      b ∈ M → b * RingQuot.mkAlgHom ℂ (Rel Γ D) x ∈ M := by
    intro x
    induction x using FreeAlgebra.induction with
    | grade0 c =>
      intro b hb
      rw [AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def]
      exact M.smul_mem c hb
    | grade1 x =>
      intro b hb
      rcases x with η | ⟨i, I, α⟩
      · refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
        · rintro _ ⟨w, ξ, rfl⟩
          refine Submodule.subset_span ⟨w, ξ * η, ?_⟩
          rw [map_mul, mul_assoc]
          rfl
        · rw [zero_mul]
          exact M.zero_mem
        · intro a b _ _ ha hb
          rw [add_mul]
          exact M.add_mem ha hb
        · intro c a _ ha
          rw [smul_mul_assoc]
          exact M.smul_mem c ha
      · refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
        · rintro _ ⟨w, ξ, rfl⟩
          change wordProd Γ hΓ D w * gauge Γ hΓ D ξ * link Γ hΓ D i I α ∈ M
          rw [mul_assoc, gauge_mul_link, Finset.mul_sum]
          refine M.sum_mem fun β _ => Submodule.subset_span
            ⟨w ++ [(i, ⟨I, β⟩)], coeffComul Γ D i I β α ξ, ?_⟩
          rw [wordProd_append_singleton, mul_assoc]
        · rw [zero_mul]
          exact M.zero_mem
        · intro a b _ _ ha hb
          rw [add_mul]
          exact M.add_mem ha hb
        · intro c a _ ha
          rw [smul_mul_assoc]
          exact M.smul_mem c ha
    | add x y hx hy =>
      intro b hb
      rw [map_add, mul_add]
      exact M.add_mem (hx b hb) (hy b hb)
    | mul x y hx hy =>
      intro b hb
      rw [map_mul, ← mul_assoc]
      exact hy _ (hx b hb)
  have h1 : (1 : LatticeAlgebra Γ hΓ D) ∈ M :=
    Submodule.subset_span ⟨[], 1, by rw [wordProd_nil, map_one, mul_one]⟩
  refine eq_top_iff.mpr fun b _ => ?_
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (Rel Γ D) b
  simpa only [one_mul] using key x 1 h1

end Hopf.LatticeAlgebra
