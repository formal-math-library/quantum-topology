/-
Translates of chains in the infinite cyclic covering of a knot complement.
-/
import Canon.Knot.BlanchfieldPairing
import Canon.Lemmas.Knot.Blanchfield.CrossingIndex
import Canon.Lemmas.Knot.Blanchfield.DeckTranslate

/-!
# Translates of chains

In an infinite cyclic covering `p` of a knot complement with covering transformation `t` only
finitely many translates of a chain meet a given chain.

## Main definitions

* `Knot.sphereProjection hp`: the covering followed by the inclusion in the sphere.
* `Knot.translate t k c`: the image of a chain under `t ^ k`.
* `Knot.Avoids t a b`: the chain `a` misses every translate of `b`.
* `Knot.IsAdmissible t α c`: every translate of `c` has an intersection number with `α`.

## Main results

* `Knot.finite_setOf_not_chainsDisjoint_translate`: the finiteness.
* `Knot.polynomialTranslate_mul`, `Knot.Avoids.polynomialTranslate_right`: translation by
  polynomials.
-/

open CategoryTheory Simplicial Opposite Set Metric AlgebraicTopology LaurentPolynomial
open scoped Manifold Topology

noncomputable section

namespace Knot

variable {E : Type} [TopologicalSpace E] {n m : ℕ}

/-- The image of a chain under a power of a homeomorphism. -/
def translate (t : E ≃ₜ E) (k : ℤ) : singularChain E n →ₗ[ℤ] singularChain E n :=
  singularChainPush n ((t ^ k : E ≃ₜ E) : C(E, E))

variable {t : E ≃ₜ E}

/-- The powers of a homeomorphism add. -/
theorem zpow_add_apply (j k : ℤ) (e : E) : (t ^ (j + k)) e = (t ^ j) ((t ^ k) e) := by
  rw [zpow_add]
  rfl

/-- Translating twice. -/
theorem translate_translate (j k : ℤ) (c : singularChain E n) :
    translate t j (translate t k c) = translate t (j + k) c := by
  simp only [translate]
  rw [← singularChainPush_comp]
  exact congrArg (fun f => singularChainPush n f c)
    (ContinuousMap.ext fun e => (zpow_add_apply j k e).symm)

/-- Translating by zero. -/
theorem translate_zero (c : singularChain E n) : translate t 0 c = c := by
  rw [translate, singularChainPush, Finsupp.lmapDomain_apply, show singularSimplexMap n
    ((t ^ (0 : ℤ) : E ≃ₜ E) : C(E, E)) = id from funext fun s => SingularSimplex.ext_toMap
      fun _ => rfl, Finsupp.mapDomain_id]

/-- The boundary of a translate. -/
theorem singularChainBoundary_translate (k : ℤ) (c : singularChain E n) :
    singularChainBoundary E n (translate t k c) = translate t k (singularChainBoundary E n c) :=
  singularChainBoundary_singularChainPush n _ c

/-- Translation by a polynomial as a combination of translates. -/
theorem polynomialTranslate_eq_sum (f : ℤ[T;T⁻¹]) (c : singularChain E n) :
    polynomialTranslate t f c = f.coeff.sum fun k a => a • translate t k c :=
  rfl

/-- Translation by a polynomial is additive in the chain. -/
theorem polynomialTranslate_add_right (f : ℤ[T;T⁻¹]) (c c' : singularChain E n) :
    polynomialTranslate t f (c + c') = polynomialTranslate t f c + polynomialTranslate t f c' := by
  simp only [polynomialTranslate_eq_sum, map_add, smul_add, Finsupp.sum_add]

/-- Translation by a polynomial commutes with negation. -/
theorem polynomialTranslate_neg_right (f : ℤ[T;T⁻¹]) (c : singularChain E n) :
    polynomialTranslate t f (-c) = -polynomialTranslate t f c := by
  simp only [polynomialTranslate_eq_sum, map_neg, smul_neg, Finsupp.sum, Finset.sum_neg_distrib]

/-- Translation by a polynomial of a difference. -/
theorem polynomialTranslate_sub_right (f : ℤ[T;T⁻¹]) (c c' : singularChain E n) :
    polynomialTranslate t f (c - c') = polynomialTranslate t f c - polynomialTranslate t f c' := by
  rw [sub_eq_add_neg, polynomialTranslate_add_right, polynomialTranslate_neg_right, sub_eq_add_neg]

/-- A monomial translates by one power. -/
theorem polynomialTranslate_monomial (a k : ℤ) (c : singularChain E n) :
    polynomialTranslate t (C a * T k) c = a • translate t k c :=
  polynomialTranslate_C_mul_T t a k c

/-- Translation by a product. -/
theorem polynomialTranslate_mul (f g : ℤ[T;T⁻¹]) (c : singularChain E n) :
    polynomialTranslate t (f * g) c = polynomialTranslate t f (polynomialTranslate t g c) := by
  induction f using LaurentPolynomial.induction_on' with
  | add f f' hf hf' => rw [add_mul, polynomialTranslate_add, hf, hf', polynomialTranslate_add]
  | C_mul_T j a =>
    induction g using LaurentPolynomial.induction_on' with
    | add g g' hg hg' =>
      rw [mul_add, polynomialTranslate_add, hg, hg', polynomialTranslate_add,
        polynomialTranslate_add_right]
    | C_mul_T k b =>
      rw [show (C a * T j : ℤ[T;T⁻¹]) * (C b * T k) = C (a * b) * T (j + k) by
        rw [map_mul, T_add]; ring, polynomialTranslate_monomial, polynomialTranslate_monomial,
        polynomialTranslate_monomial, map_zsmul, translate_translate, mul_smul]

/-- The chain `a` misses every translate of `b`. -/
def Avoids (t : E ≃ₜ E) (a : singularChain E n) (b : singularChain E m) : Prop :=
  ∀ k : ℤ, ChainsDisjoint a (translate t k b)

namespace Avoids

variable {a a' : singularChain E n} {b b' : singularChain E m}

/-- Translates of disjoint chains are disjoint. -/
theorem translate_both (h : Avoids t a b) (j k : ℤ) :
    ChainsDisjoint (translate t j a) (translate t k b) := by
  have := (h (k - j)).push (f := ((t ^ j : E ≃ₜ E) : C(E, E))) (t ^ j).injective
  rw [show k = j + (k - j) by ring, ← translate_translate]
  exact this

/-- The relation is symmetric. -/
theorem symm (h : Avoids t a b) : Avoids t b a := fun k => by
  have := (h.translate_both k 0).symm
  rwa [translate_zero] at this

/-- A chain avoids what its translate avoids. -/
theorem translate_left (h : Avoids t a b) (j : ℤ) : Avoids t (translate t j a) b :=
  fun k => h.translate_both j k

/-- A chain avoids what its translate avoids. -/
theorem translate_right (h : Avoids t a b) (j : ℤ) : Avoids t a (translate t j b) :=
  (h.symm.translate_left j).symm

/-- Sums. -/
theorem add_left (h : Avoids t a b) (h' : Avoids t a' b) : Avoids t (a + a') b :=
  fun k => (h k).add_left (h' k)

/-- Sums. -/
theorem add_right (h : Avoids t a b) (h' : Avoids t a b') : Avoids t a (b + b') :=
  (h.symm.add_left h'.symm).symm

/-- Integer multiples. -/
theorem zsmul_left (h : Avoids t a b) (r : ℤ) : Avoids t (r • a) b :=
  fun k => (h k).zsmul_left r

/-- Negation. -/
theorem neg_left (h : Avoids t a b) : Avoids t (-a) b := by
  have := h.zsmul_left (-1)
  rwa [neg_smul, one_smul] at this

/-- Differences. -/
theorem sub_left (h : Avoids t a b) (h' : Avoids t a' b) : Avoids t (a - a') b := by
  rw [sub_eq_add_neg]
  exact h.add_left h'.neg_left

/-- Differences. -/
theorem sub_right (h : Avoids t a b) (h' : Avoids t a b') : Avoids t a (b - b') :=
  (h.symm.sub_left h'.symm).symm

/-- Zero. -/
theorem zero_left : Avoids t (0 : singularChain E n) b := fun _ => ChainsDisjoint.zero_left

/-- A boundary avoids what the chain avoids. -/
theorem boundary_left (h : Avoids t a b) : Avoids t (singularChainBoundary E n a) b :=
  fun k => (h k).boundary_left

/-- A boundary avoids what the chain avoids. -/
theorem boundary_right (h : Avoids t a b) : Avoids t a (singularChainBoundary E m b) :=
  h.symm.boundary_left.symm

/-- Translates by polynomials. -/
theorem polynomialTranslate_left (h : Avoids t a b) (f : ℤ[T;T⁻¹]) :
    Avoids t (polynomialTranslate t f a) b := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => rw [polynomialTranslate_add]; exact hf.add_left hg
  | C_mul_T k r => rw [polynomialTranslate_monomial]; exact (h.translate_left k).zsmul_left r

/-- Translates by polynomials. -/
theorem polynomialTranslate_right (h : Avoids t a b) (f : ℤ[T;T⁻¹]) :
    Avoids t a (polynomialTranslate t f b) :=
  (h.symm.polynomialTranslate_left f).symm

end Avoids

/-- Every translate of `c` has an intersection number with `α`. -/
def IsAdmissible (t : E ≃ₜ E) (α : singularChain E 1) (c : singularChain E 2) : Prop :=
  Avoids t (singularChainBoundary E 1 α) c ∧ Avoids t α (singularChainBoundary E 2 c)

namespace IsAdmissible

variable {α α' : singularChain E 1} {c c' : singularChain E 2}

/-- A cycle that avoids the translates of the boundary. -/
theorem of_cycle (hα : singularChainBoundary E 1 α = 0)
    (h : Avoids t α (singularChainBoundary E 2 c)) : IsAdmissible t α c :=
  ⟨by rw [hα]; exact Avoids.zero_left, h⟩

/-- Sums. -/
theorem add_left (h : IsAdmissible t α c) (h' : IsAdmissible t α' c) :
    IsAdmissible t (α + α') c :=
  ⟨by rw [map_add]; exact h.1.add_left h'.1, h.2.add_left h'.2⟩

/-- Sums. -/
theorem add_right (h : IsAdmissible t α c) (h' : IsAdmissible t α c') :
    IsAdmissible t α (c + c') :=
  ⟨h.1.add_right h'.1, by rw [map_add]; exact h.2.add_right h'.2⟩

/-- Integer multiples. -/
theorem zsmul_left (h : IsAdmissible t α c) (r : ℤ) : IsAdmissible t (r • α) c :=
  ⟨by rw [map_zsmul]; exact h.1.zsmul_left r, h.2.zsmul_left r⟩

/-- Integer multiples. -/
theorem zsmul_right (h : IsAdmissible t α c) (r : ℤ) : IsAdmissible t α (r • c) :=
  ⟨(h.1.symm.zsmul_left r).symm, by rw [map_zsmul]; exact (h.2.symm.zsmul_left r).symm⟩

/-- Translates. -/
theorem translate_left (h : IsAdmissible t α c) (j : ℤ) : IsAdmissible t (translate t j α) c :=
  ⟨by rw [singularChainBoundary_translate]; exact h.1.translate_left j, h.2.translate_left j⟩

/-- Translates. -/
theorem translate_right (h : IsAdmissible t α c) (j : ℤ) : IsAdmissible t α (translate t j c) :=
  ⟨h.1.translate_right j, by
    rw [singularChainBoundary_translate]; exact h.2.translate_right j⟩

/-- The intersection number of the `k`-th translate is defined. -/
theorem disjoint₁ (h : IsAdmissible t α c) (k : ℤ) :
    ChainsDisjoint (singularChainBoundary E 1 α) (translate t k c) :=
  h.1 k

/-- The intersection number of the `k`-th translate is defined. -/
theorem disjoint₂ (h : IsAdmissible t α c) (k : ℤ) :
    ChainsDisjoint α (singularChainBoundary E 2 (translate t k c)) := by
  rw [singularChainBoundary_translate]
  exact h.2 k

end IsAdmissible

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {p : E → K.complement}

/-- The covering followed by the inclusion in the sphere. -/
def sphereProjection (hp : IsInfiniteCyclicCovering p t) :
    C(E, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨fun e => (p e).1, continuous_subtype_val.comp hp.1.continuous⟩

variable (hp : IsInfiniteCyclicCovering p t)
include hp

/-- It is locally injective. -/
theorem isLocallyInjective_sphereProjection : IsLocallyInjective (sphereProjection hp) :=
  hp.1.isLocalHomeomorph.isLocallyInjective.comp_left Subtype.val_injective

/-- The powers of the covering transformation lie over the base. -/
theorem apply_zpow_eq (k : ℤ) (e : E) : p ((t ^ k) e) = p e :=
  ((hp.2.2.2.1 e _).2 ⟨k, rfl⟩).symm

/-- The powers of the covering transformation keep the projection to the sphere. -/
theorem sphereProjection_comp_zpow (k : ℤ) :
    (sphereProjection hp).comp ((t ^ k : E ≃ₜ E) : C(E, E)) = sphereProjection hp :=
  ContinuousMap.ext fun e => congrArg Subtype.val (apply_zpow_eq hp k e)

/-- Chains with disjoint images downstairs avoid each other's translates. -/
theorem Avoids.of_disjoint_image {a : singularChain E n} {b : singularChain E m}
    (h : ∀ σ ∈ a.support, ∀ ρ ∈ b.support,
      Disjoint (p '' range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋n⦌) σ))
        (p '' range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋m⦌) ρ))) : Avoids t a b := by
  intro k σ hσ τ hτ
  classical
  obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  refine Set.disjoint_left.1 (h σ hσ ρ hρ) ⟨_, mem_range_self x, rfl⟩
    ⟨_, mem_range_self y, ?_⟩
  refine (apply_zpow_eq hp k _).symm.trans (congrArg p ?_)
  exact hy

/-- Only finitely many translates of a compact set meet a compact set. -/
theorem finite_setOf_translate_mem {A B : Set E} (hA : IsCompact A) (hB : IsCompact B) :
    ({k | ∃ e ∈ A, (t ^ k) e ∈ B} : Set ℤ).Finite := by
  have hpc := hp.1.continuous
  let R : Set (E × E) := A ×ˢ B ∩ {z | p z.1 = p z.2}
  have hR : IsCompact R := (hA.prod hB).inter_right
    (isClosed_eq (hpc.comp continuous_fst) (hpc.comp continuous_snd))
  let O : ℤ → Set (E × E) := fun k =>
    {z | ∃ W, IsOpen W ∧ W.InjOn p ∧ (t ^ k) z.1 ∈ W ∧ z.2 ∈ W}
  have hO : ∀ k, IsOpen (O k) := fun k => isOpen_iff_forall_mem_open.2 fun z ⟨W, hW, hi, h1, h2⟩ =>
    ⟨((t ^ k) ⁻¹' W) ×ˢ W, fun w hw => ⟨W, hW, hi, hw.1, hw.2⟩,
      (hW.preimage (t ^ k).continuous).prod hW, h1, h2⟩
  have hcover : R ⊆ ⋃ k, O k := by
    rintro ⟨a, b⟩ ⟨-, hab⟩
    obtain ⟨k, rfl⟩ := (hp.2.2.2.1 a b).1 hab
    obtain ⟨W, hW, hmem, hi⟩ := hp.1.isLocalHomeomorph.isLocallyInjective ((t ^ k) a)
    exact mem_iUnion.2 ⟨k, W, hW, hi, hmem, hmem⟩
  obtain ⟨s, hs⟩ := hR.elim_finite_subcover O hO hcover
  refine s.finite_toSet.subset ?_
  rintro k ⟨e, he, hek⟩
  obtain ⟨j, hj, W, -, hi, h1, h2⟩ := mem_iUnion₂.1
    (hs (show (e, (t ^ k) e) ∈ R from ⟨⟨he, hek⟩, (apply_zpow_eq hp k e).symm⟩))
  have h := hi h1 h2 (by rw [apply_zpow_eq hp, apply_zpow_eq hp])
  have h0 : (t ^ (k - j)) ((t ^ j) e) = (t ^ j) e := by
    rw [← zpow_add_apply, sub_add_cancel, h]
  rw [Finset.mem_coe, show k = j from sub_eq_zero.1 (hp.2.2.2.2 _ _ h0)]
  exact hj

/-- Only finitely many translates of a chain meet a chain. -/
theorem finite_setOf_not_chainsDisjoint_translate (a : singularChain E n) (b : singularChain E m) :
    {k | ¬ ChainsDisjoint a (translate t k b)}.Finite := by
  have hA : IsCompact (⋃ σ ∈ a.support, range (SingularSimplex.toMap σ)) :=
    a.support.isCompact_biUnion fun σ _ => isCompact_range (SingularSimplex.toMap σ).continuous
  have hB : IsCompact (⋃ τ ∈ b.support, range (SingularSimplex.toMap τ)) :=
    b.support.isCompact_biUnion fun τ _ => isCompact_range (SingularSimplex.toMap τ).continuous
  refine (finite_setOf_translate_mem hp hB hA).subset ?_
  intro k hk
  by_contra hne
  refine hk (ChainsDisjoint.of_mem (ChainsDisjoint.mem_biUnion a)
    (singularChainPush_mem_singularChainsIn m ((t ^ k : E ≃ₜ E) : C(E, E))
      (fun x hx => mem_image_of_mem _ hx) (ChainsDisjoint.mem_biUnion b))
    (Set.disjoint_right.2 ?_))
  rintro _ ⟨e, he, rfl⟩ hek
  exact hne ⟨e, he, hek⟩

end Knot
