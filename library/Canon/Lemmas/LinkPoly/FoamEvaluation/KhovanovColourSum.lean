/-
Khovanov's evaluation of closed foams as a sum over colourings.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovGenus
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovLabels

/-!
# Khovanov's evaluation as a sum over colourings

The facets of a closed foam are coloured by three variables, with three different ones at each
singular curve.  The evaluation of the foam is the constant term of a sum over these colourings,
whose terms are made of Euler characteristics and signs of the singular curves.

## Main results

* `KhovanovFoam.exists_constantCoeff_eq_value`: the evaluation is the constant term of the sum.
-/

namespace KhovanovFoam

open GlFoam GlFoam.Triangulation LinkPoly.FoamEvaluation MvPolynomial

variable {T : ℕ} (vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ)

/-- The triangles with one of the colours `i` and `j`. -/
def pairSurface (c : Fin T → Fin 3) (i j : Fin 3) : Finset (Fin T) :=
  Finset.univ.filter fun t => c t = i ∨ c t = j

/-- A singular curve is negative for a colouring when by the left-hand rule the colours of its
three triangles follow each other as `0`, `2`, `1`. -/
def IsNegative (c : Fin T → Fin 3) (C : SingularCurve vertex) : Prop :=
  ∃ s s' s'', Quot.mk _ s = C ∧ IsTurn vertex s.1 s' s'' ∧ c s.1.1 = 0 ∧ c s'.1 = 2 ∧ c s''.1 = 1

/-- The value of a closed foam with `dots t` dots on the triangle `t` at a colouring. -/
noncomputable def colourValue (dots : Fin T → ℕ) (c : Fin T → Fin 3) :
    FractionRing (MvPolynomial (Fin 3) ℤ) :=
  (-1) ^ (eulerChar vertex (pairSurface c 0 2) / 2 +
      Nat.card {C : SingularCurve vertex // IsNegative vertex c C}) *
    (∏ t, PreFoam.root (c t) ^ dots t) /
      ((PreFoam.root 0 - PreFoam.root 1) ^ (eulerChar vertex (pairSurface c 0 1) / 2) *
        (PreFoam.root 0 - PreFoam.root 2) ^ (eulerChar vertex (pairSurface c 0 2) / 2) *
        (PreFoam.root 1 - PreFoam.root 2) ^ (eulerChar vertex (pairSurface c 1 2) / 2))

open Classical in
/-- The sum of the values of a closed foam over all colourings. -/
noncomputable def colourSum (dots : Fin T → ℕ) : FractionRing (MvPolynomial (Fin 3) ℤ) :=
  ∑ c : Fin T → Fin 3, if IsColouring vertex c then colourValue vertex dots c else 0

variable {vertex}

noncomputable local instance : Fintype (Facet vertex) := Fintype.ofFinite _

noncomputable local instance : Fintype (SingularCurve vertex) := Fintype.ofFinite _

theorem prod_zpow_eq {K ι : Type*} [Field K] {a : K} (ha : a ≠ 0) (s : Finset ι) (n : ι → ℤ) :
    ∏ i ∈ s, a ^ n i = a ^ ∑ i ∈ s, n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ ha]

/-- The powers of the differences of three elements that make up the term of a colouring. -/
theorem differences_term {K : Type*} [Field K] {a b d : K} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (x : K) (i j k : ℤ) (m n : ℕ) :
    (-(a * b)⁻¹) ^ i * ((a * d)⁻¹) ^ j * (-(b * d)⁻¹) ^ k * x * ((-1) ^ n * (-(a * b * d)) ^ m) =
      (-1) ^ (i + k - m + n) * x / (a ^ (i + j - m) * b ^ (i + k - m) * d ^ (j + k - m)) := by
  have h1 : (-1 : K) ≠ 0 := by simp
  have hm : ((-1 : K) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; simp
  have e0 : -(a * b)⁻¹ = -1 * a⁻¹ * b⁻¹ := by rw [mul_inv]; ring
  have e1 : (a * d)⁻¹ = a⁻¹ * d⁻¹ := mul_inv _ _
  have e2 : -(b * d)⁻¹ = -1 * b⁻¹ * d⁻¹ := by rw [mul_inv]; ring
  have e3 : -(a * b * d) = -1 * a * b * d := by ring
  rw [e0, e1, e2, e3]
  simp only [mul_zpow, mul_pow, inv_zpow, zpow_sub₀ ha, zpow_sub₀ hb, zpow_sub₀ hd, zpow_sub₀ h1,
    zpow_add₀ ha, zpow_add₀ hb, zpow_add₀ hd, zpow_add₀ h1, zpow_natCast]
  field_simp
  rw [show ((-1 : K) ^ m) ^ 2 = 1 by rw [sq, hm], mul_one]

namespace IsLabelling

variable {l : Fin T → Fin 3} (hl : IsLabelling vertex l) (h : IsComplex vertex)
  (hc : ∀ s, ¬ IsBoundary vertex s)
include hl h hc

/-- A colouring of facets that is no colouring of the foam gives two annuli at a singular curve
the same colour. -/
theorem exists_annulus_eq {c : Facet vertex → Fin 3}
    (hcol : ¬ IsColouring vertex fun t => c (facetOf vertex t)) :
    ∃ (C : SingularCurve vertex) (i j : Fin 3), i ≠ j ∧
      c (annulus vertex C i) = c (annulus vertex C j) := by
  simp only [IsColouring, not_forall] at hcol
  obtain ⟨s, s', hne, he, hcol⟩ := hcol
  have hreg : IsRegular vertex s → c (facetOf vertex s'.1) = c (facetOf vertex s.1) := by
    intro hs
    rcases (opposite_spec hs).2.2 s' he with e | e
    · rw [e]
    · rw [e, facetOf_opposite hs]
  obtain ⟨hb, hcol⟩ : IsBinding vertex s ∧ c (facetOf vertex s'.1) = c (facetOf vertex s.1) := by
    by_contra hn
    exact hcol ⟨hreg, fun hb e => hn ⟨hb, e⟩⟩
  obtain ⟨i, hi, -⟩ := hl.existsUnique_annulus_eq h hc ⟨s, hb⟩ (s' := s) rfl
  obtain ⟨j, hj, -⟩ := hl.existsUnique_annulus_eq h hc ⟨s, hb⟩ he
  refine ⟨_, i, j, fun e => hne ?_, by rw [hi, hj, hcol]⟩
  rw [e] at hi
  exact (IsComplex.eq_of_edge_eq hl.isColouring hb he (hj.symm.trans hi)).symm

omit hl in
open Classical in
/-- The Euler characteristic of a union of facets is the sum of theirs. -/
theorem eulerChar_biUnion (F : Finset (Facet vertex)) :
    eulerChar vertex (F.biUnion fun f => facetTriangles vertex f) =
      ∑ f ∈ F, eulerChar vertex (facetTriangles vertex f) := by
  have hU : ∀ F : Finset (Facet vertex),
      IsFacetUnion vertex (F.biUnion fun f => facetTriangles vertex f) := fun F s hs => by
    simp only [Finset.mem_biUnion, IsComplex.mem_facetTriangles, facetOf_opposite hs]
  induction F using Finset.induction_on with
  | empty => simp [eulerChar]
  | insert f F hf ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hf, ← ih]
    refine h.eulerChar_union hc (IsComplex.isFacetUnion_facetTriangles f) (hU F) ?_
    refine Finset.disjoint_left.2 fun t ht ht' => hf ?_
    simp only [Finset.mem_biUnion, IsComplex.mem_facetTriangles] at ht ht'
    obtain ⟨g, hg, hg'⟩ := ht'
    rwa [← ht, hg']

open Classical in
/-- Twice the sum of `1 - g` over the facets of one colour. -/
theorem two_mul_sum_one_sub_genus (dots : Fin T → ℕ) {c : Facet vertex → Fin 3}
    (hcol : ∀ C, Function.Injective fun i => c (annulus vertex C i)) (i : Fin 3) :
    2 * ∑ f : Facet vertex with c f = i, (1 - ((preFoam vertex dots).genus f : ℤ)) =
      eulerChar vertex (Finset.univ.filter fun t => c (facetOf vertex t) = i) +
        Nat.card (SingularCurve vertex) := by
  rw [Finset.mul_sum, Finset.sum_congr rfl fun f _ => hl.two_mul_one_sub_genus h hc dots f,
    Finset.sum_add_distrib]
  congr 1
  · rw [← eulerChar_biUnion h hc]
    congr 1
    ext t
    simp only [Finset.mem_biUnion, IsComplex.mem_facetTriangles, exists_eq_right']
    exact Finset.mem_filter.trans ⟨fun hh => by simpa using hh.2,
      fun hh => ⟨Finset.mem_univ _, by simpa using hh⟩⟩
  · have hcard : ∀ f,
        (Nat.card {x : SingularCurve vertex × Fin 3 // annulus vertex x.1 x.2 = f} : ℤ) =
        ∑ C, ∑ k, if annulus vertex C k = f then 1 else 0 := by
      intro f
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
        Fintype.sum_prod_type]
      push_cast
      rfl
    have hone : ∀ C, (∑ k, if c (annulus vertex C k) = i then (1 : ℤ) else 0) = 1 := by
      intro C
      obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.1 (hcol C)) i
      rw [Finset.sum_eq_single k, if_pos hk]
      · exact fun k' _ hne => if_neg fun e => hne (hcol C (e.trans hk.symm))
      · simp
    rw [Finset.sum_congr rfl fun f _ => hcard f, Finset.sum_comm, Nat.card_eq_fintype_card,
      ← Finset.card_univ, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.sum_comm, Nat.cast_one]
    refine (Finset.sum_congr rfl fun k _ => ?_).trans (hone C)
    rw [Finset.sum_ite_eq]
    exact if_congr (Finset.mem_filter.trans ⟨And.right,
      fun hh => ⟨Finset.mem_univ _, hh⟩⟩) rfl rfl

open Classical in
/-- The Euler characteristic of the triangles with one of two colours. -/
theorem eulerChar_pairSurface (dots : Fin T → ℕ) {c : Facet vertex → Fin 3}
    (hcol : ∀ C, Function.Injective fun i => c (annulus vertex C i)) {i j : Fin 3} (hij : i ≠ j) :
    eulerChar vertex (pairSurface (fun t => c (facetOf vertex t)) i j) =
      2 * ((∑ f : Facet vertex with c f = i, (1 - ((preFoam vertex dots).genus f : ℤ))) +
        (∑ f : Facet vertex with c f = j, (1 - ((preFoam vertex dots).genus f : ℤ))) -
          (Nat.card (SingularCurve vertex) : ℤ)) := by
  have h1 := hl.two_mul_sum_one_sub_genus h hc dots hcol i
  have h2 := hl.two_mul_sum_one_sub_genus h hc dots hcol j
  have h3 : eulerChar vertex (pairSurface (fun t => c (facetOf vertex t)) i j) =
      eulerChar vertex (Finset.univ.filter fun t => c (facetOf vertex t) = i) +
        eulerChar vertex (Finset.univ.filter fun t => c (facetOf vertex t) = j) := by
    rw [← h.eulerChar_union hc (fun s hs => by simp [facetOf_opposite hs])
      (fun s hs => by simp [facetOf_opposite hs])
      (Finset.disjoint_filter.2 fun t _ e e' => hij (e.symm.trans e')), ← Finset.filter_or]
    rfl
  omega

/-- A singular curve is negative exactly when the colours of its annuli are in the opposite
order. -/
theorem isNegative_iff {c : Facet vertex → Fin 3} (C : SingularCurve vertex)
    (hcol : Function.Injective fun i => c (annulus vertex C i)) :
    IsNegative vertex (fun t => c (facetOf vertex t)) C ↔
      ∀ i, c (annulus vertex C i) = c (annulus vertex C 0) + 2 * i := by
  have hlab : ∀ (i : Fin 3) (s : Fin T × Fin 3), annulus vertex C i = facetOf vertex s.1 →
      l C.out.1.1 + 2 * i = l s.1 := fun i s hi => by
    rw [← (hl.turn_spec C.out.2 i).2]
    exact hl.isColouring.eq_of_facetOf_eq hi
  constructor
  · rintro ⟨s, s', s'', rfl, ht, h0, h2, h1⟩
    obtain ⟨i, hi, -⟩ := hl.existsUnique_annulus_eq h hc s (s' := s.1) rfl
    obtain ⟨i', hi', -⟩ := hl.existsUnique_annulus_eq h hc s ht.1
    obtain ⟨i'', hi'', -⟩ := hl.existsUnique_annulus_eq h hc s ht.2.1
    have e := hlab _ _ hi
    have e' := hlab _ _ hi'
    have e'' := hlab _ _ hi''
    rw [(hl.turn_eq _ _ _ s.2 ht).1, ← e] at e'
    rw [(hl.turn_eq _ _ _ s.2 ht).2, ← e] at e''
    simp only at h0 h1 h2
    rw [← hi] at h0
    rw [← hi'] at h2
    rw [← hi''] at h1
    have key : ∀ (a i i' i'' : Fin 3) (f : Fin 3 → Fin 3), a + 2 * i' = a + 2 * i + 2 →
        a + 2 * i'' = a + 2 * i + 1 → f i = 0 → f i' = 2 → f i'' = 1 →
        ∀ i, f i = f 0 + 2 * i := by decide
    exact key _ _ _ _ (fun i => c (annulus vertex (Quot.mk _ s) i)) e' e'' h0 h2 h1
  · intro hσ
    have hb : IsBinding vertex (turn vertex C.out.1 (c (annulus vertex C 0))) :=
      (isBinding_congr (hl.turn_spec C.out.2 _).1).2 C.out.2
    obtain ⟨s', s'', ht⟩ := hl.exists_turn _ hb
    obtain ⟨i', rfl⟩ := hl.exists_turn_eq C.out.2 (ht.1.trans (hl.turn_spec C.out.2 _).1)
    obtain ⟨i'', rfl⟩ := hl.exists_turn_eq C.out.2 (ht.2.1.trans (hl.turn_spec C.out.2 _).1)
    have e := hl.turn_eq _ _ _ hb ht
    simp only [(hl.turn_spec C.out.2 _).2] at e
    have hσ' : ∀ i, c (facetOf vertex (turn vertex C.out.1 i).1) = c (annulus vertex C 0) + 2 * i :=
      hσ
    have key : ∀ a b i' i'' : Fin 3, b + 2 * i' = b + 2 * a + 2 → b + 2 * i'' = b + 2 * a + 1 →
        a + 2 * a = 0 ∧ a + 2 * i' = 2 ∧ a + 2 * i'' = 1 := by decide
    obtain ⟨h0, h2, h1⟩ := key _ _ _ _ e.1 e.2
    exact ⟨⟨_, hb⟩, _, _, hl.mk_turn C _ hb, ht, (hσ' _).trans h0, (hσ' _).trans h2,
      (hσ' _).trans h1⟩

/-- The product of the differences along a singular curve. -/
theorem differences_annulus {c : Facet vertex → Fin 3} (C : SingularCurve vertex)
    (hcol : Function.Injective fun i => c (annulus vertex C i)) :
    PreFoam.differences (fun i => PreFoam.root (c (annulus vertex C i))) =
      (open Classical in if IsNegative vertex (fun t => c (facetOf vertex t)) C then -1 else 1) *
        PreFoam.differences PreFoam.root := by
  classical
  have hiff := hl.isNegative_iff h hc C hcol
  rw [if_congr hiff rfl rfl]
  generalize hσ : (fun i => c (annulus vertex C i)) = σ at hcol
  have hσ' : ∀ i, c (annulus vertex C i) = σ i := fun i => congrFun hσ i
  simp only [hσ', PreFoam.differences]
  have key : ∀ σ : Fin 3 → Fin 3, Function.Injective σ → σ ∈ ({![0, 1, 2], ![1, 2, 0], ![2, 0, 1],
    ![0, 2, 1], ![2, 1, 0], ![1, 0, 2]} : Finset (Fin 3 → Fin 3)) := by decide
  have := key σ hcol
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [if_neg (by decide)]; simp
  · rw [if_neg (by decide)]; simp; ring
  · rw [if_neg (by decide)]; simp; ring
  · rw [if_pos (by decide)]; simp; ring
  · rw [if_pos (by decide)]; simp; ring
  · rw [if_pos (by decide)]; simp; ring

open Classical in
/-- The term of a colouring in the two sums. -/
theorem colourValue_eq (dots : Fin T → ℕ) {c : Facet vertex → Fin 3}
    (hcol : ∀ C, Function.Injective fun i => c (annulus vertex C i)) :
    (∏ f : Facet vertex,
      PreFoam.rootWeight (c f) ^ (1 - ((preFoam vertex dots).genus f : ℤ)) *
        PreFoam.root (c f) ^ (preFoam vertex dots).dots f) *
      ∏ C : SingularCurve vertex, PreFoam.differences (fun i =>
        PreFoam.root (c (annulus vertex C i))) =
    colourValue vertex dots fun t => c (facetOf vertex t) := by
  have h01 := PreFoam.root_sub_root_ne_zero (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := PreFoam.root_sub_root_ne_zero (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := PreFoam.root_sub_root_ne_zero (show (1 : Fin 3) ≠ 2 by decide)
  -- the dots
  have hdots : ∏ f : Facet vertex, PreFoam.root (c f) ^ (preFoam vertex dots).dots f =
      ∏ t, PreFoam.root (c (facetOf vertex t)) ^ dots t := by
    rw [← Finset.prod_fiberwise Finset.univ (facetOf vertex)]
    refine Finset.prod_congr rfl fun f _ => ?_
    rw [show (preFoam vertex dots).dots f = ∑ t ∈ facetTriangles vertex f, dots t from rfl,
      ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun t ht => ?_
    rw [IsComplex.mem_facetTriangles.1 ht]
  -- the singular curves
  have hcurve : ∏ C : SingularCurve vertex, PreFoam.differences (fun i =>
      PreFoam.root (c (annulus vertex C i))) =
      (-1) ^ Nat.card {C : SingularCurve vertex //
        IsNegative vertex (fun t => c (facetOf vertex t)) C} *
        (-((PreFoam.root 0 - PreFoam.root 1) * (PreFoam.root 0 - PreFoam.root 2) *
          (PreFoam.root 1 - PreFoam.root 2))) ^ Nat.card (SingularCurve vertex) := by
    rw [Finset.prod_congr rfl fun C _ => hl.differences_annulus h hc C (hcol C),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_ite, Finset.prod_const,
      Finset.prod_const_one, mul_one, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Nat.card_eq_fintype_card, ← Finset.card_univ, PreFoam.differences]
    congr 2
    ring
  -- the facets
  have hfacet : ∏ f : Facet vertex,
      PreFoam.rootWeight (c f) ^ (1 - ((preFoam vertex dots).genus f : ℤ)) =
      ∏ i, PreFoam.rootWeight i ^ ∑ f : Facet vertex with c f = i,
        (1 - ((preFoam vertex dots).genus f : ℤ)) := by
    rw [← Finset.prod_fiberwise Finset.univ c]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← prod_zpow_eq (PreFoam.rootWeight_ne_zero i)]
    exact Finset.prod_congr rfl fun f hf => by rw [(Finset.mem_filter.1 hf).2]
  have hhalf : ∀ i j : Fin 3, i ≠ j →
      eulerChar vertex (pairSurface (fun t => c (facetOf vertex t)) i j) / 2 =
      (∑ f : Facet vertex with c f = i, (1 - ((preFoam vertex dots).genus f : ℤ))) +
        (∑ f : Facet vertex with c f = j, (1 - ((preFoam vertex dots).genus f : ℤ))) -
          (Nat.card (SingularCurve vertex) : ℤ) := by
    intro i j hij
    have := hl.eulerChar_pairSurface h hc dots hcol hij
    omega
  have w1 : PreFoam.rootWeight 1 =
      ((PreFoam.root 0 - PreFoam.root 1) * (PreFoam.root 1 - PreFoam.root 2))⁻¹ := by
    rw [PreFoam.rootWeight, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      ← inv_neg]
    congr 1
    ring
  have w2 : PreFoam.rootWeight 2 =
      -((PreFoam.root 0 - PreFoam.root 2) * (PreFoam.root 1 - PreFoam.root 2))⁻¹ := by
    rw [PreFoam.rootWeight, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    congr 2
    ring
  rw [Finset.prod_mul_distrib, hdots, hcurve, hfacet, Fin.prod_univ_three, w1, w2, colourValue,
    hhalf 0 1 (by decide), hhalf 0 2 (by decide), hhalf 1 2 (by decide)]
  exact differences_term h01 h02 h12 _ _ _ _ _ _

omit h hc in
/-- The annuli at a singular curve have different colours. -/
theorem annulus_injective {c : Facet vertex → Fin 3}
    (hcol : IsColouring vertex fun t => c (facetOf vertex t)) (C : SingularCurve vertex) :
    Function.Injective fun i => c (annulus vertex C i) := by
  intro i j hij
  have hi := hl.turn_spec C.out.2 i
  have hj := hl.turn_spec C.out.2 j
  have he := hcol.eq_of_isBinding (hi.1.trans hj.1.symm) ((isBinding_congr hj.1).2 C.out.2) hij
  have key : ∀ a i j : Fin 3, a + 2 * i = a + 2 * j → i = j := by decide
  exact key _ _ _ (hi.2.symm.trans ((congrArg (fun s : Fin T × Fin 3 => l s.1) he).trans hj.2))

/-- The sum over the colourings of the underlying pre-foam is that over the colourings of the
foam. -/
theorem colourSum_preFoam (dots : Fin T → ℕ) :
    (preFoam vertex dots).colourSum = colourSum vertex dots := by
  classical
  refine Finset.sum_of_injOn (fun c t => c (facetOf vertex t)) (fun c _ c' _ e => ?_)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun c _ hc' => ?_) fun c _ => ?_
  · exact funext fun f => Quot.ind (β := fun f => c f = c' f) (congrFun e) f
  · refine if_neg fun hcol => hc' ?_
    exact ⟨Quot.lift c fun t t' htt => hcol.eq_of_facetOf_eq (Quot.sound htt),
      Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
  · by_cases hcol : IsColouring vertex fun t => c (facetOf vertex t)
    · rw [if_pos hcol]
      exact hl.colourValue_eq h hc dots (hl.annulus_injective hcol)
    · rw [if_neg hcol]
      obtain ⟨C, i, j, hij, he⟩ := hl.exists_annulus_eq h hc hcol
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ C)
        (PreFoam.differences_eq_zero hij (congrArg PreFoam.root he)))

end IsLabelling

namespace IsComplex

variable (h : IsComplex vertex) (hc : ∀ s, ¬ IsBoundary vertex s)
include h hc

/-- In a closed coloured foam the triangles with one of two colours have an even Euler
characteristic. -/
theorem even_eulerChar_pairSurface {c : Fin T → Fin 3} (hcol : IsColouring vertex c) {i j : Fin 3}
    (hij : i ≠ j) : Even (eulerChar vertex (pairSurface c i j)) := by
  obtain ⟨l, hl⟩ := h.exists_isLabelling hc
  have := hl.eulerChar_pairSurface h hc (fun _ => 0)
    (c := Quot.lift c fun t t' htt => hcol.eq_of_facetOf_eq (Quot.sound htt))
    (hl.annulus_injective hcol) hij
  exact (congrArg Even this).mpr (even_two_mul _)

/-- The sense in which the colours follow each other is the same all along a singular curve. -/
theorem exists_turn_of_mk_eq {c : Fin T → Fin 3} (hcol : IsColouring vertex c)
    {s r : {s // IsBinding vertex s}} (hsr : (Quot.mk _ s : SingularCurve vertex) = Quot.mk _ r)
    {s' s'' : Fin T × Fin 3} (ht : IsTurn vertex s.1 s' s'') :
    ∃ q q' q'', edge vertex q = edge vertex r.1 ∧ IsTurn vertex q q' q'' ∧ c q.1 = c s.1.1 ∧
      c q'.1 = c s'.1 ∧ c q''.1 = c s''.1 := by
  obtain ⟨l, hl⟩ := h.exists_isLabelling hc
  obtain ⟨q, hq, hf⟩ := h.exists_facetOf_eq hc hsr (s' := s.1) rfl
  have hqb := (isBinding_congr hq).2 r.2
  obtain ⟨q', q'', hqt⟩ := hl.exists_turn q hqb
  have e := hl.turn_eq _ _ _ s.2 ht
  have e' := hl.turn_eq _ _ _ hqb hqt
  rw [hl.isColouring.eq_of_facetOf_eq hf] at e'
  exact ⟨q, q', q'', hq, hqt, hcol.eq_of_facetOf_eq hf,
    hcol.eq_of_facetOf_eq (h.facetOf_eq hc hl.isColouring hsr ht.1 (hqt.1.trans hq)
      (e.1.trans e'.1.symm)).symm,
    hcol.eq_of_facetOf_eq (h.facetOf_eq hc hl.isColouring hsr ht.2.1 (hqt.2.1.trans hq)
      (e.2.trans e'.2.symm)).symm⟩

end IsComplex

/-- The evaluation of a closed foam is the constant term of the sum over its colourings. -/
theorem exists_constantCoeff_eq_value (h : IsComplex vertex) (hc : ∀ s, ¬ IsBoundary vertex s)
    (dots : Fin T → ℕ) : ∃ p : MvPolynomial (Fin 3) ℤ,
      algebraMap _ (FractionRing (MvPolynomial (Fin 3) ℤ)) p = colourSum vertex dots ∧
        constantCoeff p = value vertex dots := by
  obtain ⟨l, hl⟩ := h.exists_isLabelling hc
  rw [← hl.colourSum_preFoam h hc]
  exact (preFoam vertex dots).exists_constantCoeff_eq_value

end KhovanovFoam
