import Canon.Lemmas.JacobiDiagram.Degree
import Canon.Lemmas.JacobiDiagram.SpaceForms

/-!
# The `so(3)` weight system on Jacobi diagrams

The state sum of the Lie algebra `so(3)`: the edges of a Jacobi diagram are coloured by three
colours, every trivalent vertex contributes the structure constant of the colours of its three
half-edges, taken in the order of the slots, and the contributions are summed over all
colourings. A diagram with a univalent vertex gets the weight zero.

The weight is constant on isomorphism classes, changes sign under the antisymmetry relation and
satisfies the IHX relation, which is the Jacobi identity of `so(3)`; the three diagrams of an
STU relation have a foot, so their weights vanish. Hence the weight is a linear form on
`JacobiSpace R X Y`. It is multiplicative for disjoint unions and the degree is additive, so
the weight times the power of a variable given by the degree is an algebra map from
`JacobiAlgebra R L` to the polynomials, which takes the ideal spanned by the diagrams of
degree at least `n` into the multiples of the `n`-th power of the variable.

The theta graph has weight `6`, the number of colourings of its three edges by different
colours, and a diagram with a loop at a vertex has weight `0`. So over a ring in which `6` is
not zero the theta graph is not zero in the space of Jacobi diagrams, does not lie in the ideal
spanned by the diagrams of degree at least `2`, and is not zero in the degree completion of
the algebra of Jacobi diagrams.
-/

noncomputable section

open JacobiDiagram (HalfEdge)
open JacobiDiagram.HalfEdge

namespace JacobiDiagram

variable {X : TangleSkeleton} {Y : Type*}

/-- The structure constants of the Lie algebra `so(3)` in its standard basis: the sign of the
triple `(a, b, c)` as a permutation of the three colours, and `0` if two colours agree. -/
def leviCivita (a b c : Fin 3) : ℤ :=
  cyclicSign (some a) (some b) (some c)

/-- The structure constants of `so(3)` do not change under a cyclic rotation of the three colours.
-/
theorem leviCivita_rotate (a b c : Fin 3) : leviCivita c a b = leviCivita a b c :=
  cyclicSign_rotate _ _ _

/-- Exchanging the last two colours changes the sign of the structure constant. -/
theorem leviCivita_swap (a b c : Fin 3) : leviCivita a c b = -leviCivita a b c :=
  cyclicSign_swap _ _ _

/-- The structure constant vanishes when the first two colours agree. -/
theorem leviCivita_self_left : ∀ a b : Fin 3, leviCivita a a b = 0 := by decide

/-- The structure constant vanishes when the first and the last colour agree. -/
theorem leviCivita_self_outer : ∀ a b : Fin 3, leviCivita a b a = 0 := by decide

/-- The weight of a trivalent vertex whose half-edges in the slots `0, 1, 2` carry the colours
`a, b, c`: the product of the structure constants read from each of the three slots, which is
the structure constant `leviCivita a b c` itself. -/
def vertexWeight (a b c : Fin 3) : ℤ :=
  leviCivita a b c * leviCivita b c a * leviCivita c a b

/-- The weight of a trivalent vertex is the structure constant of its three colours. -/
theorem vertexWeight_eq : ∀ a b c : Fin 3, vertexWeight a b c = leviCivita a b c := by decide

/-- Exchanging the last two colours changes the sign of the weight of a trivalent vertex. -/
theorem vertexWeight_swap : ∀ a b c : Fin 3, vertexWeight a c b = -vertexWeight a b c := by
  decide

/-- The Jacobi identity for the structure constants of `so(3)`, summed over the colour of the
edge between the two vertices of an IHX relation. -/
theorem sum_vertexWeight_jacobi : ∀ p p₁ p₂ q₁ q₂ : Fin 3,
    ∑ a : Fin 3, (vertexWeight (p + a) p₁ p₂ * vertexWeight (p + a) q₁ q₂ +
      vertexWeight (p + a) q₁ p₁ * vertexWeight (p + a) p₂ q₂ +
      vertexWeight (p + a) p₂ q₁ * vertexWeight (p + a) p₁ q₂) = 0 := by
  decide

/-- The factor of a half-edge in the `so(3)` state sum of a colouring `c` of the half-edges:
for a half-edge at a trivalent vertex, the structure constant of the colours of the three
half-edges at that vertex, read from this half-edge on; `0` for a half-edge at a univalent
vertex. -/
def vertexFactor (c : HalfEdge X Y → Fin 3) : HalfEdge X Y → ℤ
  | .inner v k => leviCivita (c (.inner v k)) (c (.inner v (k + 1))) (c (.inner v (k + 2)))
  | _ => 0

/-- The factor of a half-edge that is not at a trivalent vertex is `0`. -/
theorem vertexFactor_of_isInner_eq_false (c : HalfEdge X Y → Fin 3) {e : HalfEdge X Y}
    (he : e.isInner = false) : vertexFactor c e = 0 := by
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · cases he
  · rfl
  · rfl

/-- The factor of a half-edge depends only on the colours at the vertex of the half-edge. -/
theorem vertexFactor_congr {c d : HalfEdge X Y → Fin 3} {e : HalfEdge X Y}
    (h : ∀ v k, e = .inner v k → ∀ l, c (.inner v l) = d (.inner v l)) :
    vertexFactor c e = vertexFactor d e := by
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · simp only [vertexFactor, h v k rfl]
  · rfl
  · rfl

/-- The product of the factors of the three half-edges at a vertex is the weight of the
vertex. -/
theorem vertexFactor_mul_mul (c : HalfEdge X Y → Fin 3) (v : ℕ) :
    vertexFactor c (.inner v 0) * vertexFactor c (.inner v 1) * vertexFactor c (.inner v 2) =
      vertexWeight (c (.inner v 0)) (c (.inner v 1)) (c (.inner v 2)) :=
  rfl

open Classical in
/-- The colourings of the edges of a diagram by three colours, as functions on the half-edges:
the two half-edges of an edge have the same colour, and the half-edges outside the diagram
have the colour `0`. -/
def colourings (D : JacobiDiagram X Y) : Finset (HalfEdge X Y → Fin 3) :=
  ((Finset.univ : Finset (↥D.ends → Fin 3)).image fun c e =>
    if h : e ∈ D.ends then c ⟨e, h⟩ else 0).filter fun c => ∀ e, c (D.pair e) = c e

/-- A function on the half-edges is a colouring of a diagram exactly when it is `0` outside the
diagram and takes the same value on the two half-edges of every edge. -/
theorem mem_colourings {D : JacobiDiagram X Y} {c : HalfEdge X Y → Fin 3} :
    c ∈ D.colourings ↔ (∀ e, e ∉ D.ends → c e = 0) ∧ ∀ e, c (D.pair e) = c e := by
  classical
  rw [colourings, Finset.mem_filter, Finset.mem_image]
  refine and_congr_left fun _ => ⟨?_, fun h => ⟨fun e => c e, Finset.mem_univ _, ?_⟩⟩
  · rintro ⟨c', -, rfl⟩ e he
    exact dif_neg he
  · funext e
    by_cases he : e ∈ D.ends
    · exact dif_pos he
    · rw [dif_neg he, h e he]

/-- The value of the `so(3)` weight system on a Jacobi diagram: the sum over the colourings of
the edges by three colours of the product of the structure constants at the trivalent
vertices. It is zero on a diagram with a univalent vertex. -/
def soThreeWeight (D : JacobiDiagram X Y) : ℤ :=
  ∑ c ∈ D.colourings, ∏ e ∈ D.ends, vertexFactor c e

/-- A diagram with a univalent vertex has `so(3)` weight zero. -/
theorem soThreeWeight_eq_zero {D : JacobiDiagram X Y} {e : HalfEdge X Y} (he : e ∈ D.ends)
    (h : e.isInner = false) : D.soThreeWeight = 0 :=
  Finset.sum_eq_zero fun c _ =>
    Finset.prod_eq_zero he (vertexFactor_of_isInner_eq_false c h)

/-- A diagram with a loop at a trivalent vertex has `so(3)` weight zero: two half-edges at the
vertex have the same colour. -/
theorem soThreeWeight_eq_zero_of_loop {D : JacobiDiagram X Y} {v : ℕ} {k l : Fin 3} (hkl : k ≠ l)
    (h : D.pair (.inner v k) = .inner v l) : D.soThreeWeight = 0 := by
  refine Finset.sum_eq_zero fun c hc =>
    Finset.prod_eq_zero (mem_ends_of_pair_eq h (by simp [hkl])).1 ?_
  have hc' : c (.inner v l) = c (.inner v k) := by
    rw [← h]
    exact (mem_colourings.1 hc).2 _
  have hl : ∀ k l : Fin 3, k ≠ l → l = k + 1 ∨ l = k + 2 := by decide
  rcases hl k l hkl with rfl | rfl
  · simp only [vertexFactor, hc', leviCivita_self_left]
  · simp only [vertexFactor, hc', leviCivita_self_outer]

/-- The `so(3)` weight of a relabelled diagram, as a sum over the colourings of the first
diagram. -/
theorem IsRelabel.soThreeWeight_eq {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') :
    D'.soThreeWeight = ∑ c ∈ D.colourings, ∏ e ∈ D'.ends, vertexFactor (c ∘ σ.symm) e := by
  have key : ∀ (c : HalfEdge X Y → Fin 3) (x : HalfEdge X Y),
      (Equiv.arrowCongr σ (Equiv.refl (Fin 3))) c x = c (σ.symm x) := fun _ _ => rfl
  refine (Finset.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin 3))) (fun c => ?_)
    fun c _ => rfl).symm
  rw [mem_colourings, mem_colourings]
  simp only [key]
  refine and_congr ⟨fun hc e he => ?_, fun hc e he => ?_⟩ ⟨fun hc e => ?_, fun hc e => ?_⟩
  · exact hc _ fun h' => he (by rwa [← h.mem_ends_iff, σ.apply_symm_apply] at h')
  · have := hc (σ e) fun h' => he ((h.mem_ends_iff e).1 h')
    rwa [σ.symm_apply_apply] at this
  · have h2 := h (σ.symm e)
    rw [σ.apply_symm_apply] at h2
    rw [h2, σ.symm_apply_apply]
    exact hc (σ.symm e)
  · have := hc (σ e)
    rwa [h, σ.symm_apply_apply, σ.symm_apply_apply] at this

/-- Isomorphic diagrams have the same `so(3)` weight. -/
theorem IsIso.soThreeWeight_eq {D D' : JacobiDiagram X Y} (h : IsIso D D') :
    D'.soThreeWeight = D.soThreeWeight := by
  obtain ⟨σ, hσ, hin, hleg, φ, hfoot, -, -⟩ := h
  rw [hσ.soThreeWeight_eq, soThreeWeight]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hσ.ends_eq_map, Finset.prod_map]
  refine Finset.prod_congr rfl fun e _ => ?_
  rcases e with ⟨v, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
  · obtain ⟨w, r, hw⟩ := hin v
    have h1 : ∀ l, σ.symm (.inner w (l + r)) = .inner v l := fun l => by
      rw [← hw, σ.symm_apply_apply]
    change vertexFactor (c ∘ σ.symm) (σ (.inner v k)) = _
    rw [hw]
    simp only [vertexFactor, Function.comp_apply, add_right_comm _ r, h1]
  · obtain ⟨m, hm⟩ := hleg y n
    change vertexFactor (c ∘ σ.symm) (σ (.leg y n)) = _
    rw [hm]
    rfl
  · change vertexFactor (c ∘ σ.symm) (σ (.foot j t)) = _
    rw [hfoot]
    rfl

/-- Splitting off the three half-edges at a vertex from a product over a set of half-edges. -/
theorem prod_eq_mul_vertex (s : Finset (HalfEdge X Y)) {v : ℕ}
    [DecidablePred fun e : HalfEdge X Y => ∀ k, e ≠ .inner v k]
    (hv : ∀ k, HalfEdge.inner v k ∈ s) (f : HalfEdge X Y → ℤ) :
    ∏ e ∈ s, f e = (∏ e ∈ s.filter fun e => ∀ k, e ≠ .inner v k, f e) *
      (f (.inner v 0) * f (.inner v 1) * f (.inner v 2)) := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not s fun e => ∀ k, e ≠ .inner v k]
  have hs : (s.filter fun e => ¬ ∀ k, e ≠ HalfEdge.inner v k) =
      Finset.univ.image fun k : Fin 3 => (HalfEdge.inner v k : HalfEdge X Y) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, not_forall,
      not_not]
    constructor
    · rintro ⟨-, k, rfl⟩
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨hv k, k, rfl⟩
  rw [hs, Finset.prod_image fun a _ b _ hab => (HalfEdge.inner.inj hab).2, Fin.prod_univ_three]

/-- The product of the factors of a colouring `d` that agrees with `c` away from a vertex `v`
is a multiple, independent of `d`, of the weight of `v`. -/
theorem exists_prod_vertexFactor_eq (s : Finset (HalfEdge X Y)) (c : HalfEdge X Y → Fin 3)
    {v : ℕ} (hv : ∀ k, HalfEdge.inner v k ∈ s) :
    ∃ r : ℤ, ∀ d : HalfEdge X Y → Fin 3, (∀ x, x ≠ v → ∀ l, d (.inner x l) = c (.inner x l)) →
      ∏ e ∈ s, vertexFactor d e =
        r * vertexWeight (d (.inner v 0)) (d (.inner v 1)) (d (.inner v 2)) := by
  classical
  refine ⟨∏ e ∈ s.filter fun e => ∀ k, e ≠ .inner v k, vertexFactor c e, fun d hd => ?_⟩
  rw [prod_eq_mul_vertex s hv, vertexFactor_mul_mul]
  congr 1
  refine Finset.prod_congr rfl fun e he => vertexFactor_congr fun x k hx l => hd x ?_ l
  rintro rfl
  exact (Finset.mem_filter.1 he).2 k hx

/-- The product of the factors of a colouring `d` that agrees with `c` away from two vertices
`u` and `w` is a multiple, independent of `d`, of the product of the weights of `u` and `w`. -/
theorem exists_prod_vertexFactor_eq₂ (s : Finset (HalfEdge X Y)) (c : HalfEdge X Y → Fin 3)
    {u w : ℕ} (huw : u ≠ w) (hu : ∀ k, HalfEdge.inner u k ∈ s)
    (hw : ∀ k, HalfEdge.inner w k ∈ s) :
    ∃ r : ℤ, ∀ d : HalfEdge X Y → Fin 3,
      (∀ x, x ≠ u → x ≠ w → ∀ l, d (.inner x l) = c (.inner x l)) →
      ∏ e ∈ s, vertexFactor d e =
        r * (vertexWeight (d (.inner u 0)) (d (.inner u 1)) (d (.inner u 2)) *
          vertexWeight (d (.inner w 0)) (d (.inner w 1)) (d (.inner w 2))) := by
  classical
  refine ⟨∏ e ∈ (s.filter fun e => ∀ k, e ≠ .inner u k).filter fun e => ∀ k, e ≠ .inner w k,
    vertexFactor c e, fun d hd => ?_⟩
  rw [prod_eq_mul_vertex s hu, vertexFactor_mul_mul, prod_eq_mul_vertex (v := w) _ fun k =>
    Finset.mem_filter.2 ⟨hw k, fun l h => huw (HalfEdge.inner.inj h).1.symm⟩,
    vertexFactor_mul_mul, mul_assoc, mul_comm (vertexWeight _ _ _)]
  congr 1
  refine Finset.prod_congr rfl fun e he => vertexFactor_congr fun x k hx l => hd x ?_ ?_ l
  · rintro rfl
    exact (Finset.mem_filter.1 (Finset.mem_filter.1 he).1).2 k hx
  · rintro rfl
    exact (Finset.mem_filter.1 he).2 k hx

/-- A relabelling by a permutation that keeps the set of half-edges of the first diagram keeps
the set of half-edges. -/
theorem IsRelabel.ends_eq_of_forall {σ : Equiv.Perm (HalfEdge X Y)} {D D' : JacobiDiagram X Y}
    (h : IsRelabel σ D D') (hσ : ∀ e, σ e ∈ D.ends ↔ e ∈ D.ends) : D'.ends = D.ends := by
  ext e
  rw [← σ.apply_symm_apply e, h.mem_ends_iff, hσ]

/-- A relabelling by the transposition of two half-edges of a vertex turns the `so(3)` weight
into its opposite. -/
theorem soThreeWeight_add_of_isRelabel {D D' : JacobiDiagram X Y}
    {σ : Equiv.Perm (HalfEdge X Y)} {v : ℕ} (hv : HalfEdge.inner v 0 ∈ D.ends)
    (hσ : IsRelabel σ D D') (σ1 : σ (.inner v 1) = .inner v 2)
    (σ2 : σ (.inner v 2) = .inner v 1)
    (σfix : ∀ e, e ≠ .inner v 1 → e ≠ .inner v 2 → σ e = e) :
    D.soThreeWeight + D'.soThreeWeight = 0 := by
  have hmem : ∀ k, HalfEdge.inner v k ∈ D.ends := fun k => D.inner_mem v 0 k hv
  have hends : D'.ends = D.ends := hσ.ends_eq_of_forall fun e => by
    by_cases e1 : e = .inner v 1
    · subst e1
      rw [σ1]
      exact iff_of_true (hmem 2) (hmem 1)
    by_cases e2 : e = .inner v 2
    · subst e2
      rw [σ2]
      exact iff_of_true (hmem 1) (hmem 2)
    rw [σfix e e1 e2]
  have s1 : σ.symm (.inner v 1) = .inner v 2 := σ.symm_apply_eq.2 σ2.symm
  have s2 : σ.symm (.inner v 2) = .inner v 1 := σ.symm_apply_eq.2 σ1.symm
  have sfix : ∀ e, e ≠ .inner v 1 → e ≠ .inner v 2 → σ.symm e = e := fun e e1 e2 =>
    σ.symm_apply_eq.2 (σfix e e1 e2).symm
  rw [hσ.soThreeWeight_eq, soThreeWeight, ← Finset.sum_add_distrib, hends]
  refine Finset.sum_eq_zero fun c _ => ?_
  obtain ⟨r, hr⟩ := exists_prod_vertexFactor_eq D.ends c hmem
  rw [hr c fun _ _ _ => rfl, hr (c ∘ σ.symm) fun x hx l => by
    rw [Function.comp_apply, sfix _ (by simp [hx]) (by simp [hx])]]
  simp only [Function.comp_apply, s1, s2, sfix (.inner v 0) (by simp) (by simp),
    vertexWeight_swap (c (.inner v 0)) (c (.inner v 1)) (c (.inner v 2))]
  ring

/-- The two diagrams of the antisymmetry relation have opposite `so(3)` weights. -/
theorem IsAS.soThreeWeight_add {D D' : JacobiDiagram X Y} (h : IsAS D D') :
    D.soThreeWeight + D'.soThreeWeight = 0 := by
  obtain ⟨v, hv, hσ⟩ := h
  exact soThreeWeight_add_of_isRelabel hv hσ (swap_spec _ _ _).1 (swap_spec _ _ _).2.1
    (swap_spec _ _ _).2.2

/-- A relabelling, twice, by the cyclic permutation of three half-edges at the two ends of an
edge: the `so(3)` weights of the three diagrams add up to zero, by the Jacobi identity. -/
theorem soThreeWeight_add_add_of_isRelabel {D₁ D₂ D₃ : JacobiDiagram X Y}
    {τ : Equiv.Perm (HalfEdge X Y)} {u w : ℕ} (huw : u ≠ w)
    (h₁ : D₁.pair (.inner u 0) = .inner w 0) (τ1 : τ (.inner u 1) = .inner u 2)
    (τ2 : τ (.inner u 2) = .inner w 1) (τ3 : τ (.inner w 1) = .inner u 1)
    (τfix : ∀ e, e ≠ .inner u 1 → e ≠ .inner u 2 → e ≠ .inner w 1 → τ e = e)
    (h₁₂ : IsRelabel τ D₁ D₂) (h₂₃ : IsRelabel τ D₂ D₃) :
    D₁.soThreeWeight + D₂.soThreeWeight + D₃.soThreeWeight = 0 := by
  classical
  have hwu : w ≠ u := huw.symm
  obtain ⟨hu0, hw0⟩ := mem_ends_of_pair_eq h₁ (by simp [huw])
  have hu : ∀ k, HalfEdge.inner u k ∈ D₁.ends := fun k => D₁.inner_mem u 0 k hu0
  have hw : ∀ k, HalfEdge.inner w k ∈ D₁.ends := fun k => D₁.inner_mem w 0 k hw0
  have h₁' : D₁.pair (.inner w 0) = .inner u 0 := by rw [← h₁, D₁.pair_pair]
  -- the permutation keeps the set of half-edges
  have hτ : ∀ (D : JacobiDiagram X Y), D.ends = D₁.ends → ∀ e, τ e ∈ D.ends ↔ e ∈ D.ends := by
    intro D hD e
    rw [hD]
    by_cases e1 : e = .inner u 1
    · subst e1
      rw [τ1]
      exact iff_of_true (hu 2) (hu 1)
    by_cases e2 : e = .inner u 2
    · subst e2
      rw [τ2]
      exact iff_of_true (hw 1) (hu 2)
    by_cases e3 : e = .inner w 1
    · subst e3
      rw [τ3]
      exact iff_of_true (hu 1) (hw 1)
    rw [τfix e e1 e2 e3]
  have hends₂ : D₂.ends = D₁.ends := h₁₂.ends_eq_of_forall (hτ D₁ rfl)
  have hends₃ : D₃.ends = D₁.ends := (h₂₃.ends_eq_of_forall (hτ D₂ hends₂)).trans hends₂
  -- the inverse permutation
  have s1 : τ.symm (.inner u 1) = .inner w 1 := τ.symm_apply_eq.2 τ3.symm
  have s2 : τ.symm (.inner u 2) = .inner u 1 := τ.symm_apply_eq.2 τ1.symm
  have s3 : τ.symm (.inner w 1) = .inner u 2 := τ.symm_apply_eq.2 τ2.symm
  have sfix : ∀ e, e ≠ .inner u 1 → e ≠ .inner u 2 → e ≠ .inner w 1 → τ.symm e = e :=
    fun e e1 e2 e3 => τ.symm_apply_eq.2 (τfix e e1 e2 e3).symm
  have hττ : ∀ e, τ (τ e) = τ.symm e := by
    intro e
    by_cases e1 : e = .inner u 1
    · subst e1
      rw [τ1, τ2, s1]
    by_cases e2 : e = .inner u 2
    · subst e2
      rw [τ2, τ3, s2]
    by_cases e3 : e = .inner w 1
    · subst e3
      rw [τ3, τ1, s3]
    rw [τfix e e1 e2 e3, τfix e e1 e2 e3, sfix e e1 e2 e3]
  have h₁₃ : IsRelabel τ.symm D₁ D₃ := fun e => by
    rw [← hττ, ← hττ, h₂₃, h₁₂]
  rw [h₁₂.soThreeWeight_eq, h₁₃.soThreeWeight_eq, soThreeWeight, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, hends₂, hends₃, Equiv.symm_symm]
  -- shifting the colour of the edge between the two vertices
  set shift : Fin 3 → (HalfEdge X Y → Fin 3) → HalfEdge X Y → Fin 3 := fun a c e =>
    c e + if e = .inner u 0 ∨ e = .inner w 0 then a else 0 with hshift
  have hpair : ∀ e, (D₁.pair e = .inner u 0 ∨ D₁.pair e = .inner w 0) ↔
      (e = .inner u 0 ∨ e = .inner w 0) := by
    intro e
    constructor
    · rintro (h | h)
      · exact Or.inr (by rw [← D₁.pair_pair e, h, h₁])
      · exact Or.inl (by rw [← D₁.pair_pair e, h, h₁'])
    · rintro (rfl | rfl)
      · exact Or.inr h₁
      · exact Or.inl h₁'
  have hmem : ∀ a c, c ∈ D₁.colourings → shift a c ∈ D₁.colourings := by
    intro a c hc
    rw [mem_colourings] at hc ⊢
    refine ⟨fun e he => ?_, fun e => ?_⟩
    · have h0 : ¬ (e = .inner u 0 ∨ e = .inner w 0) := by
        rintro (rfl | rfl)
        · exact he hu0
        · exact he hw0
      simp only [hshift, if_neg h0, add_zero, hc.1 e he]
    · simp only [hshift, hc.2 e, hpair e]
  have hinv : ∀ a c, shift (-a) (shift a c) = c := by
    intro a c
    funext e
    simp only [hshift]
    split_ifs
    · rw [add_neg_cancel_right]
    · rw [add_zero, add_zero]
  set F : (HalfEdge X Y → Fin 3) → ℤ := fun c =>
    ∏ e ∈ D₁.ends, vertexFactor c e + ∏ e ∈ D₁.ends, vertexFactor (c ∘ τ.symm) e +
      ∏ e ∈ D₁.ends, vertexFactor (c ∘ τ) e with hF
  have hsum : ∀ a : Fin 3, ∑ c ∈ D₁.colourings, F (shift a c) = ∑ c ∈ D₁.colourings, F c :=
    fun a => Finset.sum_nbij' (shift a) (shift (-a)) (fun c hc => hmem a c hc)
      (fun c hc => hmem (-a) c hc) (fun c _ => hinv a c)
      (fun c _ => by simpa using hinv (-a) c) fun c _ => rfl
  have hzero : ∀ c ∈ D₁.colourings, ∑ a : Fin 3, F (shift a c) = 0 := by
    intro c hc
    obtain ⟨r, hr⟩ := exists_prod_vertexFactor_eq₂ D₁.ends c huw hu hw
    have hcw : c (.inner w 0) = c (.inner u 0) := by
      rw [← h₁]
      exact (mem_colourings.1 hc).2 _
    have e1 : ∀ a, shift a c (.inner u 0) = c (.inner u 0) + a := fun a => by
      simp only [hshift, true_or, if_true]
    have e2 : ∀ a, shift a c (.inner w 0) = c (.inner u 0) + a := fun a => by
      simp only [hshift, or_true, if_true, hcw]
    have e3 : ∀ a (x : ℕ) (l : Fin 3), l ≠ 0 → shift a c (.inner x l) = c (.inner x l) :=
      fun a x l hl => by
        simp only [hshift, HalfEdge.inner.injEq, hl, and_false, or_self, if_false, add_zero]
    have e4 : ∀ a (x : ℕ) (l : Fin 3), x ≠ u → x ≠ w →
        shift a c (.inner x l) = c (.inner x l) := fun a x l hxu hxw => by
      simp only [hshift, HalfEdge.inner.injEq, hxu, hxw, false_and, or_self, if_false, add_zero]
    have key : ∀ a, F (shift a c) = r * (vertexWeight (c (.inner u 0) + a) (c (.inner u 1))
        (c (.inner u 2)) * vertexWeight (c (.inner u 0) + a) (c (.inner w 1)) (c (.inner w 2)) +
        vertexWeight (c (.inner u 0) + a) (c (.inner w 1)) (c (.inner u 1)) *
          vertexWeight (c (.inner u 0) + a) (c (.inner u 2)) (c (.inner w 2)) +
        vertexWeight (c (.inner u 0) + a) (c (.inner u 2)) (c (.inner w 1)) *
          vertexWeight (c (.inner u 0) + a) (c (.inner u 1)) (c (.inner w 2))) := by
      intro a
      simp only [hF]
      rw [hr (shift a c) fun x hxu hxw l => e4 a x l hxu hxw,
        hr (shift a c ∘ τ.symm) fun x hxu hxw l => by
          rw [Function.comp_apply, sfix _ (by simp [hxu]) (by simp [hxu]) (by simp [hxw]),
            e4 a x l hxu hxw],
        hr (shift a c ∘ τ) fun x hxu hxw l => by
          rw [Function.comp_apply, τfix _ (by simp [hxu]) (by simp [hxu]) (by simp [hxw]),
            e4 a x l hxu hxw]]
      simp only [Function.comp_apply, s1, s2, s3, τ1, τ2, τ3,
        sfix (.inner u 0) (by simp) (by simp) (by simp [huw]),
        sfix (.inner w 0) (by simp [hwu]) (by simp [hwu]) (by simp),
        sfix (.inner w 2) (by simp [hwu]) (by simp [hwu]) (by simp),
        τfix (.inner u 0) (by simp) (by simp) (by simp [huw]),
        τfix (.inner w 0) (by simp [hwu]) (by simp [hwu]) (by simp),
        τfix (.inner w 2) (by simp [hwu]) (by simp [hwu]) (by simp),
        e1, e2, e3 a _ 1 (by decide), e3 a _ 2 (by decide)]
      ring
    simp only [key]
    rw [← Finset.mul_sum, sum_vertexWeight_jacobi, mul_zero]
  have h3 : ∑ a : Fin 3, ∑ c ∈ D₁.colourings, F (shift a c) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero hzero
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  exact (mul_eq_zero.1 h3).resolve_left (by norm_num)

/-- The three diagrams of the IHX relation have `so(3)` weights that add up to zero. -/
theorem IsIHX.soThreeWeight_add_add {D₁ D₂ D₃ : JacobiDiagram X Y} (h : IsIHX D₁ D₂ D₃) :
    D₁.soThreeWeight + D₂.soThreeWeight + D₃.soThreeWeight = 0 := by
  obtain ⟨u, w, huw, h₁, h₁₂, h₂₃⟩ := h
  have hwu : w ≠ u := huw.symm
  refine soThreeWeight_add_add_of_isRelabel huw h₁ ?_ ?_ ?_ ?_ h₁₂ h₂₃
  · rw [Equiv.Perm.mul_apply,
      (swap_spec _ (HalfEdge.inner u 2) (.inner w 1)).2.2 (.inner u 1) (by simp) (by simp [huw]),
      (swap_spec _ (HalfEdge.inner u 1) (.inner u 2)).1]
  · rw [Equiv.Perm.mul_apply, (swap_spec _ (HalfEdge.inner u 2) (.inner w 1)).1,
      (swap_spec _ (HalfEdge.inner u 1) (.inner u 2)).2.2 (.inner w 1) (by simp [hwu])
        (by simp [hwu])]
  · rw [Equiv.Perm.mul_apply, (swap_spec _ (HalfEdge.inner u 2) (.inner w 1)).2.1,
      (swap_spec _ (HalfEdge.inner u 1) (.inner u 2)).2.1]
  · intro e e1 e2 e3
    rw [Equiv.Perm.mul_apply, (swap_spec _ (HalfEdge.inner u 2) (.inner w 1)).2.2 e e2 e3,
      (swap_spec _ (HalfEdge.inner u 1) (.inner u 2)).2.2 e e1 e2]

/-- The three diagrams of the STU relation have `so(3)` weight zero: each has a foot. -/
theorem IsSTU.soThreeWeight_eq_zero {S T U : JacobiDiagram X Y} (h : IsSTU S T U) :
    S.soThreeWeight = 0 ∧ T.soThreeWeight = 0 ∧ U.soThreeWeight = 0 := by
  obtain ⟨v, j, t', -, -, hT, hU⟩ := h.exists_ends
  obtain ⟨v', j', t, -, -, hS, -⟩ := h
  have hT' : HalfEdge.foot j t' ∈ T.ends := (hT _).2 (Or.inl rfl)
  exact ⟨JacobiDiagram.soThreeWeight_eq_zero (mem_ends_of_pair_eq hS (by simp)).2 rfl,
    JacobiDiagram.soThreeWeight_eq_zero hT' rfl,
    JacobiDiagram.soThreeWeight_eq_zero (hU ▸ hT') rfl⟩

/-- The `so(3)` weight kills the relators of the space of Jacobi diagrams. -/
theorem soThreeWeight_relator (R : Type*) [CommRing R] {r : JacobiDiagram X Y →₀ R}
    (hr : Relator R true r) :
    Finsupp.linearCombination R (fun D : JacobiDiagram X Y => (D.soThreeWeight : R)) r = 0 := by
  cases hr with
  | iso h =>
    rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      h.soThreeWeight_eq, sub_self]
  | as _ h =>
    rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
      one_smul, ← Int.cast_add, h.soThreeWeight_add, Int.cast_zero]
  | ihx _ h =>
    rw [map_add, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, one_smul, ← Int.cast_add,
      ← Int.cast_add, h.soThreeWeight_add_add, Int.cast_zero]
  | stu h =>
    obtain ⟨h₁, h₂, h₃⟩ := h.soThreeWeight_eq_zero
    simp only [map_add, map_sub, Finsupp.linearCombination_single, h₁, h₂, h₃, Int.cast_zero,
      smul_zero, sub_zero, add_zero]

/-- The product of the factors of a colouring of a diagram with exactly two trivalent vertices
and no univalent vertex is the product of the weights of the two vertices. -/
theorem prod_vertexFactor_of_two_vertices {D : JacobiDiagram X Y} {u w : ℕ} (huw : u ≠ w)
    (hends : ∀ e, e ∈ D.ends ↔ ∃ k, e = .inner u k ∨ e = .inner w k)
    (d : HalfEdge X Y → Fin 3) :
    ∏ e ∈ D.ends, vertexFactor d e =
      vertexWeight (d (.inner u 0)) (d (.inner u 1)) (d (.inner u 2)) *
        vertexWeight (d (.inner w 0)) (d (.inner w 1)) (d (.inner w 2)) := by
  classical
  have hu : ∀ k, HalfEdge.inner u k ∈ D.ends := fun k => (hends _).2 ⟨k, Or.inl rfl⟩
  have hw : ∀ k, HalfEdge.inner w k ∈ D.ends := fun k => (hends _).2 ⟨k, Or.inr rfl⟩
  rw [prod_eq_mul_vertex D.ends hu, vertexFactor_mul_mul, prod_eq_mul_vertex (v := w) _ fun k =>
    Finset.mem_filter.2 ⟨hw k, fun l h => huw (HalfEdge.inner.inj h).1.symm⟩,
    vertexFactor_mul_mul, Finset.prod_eq_one, one_mul, mul_comm]
  intro e he
  obtain ⟨he, hew⟩ := Finset.mem_filter.1 he
  obtain ⟨he, heu⟩ := Finset.mem_filter.1 he
  obtain ⟨k, h | h⟩ := (hends e).1 he
  · exact absurd h (heu k)
  · exact absurd h (hew k)

/-- The `so(3)` weight of the theta graph, two trivalent vertices joined by three edges that
respect the slots, is `6`: the number of colourings of the three edges by different colours. -/
theorem soThreeWeight_theta {D : JacobiDiagram X Y} {u w : ℕ} (huw : u ≠ w)
    (hends : ∀ e, e ∈ D.ends ↔ ∃ k, e = .inner u k ∨ e = .inner w k)
    (hpair : ∀ k, D.pair (.inner u k) = .inner w k) : D.soThreeWeight = 6 := by
  have hpair' : ∀ k, D.pair (.inner w k) = .inner u k := fun k => by
    rw [← hpair, D.pair_pair]
  set g : Fin 3 × Fin 3 × Fin 3 → HalfEdge X Y → Fin 3 := fun a e =>
    match e with
    | .inner x k => if x = u ∨ x = w then ![a.1, a.2.1, a.2.2] k else 0
    | _ => 0 with hg
  have hsum : ∑ a : Fin 3 × Fin 3 × Fin 3, vertexWeight a.1 a.2.1 a.2.2 *
      vertexWeight a.1 a.2.1 a.2.2 = D.soThreeWeight := by
    refine Finset.sum_nbij' g
      (fun c => (c (.inner u 0), c (.inner u 1), c (.inner u 2))) (fun a _ => ?_)
      (fun _ _ => Finset.mem_univ _) (fun a _ => ?_) (fun c hc => ?_) fun a _ => ?_
    · rw [mem_colourings]
      refine ⟨fun e he => ?_, fun e => ?_⟩
      · rcases e with ⟨x, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
        · have hx : ¬ (x = u ∨ x = w) := by
            rintro (rfl | rfl)
            · exact he ((hends _).2 ⟨k, Or.inl rfl⟩)
            · exact he ((hends _).2 ⟨k, Or.inr rfl⟩)
          simp only [hg, if_neg hx]
        · rfl
        · rfl
      · by_cases he : e ∈ D.ends
        · obtain ⟨k, rfl | rfl⟩ := (hends e).1 he
          · rw [hpair]
            simp only [hg, true_or, or_true, if_true]
          · rw [hpair']
            simp only [hg, true_or, or_true, if_true]
        · rw [(D.pair_eq_self e).2 he]
    · simp only [hg, true_or, if_true]
      rfl
    · obtain ⟨hc0, hcp⟩ := mem_colourings.1 hc
      funext e
      rcases e with ⟨x, k⟩ | ⟨y, n⟩ | ⟨j, t⟩
      · by_cases hx : x = u ∨ x = w
        · have hk : c (.inner x k) = c (.inner u k) := by
            rcases hx with rfl | rfl
            · rfl
            · rw [← hpair, hcp]
          simp only [hg, if_pos hx, hk]
          fin_cases k <;> rfl
        · simp only [hg, if_neg hx]
          refine (hc0 _ fun h => ?_).symm
          obtain ⟨l, h | h⟩ := (hends _).1 h
          · exact hx (Or.inl (HalfEdge.inner.inj h).1)
          · exact hx (Or.inr (HalfEdge.inner.inj h).1)
      · exact (hc0 _ fun h => by obtain ⟨l, h | h⟩ := (hends _).1 h <;> cases h).symm
      · exact (hc0 _ fun h => by obtain ⟨l, h | h⟩ := (hends _).1 h <;> cases h).symm
    · rw [prod_vertexFactor_of_two_vertices huw hends]
      simp only [hg, true_or, or_true, if_true]
      rfl
  rw [← hsum]
  decide

/-- The `so(3)` weight of a diagram without half-edges is `1`. -/
theorem soThreeWeight_of_ends_eq_empty {D : JacobiDiagram X Y} (h : D.ends = ∅) :
    D.soThreeWeight = 1 := by
  have hcol : D.colourings = {fun _ => 0} := by
    ext c
    rw [mem_colourings, Finset.mem_singleton]
    constructor
    · rintro ⟨hc, -⟩
      funext e
      exact hc e (by rw [h]; exact Finset.notMem_empty e)
    · rintro rfl
      exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  rw [soThreeWeight, hcol, Finset.sum_singleton, h, Finset.prod_empty]

/-- The `so(3)` weight is multiplicative for disjoint unions of diagrams. -/
theorem IsDisjUnion.soThreeWeight_eq {D E F : JacobiDiagram X Y} (h : IsDisjUnion D E F) :
    F.soThreeWeight = D.soThreeWeight * E.soThreeWeight := by
  classical
  obtain ⟨hdisj, hF, hFD, hFE⟩ := h
  have hDE : ∀ e, e ∈ E.ends → e ∉ D.ends := fun e he hd =>
    Finset.disjoint_left.1 hdisj hd he
  have hends : F.ends = D.ends ∪ E.ends := by
    ext e
    rw [Finset.mem_union]
    exact hF e
  rw [soThreeWeight, soThreeWeight, soThreeWeight, Finset.sum_mul_sum, ← Finset.sum_product']
  refine (Finset.sum_nbij' (fun c : (HalfEdge X Y → Fin 3) × (HalfEdge X Y → Fin 3) =>
      fun e => if e ∈ D.ends then c.1 e else c.2 e)
    (fun c => (fun e => if e ∈ D.ends then c e else 0, fun e => if e ∈ E.ends then c e else 0))
    (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_) (fun c hc => ?_) fun c hc => ?_).symm
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hc
    rw [mem_colourings] at h1 h2 ⊢
    refine ⟨fun e he => ?_, fun e => ?_⟩
    · have hd : e ∉ D.ends := fun hd => he ((hF e).2 (Or.inl hd))
      rw [if_neg hd]
      exact h2.1 e fun he' => he ((hF e).2 (Or.inr he'))
    · by_cases hd : e ∈ D.ends
      · rw [hFD e hd, if_pos hd, if_pos (D.pair_mem_ends_of_mem hd)]
        exact h1.2 e
      · by_cases he : e ∈ E.ends
        · rw [hFE e he, if_neg hd, if_neg (hDE _ (E.pair_mem_ends_of_mem he))]
          exact h2.2 e
        · rw [(F.pair_eq_self e).2 fun hf => ((hF e).1 hf).elim hd he]
  · rw [mem_colourings] at hc
    refine Finset.mem_product.2 ⟨mem_colourings.2 ⟨fun e he => if_neg he, fun e => ?_⟩,
      mem_colourings.2 ⟨fun e he => if_neg he, fun e => ?_⟩⟩
    · dsimp only
      by_cases hd : e ∈ D.ends
      · rw [if_pos hd, if_pos (D.pair_mem_ends_of_mem hd), ← hFD e hd]
        exact hc.2 e
      · rw [(D.pair_eq_self e).2 hd]
    · dsimp only
      by_cases he : e ∈ E.ends
      · rw [if_pos he, if_pos (E.pair_mem_ends_of_mem he), ← hFE e he]
        exact hc.2 e
      · rw [(E.pair_eq_self e).2 he]
  · obtain ⟨h1, h2⟩ := Finset.mem_product.1 hc
    rw [mem_colourings] at h1 h2
    refine Prod.ext (funext fun e => ?_) (funext fun e => ?_)
    · by_cases hd : e ∈ D.ends
      · simp only [if_pos hd]
      · simp only [if_neg hd, h1.1 e hd]
    · by_cases he : e ∈ E.ends
      · simp only [if_pos he, if_neg (hDE e he)]
      · simp only [if_neg he, h2.1 e he]
  · rw [mem_colourings] at hc
    funext e
    by_cases hd : e ∈ D.ends
    · simp only [if_pos hd]
    · by_cases he : e ∈ E.ends
      · simp only [if_neg hd, if_pos he]
      · simp only [if_neg hd, if_neg he]
        exact (hc.1 e fun hf => ((hF e).1 hf).elim hd he).symm
  · rw [hends, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun e he => vertexFactor_congr fun v k hv l => ?_
      rw [if_pos (D.inner_mem v k l (hv ▸ he))]
    · refine Finset.prod_congr rfl fun e he => vertexFactor_congr fun v k hv l => ?_
      rw [if_neg (hDE _ (E.inner_mem v k l (hv ▸ he)))]

/-- The number of vertices of a diagram, trivalent and univalent, is even. -/
theorem even_innerCard_div_add_outerCard (D : JacobiDiagram X Y) :
    Even (D.innerCard / 3 + D.outerCard) := by
  have hsum := Finset.card_filter_add_card_filter_not (s := D.ends) (fun e => e.isInner = true)
  have h2 : (D.ends.filter fun e => ¬ e.isInner = true) =
      D.ends.filter fun e => (!e.isInner) = true := by
    refine Finset.filter_congr fun e _ => ?_
    cases e.isInner <;> simp
  rw [h2] at hsum
  obtain ⟨m, hm⟩ := D.three_dvd_card_filter_isInner
  obtain ⟨c, hc⟩ := D.even_card_ends
  rw [innerCard, outerCard, Nat.even_iff]
  omega

/-- The degree is additive for disjoint unions of diagrams. -/
theorem IsDisjUnion.degree_eq {D E F : JacobiDiagram X Y} (h : IsDisjUnion D E F) :
    F.degree = D.degree + E.degree := by
  classical
  obtain ⟨hdisj, hF, -, -⟩ := h
  have hends : F.ends = D.ends ∪ E.ends := by
    ext e
    rw [Finset.mem_union]
    exact hF e
  have hi : F.innerCard = D.innerCard + E.innerCard := by
    rw [innerCard, innerCard, innerCard, hends, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  have ho : F.outerCard = D.outerCard + E.outerCard := by
    rw [outerCard, outerCard, outerCard, hends, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  obtain ⟨m, hm⟩ := D.three_dvd_card_filter_isInner
  obtain ⟨n, hn⟩ := E.three_dvd_card_filter_isInner
  have hD := Nat.even_iff.1 D.even_innerCard_div_add_outerCard
  have hE := Nat.even_iff.1 E.even_innerCard_div_add_outerCard
  rw [degree_eq_innerCard_outerCard, degree_eq_innerCard_outerCard,
    degree_eq_innerCard_outerCard, hi, ho]
  simp only [innerCard] at hD hE ⊢
  omega

end JacobiDiagram

namespace JacobiSpace

variable (R : Type*) [CommRing R] (X : TangleSkeleton) (Y : Type*)

/-- The `so(3)` weight system on the space of Jacobi diagrams: the class of a diagram goes to
its `so(3)` weight. -/
def soThreeFunctional : JacobiSpace R X Y →ₗ[R] R :=
  Submodule.liftQ _
    (Finsupp.linearCombination R fun D : JacobiDiagram X Y => (D.soThreeWeight : R))
    (Submodule.span_le.2 fun _ hr => JacobiDiagram.soThreeWeight_relator R hr)

variable {R X Y}

/-- The `so(3)` weight system sends the class of a diagram to its `so(3)` weight. -/
theorem soThreeFunctional_mk (D : JacobiDiagram X Y) :
    soThreeFunctional R X Y (Submodule.Quotient.mk (Finsupp.single D 1)) =
      (D.soThreeWeight : R) := by
  rw [soThreeFunctional, Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]

/-- A diagram whose `so(3)` weight is not zero in the ground ring has a class that is not
zero. -/
theorem mk_ne_zero_of_soThreeWeight {D : JacobiDiagram X Y} (h : (D.soThreeWeight : R) ≠ 0) :
    (Submodule.Quotient.mk (Finsupp.single D 1) : JacobiSpace R X Y) ≠ 0 := fun h0 =>
  h (by rw [← soThreeFunctional_mk, h0, map_zero])

end JacobiSpace

namespace JacobiAlgebra

open JacobiDiagram Polynomial

variable (R : Type*) [CommRing R] (L : Type*)

/-- The graded `so(3)` weight of a diagram without skeleton: its `so(3)` weight times the power
of the variable given by its degree. -/
def soThreePolynomial (D : JacobiDiagram (.twist 0) L) : R[X] :=
  C (D.soThreeWeight : R) * X ^ D.degree

variable {R L} in
/-- The graded `so(3)` weight kills the relators of the space of Jacobi diagrams. -/
theorem linearCombination_soThreePolynomial {r : JacobiDiagram (.twist 0) L →₀ R}
    (hr : Relator R true r) : Finsupp.linearCombination R (soThreePolynomial R L) r = 0 := by
  cases hr with
  | iso h =>
    rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      soThreePolynomial, soThreePolynomial, h.soThreeWeight_eq, h.degree_eq, sub_self]
  | as _ h =>
    rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
      one_smul, soThreePolynomial, soThreePolynomial, h.degree_eq, ← add_mul, ← C_add,
      ← Int.cast_add, h.soThreeWeight_add, Int.cast_zero, C_0, zero_mul]
  | ihx _ h =>
    rw [map_add, map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, one_smul, soThreePolynomial,
      soThreePolynomial, soThreePolynomial, h.degree_eq.1, h.degree_eq.2, ← add_mul, ← add_mul,
      ← C_add, ← C_add, ← Int.cast_add, ← Int.cast_add, h.soThreeWeight_add_add, Int.cast_zero,
      C_0, zero_mul]
  | stu h =>
    obtain ⟨h₁, h₂, h₃⟩ := h.soThreeWeight_eq_zero
    simp only [map_add, map_sub, Finsupp.linearCombination_single, soThreePolynomial, h₁, h₂, h₃,
      Int.cast_zero, C_0, zero_mul, smul_zero, sub_zero, add_zero]

/-- The graded `so(3)` weight respects the relations of the algebra of Jacobi diagrams: it is
multiplicative for disjoint unions, `1` on the empty diagram, and kills the relators. -/
theorem lift_soThreePolynomial_rel {x y : FreeAlgebra R (JacobiDiagram (.twist 0) L)}
    (h : AlgRel R L x y) :
    FreeAlgebra.lift R (soThreePolynomial R L) x =
      FreeAlgebra.lift R (soThreePolynomial R L) y := by
  cases h with
  | @union D E F hu =>
    rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
      soThreePolynomial, soThreePolynomial, soThreePolynomial, hu.soThreeWeight_eq,
      hu.degree_eq, Int.cast_mul, C_mul, pow_add]
    ring
  | @empty D hD =>
    have hdeg : D.degree = 0 := by
      rw [JacobiDiagram.degree, hD, Finset.filter_empty, Finset.filter_empty, Finset.card_empty]
    rw [FreeAlgebra.lift_ι_apply, map_one, soThreePolynomial, soThreeWeight_of_ends_eq_empty hD,
      hdeg, Int.cast_one, C_1, pow_zero, mul_one]
  | @relator r hr =>
    rw [map_zero, ← AlgHom.toLinearMap_apply, Finsupp.apply_linearCombination]
    refine Eq.trans (congrArg (fun f => Finsupp.linearCombination R f r) (funext fun D => ?_))
      (linearCombination_soThreePolynomial hr)
    simp only [Function.comp_apply, AlgHom.toLinearMap_apply, FreeAlgebra.lift_ι_apply]

/-- The graded `so(3)` weight system: the algebra map from the algebra of Jacobi diagrams to
the polynomials sending a diagram to its `so(3)` weight times the power of the variable given
by its degree. -/
def soThreeCharacter : JacobiAlgebra R L →ₐ[R] R[X] :=
  RingQuot.liftAlgHom R
    ⟨FreeAlgebra.lift R (soThreePolynomial R L), fun _ _ h => lift_soThreePolynomial_rel R L h⟩

/-- The graded `so(3)` weight system sends the class of a diagram `D` to its `so(3)` weight times `X
^ D.degree`. -/
theorem soThreeCharacter_diagram (D : JacobiDiagram (.twist 0) L) :
    soThreeCharacter R L (RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D)) =
      C (D.soThreeWeight : R) * X ^ D.degree := by
  rw [soThreeCharacter, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
    soThreePolynomial]

/-- The graded `so(3)` weight system takes the ideal spanned by the diagrams of degree at least
`n` into the multiples of the `n`-th power of the variable. -/
theorem degreeIdeal_le_comap_soThreeCharacter (n : ℕ) :
    degreeIdeal R L n ≤ (Ideal.span {(X : R[X]) ^ n}).comap (soThreeCharacter R L) := by
  rw [degreeIdeal, Ideal.span_le]
  rintro _ ⟨D, hD, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap, soThreeCharacter_diagram, Ideal.mem_span_singleton]
  exact Dvd.dvd.mul_left (pow_dvd_pow X hD) _

variable {R L}

/-- A diagram whose `so(3)` weight is not zero in the ground ring does not lie in the ideal
spanned by the diagrams of higher degree. -/
theorem diagram_notMem_degreeIdeal_succ {D : JacobiDiagram (.twist 0) L}
    (h : (D.soThreeWeight : R) ≠ 0) :
    RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D) ∉ degreeIdeal R L (D.degree + 1) := by
  intro hmem
  have h1 := degreeIdeal_le_comap_soThreeCharacter R L _ hmem
  rw [Ideal.mem_comap, soThreeCharacter_diagram, Ideal.mem_span_singleton, X_pow_dvd_iff] at h1
  have h2 := h1 D.degree (Nat.lt_succ_self _)
  rw [coeff_C_mul_X_pow, if_pos rfl] at h2
  exact h h2

/-- A diagram whose `so(3)` weight is not zero in the ground ring is not zero in the degree
completion of the algebra of Jacobi diagrams. -/
theorem toCompletion_diagram_ne_zero {D : JacobiDiagram (.twist 0) L}
    (h : (D.soThreeWeight : R) ≠ 0) :
    toCompletion R L (RingQuot.mkAlgHom R (AlgRel R L) (FreeAlgebra.ι R D)) ≠ 0 := by
  intro h0
  refine diagram_notMem_degreeIdeal_succ h ?_
  have h1 := congrArg (fun x : Completion R L => x.1 (D.degree + 1)) h0
  exact Ideal.Quotient.eq_zero_iff_mem.1 h1

end JacobiAlgebra
