/-
Signed configurations of rectangles give the entries of the equation of associativity.
-/
import Canon.Lemmas.FloerTheory.TriangleLevels.WeightedFibres
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws

/-!
# Signed configurations of rectangles

The one-dimensional spaces of rectangles end in pairs of triangles of the two kinds and in a disc
broken off at one of the four vertices of a rigid rectangle.  Give discs, triangles and rectangles
values in a commutative ring, for example signs.  The two pairs then count with the products,
the second kind times a sign `μ` of the first corner; a disc counts with the product, times
characters `κ` and `κ'` at the middle vertices and plainly at the first and last one, as the
rectangles have one parameter more than the triangles.  When these add up to
zero over each class, the counts of each multiplicity satisfy the equation of associativity
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Theorem 8.16, with signs).

## Main definitions

* `FloerTheory.SignedRectangles.Configurations`: the broken configurations at four corners.
* `FloerTheory.SignedRectangles.configurationSign`: their values.
* `FloerTheory.SignedRectangles.IsLevelledPair`: two kinds of points whose pairs add multiplicities.
* `FloerTheory.SignedRectangles.levelCount`: the sum of the values in one multiplicity.

## Main results

* `FloerTheory.SignedRectangles.configurationSign_weighted`: weights that multiply over classes.
* `FloerTheory.SignedRectangles.finsum_fibre_weighted_eq_zero`: they keep the sums over a class zero.
* `FloerTheory.SignedRectangles.levelEntries_of_configurations`: the equation of associativity.
-/

open FloerAnalysis.FlavourLevels (convolve)
open FloerTheory.TriangleLevels (finsum_mul_eq_sum_fibres finsum_subtype_sigma finsum_subtype_sum)

noncomputable section

namespace FloerTheory.SignedRectangles

variable {R A B C P Q V : Type*} [CommRing R]
  (DA : A → A → Type*) (DB : B → B → Type*) (DC : C → C → Type*) (DV : V → V → Type*)
  (T₁ : A → B → P → Type*) (T₂ : P → C → V → Type*) (T₃ : B → C → Q → Type*)
  (T₄ : A → Q → V → Type*) (Rc : A → B → C → V → Type*)

/-- The broken configurations at the corners `x`, `y`, `z`, `v`: pairs of triangles of the two
kinds and discs at the four vertices of a rectangle. -/
abbrev Configurations (x : A) (y : B) (z : C) (v : V) :=
  (((((Σ p, T₁ x y p × T₂ p z v) ⊕ (Σ q, T₃ y z q × T₄ x q v)) ⊕
    (Σ x', DA x x' × Rc x' y z v)) ⊕ (Σ y', DB y y' × Rc x y' z v)) ⊕
    (Σ z', DC z z' × Rc x y z' v)) ⊕ (Σ v', Rc x y z v' × DV v' v)

variable {DA DB DC DV T₁ T₂ T₃ T₄ Rc}
  (a : ∀ x x', DA x x' → R) (b : ∀ y y', DB y y' → R) (c : ∀ z z', DC z z' → R)
  (d : ∀ v v', DV v v' → R) (s₁ : ∀ x y p, T₁ x y p → R) (s₂ : ∀ p z v, T₂ p z v → R)
  (s₃ : ∀ y z q, T₃ y z q → R) (s₄ : ∀ x q v, T₄ x q v → R) (r : ∀ x y z v, Rc x y z v → R)
  (κ : A → R) (κ' : A → B → R) (μ : A → R)

/-- The value of a configuration: the product of the two values, times `μ` for the second kind
of pairs and `κ` and `κ'` for discs at the middle vertices. -/
def configurationSign (x : A) (y : B) (z : C) (v : V) :
    Configurations DA DB DC DV T₁ T₂ T₃ T₄ Rc x y z v → R
  | .inl (.inl (.inl (.inl (.inl t)))) => s₁ x y t.1 t.2.1 * s₂ t.1 z v t.2.2
  | .inl (.inl (.inl (.inl (.inr t)))) => μ x * (s₃ y z t.1 t.2.1 * s₄ x t.1 v t.2.2)
  | .inl (.inl (.inl (.inr t))) => a x t.1 t.2.1 * r t.1 y z v t.2.2
  | .inl (.inl (.inr t)) => κ x * (b y t.1 t.2.1 * r x t.1 z v t.2.2)
  | .inl (.inr t) => κ' x y * (c z t.1 t.2.1 * r x y t.1 v t.2.2)
  | .inr t => r x y z t.1 t.2.1 * d t.1 v t.2.2

variable {x : A} {y : B} {z : C} {v : V} {K : Type*}
  {glue : Configurations DA DB DC DV T₁ T₂ T₃ T₄ Rc x y z v → K} {W : K → R}
  {ωA : ∀ x x', DA x x' → R} {ωB : ∀ y y', DB y y' → R} {ωC : ∀ z z', DC z z' → R}
  {ωV : ∀ v v', DV v v' → R} {ω₁ : ∀ x y p, T₁ x y p → R} {ω₂ : ∀ p z v, T₂ p z v → R}
  {ω₃ : ∀ y z q, T₃ y z q → R} {ω₄ : ∀ x q v, T₄ x q v → R}
  {ωR : ∀ x y z v, Rc x y z v → R}

/-- **Weights.**  Where the weights of the two parts of every configuration multiply to the
weight of its class, the weighted value is the weight of the class times the value. -/
theorem configurationSign_weighted
    (h₁ : ∀ t, ω₁ x y t.1 t.2.1 * ω₂ t.1 z v t.2.2 = W (glue (.inl (.inl (.inl (.inl (.inl t)))))))
    (h₂ : ∀ t, ω₃ y z t.1 t.2.1 * ω₄ x t.1 v t.2.2 = W (glue (.inl (.inl (.inl (.inl (.inr t)))))))
    (h₃ : ∀ t, ωA x t.1 t.2.1 * ωR t.1 y z v t.2.2 = W (glue (.inl (.inl (.inl (.inr t))))))
    (h₄ : ∀ t, ωB y t.1 t.2.1 * ωR x t.1 z v t.2.2 = W (glue (.inl (.inl (.inr t)))))
    (h₅ : ∀ t, ωC z t.1 t.2.1 * ωR x y t.1 v t.2.2 = W (glue (.inl (.inr t))))
    (h₆ : ∀ t, ωR x y z t.1 t.2.1 * ωV t.1 v t.2.2 = W (glue (.inr t)))
    (t : Configurations DA DB DC DV T₁ T₂ T₃ T₄ Rc x y z v) :
    configurationSign (fun x x' e => ωA x x' e * a x x' e) (fun y y' e => ωB y y' e * b y y' e)
        (fun z z' e => ωC z z' e * c z z' e) (fun v v' e => ωV v v' e * d v v' e)
        (fun x y p e => ω₁ x y p e * s₁ x y p e) (fun p z v e => ω₂ p z v e * s₂ p z v e)
        (fun y z q e => ω₃ y z q e * s₃ y z q e) (fun x q v e => ω₄ x q v e * s₄ x q v e)
        (fun x y z v e => ωR x y z v e * r x y z v e) κ κ' μ x y z v t =
      W (glue t) * configurationSign a b c d s₁ s₂ s₃ s₄ r κ κ' μ x y z v t := by
  rcases t with ((((t | t) | t) | t) | t) | t <;>
    simp only [configurationSign, ← h₁, ← h₂, ← h₃, ← h₄, ← h₅, ← h₆] <;> ring

omit glue W ωA ωB ωC ωV ω₁ ω₂ ω₃ ω₄ ωR x y z v in
/-- A sum over one class that vanishes still vanishes with the weight of the class. -/
theorem finsum_fibre_weighted_eq_zero {T K : Type*} {glue : T → K} {W : K → R} {σ σ' : T → R}
    (hσ : ∀ t, σ' t = W (glue t) * σ t) (k : K) [Finite {t // glue t = k}]
    (h : ∑ᶠ t : {t // glue t = k}, σ t.1 = 0) : ∑ᶠ t : {t // glue t = k}, σ' t.1 = 0 := by
  rw [finsum_congr fun t : {t // glue t = k} => show σ' t.1 = W k * σ t.1 by rw [hσ, t.2],
    ← mul_finsum' _ _ (Set.toFinite _), h, mul_zero]

/-- Two kinds of points with multiplicities `P₁` and `P₂`, and the multiplicity `S` of their pairs:
unique, non-negative, finitely many of each beside a point of the other kind, and additive. -/
structure IsLevelledPair {T U : Type*} (P₁ : T → ℤ → Prop) (P₂ : U → ℤ → Prop)
    (S : T × U → ℤ → Prop) : Prop where
  /-- One multiplicity of each point of the first kind. -/
  unique_left : ∀ t, ∃! k, P₁ t k
  /-- One multiplicity of each point of the second kind. -/
  unique_right : ∀ u, ∃! k, P₂ u k
  /-- None is negative on the first kind. -/
  nonneg_left : ∀ t k, P₁ t k → 0 ≤ k
  /-- None is negative on the second kind. -/
  nonneg_right : ∀ u k, P₂ u k → 0 ≤ k
  /-- Finitely many of each multiplicity on the first kind. -/
  finite_left : Nonempty U → ∀ k, Finite {t // P₁ t k}
  /-- Finitely many of each multiplicity on the second kind. -/
  finite_right : Nonempty T → ∀ k, Finite {u // P₂ u k}
  /-- A pair has the sum. -/
  add : ∀ t u k m n, P₁ t k → P₂ u m → (S (t, u) n ↔ k + m = n)

/-- The sum of the values of the points of multiplicity `n`. -/
def levelCount {T : Type*} (w : T → R) (P₁ : T → ℤ → Prop) (n : ℤ) : R :=
  ∑ᶠ t : {t // P₁ t n}, w t.1

/-- The pairs of one multiplicity are finitely many and their products sum to the Cauchy
product. -/
theorem IsLevelledPair.finsum_eq {T U : Type*} {P₁ : T → ℤ → Prop} {P₂ : U → ℤ → Prop}
    {S : T × U → ℤ → Prop} (h : IsLevelledPair P₁ P₂ S) (w : T → R) (w' : U → R) (n : ℤ) :
    Finite {t // S t n} ∧ ∑ᶠ t : {t // S t n}, w t.1.1 * w' t.1.2 =
      ∑ k ∈ Finset.Icc 0 n, levelCount w P₁ k * levelCount w' P₂ (n - k) :=
  finsum_mul_eq_sum_fibres h.unique_left h.unique_right h.nonneg_left h.nonneg_right h.finite_left
    h.finite_right (fun t u k m => h.add t u k m n) w w'

variable {MA : ∀ x x', DA x x' → ℤ → Prop} {MB : ∀ y y', DB y y' → ℤ → Prop}
  {MC : ∀ z z', DC z z' → ℤ → Prop} {MV : ∀ v v', DV v v' → ℤ → Prop}
  {M₁ : ∀ x y p, T₁ x y p → ℤ → Prop} {M₂ : ∀ p z v, T₂ p z v → ℤ → Prop}
  {M₃ : ∀ y z q, T₃ y z q → ℤ → Prop} {M₄ : ∀ x q v, T₄ x q v → ℤ → Prop}
  {MR : ∀ x y z v, Rc x y z v → ℤ → Prop} {M : K → ℤ → Prop}
  [Finite A] [Finite B] [Finite C] [Finite P] [Finite Q] [Finite V]

/-- **The equation of associativity.**  When the values of the configurations over each class of
multiplicity `n` add up to zero, the counts of discs, triangles and rectangles of each
multiplicity satisfy the equation of associativity at `n`. -/
theorem levelEntries_of_configurations (n : ℤ)
    (h₁ : ∀ p, IsLevelledPair (M₁ x y p) (M₂ p z v)
      fun e m => M (glue (.inl (.inl (.inl (.inl (.inl ⟨p, e⟩)))))) m)
    (h₂ : ∀ q, IsLevelledPair (M₃ y z q) (M₄ x q v)
      fun e m => M (glue (.inl (.inl (.inl (.inl (.inr ⟨q, e⟩)))))) m)
    (h₃ : ∀ x', IsLevelledPair (MA x x') (MR x' y z v)
      fun e m => M (glue (.inl (.inl (.inl (.inr ⟨x', e⟩))))) m)
    (h₄ : ∀ y', IsLevelledPair (MB y y') (MR x y' z v)
      fun e m => M (glue (.inl (.inl (.inr ⟨y', e⟩)))) m)
    (h₅ : ∀ z', IsLevelledPair (MC z z') (MR x y z' v)
      fun e m => M (glue (.inl (.inr ⟨z', e⟩))) m)
    (h₆ : ∀ v', IsLevelledPair (MR x y z v') (MV v' v) fun e m => M (glue (.inr ⟨v', e⟩)) m)
    (hsum : ∀ k, M k n → (∃ t, glue t = k) → Finite {t // glue t = k} →
      ∑ᶠ t : {t // glue t = k}, configurationSign a b c d s₁ s₂ s₃ s₄ r κ κ' μ x y z v t.1 = 0) :
    convolve (fun x p => levelCount (s₁ x y p) (M₁ x y p))
        (fun p v => levelCount (s₂ p z v) (M₂ p z v)) x v n +
      μ x * convolve (fun y q => levelCount (s₃ y z q) (M₃ y z q))
        (fun q v => levelCount (s₄ x q v) (M₄ x q v)) y v n +
      convolve (fun x x' => levelCount (a x x') (MA x x'))
        (fun x' v => levelCount (r x' y z v) (MR x' y z v)) x v n +
      κ x * convolve (fun y y' => levelCount (b y y') (MB y y'))
        (fun y' v => levelCount (r x y' z v) (MR x y' z v)) y v n +
      κ' x y * convolve (fun z z' => levelCount (c z z') (MC z z'))
        (fun z' v => levelCount (r x y z' v) (MR x y z' v)) z v n +
      convolve (fun x v' => levelCount (r x y z v') (MR x y z v'))
        (fun v' v => levelCount (d v' v) (MV v' v)) x v n = 0 := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have := Fintype.ofFinite C
  have := Fintype.ofFinite P
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite V
  have e₁ := fun p => (h₁ p).finsum_eq (s₁ x y p) (s₂ p z v) n
  have e₂ := fun q => (h₂ q).finsum_eq (s₃ y z q) (s₄ x q v) n
  have e₃ := fun x' => (h₃ x').finsum_eq (a x x') (r x' y z v) n
  have e₄ := fun y' => (h₄ y').finsum_eq (b y y') (r x y' z v) n
  have e₅ := fun z' => (h₅ z').finsum_eq (c z z') (r x y z' v) n
  have e₆ := fun v' => (h₆ v').finsum_eq (r x y z v') (d v' v) n
  let S := fun t => M (glue t) n
  let σ := configurationSign a b c d s₁ s₂ s₃ s₄ r κ κ' μ x y z v
  have := fun p => (e₁ p).1
  have := fun q => (e₂ q).1
  have := fun x' => (e₃ x').1
  have := fun y' => (e₄ y').1
  have := fun z' => (e₅ z').1
  have := fun v' => (e₆ v').1
  obtain ⟨f₁, u₁⟩ := finsum_subtype_sigma
    (fun t => S (.inl (.inl (.inl (.inl (.inl t))))))
    fun t => σ (.inl (.inl (.inl (.inl (.inl t)))))
  obtain ⟨f₂, u₂⟩ := finsum_subtype_sigma
    (fun t => S (.inl (.inl (.inl (.inl (.inr t))))))
    fun t => σ (.inl (.inl (.inl (.inl (.inr t)))))
  obtain ⟨f₃, u₃⟩ := finsum_subtype_sigma
    (fun t => S (.inl (.inl (.inl (.inr t))))) fun t => σ (.inl (.inl (.inl (.inr t))))
  obtain ⟨f₄, u₄⟩ := finsum_subtype_sigma
    (fun t => S (.inl (.inl (.inr t)))) fun t => σ (.inl (.inl (.inr t)))
  obtain ⟨f₅, u₅⟩ := finsum_subtype_sigma
    (fun t => S (.inl (.inr t))) fun t => σ (.inl (.inr t))
  obtain ⟨f₆, u₆⟩ := finsum_subtype_sigma (fun t => S (.inr t)) fun t => σ (.inr t)
  obtain ⟨g₂, w₂⟩ := finsum_subtype_sum (fun t => S (.inl (.inl (.inl (.inl t)))))
    fun t => σ (.inl (.inl (.inl (.inl t))))
  obtain ⟨g₃, w₃⟩ := finsum_subtype_sum (fun t => S (.inl (.inl (.inl t))))
    fun t => σ (.inl (.inl (.inl t)))
  obtain ⟨g₄, w₄⟩ := finsum_subtype_sum (fun t => S (.inl (.inl t))) fun t => σ (.inl (.inl t))
  obtain ⟨g₅, w₅⟩ := finsum_subtype_sum (fun t => S (.inl t)) fun t => σ (.inl t)
  obtain ⟨g₆, w₆⟩ := finsum_subtype_sum S σ
  -- the configurations of the multiplicity, sorted by their classes
  have total : ∑ᶠ t : {t // S t}, σ t.1 = 0 := by
    have := Fintype.ofFinite {t // S t}
    let g := fun t : {t // S t} => glue t.1
    rw [finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image g)
      (g := g) fun t ht => Finset.mem_image_of_mem _ ht]
    refine Finset.sum_eq_zero fun k hk => ?_
    obtain ⟨⟨t₀, ht₀⟩, -, rfl⟩ := Finset.mem_image.1 hk
    let e : {t : {t // S t} // g t = glue t₀} ≃ {t // glue t = glue t₀} :=
      { toFun := fun t => ⟨t.1.1, t.2⟩
        invFun := fun t => ⟨⟨t.1, by show M _ n; rw [t.2]; exact ht₀⟩, t.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← hsum _ ht₀ ⟨t₀, rfl⟩ (Finite.of_equiv _ e), ← finsum_comp_equiv e,
      finsum_eq_sum_of_fintype]
    exact Finset.sum_subtype (p := fun t => g t = glue t₀) _
      (fun t => by rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ t)) _
  rw [w₆, w₅, w₄, w₃, w₂, u₁, u₂, u₃, u₄, u₅, u₆] at total
  simp only [S, σ, configurationSign] at total
  rw [Finset.sum_congr rfl fun q _ => (mul_finsum' _ _ (Set.toFinite _)).symm,
    Finset.sum_congr rfl fun y' _ => (mul_finsum' (fun f : {f // M (glue (.inl (.inl (.inr
      ⟨y', f⟩)))) n} => b y y' f.1.1 * r x y' z v f.1.2) _ (Set.toFinite _)).symm,
    Finset.sum_congr rfl fun z' _ => (mul_finsum' (fun f : {f // M (glue (.inl (.inr
      ⟨z', f⟩))) n} => c z z' f.1.1 * r x y z' v f.1.2) _ (Set.toFinite _)).symm] at total
  simp only [(e₁ _).2, (e₂ _).2, (e₃ _).2, (e₄ _).2, (e₅ _).2, (e₆ _).2,
    ← Finset.mul_sum] at total
  simp only [convolve, finsum_eq_sum_of_fintype]
  linear_combination total

end FloerTheory.SignedRectangles
