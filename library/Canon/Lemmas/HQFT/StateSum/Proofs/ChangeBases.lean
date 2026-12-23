/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Relative.BoundaryTriples
import Canon.Lemmas.HQFT.StateSum.ChangeBases
import Canon.Lemmas.HQFT.StateSum.Cylinder.CollarTriangulation
import Canon.Lemmas.HQFT.StateSum.Existence.Gluing
import Canon.Lemmas.HQFT.StateSum.Relative.NegativeTriangles

/-!
# The value of a filling in other dual pairs

On the colourings of a marked surface a change of the dual pairs of morphisms is an invertible
matrix, and the values of fillings for two choices of the dual pairs differ by these matrices.

## Main definitions

* `HQFT.StateSum.Mark.changeBases`: the matrix of a mark.

## Main results

* `HQFT.StateSum.Filling.value_rebase`: the value of a filling in other dual pairs.
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork PreAbstractSimplicialComplex Matrix
open _root_.StateSum (tracePairing sphericalTrace)
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} (φ : FundamentalGroup.Concat X x ≃* G)
  (R : Reps k γ) (B : ∀ a b c : R.Label, ℕ → (R.obj b ⟶ R.obj a ⊗ R.obj c))
  (B' : ∀ a b c : R.Label, ℕ → (R.obj a ⊗ R.obj c ⟶ R.obj b))

namespace Mark

variable {M : XManifold.{u} X x 2} (m : Mark x M) (N : Set (Fin 3 → Fin m.T.numVertices))

/-- The states of the triangles of a marked surface with labelled edges. -/
abbrev State (ℓ : m.EdgeColouring φ R) : Type :=
  ∀ t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
    Fin (R.rank (m.label φ R ℓ t.edge0) (m.label φ R ℓ t.edge1) (m.label φ R ℓ t.edge2))

/-- The coordinate of a state at the triangle `t` in another one, for labelled edges. -/
def triangleCoeff (ℓ : m.EdgeColouring φ R)
    (t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) (i j : ℕ) : k :=
  R.coeff B B' (![t.1.1, t.1.2.1, t.1.2.2] ∈ N) (m.label φ R ℓ t.edge0) (m.label φ R ℓ t.edge1)
    (m.label φ R ℓ t.edge2) i j

open Classical in
/-- The change of the dual pairs on the colourings of a mark: the coordinates of the new vectors at
the triangles in `N` and of the new covectors at the others. -/
def changeBases : Matrix (m.Col φ R) (m.Col φ R) k := fun d c =>
  if c.1 = d.1 then ∏ᶠ t, m.triangleCoeff φ R B B' N d.1 t (d.2 t) (c.2 t) else 0

open Classical in
/-- A sum over the colourings weighted by a change of the dual pairs is one over the states. -/
theorem sum_changeBases_mul [Fintype m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle]
    (d : m.Col φ R) (f : m.Col φ R → k) :
    ∑ c, m.changeBases φ R B B' N d c * f c =
      ∑ s : m.State φ R d.1,
        (∏ t, m.triangleCoeff φ R B B' N d.1 t (d.2 t) (s t)) * f ⟨d.1, s⟩ := by
  refine (Fintype.sum_of_injective (fun s => (⟨d.1, s⟩ : m.Col φ R))
    (fun s s' h => eq_of_heq (Sigma.mk.inj_iff.1 h).2) _ _
    (fun c hc => ?_) fun s => ?_).symm
  · rw [changeBases, if_neg, zero_mul]
    rintro h
    exact hc ⟨h ▸ c.2, by obtain ⟨ℓ, s⟩ := c; obtain rfl : ℓ = d.1 := h; rfl⟩
  · rw [changeBases, if_pos rfl, finprod_eq_prod_of_fintype]

variable {R B B'} in
/-- **The change of the dual pairs is invertible**: its inverse transpose reads the coordinates of
the covectors where it reads those of the vectors. -/
theorem changeBases_mul_transpose [DecidableEq (m.Col φ R)]
    (hB : ∀ a b c, IsDualPair (tracePairing (sphericalTrace k) (R.obj b) (R.obj a ⊗ R.obj c))
      (fun i : Fin (R.rank a b c) => B a b c i) (fun i => B' a b c i)) :
    m.changeBases φ R B B' N * (m.changeBases φ R B B' Nᶜ)ᵀ = 1 := by
  classical
  have : Finite m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  let := Fintype.ofFinite m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle
  ext ⟨ℓ, s⟩ d'
  rw [mul_apply, Matrix.one_apply]
  refine (m.sum_changeBases_mul φ R B B' N ⟨ℓ, s⟩ fun c => m.changeBases φ R B B' Nᶜ d' c).trans ?_
  by_cases h : ℓ = d'.1
  · obtain ⟨ℓ', s'⟩ := d'
    obtain rfl : ℓ = ℓ' := h
    have hδ : ∀ t, ∑ j : Fin (R.rank (m.label φ R ℓ t.edge0) (m.label φ R ℓ t.edge1)
        (m.label φ R ℓ t.edge2)), m.triangleCoeff φ R B B' N ℓ t (s t) j *
          m.triangleCoeff φ R B B' Nᶜ ℓ t (s' t) j = if s t = s' t then 1 else 0 := fun t =>
      R.sum_coeff_mul hB _ _ _ _ (s t) (s' t)
    simp only [changeBases, if_true, finprod_eq_prod_of_fintype, ← Finset.prod_mul_distrib]
    refine (Fintype.prod_sum _).symm.trans ((Finset.prod_congr rfl fun t _ => hδ t).trans ?_)
    by_cases hs : s = s'
    · subst hs
      simp
    · obtain ⟨t, ht⟩ := Function.ne_iff.1 hs
      rw [Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht),
        if_neg fun h' => hs (eq_of_heq (Sigma.mk.inj_iff.1 h').2)]
  · rw [if_neg fun h' => h (congrArg Sigma.fst h')]
    exact Finset.sum_eq_zero fun c _ => by rw [changeBases, if_neg h, mul_zero]

open Classical in
/-- The coordinates at a family of states are the sum of those at the states below the ranks. -/
theorem sum_prod_triangleCoeff [Fintype m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle]
    (ℓ : m.EdgeColouring φ R) (i s : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle → ℕ) :
    ∑ u : m.State φ R ℓ, (∏ t, m.triangleCoeff φ R B B' N ℓ t (i t) (u t)) *
        ∏ t, (if s t = (u t : ℕ) then (1 : k) else 0) =
      ∏ t, m.triangleCoeff φ R B B' N ℓ t (i t) (s t) := by
  simp only [← Finset.prod_mul_distrib]
  refine (Fintype.prod_sum fun t (j : Fin (R.rank (m.label φ R ℓ t.edge0) (m.label φ R ℓ t.edge1)
    (m.label φ R ℓ t.edge2))) => m.triangleCoeff φ R B B' N ℓ t (i t) j *
      if s t = (j : ℕ) then (1 : k) else 0).symm.trans (Finset.prod_congr rfl fun t _ => ?_)
  simp only [mul_ite, mul_one, mul_zero]
  by_cases h : s t < R.rank (m.label φ R ℓ t.edge0) (m.label φ R ℓ t.edge1) (m.label φ R ℓ t.edge2)
  · rw [Finset.sum_eq_single ⟨s t, h⟩ (fun j _ hj => if_neg fun h' => hj (Fin.ext h'.symm))
      fun h' => absurd (Finset.mem_univ _) h', if_pos rfl]
  · rw [Finset.sum_eq_zero fun j _ => if_neg fun h' => h (by rw [h']; exact j.isLt)]
    exact (R.coeff_eq_zero _ _ (not_lt.1 h)).symm

/-- An order of a triangle of a marked surface is negative exactly when the one with the first two
vertices exchanged is not. -/
theorem comp_swap_mem_negativeTriangles_iff
    (t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    ![t.1.1, t.1.2.1, t.1.2.2] ∘ Equiv.swap 0 1 ∈ m.negativeTriangles ↔
      ![t.1.1, t.1.2.1, t.1.2.2] ∉ m.negativeTriangles := by
  constructor
  · rintro ⟨ε', hε', s', π', hp', hπ'⟩ ⟨ε, hε, s, π, hp, hπ⟩
    have hs : s' = s := Subtype.ext (by
      rw [← TriangulationB.Simplex.image_vertex_comp s' π', ← hp', hp, Function.comp_assoc,
        ← Equiv.Perm.coe_mul, TriangulationB.Simplex.image_vertex_comp])
    subst hs
    rw [hp, Function.comp_assoc, ← Equiv.Perm.coe_mul] at hp'
    have hππ : π * Equiv.swap 0 1 = π' :=
      Equiv.ext fun i => s'.vertex.injective (congrFun hp' i)
    rw [← hππ, map_mul, Equiv.Perm.sign_swap (by decide), hπ,
      m.isOfClass.signs_unique hε hε'] at hπ'
    rcases Int.units_eq_one_or (ε s') with h | h <;> rw [h] at hπ' <;> exact absurd hπ' (by decide)
  · intro h
    have h01 : t.1.1 ≠ t.1.2.1 := ne_of_lt t.2.1
    have h12 : t.1.2.1 ≠ t.1.2.2 := ne_of_lt t.2.2.1
    have h02 : t.1.1 ≠ t.1.2.2 := ne_of_lt (t.2.1.trans t.2.2.1)
    have := (m.mem_negativeTriangles_or_swap h01 h02 h12 t.2.2.2).resolve_left h
    rwa [show (![t.1.2.1, t.1.1, t.1.2.2] : Fin 3 → _) =
      ![t.1.1, t.1.2.1, t.1.2.2] ∘ Equiv.swap 0 1 from
        funext fun i => by fin_cases i <;> rfl] at this

end Mark

namespace Filling

variable {W : XCobordism.{u} X x 2} {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁}
  (F : Filling W m₀ m₁)

/-- A product over the triangles of a filling of factors that are one off the bases. -/
theorem finprod_triangle
    {f : F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle → k}
    (h : ∀ t, t ∉ Set.range (OrdTriangle.push F.isOrdEmbedding₀) →
      t ∉ Set.range (OrdTriangle.push F.isOrdEmbedding₁) → f t = 1) :
    ∏ᶠ t, f t = (∏ᶠ t, f (OrdTriangle.push F.isOrdEmbedding₀ t)) *
      ∏ᶠ t, f (OrdTriangle.push F.isOrdEmbedding₁ t) := by
  have : Finite m₀.T.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  have : Finite m₁.T.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  let := Fintype.ofFinite m₀.T.complex.toPreAbstractSimplicialComplex.OrdTriangle
  let := Fintype.ofFinite m₁.T.complex.toPreAbstractSimplicialComplex.OrdTriangle
  rw [_root_.StateSum.finprod_comp_eq_of_forall_eq_one f
    (i := Sum.elim (OrdTriangle.push F.isOrdEmbedding₀) (OrdTriangle.push F.isOrdEmbedding₁))
    ((OrdTriangle.push_injective _).sumElim (OrdTriangle.push_injective _) fun a b hab =>
      F.ι₀_ne_ι₁ _ _ (congrArg (fun t => t.1.1) hab))
    fun t ht => h t (fun ⟨a, ha⟩ => ht ⟨Sum.inl a, ha⟩) fun ⟨a, ha⟩ => ht ⟨Sum.inr a, ha⟩]
  simp only [finprod_eq_prod_of_fintype, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- **Expansion in the states of the bases.**  A state sum that is weighted on the bases by the
coordinates of the states of two colourings is the sum of the state sums with frozen states. -/
theorem positionalSum_triangleCoeff (N₀ : Set (Fin 3 → Fin m₀.T.numVertices))
    (N₁ : Set (Fin 3 → Fin m₁.T.numVertices)) (d₀ : m₀.Col φ R) (d₁ : m₁.Col φ R)
    {wt : Fin F.T.numVertices → Fin F.T.numVertices → Fin F.T.numVertices → ℕ → k}
    (h₀ : ∀ t : m₀.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      wt (F.ι₀ t.1.1) (F.ι₀ t.1.2.1) (F.ι₀ t.1.2.2) =
        m₀.triangleCoeff φ R B B' N₀ d₀.1 t (d₀.2 t))
    (h₁ : ∀ t : m₁.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      wt (F.ι₁ t.1.1) (F.ι₁ t.1.2.1) (F.ι₁ t.1.2.2) =
        m₁.triangleCoeff φ R B B' N₁ d₁.1 t (d₁.2 t))
    (h₂ : ∀ t : F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      t ∉ Set.range (OrdTriangle.push F.isOrdEmbedding₀) →
      t ∉ Set.range (OrdTriangle.push F.isOrdEmbedding₁) → wt t.1.1 t.1.2.1 t.1.2.2 = 1)
    (P : Set (Fin 4 → Fin F.T.numVertices)) :
    _root_.StateSum.positionalSum R.gp R.gn ∅ (F.edgeWeight φ R d₀ d₁) wt
        F.T.complex.toPreAbstractSimplicialComplex P =
      ∑ c₁, m₁.changeBases φ R B B' N₁ d₁ c₁ * ∑ c₀, m₀.changeBases φ R B B' N₀ d₀ c₀ *
        _root_.StateSum.positionalSum R.gp R.gn ∅ (F.edgeWeight φ R c₀ c₁)
          (F.triangleWeight φ R c₀ c₁) F.T.complex.toPreAbstractSimplicialComplex P := by
  classical
  have : Finite m₀.T.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  have : Finite m₁.T.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  let := Fintype.ofFinite m₀.T.complex.toPreAbstractSimplicialComplex.OrdTriangle
  let := Fintype.ofFinite m₁.T.complex.toPreAbstractSimplicialComplex.OrdTriangle
  rw [Mark.sum_changeBases_mul]
  simp only [Mark.sum_changeBases_mul]
  let f₀ : m₀.State φ R d₀.1 → k := fun u =>
    ∏ t, m₀.triangleCoeff φ R B B' N₀ d₀.1 t (d₀.2 t) (u t)
  let f₁ : m₁.State φ R d₁.1 → k := fun u =>
    ∏ t, m₁.triangleCoeff φ R B B' N₁ d₁.1 t (d₁.2 t) (u t)
  refine (_root_.StateSum.positionalSum_eq_sum_mul_of_prod
    (κ := m₁.State φ R d₁.1 × m₀.State φ R d₀.1) (fun u => f₁ u.1 * f₀ u.2)
    (fun u => F.triangleWeight φ R ⟨d₀.1, u.2⟩ ⟨d₁.1, u.1⟩) (fun s => ?_)
    fun u => F.finite_support_term φ R ⟨d₀.1, u.2⟩ ⟨d₁.1, u.1⟩
      (F.isOfClass.exists_ordTetrahedron finrank_euclideanSpace_fin) P).trans ?_
  · have hw : ∀ u : m₁.State φ R d₁.1 × m₀.State φ R d₀.1,
        ∏ᶠ t : F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
          F.triangleWeight φ R ⟨d₀.1, u.2⟩ ⟨d₁.1, u.1⟩ t.1.1 t.1.2.1 t.1.2.2 (s t) =
        (∏ t, if s (OrdTriangle.push F.isOrdEmbedding₀ t) = (u.2 t : ℕ) then 1 else 0) *
          ∏ t, if s (OrdTriangle.push F.isOrdEmbedding₁ t) = (u.1 t : ℕ) then 1 else 0 := by
      intro u
      rw [F.finprod_triangle fun t h h' => F.triangleWeight_of_notMem φ R _ _ t h h' _,
        finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
      exact congrArg₂ _
        (Finset.prod_congr rfl fun t _ => F.triangleWeight_ι₀ φ R ⟨d₀.1, u.2⟩ ⟨d₁.1, u.1⟩ t _)
        (Finset.prod_congr rfl fun t _ => F.triangleWeight_ι₁ φ R ⟨d₀.1, u.2⟩ ⟨d₁.1, u.1⟩ t _)
    rw [F.finprod_triangle fun t h h' => congrFun (h₂ t h h') _, finprod_eq_prod_of_fintype,
      finprod_eq_prod_of_fintype]
    refine (congrArg₂ (· * ·) (Finset.prod_congr rfl fun t _ => congrFun (h₀ t) _)
      (Finset.prod_congr rfl fun t _ => congrFun (h₁ t) _)).trans ?_
    rw [← m₀.sum_prod_triangleCoeff φ R B B' N₀ d₀.1 (fun t => d₀.2 t),
      ← m₁.sum_prod_triangleCoeff φ R B B' N₁ d₁.1 (fun t => d₁.2 t), mul_comm,
      Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [hw (u, v)]
    ring
  · rw [Fintype.sum_prod_type]
    simp only [Finset.mul_sum, mul_assoc]
    rfl

/-- Whether the tetrahedron at a triangle of the bases is negative when its apex comes first, read
with the apex at the end. -/
theorem coneTuple_notMem_signedOrderings_iff
    {t : F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle}
    (ht : t.verts ∈ F.baseComplex.faces) {a : Fin F.T.numVertices} (ha : a ∉ t.verts)
    (haT : insert a t.verts ∈ F.T.faces) :
    coneTuple a t ∉ F.T.signedOrderings (fun s => -F.sign s) ↔
      ∃ d, (![t.1.1, t.1.2.1, t.1.2.2, d] : Fin 4 → _) ∈
        F.T.signedOrderings fun s => -F.sign s := by
  have hP := F.isOrientation_signedOrderings_neg
  have himg : Finset.univ.image (coneTuple a t) ∈ F.T.faces := by rwa [image_coneTuple]
  have hrot := hP.2.1 (coneTuple a t) (coneTuple_injective ha) himg (finRotate 4)
  have hcomp : coneTuple a t ∘ finRotate 4 = ![t.1.1, t.1.2.1, t.1.2.2, a] :=
    funext fun i => by fin_cases i <;> rfl
  rw [hcomp, sign_finRotate, show ((-1 : ℤˣ) ^ 3 = 1) = False by decide, iff_false] at hrot
  refine hrot.symm.trans ⟨fun h => ⟨a, h⟩, fun ⟨d, hd⟩ => ?_⟩
  obtain ⟨b, hb⟩ := F.exists_unique_apex ht t.card_verts
  obtain ⟨hinj, hmem⟩ := hP.1 _ hd
  have hdT : insert d t.verts ∈ F.T.faces := by
    convert hmem using 1
    ext v
    simp only [OrdTriangle.verts, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
    simp [eq_comm]
    tauto
  have hd' : d ∉ t.verts := by
    have h0 := hinj.ne (a₁ := 0) (a₂ := 3) (by decide)
    have h1 := hinj.ne (a₁ := 1) (a₂ := 3) (by decide)
    have h2 := hinj.ne (a₁ := 2) (a₂ := 3) (by decide)
    simp only [OrdTriangle.verts, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm h0, Ne.symm h1, Ne.symm h2⟩
  rwa [(hb a).1 ⟨ha, haT⟩, ← (hb d).1 ⟨hd', hdT⟩]

variable {R B B'}
  (hB : ∀ a b c, IsDualPair (tracePairing (sphericalTrace k) (R.obj b) (R.obj a ⊗ R.obj c))
    (fun i : Fin (R.rank a b c) => B a b c i) (fun i => B' a b c i))
  (h0 : ∀ a b c i, R.rank a b c ≤ i → B a b c i = 0)
  (h0' : ∀ a b c i, R.rank a b c ≤ i → B' a b c i = 0)

/-- **The value of a filling in other dual pairs.** -/
theorem value_rebase : F.value φ (R.rebase hB h0 h0') =
    m₁.changeBases φ R B B' m₁.negativeTrianglesᶜ * F.value φ R *
      (m₀.changeBases φ R B B' m₀.negativeTriangles)ᵀ := by
  classical
  refine funext₂ fun (d₁ : m₁.Col φ R) (d₀ : m₀.Col φ R) => ?_
  let wt : Fin F.T.numVertices → Fin F.T.numVertices → Fin F.T.numVertices → ℕ → k := fun a b c =>
    Function.extend
      (fun t : m₀.T.complex.toPreAbstractSimplicialComplex.OrdTriangle =>
        (F.ι₀ t.1.1, F.ι₀ t.1.2.1, F.ι₀ t.1.2.2))
      (fun t => m₀.triangleCoeff φ R B B' m₀.negativeTriangles d₀.1 t (d₀.2 t))
      (Function.extend
        (fun t : m₁.T.complex.toPreAbstractSimplicialComplex.OrdTriangle =>
          (F.ι₁ t.1.1, F.ι₁ t.1.2.1, F.ι₁ t.1.2.2))
        (fun t => m₁.triangleCoeff φ R B B' m₁.negativeTrianglesᶜ d₁.1 t (d₁.2 t))
        (fun _ _ => 1)) (a, b, c)
  have h₀ : ∀ t : m₀.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      wt (F.ι₀ t.1.1) (F.ι₀ t.1.2.1) (F.ι₀ t.1.2.2) =
        m₀.triangleCoeff φ R B B' m₀.negativeTriangles d₀.1 t (d₀.2 t) :=
    (Subtype.val_injective.comp (OrdTriangle.push_injective F.isOrdEmbedding₀)).extend_apply _ _
  have h₁ : ∀ t : m₁.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      wt (F.ι₁ t.1.1) (F.ι₁ t.1.2.1) (F.ι₁ t.1.2.2) =
        m₁.triangleCoeff φ R B B' m₁.negativeTrianglesᶜ d₁.1 t (d₁.2 t) := fun t =>
    (Function.extend_apply' _ _ _ fun ⟨t', ht'⟩ => F.ι₀_ne_ι₁ _ _ (congrArg Prod.fst ht')).trans
      ((Subtype.val_injective.comp (OrdTriangle.push_injective F.isOrdEmbedding₁)).extend_apply
        _ _ t)
  have h₂ : ∀ t : F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      t ∉ Set.range (OrdTriangle.push F.isOrdEmbedding₀) →
      t ∉ Set.range (OrdTriangle.push F.isOrdEmbedding₁) → wt t.1.1 t.1.2.1 t.1.2.2 = 1 :=
    fun t h h' => (Function.extend_apply' _ _ _ fun ⟨t', ht'⟩ => h ⟨t', Subtype.ext ht'⟩).trans
      (Function.extend_apply' _ _ _ fun ⟨t', ht'⟩ => h' ⟨t', Subtype.ext ht'⟩)
  have hv₀ : ∀ t, (OrdTriangle.push F.isOrdEmbedding₀ t).verts ∈ F.baseComplex.faces := fun t =>
    F.mem_baseComplex.2 (Or.inl ⟨t.verts, t.verts_mem, by
      simp [OrdTriangle.verts, OrdTriangle.push]⟩)
  have hv₁ : ∀ t, (OrdTriangle.push F.isOrdEmbedding₁ t).verts ∈ F.baseComplex.faces := fun t =>
    F.mem_baseComplex.2 (Or.inr ⟨t.verts, t.verts_mem, by
      simp [OrdTriangle.verts, OrdTriangle.push]⟩)
  have key := R.positionalSum_rebase hB h0 h0' F.isManifoldPair F.isOrientation_signedOrderings_neg
    (F.isOfClass.exists_ordTetrahedron finrank_euclideanSpace_fin)
    (F := Finset.univ.image fun p : Fin F.T.numVertices × Fin F.T.numVertices => F.deg φ p.1 p.2)
    (de := F.edgeWeight φ R d₀ d₁) (wt := wt) (wt' := F.triangleWeight φ R d₀ d₁)
    (fun e j hj => Finset.mem_image.2 ⟨(e.1.1, e.1.2), Finset.mem_univ _,
      (F.fst_eq_deg_of_edgeWeight_ne_zero φ R d₀ d₁ e hj).symm⟩) (fun t ht => ?_)
    fun ℓ hℓ t ht => ?_
  · have hsum := key.trans (F.positionalSum_triangleCoeff φ R B B' m₀.negativeTriangles
      m₁.negativeTrianglesᶜ d₀ d₁ h₀ h₁ h₂ _)
    refine (congrArg _ hsum).trans ?_
    rw [mul_apply]
    simp only [mul_apply, transpose_apply, value, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · have n₀ : t ∉ Set.range (OrdTriangle.push F.isOrdEmbedding₀) := fun ⟨t', h⟩ => ht (h ▸ hv₀ t')
    have n₁ : t ∉ Set.range (OrdTriangle.push F.isOrdEmbedding₁) := fun ⟨t', h⟩ => ht (h ▸ hv₁ t')
    exact ⟨h₂ t n₀ n₁, funext fun i => F.triangleWeight_of_notMem φ R d₀ d₁ t n₀ n₁ i⟩
  · have himg : ∀ {M : XManifold.{u} X x 2} {m : Mark x M}
        (t : m.T.complex.toPreAbstractSimplicialComplex.OrdTriangle),
        Finset.univ.image ![t.1.1, t.1.2.1, t.1.2.2] ∈ m.T.faces := fun t => by
      convert t.2.2.2 using 1
      ext v
      simp [Fin.exists_fin_succ, eq_comm]
    rcases F.mem_baseComplex.1 ht with ⟨s, hs, hst⟩ | ⟨s, hs, hst⟩
    · obtain ⟨t, rfl⟩ := F.isOrdEmbedding₀.exists_push_triangle t hs hst
      have hlab : ∀ e, ℓ (OrdEdge.push F.isOrdEmbedding₀ e) = m₀.label φ R d₀.1 e := fun e => by
        by_contra h
        exact hℓ (OrdEdge.push F.isOrdEmbedding₀ e)
          ((F.edgeWeight_ι₀ φ R d₀ d₁ e _).trans (if_neg h))
      have e0 : ℓ (OrdTriangle.push F.isOrdEmbedding₀ t).edge0 = _ := hlab t.edge0
      have e1 : ℓ (OrdTriangle.push F.isOrdEmbedding₀ t).edge1 = _ := hlab t.edge1
      have e2 : ℓ (OrdTriangle.push F.isOrdEmbedding₀ t).edge2 = _ := hlab t.edge2
      rw [e0, e1, e2]
      refine ⟨d₀.2 t, (d₀.2 t).isLt, fun j => (F.triangleWeight_ι₀ φ R d₀ d₁ t j).trans
        (if_congr eq_comm rfl rfl), fun a ha haT j => (congrFun (h₀ t) j).trans ?_⟩
      exact congrArg (fun p => R.coeff B B' p _ _ _ _ j)
        (propext ((F.mem_negativeTriangles₀_iff _).symm.trans ((and_iff_right (himg t)).trans
          (F.coneTuple_notMem_signedOrderings_iff (hv₀ t) ha haT).symm)))
    · obtain ⟨t, rfl⟩ := F.isOrdEmbedding₁.exists_push_triangle t hs hst
      have hlab : ∀ e, ℓ (OrdEdge.push F.isOrdEmbedding₁ e) = m₁.label φ R d₁.1 e := fun e => by
        by_contra h
        exact hℓ (OrdEdge.push F.isOrdEmbedding₁ e)
          ((F.edgeWeight_ι₁ φ R d₀ d₁ e _).trans (if_neg h))
      have e0 : ℓ (OrdTriangle.push F.isOrdEmbedding₁ t).edge0 = _ := hlab t.edge0
      have e1 : ℓ (OrdTriangle.push F.isOrdEmbedding₁ t).edge1 = _ := hlab t.edge1
      have e2 : ℓ (OrdTriangle.push F.isOrdEmbedding₁ t).edge2 = _ := hlab t.edge2
      rw [e0, e1, e2]
      refine ⟨d₁.2 t, (d₁.2 t).isLt, fun j => (F.triangleWeight_ι₁ φ R d₀ d₁ t j).trans
        (if_congr eq_comm rfl rfl), fun a ha haT j => (congrFun (h₁ t) j).trans ?_⟩
      exact congrArg (fun p => R.coeff B B' p _ _ _ _ j)
        (propext ((m₁.comp_swap_mem_negativeTriangles_iff t).symm.trans
          ((F.mem_negativeTriangles₁_iff _).symm.trans ((and_iff_right (himg t)).trans
            (F.coneTuple_notMem_signedOrderings_iff (hv₁ t) ha haT).symm))))

end Filling

end HQFT.StateSum

end
