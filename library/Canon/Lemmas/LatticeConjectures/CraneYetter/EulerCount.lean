/-
The Euler characteristic of an oriented triangulated three-manifold is zero.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.DualGraphTriangulation
import Canon.Lemmas.LatticeConjectures.CraneYetter.LinkPotential
import Canon.Lemmas.LatticeConjectures.CraneYetter.OffEdges
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The count of the simplices of a closed three-dimensional triangulation

The cochains on the simplices at a vertex `v`, with the coboundary of the triangulation, are the
augmented cochains of the link of `v`. For an oriented triangulation whose vertex stars are
connected through triangles at the vertex, and in which every cocycle of a link has a potential,
the three coboundaries have the ranks of those of a sphere, so that each link has Euler
characteristic two. Summed over the vertices this gives `E = T + V` for the numbers of edges,
tetrahedra and vertices, that is `V - E + F - T = 0`.

## Main results

* `LatticeConjectures.card_star_edge_add_tetrahedron`: the count at a vertex.
* `LatticeConjectures.natCard_edge_eq_add`: the count of the triangulation.
* `LatticeConjectures.natCard_edge_eq_add_of_isOfClass`: the count for a triangulated manifold.
-/

open TriangulationB Finset Matrix
open scoped Manifold

noncomputable section

namespace LatticeConjectures

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- The sign of the order of two vertices. -/
def orderSign {n : ℕ} (a b : Fin n) : ℚ :=
  if a < b then 1 else -1

/-- An order sign squares to one. -/
theorem orderSign_mul_self {n : ℕ} (a b : Fin n) : orderSign a b * orderSign a b = 1 := by
  unfold orderSign
  split <;> norm_num

/-- The order sign of two different vertices is alternating. -/
theorem orderSign_swap {n : ℕ} {a b : Fin n} (h : a ≠ b) : orderSign b a = -orderSign a b := by
  rcases h.lt_or_gt with h | h <;> simp [orderSign, h, not_lt.2 h.le]

/-- The alternating sign of a place in an increasing list. -/
theorem prod_erase_orderSign {m : ℕ} (i : Fin m) :
    ∏ j ∈ univ.erase i, orderSign i j = (-1) ^ (i : ℕ) := by
  have h : (univ.erase i).filter (fun j => ¬i < j) = Iio i := by
    ext j
    simp only [mem_filter, mem_erase, mem_univ, and_true, mem_Iio, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h.2 h.1, fun h => ⟨h.ne, h.le⟩⟩
  simp only [orderSign, prod_ite, prod_const, one_pow, one_mul, h, Fin.card_Iio]

/-- The simplices at a vertex. -/
abbrev StarSimplex (T : TriangulationB X) (v : Fin T.numVertices) (d : ℕ) : Type :=
  {s : T.Simplex d // v ∈ s.1}

variable {v : Fin T.numVertices}

/-- The incidence numbers of the simplices at a vertex. -/
def starIncidence (v : Fin T.numVertices) (d : ℕ) :
    Matrix (StarSimplex T v (d + 1)) (StarSimplex T v d) ℚ :=
  fun s t => ∑ i, if s.1.face i = t.1 then (-1) ^ (i : ℕ) else 0

open scoped Classical in
/-- A cochain on the simplices at a vertex, extended by zero to all sets of vertices. -/
def starExtend {d : ℕ} (f : StarSimplex T v d → ℚ) (u : Finset (Fin T.numVertices)) : ℚ :=
  if h : (u ∈ T.complex.faces ∧ u.card = d + 1) ∧ v ∈ u then f ⟨⟨u, h.1⟩, h.2⟩ else 0

/-- At a simplex of the star the extension is the cochain. -/
theorem starExtend_coe {d : ℕ} (f : StarSimplex T v d → ℚ) (t : StarSimplex T v d) :
    starExtend f t.1.1 = f t := by
  rw [starExtend, dif_pos ⟨t.1.2, t.2⟩]

/-- The coboundary, without reference to the places of the vertices. -/
theorem starIncidence_mulVec {d : ℕ} (f : StarSimplex T v d → ℚ)
    (s : StarSimplex T v (d + 1)) :
    (starIncidence v d *ᵥ f) s =
      ∑ x ∈ s.1.1, (∏ y ∈ s.1.1.erase x, orderSign x y) * starExtend f (s.1.1.erase x) := by
  classical
  simp only [mulVec, dotProduct, starIncidence, sum_mul]
  rw [sum_comm]
  have hs : univ.map s.1.vertex.toEmbedding = s.1.1 := Finset.map_orderEmbOfFin_univ _ _
  conv_rhs => arg 1; rw [← hs]
  rw [sum_map]
  refine sum_congr rfl fun i _ => ?_
  have he : s.1.1.erase (s.1.vertex i) = (univ.erase i).map s.1.vertex.toEmbedding := by
    rw [map_erase, hs]; rfl
  have hp : ∏ y ∈ s.1.1.erase (s.1.vertex i), orderSign (s.1.vertex i) y = (-1) ^ (i : ℕ) := by
    rw [he, prod_map, ← prod_erase_orderSign i]
    exact prod_congr rfl fun j _ => by simp [orderSign]
  change _ = _ * starExtend f (s.1.face i).1
  simp only [RelEmbedding.coe_toEmbedding, hp]
  by_cases h : v ∈ (s.1.face i).1
  · rw [sum_eq_single ⟨s.1.face i, h⟩ (fun t _ ht => by
      rw [if_neg fun e => ht (Subtype.ext e.symm), zero_mul]) (by simp),
      if_pos rfl, starExtend_coe f ⟨s.1.face i, h⟩]
  · rw [starExtend, dif_neg fun e => h e.2, mul_zero]
    exact sum_eq_zero fun t _ => by rw [if_neg fun e => h (by rw [e]; exact t.2), zero_mul]

/-! ### The cochains of the link -/

/-- The sign that turns a triangle at `v` into an edge of the link. -/
def linkSign (v a b : Fin T.numVertices) : ℚ :=
  orderSign v a * orderSign v b * orderSign a b

/-- The sign of a triangle squares to one. -/
theorem linkSign_mul_self (v a b : Fin T.numVertices) : linkSign v a b * linkSign v a b = 1 := by
  rw [linkSign, mul_mul_mul_comm, mul_mul_mul_comm (orderSign v a), orderSign_mul_self,
    orderSign_mul_self, orderSign_mul_self]
  norm_num

/-- The values at the edges at a vertex of a function of their other ends. -/
def edgeCochain (v : Fin T.numVertices) (g : Fin T.numVertices → ℚ) : StarSimplex T v 1 → ℚ :=
  fun e => ∑ a ∈ e.1.1.erase v, orderSign v a * g a

/-- The value of an edge cochain at an edge. -/
theorem starExtend_edgeCochain (g : Fin T.numVertices → ℚ) {a : Fin T.numVertices} (ha : a ≠ v)
    (h : {v, a} ∈ T.complex.faces) :
    starExtend (edgeCochain v g) {v, a} = orderSign v a * g a := by
  rw [starExtend, dif_pos ⟨⟨h, card_pair ha.symm⟩, mem_insert_self _ _⟩, edgeCochain,
    erase_insert (by simp [ha.symm]), sum_singleton]

/-- Every cochain on the edges at a vertex is that of a function of their other ends. -/
theorem edgeCochain_starExtend (f : StarSimplex T v 1 → ℚ) :
    edgeCochain v (fun a => orderSign v a * starExtend f {v, a}) = f := by
  funext e
  obtain ⟨a, ha⟩ : ∃ a, e.1.1.erase v = {a} :=
    card_eq_one.1 (by rw [card_erase_of_mem e.2, e.1.2.2])
  have he : {v, a} = e.1.1 := by rw [← insert_erase e.2, ha]
  rw [edgeCochain, ha, sum_singleton, ← mul_assoc, orderSign_mul_self, one_mul, he,
    starExtend_coe]

/-- The coboundary of an edge cochain is the difference of the function. -/
theorem starIncidence_one_mulVec (g : Fin T.numVertices → ℚ) (t : StarSimplex T v 2)
    {a b : Fin T.numVertices} (hav : a ≠ v) (hbv : b ≠ v) (hab : a ≠ b)
    (ht : t.1.1 = {v, a, b}) :
    (starIncidence v 1 *ᵥ edgeCochain v g) t = -(linkSign v a b) * (g b - g a) := by
  have hface : ∀ c ∈ t.1.1, c ≠ v → ({v, c} : Finset _) ∈ T.complex.faces := fun c hc _ =>
    T.down_closed _ t.1.2.1 _
      (insert_subset t.2 (singleton_subset_iff.2 hc)) (insert_nonempty _ _)
  have h0 : starExtend (edgeCochain v g) ({a, b} : Finset _) = 0 :=
    dif_neg fun h => by simp [hav.symm, hbv.symm] at h
  rw [starIncidence_mulVec, ht, sum_insert (by simp [hav.symm, hbv.symm]),
    sum_insert (by simp [hab]), sum_singleton]
  rw [show ({v, a, b} : Finset _).erase v = {a, b} by ext; aesop,
    show ({v, a, b} : Finset _).erase a = {v, b} by ext; aesop,
    show ({v, a, b} : Finset _).erase b = {v, a} by ext; aesop, h0,
    starExtend_edgeCochain g hbv (hface b (by simp [ht]) hbv),
    starExtend_edgeCochain g hav (hface a (by simp [ht]) hav), prod_pair hbv.symm,
    prod_pair hav.symm, orderSign_swap hav.symm, orderSign_swap hbv.symm, orderSign_swap hab,
    linkSign]
  ring

/-- **The coboundary of a triangle cochain at a tetrahedron** is, up to sign, the alternating sum
of the edge values round the opposite triangle of the link. -/
theorem starIncidence_two_mulVec (f : StarSimplex T v 2 → ℚ)
    (c : Fin T.numVertices → Fin T.numVertices → ℚ) (s : StarSimplex T v 3)
    {i j k : Fin T.numVertices} (hi : i ≠ v) (hj : j ≠ v) (hk : k ≠ v) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (hs : s.1.1 = {v, i, j, k})
    (hcij : starExtend f {v, i, j} = -linkSign v i j * c i j)
    (hcik : starExtend f {v, i, k} = -linkSign v i k * c i k)
    (hcjk : starExtend f {v, j, k} = -linkSign v j k * c j k) :
    (starIncidence v 2 *ᵥ f) s = orderSign v i * orderSign v j * orderSign v k * orderSign i j *
      orderSign i k * orderSign j k * (c i j + c j k - c i k) := by
  have h0 : starExtend f ({i, j, k} : Finset _) = 0 :=
    dif_neg fun h => by simp [hi.symm, hj.symm, hk.symm] at h
  rw [starIncidence_mulVec, hs, sum_insert (by simp [hi.symm, hj.symm, hk.symm]),
    sum_insert (by simp [hij, hik]), sum_insert (by simp [hjk]), sum_singleton]
  rw [show ({v, i, j, k} : Finset _).erase v = {i, j, k} by ext; aesop,
    show ({v, i, j, k} : Finset _).erase i = {v, j, k} by ext; aesop,
    show ({v, i, j, k} : Finset _).erase j = {v, i, k} by ext; aesop,
    show ({v, i, j, k} : Finset _).erase k = {v, i, j} by ext; aesop, h0, hcij, hcik, hcjk]
  simp only [prod_insert, mem_insert, mem_singleton, hi.symm, hj.symm, hk.symm, hij, hik, hjk,
    or_self, not_false_eq_true, prod_singleton]
  rw [orderSign_swap hi.symm, orderSign_swap hj.symm, orderSign_swap hk.symm,
    orderSign_swap hij, orderSign_swap hik, orderSign_swap hjk]
  simp only [linkSign]
  ring

/-! ### Two cofaces -/

variable (oT : T.Orientation 3)

/-- The rational sign of a tetrahedron at a vertex. -/
def starSign (v : Fin T.numVertices) : StarSimplex T v 3 → ℚ :=
  fun s => ((oT.sign s.1 : ℤ) : ℚ)

/-- The boundary of a weight on the tetrahedra at a vertex. -/
theorem transpose_starIncidence_mulVec (φ : StarSimplex T v 3 → ℚ) (t : StarSimplex T v 2) :
    ((starIncidence v 2)ᵀ *ᵥ φ) t =
      ∑ x ∈ univ.filter (fun x : T.Simplex 3 × Fin 4 => x.1.face x.2 = t.1),
        (-1) ^ (x.2 : ℕ) * starExtend φ x.1.1 := by
  classical
  simp only [mulVec, dotProduct, transpose_apply, starIncidence, sum_mul, ite_mul, zero_mul]
  rw [sum_filter, Fintype.sum_prod_type,
    ← sum_filter_add_sum_filter_not univ (fun s : T.Simplex 3 => v ∈ s.1)]
  have h0 : ∀ s ∈ univ.filter (fun s : T.Simplex 3 => ¬v ∈ s.1),
      (∑ i, if s.face i = t.1 then (-1 : ℚ) ^ (i : ℕ) * starExtend φ s.1 else 0) = 0 :=
    fun s hs => sum_eq_zero fun i _ => if_neg fun e => (mem_filter.1 hs).2
      (erase_subset _ _ (show v ∈ (s.face i).1 by rw [e]; exact t.2))
  dsimp only
  rw [sum_eq_zero h0, add_zero, sum_subtype (p := fun s : T.Simplex 3 => v ∈ s.1) _
    (fun s => by simp) (f := fun s =>
      ∑ i, if s.face i = t.1 then (-1 : ℚ) ^ (i : ℕ) * starExtend φ s.1 else 0)]
  exact sum_congr rfl fun s _ => sum_congr rfl fun i _ => by rw [starExtend_coe φ s]

/-! ### The count at a vertex -/

/-- A potential for every cocycle of a link. -/
abbrev HasLinkPotentials (T : TriangulationB X) : Prop :=
  ∀ (v : Fin T.numVertices) (c : Fin T.numVertices → Fin T.numVertices → ℚ),
    (∀ s ∈ T.complex.faces, v ∈ s → ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s,
      i ≠ v → j ≠ v → k ≠ v → c i j + c j k = c i k) →
    ∃ g : Fin T.numVertices → ℚ, ∀ a b, a ≠ v → b ≠ v → a ≠ b →
      ({v, a, b} : Finset (Fin T.numVertices)) ∈ T.complex.faces → g a + c a b = g b

/-- Tetrahedra at a vertex are connected through the triangles at the vertex. -/
abbrev HasConnectedStars (T : TriangulationB X) : Prop :=
  ∀ (v : Fin T.numVertices) (χ : T.Simplex 3 → ℚ),
    (∀ s s' i i', s.face i = s'.face i' → v ∈ (s.face i).1 → χ s = χ s') →
    ∀ s₁ s₂ : T.Simplex 3, v ∈ s₁.1 → v ∈ s₂.1 → χ s₁ = χ s₂

variable (hle : ∀ t : T.Simplex 2, Nat.card {s : T.Simplex 3 // t.1 ⊆ s.1} ≤ 2)
  (htop : ∀ u ∈ T.complex.faces, ∃ s : T.Simplex 3, u ⊆ s.1)
  (hconn : HasConnectedStars T)

/-- A triangle at a vertex by its other two vertices. -/
theorem exists_triangle_eq (t : StarSimplex T v 2) :
    ∃ a b, a ≠ v ∧ b ≠ v ∧ a ≠ b ∧ t.1.1 = {v, a, b} := by
  obtain ⟨a, b, hab, h⟩ := card_eq_two.1
    (show (t.1.1.erase v).card = 2 by rw [card_erase_of_mem t.2, t.1.2.2])
  refine ⟨a, b, (mem_erase.1 (h ▸ mem_insert_self a {b})).1,
    (mem_erase.1 (h ▸ mem_insert_of_mem (mem_singleton_self b))).1, hab, ?_⟩
  rw [← h, insert_erase t.2]

include htop hconn in
/-- The cocycles on the edges at a vertex are the multiples of one. -/
theorem finrank_ker_starIncidence_one :
    Module.finrank ℚ (LinearMap.ker (starIncidence v 1).mulVecLin) = 1 := by
  have hker : LinearMap.ker (starIncidence v 1).mulVecLin =
      Submodule.span ℚ {edgeCochain v fun _ => 1} := by
    refine le_antisymm (fun f hf => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    · set g := fun a => orderSign v a * starExtend f {v, a}
      have hd : ∀ a b, a ≠ v → b ≠ v →
          ({v, a, b} : Finset _) ∈ T.complex.faces → g a = g b := by
        intro a b hav hbv h
        rcases eq_or_ne a b with rfl | hab
        · rfl
        have h3 : ({v, a, b} : Finset _).card = 2 + 1 :=
          card_eq_three.2 ⟨v, a, b, hav.symm, hbv.symm, hab, rfl⟩
        have := starIncidence_one_mulVec g ⟨⟨_, h, h3⟩, mem_insert_self _ _⟩ hav hbv hab rfl
        rw [edgeCochain_starExtend, ← mulVecLin_apply, LinearMap.mem_ker.1 hf] at this
        have h1 := linkSign_mul_self v a b
        simp only [Pi.zero_apply] at this
        nlinarith [congrArg (fun z => linkSign v a b * z) this]
      obtain ⟨s, hs⟩ := htop {v} (T.singleton_mem v)
      have hex : ∀ s : T.Simplex 3, ∀ v : Fin T.numVertices, ∃ a ∈ s.1, a ≠ v := fun s v =>
        exists_mem_ne (by rw [s.2.2]; norm_num) v
      choose χ hχ hχv using fun s => hex s v
      have hwell : ∀ s : T.Simplex 3, v ∈ s.1 → ∀ a ∈ s.1, a ≠ v → g (χ s) = g a :=
        fun s hv a ha hav => hd _ _ (hχv s) hav (T.down_closed _ s.2.1 _
          (by simp [insert_subset_iff, hv, hχ, ha]) (insert_nonempty _ _))
      refine Submodule.mem_span_singleton.2 ⟨g (χ s), ?_⟩
      rw [← edgeCochain_starExtend f]
      funext e
      rw [Pi.smul_apply, smul_eq_mul, edgeCochain, edgeCochain, mul_sum]
      refine sum_congr rfl fun a ha => ?_
      obtain ⟨hav, ha⟩ := mem_erase.1 ha
      obtain ⟨s', hs'⟩ := htop e.1.1 e.1.2.1
      change g (χ s) * (orderSign v a * 1) = orderSign v a * g a
      rw [hconn v (fun s => g (χ s)) (fun s₁ s₂ i i' he hv => ?_) s s' (hs (mem_singleton_self v))
        (hs' e.2), hwell s' (hs' e.2) a (hs' ha) hav]
      · ring
      obtain ⟨a, ha, hav⟩ := exists_mem_ne (by rw [(s₁.face i).2.2]; norm_num) v
      have h₁ : (s₁.face i).1 ⊆ s₁.1 := erase_subset _ _
      have h₂ : (s₁.face i).1 ⊆ s₂.1 := he ▸ erase_subset _ _
      rw [hwell s₁ (h₁ hv) a (h₁ ha) hav, hwell s₂ (h₂ hv) a (h₂ ha) hav]
    · refine LinearMap.mem_ker.2 (funext fun t => ?_)
      obtain ⟨a, b, hav, hbv, hab, ht⟩ := exists_triangle_eq t
      rw [mulVecLin_apply, starIncidence_one_mulVec _ t hav hbv hab ht, sub_self, mul_zero,
        Pi.zero_apply]
  obtain ⟨s, hs⟩ := htop {v} (T.singleton_mem v)
  obtain ⟨a, ha, hav⟩ := exists_mem_ne (show 1 < s.1.card by rw [s.2.2]; norm_num) v
  rw [hker]
  refine finrank_span_singleton fun h => ?_
  have hf : ({v, a} : Finset _) ∈ T.complex.faces := T.down_closed _ s.2.1 _
    (by simp [insert_subset_iff, ha, hs (mem_singleton_self v)]) (insert_nonempty _ _)
  have := starExtend_edgeCochain (fun _ => (1 : ℚ)) hav hf
  rw [h] at this
  simp [starExtend, orderSign] at this
  split_ifs at this <;> norm_num at this

/-- The coboundaries of the edge cochains are the cocycles on the triangles at a vertex. -/
theorem range_starIncidence_one (hpot : HasLinkPotentials T) :
    LinearMap.range (starIncidence v 1).mulVecLin =
      LinearMap.ker (starIncidence v 2).mulVecLin := by
  refine le_antisymm ?_ fun f hf => ?_
  · rintro _ ⟨f, rfl⟩
    set g := fun a => orderSign v a * starExtend f {v, a}
    refine LinearMap.mem_ker.2 (funext fun s => ?_)
    obtain ⟨i, j, k, hij, hik, hjk, h⟩ := card_eq_three.1
      (show (s.1.1.erase v).card = 3 by rw [card_erase_of_mem s.2, s.1.2.2])
    have hne : ∀ x ∈ ({i, j, k} : Finset _), x ≠ v := fun x hx => (mem_erase.1 (h ▸ hx)).1
    have hval : ∀ a ∈ ({i, j, k} : Finset _), ∀ b ∈ ({i, j, k} : Finset _), a ≠ b →
        starExtend (starIncidence v 1 *ᵥ f) {v, a, b} = -linkSign v a b * (g b - g a) := by
      intro a ha b hb hab
      have hu : ({v, a, b} : Finset _) ∈ T.complex.faces := T.down_closed _ s.1.2.1 _
        (by rw [← h] at ha hb
            simp [insert_subset_iff, s.2, mem_of_mem_erase ha, mem_of_mem_erase hb])
        (insert_nonempty _ _)
      have h3 : ({v, a, b} : Finset _).card = 2 + 1 :=
        card_eq_three.2 ⟨v, a, b, (hne a ha).symm, (hne b hb).symm, hab, rfl⟩
      refine (starExtend_coe _ ⟨⟨_, hu, h3⟩, mem_insert_self _ _⟩).trans ?_
      conv_lhs => rw [← edgeCochain_starExtend f]
      exact starIncidence_one_mulVec g _ (hne a ha) (hne b hb) hab rfl
    rw [mulVecLin_apply, mulVecLin_apply, starIncidence_two_mulVec _ (fun a b => g b - g a) s
      (hne i (by simp)) (hne j (by simp)) (hne k (by simp)) hij hik hjk
      (by rw [← h, insert_erase s.2]) (hval i (by simp) j (by simp) hij)
      (hval i (by simp) k (by simp) hik) (hval j (by simp) k (by simp) hjk), Pi.zero_apply]
    ring
  · set c := fun a b => -linkSign v a b * starExtend f {v, a, b} with hc
    have hcdiag : ∀ a, c a a = 0 := fun a => by
      have h : starExtend f ({v, a, a} : Finset _) = 0 := dif_neg fun h => by
        have h2 : ({v, a} : Finset (Fin T.numVertices)).card ≤ 2 := card_le_two
        have h3 := h.1.2
        simp only [insert_eq_of_mem, mem_singleton] at h3
        omega
      simp only [c, h, mul_zero]
    have hanti : ∀ a b, a ≠ b → c a b + c b a = 0 := fun a b hab => by
      simp only [c, linkSign, orderSign_swap hab, show ({v, b, a} : Finset _) = {v, a, b} by
        ext; aesop]
      ring
    have hval : ∀ a b, starExtend f {v, a, b} = -linkSign v a b * c a b := fun a b => by
      simp only [c, neg_mul, mul_neg, neg_neg, ← mul_assoc, linkSign_mul_self, one_mul]
    obtain ⟨g, hg⟩ := hpot v c fun u hu hv i hi j hj k hk hiv hjv hkv => by
      rcases eq_or_ne i j with rfl | hij
      · rw [hcdiag, zero_add]
      rcases eq_or_ne j k with rfl | hjk
      · rw [hcdiag, add_zero]
      rcases eq_or_ne i k with rfl | hik
      · rw [hanti i j hij, hcdiag]
      have hu' : ({v, i, j, k} : Finset _) ∈ T.complex.faces := T.down_closed _ hu _
        (by simp [insert_subset_iff, hv, hi, hj, hk]) (insert_nonempty _ _)
      have h4 : ({v, i, j, k} : Finset _).card = 3 + 1 := by
        rw [card_insert_of_notMem (by simp [hiv.symm, hjv.symm, hkv.symm]),
          card_eq_three.2 ⟨i, j, k, hij, hik, hjk, rfl⟩]
      have := starIncidence_two_mulVec f c ⟨⟨_, hu', h4⟩, mem_insert_self _ _⟩ hiv hjv hkv
        hij hik hjk rfl (hval i j) (hval i k) (hval j k)
      rw [← mulVecLin_apply, LinearMap.mem_ker.1 hf, Pi.zero_apply, eq_comm] at this
      simp only [mul_eq_zero] at this
      rcases this with h | h
      · have hne : ∀ x y : Fin T.numVertices, orderSign x y ≠ 0 := fun x y e => by
          simpa [e] using orderSign_mul_self x y
        simp [hne] at h
      · linarith
    refine ⟨edgeCochain v g, funext fun t => ?_⟩
    obtain ⟨a, b, hav, hbv, hab, ht⟩ := exists_triangle_eq t
    have := hg a b hav hbv hab (ht ▸ t.1.2.1)
    rw [mulVecLin_apply, starIncidence_one_mulVec g t hav hbv hab ht,
      show g b - g a = c a b by linarith, ← hval, ← ht, starExtend_coe]

include oT hle htop hconn in
/-- The cycles on the tetrahedra at a vertex are the multiples of the orientation. -/
theorem finrank_ker_transpose_starIncidence_two :
    Module.finrank ℚ (LinearMap.ker (starIncidence v 2)ᵀ.mulVecLin) = 1 := by
  have hext : ∀ (φ : StarSimplex T v 3 → ℚ) (t : StarSimplex T v 2), ∃ p q : T.Simplex 3 × Fin 4,
      p ≠ q ∧ p.1.face p.2 = t.1 ∧ q.1.face q.2 = t.1 ∧
      (∀ x, x.1.face x.2 = t.1 → x = p ∨ x = q) ∧
      ((starIncidence v 2)ᵀ *ᵥ φ) t =
        (-1) ^ (p.2 : ℕ) * starExtend φ p.1.1 + (-1) ^ (q.2 : ℕ) * starExtend φ q.1.1 ∧
      (-1 : ℚ) ^ (p.2 : ℕ) * (oT.sign p.1 : ℤ) + (-1) ^ (q.2 : ℕ) * (oT.sign q.1 : ℤ) = 0 := by
    intro φ t
    obtain ⟨p, q, hpq, hA, hw⟩ := exists_pair_cofaces oT hle (fun t => htop t.1 t.2.1) t.1
    have hm : ∀ x, x.1.face x.2 = t.1 ↔ x = p ∨ x = q := fun x => by
      simpa using Finset.ext_iff.1 hA x
    refine ⟨p, q, hpq, (hm p).2 (.inl rfl), (hm q).2 (.inr rfl), fun x => (hm x).1, ?_, ?_⟩
    · rw [transpose_starIncidence_mulVec, hA, sum_pair hpq]
    · exact_mod_cast congrArg (Int.cast : ℤ → ℚ) hw
  have hsign : ∀ s : T.Simplex 3, v ∈ s.1 →
      starExtend (starSign oT v) s.1 = ((oT.sign s : ℤ) : ℚ) := fun s hs =>
    starExtend_coe (starSign oT v) ⟨s, hs⟩
  have hmem : ∀ {t : StarSimplex T v 2} {x : T.Simplex 3 × Fin 4}, x.1.face x.2 = t.1 →
      v ∈ x.1.1 := fun {t x} h => erase_subset _ _ (show v ∈ (x.1.face x.2).1 by rw [h]; exact t.2)
  have hker : LinearMap.ker (starIncidence v 2)ᵀ.mulVecLin =
      Submodule.span ℚ {starSign oT v} := by
    refine le_antisymm (fun φ hφ => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
    · let χ : T.Simplex 3 → ℚ := fun s => ((oT.sign s : ℤ) : ℚ) * starExtend φ s.1
      have hsq : ∀ s, ((oT.sign s : ℤ) : ℚ) * ((oT.sign s : ℤ) : ℚ) = 1 := fun s => by
        rcases Int.units_eq_one_or (oT.sign s) with e | e <;> simp [e]
      have hstep : ∀ s s' i i', s.face i = s'.face i' → v ∈ (s.face i).1 → χ s = χ s' := by
        intro s s' i i' he hv
        obtain ⟨p, q, -, -, -, honly, hval, hw⟩ := hext φ ⟨s.face i, hv⟩
        rw [← mulVecLin_apply, LinearMap.mem_ker.1 hφ, Pi.zero_apply] at hval
        have key : χ p.1 = χ q.1 := by
          simp only [χ]
          rcases neg_one_pow_eq_or ℚ (p.2 : ℕ) with e₁ | e₁ <;>
            rcases neg_one_pow_eq_or ℚ (q.2 : ℕ) with e₂ | e₂ <;>
            rcases Int.units_eq_one_or (oT.sign p.1) with e₃ | e₃ <;>
            rcases Int.units_eq_one_or (oT.sign q.1) with e₄ | e₄ <;>
            rw [e₁, e₂] at hval hw <;> rw [e₃, e₄] at hw ⊢ <;> norm_num at hw <;> norm_num <;>
            linarith
        rcases honly (s, i) rfl with h | h <;> rcases honly (s', i') he.symm with h' | h' <;>
          simp only [← h, ← h'] at key ⊢ <;> first | exact key | exact key.symm |
          rw [show s = s' from (congrArg Prod.fst (h.trans h'.symm))]
      obtain ⟨s, hs⟩ := htop {v} (T.singleton_mem v)
      refine Submodule.mem_span_singleton.2 ⟨χ s, funext fun s' => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul,
        hconn v χ hstep s s'.1 (hs (mem_singleton_self v)) s'.2]
      simp only [χ, starSign, starExtend_coe φ s']
      linear_combination φ s' * hsq s'.1
    · refine LinearMap.mem_ker.2 (funext fun t => ?_)
      obtain ⟨p, q, -, hp, hq, -, hval, hw⟩ := hext (starSign oT v) t
      rw [mulVecLin_apply, hval, hsign _ (hmem hp), hsign _ (hmem hq), hw, Pi.zero_apply]
  obtain ⟨s, hs⟩ := htop {v} (T.singleton_mem v)
  rw [hker]
  refine finrank_span_singleton fun h => ?_
  have := congrFun h ⟨s, hs (mem_singleton_self v)⟩
  simp [starSign] at this

include oT hle htop hconn in
/-- **The link of a vertex has Euler characteristic two.** -/
theorem card_star_edge_add_tetrahedron (hpot : HasLinkPotentials T) (v : Fin T.numVertices) :
    Fintype.card (StarSimplex T v 1) + Fintype.card (StarSimplex T v 3) =
      Fintype.card (StarSimplex T v 2) + 2 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (starIncidence v 1).mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker (starIncidence v 2).mulVecLin
  have h3 := LinearMap.finrank_range_add_finrank_ker (starIncidence v 2)ᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2 h3
  rw [finrank_ker_starIncidence_one htop hconn] at h1
  rw [finrank_ker_transpose_starIncidence_two oT hle htop hconn] at h3
  rw [← range_starIncidence_one hpot] at h2
  change Matrix.rank _ + _ = _ at h1 h2 h3
  rw [rank_transpose] at h3
  change Matrix.rank _ + Matrix.rank _ = _ at h2
  simp only [Nat.reduceAdd] at h1 h2 h3 ⊢
  omega

/-- A simplex is counted once at each of its vertices. -/
theorem sum_card_starSimplex (T : TriangulationB X) (d : ℕ) :
    ∑ v, Fintype.card (StarSimplex T v d) = (d + 1) * Fintype.card (T.Simplex d) := by
  classical
  calc ∑ v, Fintype.card (StarSimplex T v d)
      = ∑ v, ∑ s : T.Simplex d, if v ∈ s.1 then 1 else 0 := sum_congr rfl fun v _ => by
        rw [Fintype.card_subtype, card_filter]
    _ = ∑ s : T.Simplex d, s.1.card := by
        rw [sum_comm]
        simp
    _ = _ := by
        simp [fun s : T.Simplex d => s.2.2, mul_comm]

include oT hle htop hconn in
/-- **A closed oriented three-dimensional triangulation has Euler characteristic zero**: there
are as many edges as tetrahedra and vertices together. -/
theorem natCard_edge_eq_add (hpot : HasLinkPotentials T) :
    Nat.card (T.Simplex 1) = Nat.card (T.Simplex 3) + T.numVertices := by
  classical
  have hF : 4 * Fintype.card (T.Simplex 3) = 2 * Fintype.card (T.Simplex 2) := by
    have := card_eq_sum_card_fiberwise (s := (univ : Finset (T.Simplex 3 × Fin 4)))
      (t := (univ : Finset (T.Simplex 2))) (f := fun x => x.1.face x.2) fun _ _ => mem_univ _
    rw [sum_congr rfl fun t _ => show _ = 2 by
      obtain ⟨p, q, hpq, hA, -⟩ := exists_pair_cofaces oT hle (fun t => htop t.1 t.2.1) t
      rw [hA, card_pair hpq]] at this
    simpa [mul_comm] using this
  have := congrArg₂ (· + ·) (sum_card_starSimplex T 1) (sum_card_starSimplex T 3)
  rw [← sum_add_distrib,
    sum_congr rfl fun v _ => card_star_edge_add_tetrahedron oT hle htop hconn hpot v,
    sum_add_distrib, sum_card_starSimplex T 2] at this
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, Nat.card_eq_fintype_card]
    at this ⊢
  omega

/-- **A triangulated closed oriented three-manifold has as many edges as tetrahedra and vertices
together.** -/
theorem natCard_edge_eq_add_of_isOfClass {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y]
    {τ : TriangulationB Y} (hτ : τ.IsOfClass (𝓡 3) 1) (o : Manifold.Orientation (𝓡 3) Y)
    (oτ : τ.Orientation 3) :
    Nat.card (τ.Simplex 1) = Nat.card (τ.Simplex 3) + τ.numVertices :=
  natCard_edge_eq_add oτ (natCard_cofaces_le_two_of_isOfClass hτ o)
    (fun u hu => exists_tetrahedron_superset τ (k := u.card - 1)
      ⟨u, hu, (Nat.sub_add_cancel (card_pos.2 (τ.nonempty_of_mem u hu))).symm⟩)
    (fun v χ hχ s₁ s₂ h₁ h₂ => ((eq_of_eq_across_triangles hτ
      (⟨{v}, τ.complex.singleton_mem v, card_singleton v⟩ : τ.Simplex 0) (fun s => χ s = χ s₁)
      (fun s s' i i' h hm => by simp only [hχ s s' i i' h (singleton_subset_iff.1 hm)]) s₁ s₂
      (singleton_subset_iff.2 h₁) (singleton_subset_iff.2 h₂)).mp rfl).symm)
    fun v => exists_vertexLink_potential τ v

end LatticeConjectures
