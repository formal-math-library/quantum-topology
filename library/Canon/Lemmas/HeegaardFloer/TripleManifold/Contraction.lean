/-
Parts of the four-manifold of a Heegaard triple that move to a fibre.
-/
import Canon.Lemmas.AlgebraicTopology.CupLocal
import Canon.Lemmas.BordismPresentation.Signature.Wall.Middle
import Canon.Lemmas.HeegaardFloer.TripleManifold.Pieces

/-!
# Moving a part of the four-manifold of a Heegaard triple to a fibre

The pieces at the two sides of the triangle that contain a vertex move to the fibre over the vertex.
So every class of cohomology that vanishes on the fibre vanishes on them.

## Main definitions

* `FloerAnalysis.TripleManifold.vertex j`: the vertex with the number `j`.
* `FloerAnalysis.TripleManifold.toVertex j`: the deformation of the triangle to the vertex.

## Main results

* `FloerAnalysis.TripleManifold.exists_contraction`: the deformation of the pieces.
* `FloerAnalysis.TripleManifold.exists_primitive`: relative cocycles have primitives on the pieces.
* `FloerAnalysis.TripleManifold.mem_exactClasses`: the relative classes are exact on the pieces.
-/

open Set Topology Function AlgebraicTopology
open BordismPresentation.SignatureLayer
open scoped unitInterval

noncomputable section

namespace FloerAnalysis.TripleManifold

/-! ### The vertices -/

/-- The vertices of the triangle. -/
def vertex : Fin 3 → ℂ := ![0, Complex.I, 1]

/-- The barycentric coordinates of the vertices. -/
theorem coord_vertex (i j : Fin 3) : coord i (vertex j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [coord, vertex]

/-- The vertices lie in the triangle. -/
theorem vertex_mem (i : Fin 3) : vertex i ∈ triangle := fun j => by
  rw [coord_vertex]
  split_ifs <;> norm_num

/-- The vertices are different. -/
theorem vertex_injective : Injective vertex := fun i j hij => by
  have h1 := coord_vertex i j
  rw [← hij, coord_vertex, if_pos rfl] at h1
  exact by_contra fun h2 => one_ne_zero (h1.trans (if_neg h2))

/-- A vertex as a point of a side that contains it. -/
def vertexSide {i j : Fin 3} (hij : i ≠ j) : side i :=
  ⟨vertex j, vertex_mem j, by rw [coord_vertex, if_neg hij]⟩

/-- The set of the vertices is the range of their enumeration. -/
theorem mem_vertices_iff_exists {t : ℂ} : t ∈ vertices ↔ ∃ j, t = vertex j := by
  simp [vertices, vertex, Fin.exists_fin_succ]

/-! ### Moving to a vertex -/

/-- The barycentric coordinates are affine functions. -/
theorem coord_add_smul (i : Fin 3) (s : ℝ) (t v : ℂ) :
    coord i ((1 - s) • t + s • v) = (1 - s) * coord i t + s * coord i v := by
  fin_cases i
  · simp only [coord]
    simp
    ring
  · simp [coord]
  · simp [coord]

/-- The points of the triangle move to a vertex along straight lines. -/
def toVertex (j : Fin 3) : C(I × triangle, triangle) where
  toFun z := ⟨(1 - (z.1 : ℝ)) • (z.2 : ℂ) + (z.1 : ℝ) • vertex j, fun i => by
    rw [coord_add_smul, coord_vertex]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 z.1.2.2) (z.2.2 i))
      (mul_nonneg z.1.2.1 (by split_ifs <;> norm_num))⟩
  continuous_toFun := by fun_prop

/-- The points of a side which contains the vertex stay on the side. -/
def toVertexSide {i j : Fin 3} (hij : i ≠ j) : C(I × side i, side i) where
  toFun z := ⟨toVertex j (z.1, ⟨z.2, z.2.2.1⟩), (toVertex j (z.1, ⟨z.2, z.2.2.1⟩)).2, by
    show coord i ((1 - (z.1 : ℝ)) • (z.2 : ℂ) + (z.1 : ℝ) • vertex j) = 0
    rw [coord_add_smul, coord_vertex, if_neg hij, z.2.2.2, mul_zero, mul_zero, add_zero]⟩
  continuous_toFun := by fun_prop

/-- The deformation starts at the identity. -/
theorem toVertex_zero (j : Fin 3) (t : triangle) : toVertex j (0, t) = t := Subtype.ext (by
  show (1 - (0 : ℝ)) • (t : ℂ) + (0 : ℝ) • vertex j = t
  simp)

/-- The deformation of a side starts at the identity. -/
theorem toVertexSide_zero {i j : Fin 3} (hij : i ≠ j) (t : side i) :
    toVertexSide hij (0, t) = t := Subtype.ext (by
  have h := congrArg Subtype.val (toVertex_zero j ⟨t, t.2.1⟩)
  exact h)

/-- The deformation ends at the vertex. -/
theorem toVertex_one (j : Fin 3) (t : triangle) : (toVertex j (1, t) : ℂ) = vertex j := by
  show (1 - (1 : ℝ)) • (t : ℂ) + (1 : ℝ) • vertex j = vertex j
  simp

variable {S : Type} [TopologicalSpace S] {d : ℕ} {ι : Fin 3 → S → Manifold3.handlebody d}
  {X : Type} [TopologicalSpace X] {h : Space ι ≃ₜ X}

/-- The pieces at the sides which contain a vertex move to the fibre over the vertex. -/
theorem exists_contraction [CompactSpace S] [T2Space X] [Nonempty X] (hι : ∀ i, Injective (ι i))
    (j : Fin 3) : ∃ K : I × X → X, ContinuousOn K (univ ×ˢ part h {j}ᶜ) ∧
      (∀ x ∈ part h {j}ᶜ, K (0, x) = x ∧ shadow h (K (1, x)) = vertex j) ∧
      (∀ q, K (1, base h q) = level h ⟨vertex j, vertex_mem j⟩ q.2) ∧
      ∀ {i} (hi : i ≠ j) q, K (1, handle h i q) = slice h (vertexSide hi) q.2 := by
  classical
  let f : ∀ i, I × (side i × Manifold3.handlebody d) → X := fun i z =>
    if hi : i ≠ j then handle h i (toVertexSide hi (z.1, z.2.1), z.2.2) else Classical.arbitrary X
  have hf : ∀ {i} (hi : i ≠ j) z, f i z = handle h i (toVertexSide hi (z.1, z.2.1), z.2.2) :=
    fun hi z => dif_pos hi
  obtain ⟨K, hK, hK₀, hKi⟩ := exists_continuousOn_lift h hι {j}ᶜ
    (f₀ := fun z => base h (toVertex j (z.1, z.2.1), z.2.2)) (f := f) (by fun_prop)
    (fun i hi => by
      refine Continuous.congr ?_ fun z => (hf hi z).symm
      fun_prop)
    fun i hi s t p => by
      rw [hf hi]
      exact base_eq_handle h i (toVertexSide hi (s, t)) p
  refine ⟨K, hK, fun x hx => ?_, fun q => (hK₀ 1 q).trans (congrArg (fun t => base h (t, q.2))
    (Subtype.ext (toVertex_one j _))), fun {i} hi q => (hKi i hi 1 q).trans ((hf hi _).trans
      (congrArg (fun t => handle h i (t, q.2)) (Subtype.ext (toVertex_one j _))))⟩
  rcases hx with ⟨q, rfl⟩ | hx
  · rw [hK₀, hK₀, toVertex_zero, shadow_base]
    exact ⟨rfl, toVertex_one j _⟩
  · obtain ⟨i, hi, q, rfl⟩ := mem_iUnion₂.1 hx
    rw [hKi i hi, hKi i hi, hf hi, hf hi, shadow_handle]
    exact ⟨congrArg (handle h i) (Prod.ext (toVertexSide_zero hi q.1) rfl), toVertex_one j _⟩

/-- A cochain which is a cocycle where a homotopy runs takes the same value on the images of a cycle
under the two ends of the homotopy. -/
theorem linearCombination_push_eq_of_homotopy {K : Type} [CommRing K] {V : Type}
    [TopologicalSpace V] (F : C(I × V, X)) {n : ℕ} {φ : singularCochain X K n}
    (hφ : singularCoboundary K X K n φ = 0) {c : singularChain V n}
    (hc : singularChainBoundary V n c = 0) :
    Finsupp.linearCombination ℤ φ (singularChainPush n (homotopySlice F 1) c) =
      Finsupp.linearCombination ℤ φ (singularChainPush n (homotopySlice F 0) c) := by
  obtain ⟨r, hr, hr0, -⟩ := exists_singularChainBoundary_prismOperator F n c
  rw [hr0 hc, sub_zero] at hr
  rw [← sub_eq_zero, ← map_sub, ← hr, ← linearCombination_singularCoboundary_eq (R := K), hφ,
    linearCombination_zero_cochain]

/-- **A relative cocycle has a primitive on a set which moves to the pieces at the sides containing
a vertex**, when the fibre over the vertex lies in the subspace. -/
theorem exists_primitive [CompactSpace S] [T2Space X] [Nonempty X] (hι : ∀ i, Injective (ι i))
    {H : C(I × X, X)} (hH : ∀ x, H (0, x) = x) {V T : Set X} {j : Fin 3}
    (hV : ∀ x ∈ V, H (1, x) ∈ part h {j}ᶜ) (hT : ∀ x, shadow h x = vertex j → x ∈ T) {K : Type}
    [Field K] [CharZero K] {m : ℕ} (φ : relativeCocycles K X K T (m + 1)) :
    ∃ α : singularCochain X K m, IsVanishingOn (φ.1 - singularCoboundary K X K m α) V := by
  refine exists_isVanishingOn_sub_coboundary_of_baer (Module.Baer.of_divisible K) K
    fun b hb hdb => ?_
  obtain ⟨b', rfl⟩ := hb
  let v : C(V, X) := (ContinuousMap.id X).restrict V
  change singularChainBoundary X (m + 1) (singularChainPush (m + 1) v b') = 0 at hdb
  show Finsupp.linearCombination ℤ φ.1 (singularChainPush (m + 1) v b') = 0
  have hdb' : singularChainBoundary V (m + 1) b' = 0 := by
    refine singularChainPush_injective _ (f := v) Subtype.val_injective ?_
    rw [← singularChainBoundary_singularChainPush, hdb, map_zero]
  obtain ⟨F, hF, hF', -⟩ := exists_contraction (h := h) hι j
  let G₁ : C(I × V, X) := H.comp ((ContinuousMap.id I).prodMap v)
  let G₂ : C(I × V, X) := ⟨fun z => F (z.1, H (1, z.2)), hF.comp_continuous (by fun_prop)
    fun z => ⟨mem_univ _, hV _ z.2.2⟩⟩
  have h₁ := linearCombination_push_eq_of_homotopy G₁ φ.2.2 hdb'
  have h₂ := linearCombination_push_eq_of_homotopy G₂ φ.2.2 hdb'
  rw [show homotopySlice G₁ 0 = v from ContinuousMap.ext fun x => hH x] at h₁
  rw [show homotopySlice G₂ 0 = homotopySlice G₁ 1 from
    ContinuousMap.ext fun x => (hF' _ (hV _ x.2)).1, h₁] at h₂
  have hφT : IsVanishingOn φ.1 T := mem_relativeCochains_iff_forall.1 φ.2.1
  rw [← h₂]
  exact hφT.linearCombination_eq_zero
    (singularChainPush_mem_singularChainsIn_of_forall _ _
      (fun x => hT _ (hF' _ (hV _ x.2)).2) b')

/-- **Every relative class is exact on a set which moves to the pieces at the sides containing a
vertex**, when the fibre over the vertex lies in the subspace. -/
theorem mem_exactClasses [CompactSpace S] [T2Space X] [Nonempty X] (hι : ∀ i, Injective (ι i))
    {H : C(I × X, X)} (hH : ∀ x, H (0, x) = x) {V T : Set X} {j : Fin 3}
    (hV : ∀ x ∈ V, H (1, x) ∈ part h {j}ᶜ) (hT : ∀ x, shadow h x = vertex j → x ∈ T) {m : ℕ}
    (a : relativeCohomology ℝ X ℝ T (m + 1)) : a ∈ exactClasses T V m := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact mem_exactClasses_iff.2 (exists_primitive hι hH hV hT φ)

end FloerAnalysis.TripleManifold
