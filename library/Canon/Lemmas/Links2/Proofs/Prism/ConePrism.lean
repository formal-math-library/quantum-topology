import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Prism
import Canon.Published2.Prism.Basic

/-!
# The prism of cones and the triangulated prism

The prism over a simplex occurs as two chains of ordered simplices.  One is the alternating sum
over the simplices `a 0, …, a i, b i, …, b n` of the standard triangulation.  The other is made of
cones: its apex is the barycentre of the bottom, and its base the top, less the bottom, less the
prisms over the faces.  The chains are not equal, over a point they are `[a, b]` and
`[a, b] - [a, a]`.  Both have the boundary `top - bottom - sides`, and they differ, compatibly with
the faces of the simplex, by a boundary and chains on the sides.

## Main results

* `Published2.Links.Prism.bdry_tuplePrism`: the triangulated prisms are a chain homotopy.
* `Published2.Links.Prism.bdry_coneDifference`: a model homotopy and the triangulated prism differ
  by a homotopy of homotopies.
* `Published2.Links.Prism.prismChain_succ`: the case of the prism over a standard simplex.
* `Published2.Links.Prism.prismChain_zero`: the two chains over a point.
-/

noncomputable section

namespace Published2.Links.Prism

open Finsupp TupleComplex SpineCalculus SpineCalculus.Singular SpineCalculus.Tuples
  SingularSubdivision

variable {V W : Type*}

/-- The triangulated prisms over all tuples, with the bottom given by `d` and the top by `u`. -/
def tuplePrism (d u : V → W) : ∀ k, Chain V k →ₗ[ℤ] Chain W (k + 1)
  | 0 => 0
  | _ + 1 => linearCombination ℤ fun v =>
      Published2.Prism.operator (fun t => single t 1) (d ∘ v) (u ∘ v)

/-- The triangulated prism over one tuple. -/
theorem tuplePrism_single (d u : V → W) {k : ℕ} (v : Fin (k + 1) → V) :
    tuplePrism d u (k + 1) (single v 1) =
      Published2.Prism.operator (fun t => single t 1) (d ∘ v) (u ∘ v) := by
  simp [tuplePrism, linearCombination_single]

/-- The first simplex of a prism is the cone from the first vertex over the top. -/
theorem vertices_zero {n : ℕ} (a b : Fin (n + 1) → V) :
    Published2.Prism.vertices a b 0 = Fin.cons (a 0) b := by
  funext j
  refine Fin.cases rfl (fun j => ?_) j
  simp [Published2.Prism.vertices]

/-- The other simplices are the cones from the first vertex over the prism of the opposite face. -/
theorem vertices_succ {n : ℕ} (a b : Fin (n + 2) → V) (i : Fin (n + 1)) :
    Published2.Prism.vertices a b i.succ =
      Fin.cons (a 0) (Published2.Prism.vertices (Fin.tail a) (Fin.tail b) i) := by
  funext j
  refine Fin.cases (by simp [Published2.Prism.vertices]) (fun j => ?_) j
  simp only [Published2.Prism.vertices, Fin.cons_succ, Fin.tail, ← Fin.succ_castSucc,
    Fin.succ_predAbove_succ, Fin.succ_le_succ_iff]

/-- A map of the labels sends the simplices of a prism to those of a prism. -/
theorem comp_vertices (ψ : V → W) {n : ℕ} (a b : Fin (n + 1) → V) (i : Fin (n + 1)) :
    ψ ∘ Published2.Prism.vertices a b i = Published2.Prism.vertices (ψ ∘ a) (ψ ∘ b) i := by
  funext j
  simp only [Published2.Prism.vertices, Function.comp_apply]
  split_ifs <;> rfl

/-- The triangulated prism over a cone. -/
theorem tuplePrism_cone (d u : V → W) (x : V) (k : ℕ) (c : Chain V k) :
    tuplePrism d u (k + 1) (cone x k c) =
      cone (d x) (k + 1) (map u (k + 1) (cone x k c) - tuplePrism d u k c) := by
  suffices h : tuplePrism d u (k + 1) ∘ₗ cone x k =
      cone (d x) (k + 1) ∘ₗ (map u (k + 1) ∘ₗ cone x k - tuplePrism d u k) from
    LinearMap.congr_fun h c
  refine hom_ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, cone_single, map_single, map_sub,
    tuplePrism_single, Published2.Prism.operator]
  cases k with
  | zero => simp [tuplePrism, vertices_zero]
  | succ k =>
    rw [Fin.sum_univ_succ, vertices_zero, tuplePrism_single, Published2.Prism.operator, map_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      have h : ∀ w : V → W, Fin.tail (w ∘ (Fin.cons x v : Fin (k + 2) → V)) = w ∘ v := fun w => rfl
      rw [vertices_succ, h, h, map_smul, cone_single]
      simp [pow_succ]

/-- **The triangulated prisms are a chain homotopy** from the bottom to the top. -/
theorem bdry_tuplePrism (d u : V → W) (k : ℕ) (c : Chain V (k + 1)) :
    bdry W (k + 1) (tuplePrism d u (k + 1) c) + tuplePrism d u k (bdry V k c) =
      map u (k + 1) c - map d (k + 1) c := by
  suffices h : ∀ v, bdry W (k + 1) (tuplePrism d u (k + 1) (single v 1)) +
      tuplePrism d u k (bdry V k (single v 1)) =
        map u (k + 1) (single v 1) - map d (k + 1) (single v 1) by
    have h' : bdry W (k + 1) ∘ₗ tuplePrism d u (k + 1) + tuplePrism d u k ∘ₗ bdry V k =
        map u (k + 1) - map d (k + 1) := hom_ext fun v => by simpa using h v
    simpa using LinearMap.congr_fun h' c
  clear c
  induction k with
  | zero =>
    intro v
    have h0 : ∀ c : Chain V 0, map u 0 c = map d 0 c := fun c => by
      congr 1
      exact hom_ext fun v => by simp [map_single, Subsingleton.elim (u ∘ v) (d ∘ v)]
    rw [single_eq_cone v, tuplePrism_cone, bdry_cone, map_cone d]
    simp only [tuplePrism, LinearMap.zero_apply, sub_zero, add_zero, ← map_bdry, bdry_cone_zero, h0]
  | succ k ih =>
    intro v
    rw [single_eq_cone v, tuplePrism_cone, bdry_cone, bdry_cone, map_sub (bdry W (k + 1)),
      ← map_bdry, bdry_cone, eq_sub_of_add_eq (ih _), map_sub (tuplePrism d u (k + 1)),
      tuplePrism_cone, map_cone d]
    simp only [map_sub]
    abel

section Difference

variable (ctr : ∀ k, (Fin (k + 1) → V) → W) (d u : V → W)

/-- The model homotopy from the bottom to the top: on a tuple the cone from its centre over the top
less the bottom less the homotopy of the boundary. -/
abbrev conePrism : ∀ k, Chain V k →ₗ[ℤ] Chain W (k + 1) :=
  modelHomotopy ctr (fun l => map u l) fun l => map d l

/-- The chains whose boundaries are the differences between the prisms of cones and the
triangulated prisms, up to the same chains over the faces. -/
def coneDifference : ∀ k, Chain V k →ₗ[ℤ] Chain W (k + 2)
  | 0 => 0
  | k + 1 => linearCombination ℤ fun v =>
      cone (ctr k v) (k + 2) (conePrism ctr d u (k + 1) (single v 1) -
        tuplePrism d u (k + 1) (single v 1) + coneDifference k (bdry V k (single v 1)))

/-- The difference over one tuple. -/
theorem coneDifference_single {k : ℕ} (v : Fin (k + 1) → V) :
    coneDifference ctr d u (k + 1) (single v 1) =
      cone (ctr k v) (k + 2) (conePrism ctr d u (k + 1) (single v 1) -
        tuplePrism d u (k + 1) (single v 1) +
          coneDifference ctr d u k (bdry V k (single v 1))) := by
  simp [coneDifference, linearCombination_single]

/-- The prisms of cones are a chain homotopy from the bottom to the top. -/
theorem bdry_conePrism (k : ℕ) (c : Chain V (k + 1)) :
    bdry W (k + 1) (conePrism ctr d u (k + 1) c) + conePrism ctr d u k (bdry V k c) =
      map u (k + 1) c - map d (k + 1) c :=
  bdry_modelHomotopy ctr (fun l c => (map_bdry _ l c).symm) (fun l c => (map_bdry _ l c).symm)
    (hom_ext fun v => by simp [map_single, Subsingleton.elim (u ∘ v) (d ∘ v)]) k c

/-- A map of the labels sends the triangulated prisms to triangulated prisms. -/
theorem map_tuplePrism {V' W' : Type*} (φ : V → V') (ψ : W → W') (d' u' : V' → W')
    (hd : ψ ∘ d = d' ∘ φ) (hu : ψ ∘ u = u' ∘ φ) (k : ℕ) (c : Chain V k) :
    map ψ (k + 1) (tuplePrism d u k c) = tuplePrism d' u' k (map φ k c) := by
  suffices h : map ψ (k + 1) ∘ₗ tuplePrism d u k = tuplePrism d' u' k ∘ₗ map φ k from
    LinearMap.congr_fun h c
  refine hom_ext fun v => ?_
  cases k with
  | zero => simp [tuplePrism]
  | succ k =>
    have hv : ∀ i, ψ ∘ Published2.Prism.vertices (d ∘ v) (u ∘ v) i =
        Published2.Prism.vertices (d' ∘ φ ∘ v) (u' ∘ φ ∘ v) i := fun i => by
      rw [comp_vertices, ← Function.comp_assoc d', ← hd, ← Function.comp_assoc u', ← hu]
      rfl
    simp only [LinearMap.comp_apply, map_single, tuplePrism_single, Published2.Prism.operator,
      map_sum, map_smul, hv]

/-- **The two prisms agree up to a homotopy of homotopies.** -/
theorem bdry_coneDifference (k : ℕ) (c : Chain V (k + 1)) :
    bdry W (k + 2) (coneDifference ctr d u (k + 1) c) =
      conePrism ctr d u (k + 1) c - tuplePrism d u (k + 1) c +
        coneDifference ctr d u k (bdry V k c) := by
  have of_cycle : ∀ k, (∀ v : Fin (k + 1) → V, bdry W (k + 1)
      (conePrism ctr d u (k + 1) (single v 1) - tuplePrism d u (k + 1) (single v 1) +
        coneDifference ctr d u k (bdry V k (single v 1))) = 0) → ∀ c,
      bdry W (k + 2) (coneDifference ctr d u (k + 1) c) =
        conePrism ctr d u (k + 1) c - tuplePrism d u (k + 1) c +
          coneDifference ctr d u k (bdry V k c) := fun k h c => by
    suffices h' : bdry W (k + 2) ∘ₗ coneDifference ctr d u (k + 1) =
        conePrism ctr d u (k + 1) - tuplePrism d u (k + 1) +
          coneDifference ctr d u k ∘ₗ bdry V k by simpa using LinearMap.congr_fun h' c
    refine hom_ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
      coneDifference_single, bdry_cone, h, map_zero, sub_zero]
  induction k with
  | zero =>
    refine of_cycle 0 (fun v => ?_) c
    rw [map_add, map_sub, eq_sub_of_add_eq (bdry_conePrism ctr d u 0 _),
      eq_sub_of_add_eq (bdry_tuplePrism d u 0 _)]
    simp [coneDifference, modelHomotopy, tuplePrism]
  | succ k ih =>
    refine of_cycle (k + 1) (fun v => ?_) c
    rw [map_add, map_sub, eq_sub_of_add_eq (bdry_conePrism ctr d u (k + 1) _),
      eq_sub_of_add_eq (bdry_tuplePrism d u (k + 1) _), ih, bdry_bdry, map_zero]
    abel

/-- The difference is natural for maps that respect the centres, the bottom and the top. -/
theorem map_coneDifference {V' W' : Type*} (φ : V → V') (ψ : W → W')
    (ctr' : ∀ k, (Fin (k + 1) → V') → W') (d' u' : V' → W')
    (hc : ∀ k v, ψ (ctr k v) = ctr' k (φ ∘ v)) (hd : ψ ∘ d = d' ∘ φ) (hu : ψ ∘ u = u' ∘ φ)
    (k : ℕ) (c : Chain V k) :
    map ψ (k + 2) (coneDifference ctr d u k c) =
      coneDifference ctr' d' u' k (map φ k c) := by
  have hmap : ∀ (w : V → W) (w' : V' → W'), ψ ∘ w = w' ∘ φ → ∀ l (c : Chain V l),
      map ψ l (map w l c) = map w' l (map φ l c) := fun w w' h l c => by
    suffices h' : map ψ l ∘ₗ map w l = map w' l ∘ₗ map φ l from LinearMap.congr_fun h' c
    refine hom_ext fun v => ?_
    simp only [LinearMap.comp_apply, map_single, ← Function.comp_assoc, h]
  induction k with
  | zero => simp [coneDifference]
  | succ k ih =>
    suffices h : map ψ (k + 3) ∘ₗ coneDifference ctr d u (k + 1) =
        coneDifference ctr' d' u' (k + 1) ∘ₗ map φ (k + 1) from LinearMap.congr_fun h c
    refine hom_ext fun v => ?_
    simp only [LinearMap.comp_apply, coneDifference_single, map_cone, map_add, map_sub, ih, hc,
      map_tuplePrism d u φ ψ d' u' hd hu, map_single, map_bdry]
    rw [map_modelHomotopy ctr φ ψ ctr' (fun l => map u' l) (fun l => map d' l) hc (hmap _ _ hu)
      (hmap _ _ hd), map_single]

end Difference

/-- The triangulated prism over the standard simplex. -/
abbrev standardPrism (k : ℕ) : Chain (prismSet k) (k + 2) :=
  Published2.Prism.operator (fun t => single t 1) (level k 0 ∘ vertices k) (level k 1 ∘ vertices k)

/-- The chain whose boundary is the difference between the two prisms over the standard simplex,
up to the same chains on the sides. -/
def prismDifference (k : ℕ) : Chain (prismSet k) (k + 3) :=
  coneDifference (fun l v => level k 0 (bary l v)) (level k 0) (level k 1) (k + 1)
    (single (vertices k) 1)

/-- **The two prisms over a point.**  The prism of cones has one degenerate edge more than the
triangulated prism, so the two chains are not equal; the edge is a boundary. -/
theorem prismChain_zero : prismChain 0 = standardPrism 0 -
      single (Fin.cons (level 0 0 (vertices 0 0)) (level 0 0 ∘ vertices 0)) 1 ∧
    prismChain 0 - standardPrism 0 = bdry _ 2 (prismDifference 0) := by
  constructor
  · have h : standardPrism 0 = single (Fin.cons (level 0 0 (vertices 0 0))
        (level 0 1 ∘ vertices 0)) 1 := by
      simp [standardPrism, Published2.Prism.operator, vertices_zero]
    have hb : bary 0 (vertices 0) = vertices 0 0 := by
      ext l
      rw [bary_apply]
      simp
    rw [prismChain, modelHomotopy_single, hb, h]
    simp [modelHomotopy, map_single, cone_single]
  · rw [prismDifference, bdry_coneDifference, tuplePrism_single]
    simp [coneDifference, prismChain]

/-- A side of the prism over a face carries the levels to the levels. -/
theorem sideMap_comp_level (k : ℕ) (i : Fin (k + 2)) (t : unitInterval) :
    sideMap k i ∘ level k t = level (k + 1) t ∘ face k i := by
  funext p
  have h : ∀ q, sideMap k i q = level (k + 1) (prismCoords k q).2 (face k i (prismCoords k q).1) :=
    fun q => rfl
  rw [Function.comp_apply, h, prismCoords_level]
  rfl

/-- **The two prisms over a simplex.**  The prism of cones and the triangulated prism differ by a
boundary and by the chains `prismDifference` on the sides. -/
theorem prismChain_succ (k : ℕ) : prismChain (k + 1) - standardPrism (k + 1) =
    bdry _ (k + 3) (prismDifference (k + 1)) -
      ∑ i : Fin (k + 2), ((-1 : ℤ) ^ (i : ℕ)) • map (sideMap k i) (k + 3) (prismDifference k) := by
  have hside : ∀ i : Fin (k + 2), map (sideMap k i) (k + 3) (prismDifference k) =
      coneDifference (fun l v => level (k + 1) 0 (bary l v)) (level (k + 1) 0) (level (k + 1) 1)
        (k + 1) (single (vertices (k + 1) ∘ i.succAbove) 1) := fun i => by
    rw [prismDifference, map_coneDifference _ _ _ (face k i) (sideMap k i)
      (fun l v => level (k + 1) 0 (bary l v)) (level (k + 1) 0) (level (k + 1) 1) ?_
      (sideMap_comp_level k i 0) (sideMap_comp_level k i 1), map_single]
    · congr 2
      funext j
      rw [Function.comp_apply, face_eq_affine]
      exact affine_vertex _ j
    · intro l v
      rw [← Function.comp_apply (f := sideMap k i), sideMap_comp_level, Function.comp_apply,
        face_eq_affine, affine_respects_bary]
  have h := bdry_coneDifference (fun l v => level (k + 1) 0 (bary l v)) (level (k + 1) 0)
    (level (k + 1) 1) (k + 1) (single (vertices (k + 1)) 1)
  rw [tuplePrism_single, bdry_single, map_sum] at h
  simp only [map_smul, ← hside] at h
  exact eq_sub_of_add_eq h.symm

end Published2.Links.Prism
