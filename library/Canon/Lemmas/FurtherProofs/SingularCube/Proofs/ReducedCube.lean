/-
The reduced cube of a marked diagram, from a cube with one more crossing.
-/
import Canon.InstantonFloer.ReducedSpectralSequence.Proofs.OfInputs
import Canon.Lemmas.FurtherProofs.SingularCube.FaceHomology
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialCube

/-!
# The signs of the reduced cube

Let groups and maps be given on `{0, 1, 2}^(n + 1)`, whose lines have no homology, over a marked
diagram with `n` crossings.  The first crossing joins the marked strand with a circle: where its
coordinate is `1`, the vertices have the homology of Khovanov's cube, and where it is `0`, that of
the reduced cube.  All this may hold up to signs of the edges.  Then the signs can be moved into the
isomorphisms at the vertices, and the face `{0} × {0, 1}^n` is a reduced cube.

## Main definitions

* `FurtherProofs.SingularCube.vertexHomology D ε v`: the homology of the vertex `(ε, v)`.
* `FurtherProofs.SingularCube.vertexMap D f ε v ε' u`: the map in homology of a pair of vertices.

## Main result

* `FurtherProofs.SingularCube.exists_reducedCube`: the reduced cube.
-/

open Diagram KhovanovB SingularInstanton Function Finset GaugeAnalysis

noncomputable section

namespace FurtherProofs.SingularCube

variable {P : PD} {p : P.mirror.Edge} {M : (Fin (P.numCrossings + 1) → Fin 3) → Type}
  [∀ v, AddCommGroup (M v)] {D : ∀ v, M v →+ M v} {f : ∀ v w, M v →+ M w}

/-- The homology of a vertex of the cube with one more crossing. -/
abbrev vertexHomology {n : ℕ} {M : (Fin (n + 1) → Fin 3) → Type} [∀ v, AddCommGroup (M v)]
    (D : ∀ v, M v →+ M v) (ε : Fin 2) (v : Fin n → Fin 2) : AddCommGrpCat :=
  homologyOfBoundary (D (raise (n + 1) (Fin.cons (α := fun _ => Fin 2) ε v)))

/-- The map in homology of a pair of vertices of the cube with one more crossing. -/
abbrev vertexMap {n : ℕ} {M : (Fin (n + 1) → Fin 3) → Type} [∀ v, AddCommGroup (M v)]
    (D : ∀ v, M v →+ M v) (f : ∀ v w, M v →+ M w) (ε : Fin 2) (v : Fin n → Fin 2) (ε' : Fin 2)
    (u : Fin n → Fin 2) : vertexHomology D ε v →+ vertexHomology D ε' u :=
  inducedHom _ _ (f (raise (n + 1) (Fin.cons (α := fun _ => Fin 2) ε v))
    (raise (n + 1) (Fin.cons (α := fun _ => Fin 2) ε' u)))

/-- The map of an edge on a function that vanishes where the marked circle has the label `x`. -/
theorem edgeMap_dite {v u : Fin P.numCrossings → Fin 2} (i : Fin P.numCrossings)
    (g : ReducedLabelling p v → ℤ) (y : P.mirror.Circle (mirrorState u) → Bool) :
    edgeMap v u i (fun x => if h : x (P.mirror.circleOf _ p) = false then g ⟨x, h⟩ else 0) y =
      ∑ x, g x *
        edgeIncidence mulCoeff comulCoeff P.mirror i (enhance ⟨v, x.1⟩) (enhance ⟨u, y⟩) := by
  let F (x : P.mirror.Circle (mirrorState v) → Bool) : ℤ :=
    (if h : x (P.mirror.circleOf _ p) = false then g ⟨x, h⟩ else 0) *
      edgeIncidence mulCoeff comulCoeff P.mirror i (enhance ⟨v, x⟩) (enhance ⟨u, y⟩)
  have h1 : ∑ x with x (P.mirror.circleOf (mirrorState v) p) = false, F x =
      ∑ x : ReducedLabelling p v, F x.1 := sum_subtype _ (by simp) F
  rw [sum_filter_of_ne fun x _ hx => by_contra fun h => hx (by simp only [F, dif_neg h, zero_mul])]
    at h1
  refine h1.trans (sum_congr rfl fun x _ => ?_)
  simp only [F, dif_pos x.2]

/-- **The reduced cube from a cube with one more crossing**, whose last face are the links with a
separate marked circle. -/
theorem exists_reducedCube
    (hD : ∀ v, f v v = (-1 : ℤ) ^ (∑ k, (v k : ℕ)) • D v) (hf : ∀ v w, ¬w ≤ v → f v w = 0)
    (hc : ∀ k : Fin (P.numCrossings + 1), IsComplexOn f (corner _ k ∪ corner _ (k + 1)))
    (hk : ∀ k : Fin (P.numCrossings + 1), ∀ v ∈ corner _ k, IsExactOn f (line k v))
    (φ : ∀ v, ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+ vertexHomology D 1 v)
    (φ' : ∀ v, (ReducedLabelling p v → ℤ) ≃+ vertexHomology D 0 v)
    (hφ : ∀ (u : Fin P.numCrossings → Fin 2) (i : Fin P.numCrossings), u i = 0 → ∃ ε : ℤˣ, ∀ g,
      vertexMap D f 1 (update u i 1) 1 u (φ _ g) = (ε : ℤ) • φ u (edgeMap _ u i g))
    (hμ : ∀ v, ∃ ε : ℤˣ, ∀ g, vertexMap D f 1 v 0 v (φ v g) = (ε : ℤ) • φ' v fun y => g y.1) :
    Nonempty (ReducedCube P p (homologyOfBoundary (D (consZero _ (Fin 3) fun _ => 2)))) := by
  obtain ⟨E⟩ := nonempty_homology_face_equiv hD hf hc hk
  let D₂ (v) := D (raise (P.numCrossings + 1) v)
  let f₂ (v w) := f (raise (P.numCrossings + 1) v) (raise (P.numCrossings + 1) w)
  have hD₂ (v) : f₂ v v = (-1 : ℤ) ^ (∑ k, (v k : ℕ)) • D₂ v := hD _
  have hf₂ (v w) (h : ¬w ≤ v) : f₂ v w = 0 := hf _ _ fun h' => h h'
  have hc₂ : IsComplexOn f₂ univ :=
    isComplexOn_raise hf (fun _ => mem_union_right _) (hc (Fin.last _))
  obtain ⟨φ₁, h₁, hφ₁⟩ := exists_forall_eq_edgeMap_of_anticommute (fun v u => vertexMap D f 1 v 1 u)
    (fun w u i j hij hi hj hw x =>
      homMap_add_homMap hD₂ hf₂ hc₂ (u := Fin.cons (α := fun _ => Fin 2) 1 u)
        ((Fin.succ_injective _).ne hij) hi hj (Fin.cons_update ..) (Fin.cons_update ..)
        (w := Fin.cons (α := fun _ => Fin 2) 1 w) (by rw [hw, Fin.cons_update]) x) φ hφ
  choose η hη using h₁
  choose τ hτ using hμ
  let s (v : Fin P.numCrossings → Fin 2) : ℤˣ := (-1) ^ (∑ k, (v k : ℕ))
  let φ₀ (v) : (ReducedLabelling p v → ℤ) ≃+ vertexHomology D 0 v :=
    (φ' v).trans (DistribMulAction.toAddEquiv _ (s v * η v * τ v))
  have hφ₀ (v) (g : (P.mirror.Circle (mirrorState v) → Bool) → ℤ) :
      φ₀ v (fun y => g y.1) = (s v : ℤ) • vertexMap D f 1 v 0 v (φ₁ v g) := by
    rw [hη, map_zsmul, hτ, smul_smul, smul_smul]
    rfl
  have hed (u : Fin P.numCrossings → Fin 2) (i) (hi : u i = 0)
      (g : (P.mirror.Circle (mirrorState (update u i 1)) → Bool) → ℤ) :
      (pairSign (update u i 1) u : ℤ) • vertexMap D f 0 (update u i 1) 0 u
        (φ₀ _ fun y => g y.1) = φ₀ u fun y => edgeMap _ u i g y.1 := by
    have h := homMap_add_homMap hD₂ hf₂ hc₂ (u := Fin.cons (α := fun _ => Fin 2) 0 u)
      (v := Fin.cons (α := fun _ => Fin 2) 1 u)
      (v' := Fin.cons (α := fun _ => Fin 2) 0 (update u i 1))
      (w := Fin.cons (α := fun _ => Fin 2) 1 (update u i 1)) (i := 0) (j := i.succ)
      (Fin.succ_ne_zero i).symm rfl hi (by rw [Fin.update_cons_zero]) (Fin.cons_update ..)
      (Fin.cons_update ..) (φ₁ _ g)
    have hs : s (update u i 1) = -s u := by
      simp only [s, sum_update_one hi, pow_succ, mul_neg, mul_one]
    have h' := eq_neg_of_add_eq_zero_right h
    rw [hφ₀, hφ₀, ← hφ₁ u i hi, map_zsmul, hs, Units.val_neg, neg_smul, smul_neg]
    rw [map_zsmul, smul_comm, ← smul_neg, ← smul_neg]
    exact congrArg (fun y => (s u : ℤ) • (pairSign (update u i 1) u : ℤ) • y)
      (neg_eq_iff_eq_neg.2 h')
  let D₀ (v) := D₂ (consZero _ (Fin 2) v)
  let f₀ (v u) := f₂ (consZero _ (Fin 2) v) (consZero _ (Fin 2) u)
  have hD₀ (v) : f₀ v v = (-1 : ℤ) ^ (∑ k, (v k : ℕ)) • D₀ v := by
    refine (hD₂ _).trans ?_
    rw [Fin.sum_univ_succ]
    simp [consZero, D₀]
  have hf₀ (v u : Fin P.numCrossings → Fin 2) (h : ¬u ≤ v) : f₀ v u = 0 :=
    hf₂ _ _ fun h' => h fun i => h' i.succ
  have hc₀ : IsComplexOn f₀ univ := isComplexOn_consZero hf₂ hc₂
  have hsm := signedMap_pairSign hD₀ hf₀
  exact ⟨{
    M := fun v => M (raise _ (consZero _ (Fin 2) v))
    D := D₀
    m := fun v u _ => (pairSign v u : ℤ) • f₀ v u
    ε := fun v u => (-1) ^ (∑ i ∈ differing v u, ∑ l ∈ Iio i, (u l : ℕ))
    isMetricOrientation := isMetricOrientation_sum
    isComplexOn := hsm.symm ▸ hc₀
    equiv := by
      rw [hsm]
      exact E
    φ := φ₀
    edge := fun u i hi g => by
      let g₀ (x : P.mirror.Circle (mirrorState (update u i 1)) → Bool) : ℤ :=
        if h : x (P.mirror.circleOf _ p) = false then g ⟨x, h⟩ else 0
      have hg (y) : g₀ y.1 = g y := dif_pos y.2
      have h1 := hed u i hi g₀
      simp only [hg, g₀, edgeMap_dite] at h1
      exact (inducedHom_smul (isChainHom_edge hD₀ hf₀ hc₀ hi) _ _).trans h1 }⟩

end FurtherProofs.SingularCube
