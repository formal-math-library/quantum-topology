import Canon.Lemmas.Subfactor.PathLevel
import Canon.Published.Subfactor.PathAlgebra

/-!
# The path model on the line graph as a tower of path algebras

The line graph with the vertices `1, …, r - 1` and one edge from `⋆` to the vertex `1` is a diagram
in the sense of `Published.Subfactor.MarkovDiagram`. Its path algebra of level `n` has the walks of
`n` steps from `1` as rows and columns. The matrices of `Subfactor.PathLevel` are indexed by all
sequences of `n + 1` vertices; those which respect the walks form an algebra, and restriction to the
walks is a surjective homomorphism from it to the path algebra.

## Main definitions

* `Published.Links.PathLevel.lineDiagram`: the line graph.
* `Published.Links.PathLevel.walkEquiv`: the paths of level `n` are the walks from `1`.
* `Published.Links.PathLevel.restrict`: the restriction of matrices to the walks.

## Main results

* `Published.Links.PathLevel.restrict_surjective`, `Published.Links.PathLevel.restrict_eq_zero_iff`:
  every element of the path algebra is a restriction, and the kernel consists of the matrices which
  vanish on the walks.
* `Published.Links.PathLevel.restrict_up`: the embeddings of the levels agree.
* `Published.Links.PathLevel.restrict_gen`, `Published.Links.PathLevel.restrict_proj`: the
  generators and the Jones projections agree.
* `Published.Links.PathLevel.wt_eq`: the weights agree.
* `Published.Links.PathLevel.ltr_eq_markovTrace`: the traces agree.
* `Published.Links.PathLevel.gen_apply_ne_zero`: off the walks the matrix of a generator need not
  vanish, and its entries there have no counterpart in the path algebra.
-/

namespace Published.Links.PathLevel

open JonesRep _root_.Subfactor.PathLevel Published.Subfactor Published.Subfactor.MarkovDiagram

variable {r n : ℕ}

/-! ### The line graph -/

/-- The line graph with the vertices `1, …, r - 1` and one edge from `⋆` to the vertex `1`. The
eigenvector has the value `sin (π v / r) / sin (π / r)` at `v`, and its eigenvalue is
`2 cos (π / r)`. -/
noncomputable def lineDiagram (r : ℕ) (hr : 3 ≤ r) : MarkovDiagram {v : Fin r // (v : ℕ) ≠ 0} where
  adj v w := if Adj w.1 v.1 then 1 else 0
  adj_comm v w := if_congr ⟨fun h => ⟨v.2, h.2.symm⟩, fun h => ⟨w.2, h.2.symm⟩⟩ rfl rfl
  side v := !(v.1 : ℕ).bodd
  side_ne v w h := by
    have h' : Adj w.1 v.1 := by simpa using h
    obtain h' | h' := h'.2 <;> simp [← h']
  dim v := if (v.1 : ℕ) = 1 then 1 else 0
  side_of_dim_ne_zero v h := by simp [show (v.1 : ℕ) = 1 by simpa using h]
  modulus := loop r
  weight v := weight r v.1 / weight r 1
  isPerronFrobenius := by
    refine ⟨loop_pos hr, fun v => ?_, fun v => ?_⟩
    · exact div_pos (weight_pos v.2 v.1.2) (weight_pos one_ne_zero (by omega))
    · rw [loop, ← mul_div_assoc, ← sum_adj_weight v.2 v.1.2, Finset.sum_div]
      refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun w hw => ?_)
        fun w => by simp [ite_div]
      have hw' : (w : ℕ) = 0 := by simpa using hw
      simp [Adj, hw']
  sum_dim_mul_weight := by
    rw [Finset.sum_eq_single ⟨⟨1, by omega⟩, one_ne_zero⟩]
    · simp [(weight_pos one_ne_zero (by omega : 1 < r)).ne']
    · intro v _ hv
      simp [show (v.1 : ℕ) ≠ 1 from fun h => hv (Subtype.ext (Fin.ext h))]
    · simp

variable {hr : 3 ≤ r}

/-- The ends of an edge are neighbours. -/
theorem adj_dart (e : (lineDiagram r hr).Dart) : Adj e.dst.1 e.src.1 := by
  by_contra h
  exact (e.index.pos.trans_eq (if_neg h)).false

/-- Two edges with the same ends are equal. -/
theorem dart_ext {e f : (lineDiagram r hr).Dart} (h : e.src = f.src) (h' : e.dst = f.dst) :
    e = f := by
  obtain ⟨s, t, k⟩ := e
  obtain ⟨s', t', l⟩ := f
  obtain rfl : s = s' := h
  obtain rfl : t = t' := h'
  have h₁ : (lineDiagram r hr).adj s t ≤ 1 := ite_le_one le_rfl zero_le_one
  exact congrArg _ (Fin.ext (by omega))

/-- The edge from `⋆` leads to the vertex `1`. -/
theorem val_first (x : Σ v, Fin ((lineDiagram r hr).dim v)) : (x.1.1 : ℕ) = 1 := by
  by_contra h
  exact (x.2.pos.trans_eq (if_neg h)).false

/-- There is only one edge from `⋆`. -/
theorem first_eq (x y : Σ v, Fin ((lineDiagram r hr).dim v)) : x = y := by
  have h : x.1 = y.1 := Subtype.ext (Fin.ext ((val_first x).trans (val_first y).symm))
  obtain ⟨v, k⟩ := x
  obtain ⟨w, l⟩ := y
  obtain rfl : v = w := h
  have h₁ : (lineDiagram r hr).dim v ≤ 1 := ite_le_one le_rfl zero_le_one
  exact congrArg _ (Fin.ext (by omega))

/-- The vertices of a path form a walk from the vertex `1`. -/
theorem isWalk_vertex (p : (lineDiagram r hr).LevelPath n) : IsWalk fun j => (p.vertex j).1 := by
  refine ⟨?_, rfl, fun j => (p.vertex j).2, fun j => ?_⟩
  · change ((p.vertex 0).1 : ℕ) = 1
    rw [p.vertex_zero, val_first]
  · change ((p.vertex j.castSucc).1 : ℕ) + 1 = (p.vertex j.succ).1 ∨
      ((p.vertex j.succ).1 : ℕ) + 1 = (p.vertex j.castSucc).1
    rw [← p.src_dart, ← p.dst_dart]
    exact (adj_dart (p.dart j)).2.symm

variable (hr) in
/-- The paths of level `n` are the walks of `n` steps from the vertex `1`: a path is sent to the
sequence of its vertices. -/
noncomputable def walkEquiv :
    (lineDiagram r hr).LevelPath n ≃ {p : Fin (n + 1) → Fin r // IsWalk p} where
  toFun p := ⟨fun j => (p.vertex j).1, isWalk_vertex p⟩
  invFun q :=
    { first := ⟨⟨q.1 0, q.2.2.2.1 0⟩, ⟨0, one_pos.trans_eq (if_pos q.2.1).symm⟩⟩
      vertex j := ⟨q.1 j, q.2.2.2.1 j⟩
      dart i := ⟨⟨q.1 i.castSucc, q.2.2.2.1 _⟩, ⟨q.1 i.succ, q.2.2.2.1 _⟩,
        ⟨0, one_pos.trans_eq (if_pos (q.2.adj_succ i.2)).symm⟩⟩
      vertex_zero := rfl
      src_dart _ := rfl
      dst_dart _ := rfl }
  left_inv p := LevelPath.ext_dart (first_eq _ _) fun i =>
    dart_ext (p.src_dart i).symm (p.dst_dart i).symm
  right_inv _ := rfl

/-! ### The restriction to the walks -/

variable (r n) in
/-- The matrices of level `n` which respect the walks. -/
def walkAlgebra : StarSubalgebra ℂ (Level r n) where
  carrier := {x | IsGood x}
  mul_mem' := IsGood.mul
  add_mem' := IsGood.add
  algebraMap_mem' := isGood_algebraMap
  star_mem' := IsGood.star

/-- The sequence of the vertices of a path determines the path. -/
theorem walkEquiv_val_injective :
    Function.Injective fun p : (lineDiagram r hr).LevelPath n => (walkEquiv hr p).1 :=
  Subtype.val_injective.comp (walkEquiv hr).injective

/-- A sum over all sequences of vertices whose terms vanish off the walks is a sum over the
paths. -/
theorem sum_walkEquiv {f : (Fin (n + 1) → Fin r) → ℂ} (hf : ∀ q, ¬IsWalk q → f q = 0) :
    ∑ p : (lineDiagram r hr).LevelPath n, f (walkEquiv hr p).1 = ∑ q, f q :=
  Fintype.sum_of_injective _ walkEquiv_val_injective _ _
    (fun q hq => hf q fun h => hq ⟨(walkEquiv hr).symm ⟨q, h⟩, by simp⟩) fun _ => rfl

variable (hr) in
/-- The restriction of the matrices which respect the walks to the walks. -/
noncomputable def restrict : walkAlgebra r n →⋆ₐ[ℂ] (lineDiagram r hr).pathAlgebra n where
  toFun x := ⟨x.1.submatrix (fun p => (walkEquiv hr p).1) fun p => (walkEquiv hr p).1,
    fun p q h => by
      by_contra h'
      exact h (Subtype.ext (x.2.last_eq h' (walkEquiv hr p).2).symm)⟩
  map_one' := Subtype.ext (Matrix.submatrix_one _ walkEquiv_val_injective)
  map_mul' x y := Subtype.ext <| Matrix.ext fun p q => (sum_walkEquiv fun s hs => by
    by_contra h
    exact hs ((x.2.isWalk_iff (left_ne_zero_of_mul h)).1 (walkEquiv hr p).2)).symm
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' c := Subtype.ext <| Matrix.ext fun p q => by
    simp [Matrix.algebraMap_matrix_apply, walkEquiv_val_injective.eq_iff]
  map_star' _ := rfl

/-- The entries of a restriction. -/
theorem restrict_apply (x : walkAlgebra r n) (p q : (lineDiagram r hr).LevelPath n) :
    (restrict hr x).1 p q = x.1 (walkEquiv hr p).1 (walkEquiv hr q).1 := rfl

/-- Every element of the path algebra is the restriction of a matrix which respects the walks. -/
theorem restrict_surjective : Function.Surjective (restrict hr (n := n)) := by
  intro y
  refine ⟨⟨fun p q => if h : IsWalk p ∧ IsWalk q then
    y.1 ((walkEquiv hr).symm ⟨p, h.1⟩) ((walkEquiv hr).symm ⟨q, h.2⟩) else 0,
    fun p q h ℓ => ?_⟩, Subtype.ext <| Matrix.ext fun p q => ?_⟩
  · have hpq : IsWalk p ∧ IsWalk q := by
      by_contra hpq
      exact h (dif_neg hpq)
    have hl : p (Fin.last n) = q (Fin.last n) := by
      by_contra hl
      exact h ((dif_pos hpq).trans (y.2 _ _ fun h' => hl (congrArg Subtype.val h')))
    rw [isPath_iff, isPath_iff, hl, and_congr_left_iff]
    exact fun _ => iff_of_true hpq.1 hpq.2
  · rw [restrict_apply]
    simp [(walkEquiv hr p).2, (walkEquiv hr q).2]

/-- A matrix which respects the walks restricts to zero exactly when it vanishes on the walks. -/
theorem restrict_eq_zero_iff {x : walkAlgebra r n} : restrict hr x = 0 ↔ NullOn x.1 := by
  refine ⟨fun h p q hq => ?_,
    fun h => Subtype.ext <| Matrix.ext fun p q => h _ _ (walkEquiv hr q).2⟩
  by_contra hpq
  have hp := (x.2.isWalk_iff hpq).2 hq
  refine hpq ?_
  have := restrict_apply (hr := hr) x ((walkEquiv hr).symm ⟨p, hp⟩) ((walkEquiv hr).symm ⟨q, hq⟩)
  simpa [h] using this.symm

/-- The embedding of a level in the next one preserves the matrices which respect the walks. -/
theorem isGood_up {x : Level r n} (hx : IsGood x) : IsGood (up x) := by
  intro p q h ℓ
  rw [up_apply] at h
  obtain ⟨hl, h⟩ := ite_ne_right_iff.1 h
  rw [isPath_iff, isPath_iff, hl, and_congr_left_iff]
  intro _
  rw [← Fin.snoc_init_self (α := fun _ => Fin r) p, ← Fin.snoc_init_self (α := fun _ => Fin r) q,
    isWalk_snoc, isWalk_snoc, ← hx.isWalk_iff h, hl, and_congr_right_iff]
  intro hp
  rw [hx.last_eq h hp]

/-- **The embeddings of the levels agree.** The embedding `Subfactor.PathLevel.up` restricts to the
inclusion `Published.Subfactor.MarkovDiagram.inclusion` of the path algebras. -/
theorem restrict_up (x : walkAlgebra r n) :
    restrict hr ⟨up x.1, isGood_up x.2⟩ = (lineDiagram r hr).inclusion n (restrict hr x) := by
  refine Subtype.ext <| Matrix.ext fun p q => ?_
  change up x.1 _ _ = (lineDiagram r hr).extendMatrix n _ p q
  rw [up_apply, extendMatrix]
  by_cases h : p.dart (Fin.last n) = q.dart (Fin.last n)
  · rw [if_pos h, if_pos]
    · rfl
    · change (p.vertex (Fin.last n).succ).1 = (q.vertex (Fin.last n).succ).1
      rw [← p.dst_dart, ← q.dst_dart, h]
  · rw [if_neg h, ite_eq_right_iff]
    intro hl
    by_contra hx
    refine h (dart_ext ?_ ?_)
    · rw [p.src_dart, q.src_dart]
      exact Subtype.ext (x.2.last_eq hx (isWalk_vertex p.init)).symm
    · rw [p.dst_dart, q.dst_dart]
      exact Subtype.ext hl

/-! ### The generators -/

/-- Two paths enter the generator at the steps `i` and `i + 1` exactly when they visit the same
vertices except after the step `i`, and are at one vertex before and after these steps. -/
theorem related_iff (i : Fin (n + 1)) (p q : (lineDiagram r hr).LevelPath (n + 2)) :
    LevelPath.Related i p q ↔
      (∀ j : Fin (n + 3), (j : ℕ) ≠ i + 1 → p.vertex j = q.vertex j) ∧
        q.vertex i.castSucc.castSucc = q.vertex i.succ.succ := by
  have turn (s : (lineDiagram r hr).LevelPath (n + 2)) :
      s.dart i.succ = (s.dart i.castSucc).rev ↔
        s.vertex i.castSucc.castSucc = s.vertex i.succ.succ := by
    rw [← s.src_dart, ← s.dst_dart]
    refine ⟨fun h => by rw [h]; rfl, fun h => dart_ext ?_ h.symm⟩
    change _ = (s.dart i.castSucc).dst
    rw [s.src_dart, s.dst_dart]
    rfl
  constructor
  · intro h
    exact ⟨fun j hj => h.vertex_eq fun e => hj (by simp [e]), (turn q).1 h.2.2.2⟩
  · rintro ⟨h, hq⟩
    refine ⟨first_eq _ _, fun j h₀ h₁ => dart_ext ?_ ?_, (turn p).2 ?_, (turn q).2 hq⟩
    · rw [p.src_dart, q.src_dart]
      exact h _ fun e => h₁ (Fin.ext (by simpa using e))
    · rw [p.dst_dart, q.dst_dart]
      exact h _ fun e => h₀ (Fin.ext (by simpa using e))
    · rw [h _ (by simp), h _ (by simp), hq]

/-- **The generators agree.** The matrix `Subfactor.PathLevel.gen`, which respects the walks,
restricts to `Published.Subfactor.MarkovDiagram.generator`. These are all the generators of a level:
for other indices the matrix is zero. -/
theorem restrict_gen (i : Fin (n + 1)) :
    restrict hr ⟨gen r (n + 2) i, isGood_gen i⟩ = (lineDiagram r hr).generator n i := by
  refine Subtype.ext <| Matrix.ext fun p q => ?_
  change gen r (n + 2) i _ _ = _
  rw [gen_of_le (by omega), Matrix.map_apply, bigTL_apply]
  by_cases h : LevelPath.Related i p q
  · refine Eq.trans (congrArg _ ?_) (if_pos h).symm
    obtain ⟨h₁, h₂⟩ := (related_iff i p q).1 h
    have h₀ : p.vertex i.castSucc.castSucc = q.vertex i.castSucc.castSucc := h₁ _ (by simp)
    have hp := adj_dart (p.dart i.castSucc)
    have hq := adj_dart (q.dart i.castSucc)
    rw [p.src_dart, p.dst_dart, h₀] at hp
    rw [q.src_dart, q.dst_dart] at hq
    rw [p.src_dart, p.dst_dart, q.dst_dart, h₀]
    refine (if_pos fun j hj => congrArg Subtype.val (h₁ j hj)).trans <|
      (if_pos ⟨congrArg (fun v => (v.1 : ℕ)) h₂, hp, hq⟩).trans ?_
    have hw : 0 < weight r 1 := weight_pos one_ne_zero (by omega)
    change _ = √(weight r (p.vertex _).1 / weight r 1 * (weight r (q.vertex _).1 / weight r 1)) /
      (weight r (q.vertex _).1 / weight r 1)
    rw [div_mul_div_comm, Real.sqrt_div' _ (mul_self_nonneg _), Real.sqrt_mul_self hw.le,
      div_div_div_cancel_right₀ hw.ne']
    rfl
  · refine Eq.trans ?_ (if_neg h).symm
    rw [← Complex.ofReal_zero]
    congr 1
    rw [ite_eq_right_iff]
    intro h₁
    refine if_neg fun h₂ => h ((related_iff i p q).2 ⟨fun j hj => Subtype.ext (h₁ j hj), ?_⟩)
    exact Subtype.ext (Fin.ext h₂.1)

/-- **The Jones projections agree.** The matrix `Subfactor.PathLevel.proj` restricts to
`Published.Subfactor.MarkovDiagram.jonesProjection`. -/
theorem restrict_proj (i : Fin (n + 1)) :
    restrict hr ⟨proj r (n + 2) i, isGood_proj i⟩ = (lineDiagram r hr).jonesProjection n i := by
  rw [jonesProjection, ← restrict_gen, ← map_smul]
  rfl

/-- Off the walks the matrix of a generator need not vanish: at the vertices `2, 1, 2`, which do not
form a walk from `1`, the generator of the second level has a nonzero diagonal entry. -/
theorem gen_apply_ne_zero (hr : 3 ≤ r) : ∃ p, ¬IsWalk p ∧ gen r 2 0 p p ≠ 0 := by
  refine ⟨![⟨2, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩], fun h => by simpa using h.1, ?_⟩
  rw [gen_of_le le_rfl, Matrix.map_apply, bigTL_apply, if_pos fun _ _ => rfl,
    Complex.ofReal_ne_zero]
  have h₁ : 0 < weight r 1 := weight_pos one_ne_zero (by omega)
  have h₂ : 0 < weight r 2 := weight_pos two_ne_zero (by omega)
  refine (if_pos ⟨rfl, ⟨one_ne_zero, .inl rfl⟩, one_ne_zero, .inl rfl⟩).trans_ne ?_
  exact (div_pos (Real.sqrt_pos.2 (mul_pos h₁ h₁)) h₂).ne'

/-! ### The traces -/

/-- **The weights agree.** The weight `Subfactor.PathLevel.wt` of a sequence of vertices is
`Published.Subfactor.MarkovDiagram.pathWeight` if the sequence is a walk from `1`, and zero if it is
not. -/
theorem wt_eq (hr : 3 ≤ r) (q : Fin (n + 1) → Fin r) :
    wt r n q = if h : IsWalk q then pathWeight ((walkEquiv hr).symm ⟨q, h⟩) else 0 := by
  split_ifs with h
  · refine (if_pos h).trans ?_
    change _ = weight r (q (Fin.last n)) / weight r 1 / loop r ^ n
    rw [div_div, mul_comm]
  · exact if_neg h

/-- **The traces agree.** The trace `Subfactor.PathLevel.ltr` of a matrix is the trace
`Published.Subfactor.MarkovDiagram.markovTrace` of every element of the path algebra with the same
diagonal entries at the walks. -/
theorem ltr_eq_markovTrace {x : Level r n} {y : (lineDiagram r hr).pathAlgebra n}
    (h : ∀ p, x (walkEquiv hr p).1 (walkEquiv hr p).1 = y.1 p p) :
    ltr r n x = (lineDiagram r hr).markovTrace n y := by
  rw [ltr, ← sum_walkEquiv (hr := hr)]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [h, wt_eq hr, dif_pos (walkEquiv hr p).2, Subtype.coe_eta, Equiv.symm_apply_apply]
  · intro q hq
    rw [wt_of_not_isWalk hq, Complex.ofReal_zero, zero_mul]

/-- The trace of a matrix which respects the walks is the trace of its restriction. -/
theorem markovTrace_restrict (x : walkAlgebra r n) :
    (lineDiagram r hr).markovTrace n (restrict hr x) = ltr r n x.1 :=
  (ltr_eq_markovTrace fun _ => rfl).symm

end Published.Links.PathLevel
