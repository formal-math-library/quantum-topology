import Canon.Lemmas.JonesRep.Joint
import Canon.PrincipalGraph.Dynkin
import Canon.Published.PathAlgebra.StringAlgebra

/-!
# The path model of the braid group and string algebras

The path model on `n` strands with all sectors at once, `JonesRep.JointAlg r n`, has for every
vertex of the line graph with vertices `1, …, r - 1` the matrices on the walks of `n` steps from the
vertex `1` to it. For `r ≥ 2` this is the string algebra `Published.PathAlgebra.StringAlgebra` of
level `n` of the Dynkin diagram `A_{r-1}`, and `JonesRep.jointSucc` is the map from one level to the
next. For `r ≤ 1` there is no walk and the path model is zero.

## Main definitions

* `Published.Links.StringAlgebra.walkEquiv`: edge paths are walks.
* `Published.Links.StringAlgebra.jointAlg`: the isomorphism of the two star algebras.

## Main results

* `Published.Links.StringAlgebra.jointSucc`: the isomorphisms respect the maps to the next level.
-/

open PointedGraph JonesRep

noncomputable section

namespace Published.Links.StringAlgebra

open Published.PathAlgebra (EdgePath StringAlgebra)

/-- The number of edges of the path `A_{m+1}` between two vertices. -/
theorem adj_eq {m : ℕ} (v w : Fin (m + 1)) : (dynkinTypeA (m + 1)).adj v w =
    if (v : ℕ) + 1 = w ∨ (w : ℕ) + 1 = v then 1 else 0 := by
  simp only [dynkinTypeA, ofSimpleGraph, SimpleGraph.adjMatrix_apply, SimpleGraph.fromRel_adj]
  refine if_congr ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩ rfl rfl
  rintro rfl
  omega

/-- The ends of an edge of the path `A_{m+1}` are neighbours. -/
theorem neighbours {m : ℕ} {v w : Fin (m + 1)} (i : Fin ((dynkinTypeA (m + 1)).adj v w)) :
    (v : ℕ) + 1 = w ∨ (w : ℕ) + 1 = v := by
  by_contra h
  exact (Fin.pos i).ne' ((adj_eq v w).trans (if_neg h))

/-- The edge between two neighbours of the path `A_{m+1}` is unique. -/
theorem subsingleton_edge {m : ℕ} (v w : Fin (m + 1)) :
    Subsingleton (Fin ((dynkinTypeA (m + 1)).adj v w)) := by
  rw [adj_eq]
  split_ifs <;> infer_instance

/-- The sequence of the vertices of an edge path on `A_{m+1}`, numbered from `1`. -/
def walk {m : ℕ} : (n : ℕ) → (v : Fin (m + 1)) → EdgePath (dynkinTypeA (m + 1)) n v →
    Path (m + 2) n v.succ
  | 0, v, p => ⟨fun _ => v.succ, by
      have hv : v = 0 := p.2
      subst hv
      exact ⟨rfl, rfl, fun _ => Nat.succ_ne_zero _, fun j => j.elim0⟩⟩
  | n + 1, w, p => ⟨Fin.snoc (α := fun _ => Fin (m + 2)) (walk n p.1.1 p.2).1 w.succ,
      isPath_snoc (walk n p.1.1 p.2).2 w.succ (Nat.succ_ne_zero _)
        ((neighbours p.1.2).imp (congrArg Nat.succ) (congrArg Nat.succ))⟩

/-- An edge path is determined by the sequence of its vertices. -/
theorem walk_injective {m : ℕ} :
    ∀ (n : ℕ) (v : Fin (m + 1)), Function.Injective (walk n v)
  | 0, _, _, _, _ => Subtype.ext rfl
  | n + 1, w, ⟨⟨a, i⟩, p⟩, ⟨⟨b, j⟩, q⟩, h => by
    have h1 := congrArg (Fin.init (α := fun _ => Fin (m + 2))) (congrArg Subtype.val h)
    simp only [walk, Fin.init_snoc] at h1
    obtain rfl : a = b := Fin.succ_injective _ <| Fin.ext <|
      (walk n a p).2.2.1.symm.trans ((congrArg Fin.val (congrFun h1 _)).trans (walk n b q).2.2.1)
    obtain rfl : p = q := walk_injective n a (Subtype.ext h1)
    rw [(subsingleton_edge a w).elim i j]

/-- Every walk on the line graph is the sequence of the vertices of an edge path. -/
theorem walk_surjective {m : ℕ} :
    ∀ (n : ℕ) (v : Fin (m + 1)), Function.Surjective (walk n v)
  | 0, v, q => ⟨⟨PUnit.unit, Fin.succ_injective _ <| Fin.ext <| q.2.2.1.symm.trans q.2.1⟩,
      Subtype.ext <| funext fun j => Fin.ext <| by
        rw [Fin.fin_one_eq_zero j]
        exact q.2.2.1.symm⟩
  | n + 1, w, q => by
    have h1 := q.2.2.2.2 (Fin.last n)
    have h2 : q.1 (Fin.last n).succ = w.succ := Fin.ext q.2.2.1
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq.2 fun h : q.1 (Fin.last n).castSucc = 0 =>
      q.2.2.2.1 (Fin.last n).castSucc (congrArg Fin.val h)
    have h3 := isPath_init q.2
    rw [h2, ← ha] at h1
    rw [← ha] at h3
    obtain ⟨p, hp⟩ := walk_surjective n a ⟨_, h3⟩
    have h4 : 0 < (dynkinTypeA (m + 1)).adj a w := by
      rw [adj_eq, if_pos]
      · exact one_pos
      · exact h1.imp Nat.succ.inj Nat.succ.inj
    refine ⟨⟨⟨a, ⟨0, h4⟩⟩, p⟩, Subtype.ext ?_⟩
    simp only [walk, hp]
    exact (congrArg (Fin.snoc (α := fun _ => Fin (m + 2)) (Fin.init q.1)) h2.symm).trans
      (Fin.snoc_init_self (α := fun _ => Fin (m + 2)) q.1)

/-- The edge paths on `A_{m+1}` are the walks of the path model. -/
def walkEquiv {m : ℕ} (n : ℕ) (v : Fin (m + 1)) :
    EdgePath (dynkinTypeA (m + 1)) n v ≃ Path (m + 2) n v.succ :=
  Equiv.ofBijective (walk n v) ⟨walk_injective n v, walk_surjective n v⟩

/-- No walk ends at the vertex `0`. -/
instance isEmpty_path (r n : ℕ) : IsEmpty (Path r n 0) :=
  Fintype.card_eq_zero_iff.1 (card_path_end_zero r n)

/-- **The path model is a string algebra.** For `r = m + 2` the algebra `JonesRep.JointAlg r n` of
the path model on `n` strands is isomorphic, as a star algebra, to the string algebra
`Published.PathAlgebra.StringAlgebra` of level `n` of the Dynkin diagram `A_{r-1}`: the coefficients
at two edge paths are those at the sequences of their vertices, where the vertices are numbered from
`1`. -/
def jointAlg (m n : ℕ) : JointAlg (m + 2) n ≃⋆ₐ[ℂ] StringAlgebra (dynkinTypeA (m + 1)) n where
  toFun M v := (M v.succ).submatrix (walkEquiv n v) (walkEquiv n v)
  invFun x := Fin.cons
    (α := fun ℓ : Fin (m + 2) => Matrix (Path (m + 2) n ℓ) (Path (m + 2) n ℓ) ℂ) 0 fun v =>
      (x v).submatrix (walkEquiv n v).symm (walkEquiv n v).symm
  left_inv M := by
    funext ℓ
    refine Fin.cases ?_ (fun v => ?_) ℓ
    · exact Subsingleton.elim (α := Matrix (Path (m + 2) n 0) (Path (m + 2) n 0) ℂ) _ _
    · exact (Matrix.reindex (walkEquiv n v) (walkEquiv n v)).apply_symm_apply (M v.succ)
  right_inv x := funext fun v =>
    (Matrix.reindex (walkEquiv n v) (walkEquiv n v)).symm_apply_apply (x v)
  map_mul' M N := funext fun v => (Matrix.submatrix_mul_equiv _ _ _ _ _).symm
  map_add' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

/-- The coefficients of the image. -/
theorem jointAlg_apply {m n : ℕ} (M : JointAlg (m + 2) n) (v : Fin (m + 1))
    (ξ η : EdgePath (dynkinTypeA (m + 1)) n v) :
    jointAlg m n M v ξ η = M v.succ (walk n v ξ) (walk n v η) :=
  rfl

section

variable {r n : ℕ} (M : JointAlg r n) {x : Fin r} (hx : (x : ℕ) ≠ 0)

/-- A walk followed by a step to the neighbour `x` of its end. -/
abbrev extend {a : ℕ} (q : Path r n a) (x : Fin r) (hx : (x : ℕ) ≠ 0)
    (h : a + 1 = x ∨ (x : ℕ) + 1 = a) : Path r (n + 1) x :=
  ⟨Fin.snoc (α := fun _ => Fin r) q.1 x, isPath_snoc q.2 x hx h⟩

/-- The place of a walk with a last step upwards in the decomposition by the last step. -/
theorem pathSuccEquiv_extend_pred (q : Path r n (x - 1)) (h) :
    pathSuccEquiv r n x (Nat.pos_of_ne_zero hx) x.2 (extend q x hx h) = Sum.inl q :=
  (Equiv.eq_symm_apply _).1 rfl

/-- The place of a walk with a last step downwards in the decomposition by the last step. -/
theorem pathSuccEquiv_extend_succ (q : Path r n (x + 1)) (h) :
    pathSuccEquiv r n x (Nat.pos_of_ne_zero hx) x.2 (extend q x hx h) = Sum.inr q :=
  (Equiv.eq_symm_apply _).1 rfl

/-- The entry of `jointSucc M` at two walks with the same vertex before the last one. -/
theorem jointSucc_extend_same {a : ℕ} (ha : a < r) (q q' : Path r n a) (h) (h') :
    jointSucc M x (extend q x hx h) (extend q' x hx h') = M ⟨a, ha⟩ q q' := by
  refine (congrFun (congrFun (jointSucc_apply M x (Nat.pos_of_ne_zero hx)) _) _).trans ?_
  refine (Matrix.submatrix_apply _ _ _ _ _).trans ?_
  rcases h with h | h
  · obtain rfl : a = x - 1 := by omega
    rw [pathSuccEquiv_extend_pred, pathSuccEquiv_extend_pred, Matrix.fromBlocks_apply₁₁,
      JointAlg.comp_of_lt M ha]
  · obtain rfl : a = x + 1 := by omega
    rw [pathSuccEquiv_extend_succ, pathSuccEquiv_extend_succ, Matrix.fromBlocks_apply₂₂,
      JointAlg.comp_of_lt M ha]

/-- The entry of `jointSucc M` at two walks with different vertices before the last one. -/
theorem jointSucc_extend_of_ne {a b : ℕ} (hab : a ≠ b) (q : Path r n a) (q' : Path r n b) (h)
    (h') : jointSucc M x (extend q x hx h) (extend q' x hx h') = 0 := by
  refine (congrFun (congrFun (jointSucc_apply M x (Nat.pos_of_ne_zero hx)) _) _).trans ?_
  refine (Matrix.submatrix_apply _ _ _ _ _).trans ?_
  rcases h with h | h <;> rcases h' with h' | h'
  · omega
  · obtain rfl : a = x - 1 := by omega
    obtain rfl : b = x + 1 := by omega
    rw [pathSuccEquiv_extend_pred, pathSuccEquiv_extend_succ, Matrix.fromBlocks_apply₁₂,
      Matrix.zero_apply]
  · obtain rfl : a = x + 1 := by omega
    obtain rfl : b = x - 1 := by omega
    rw [pathSuccEquiv_extend_succ, pathSuccEquiv_extend_pred, Matrix.fromBlocks_apply₂₁,
      Matrix.zero_apply]
  · omega

end

/-- For `r ≤ 1` the path model is zero. -/
theorem subsingleton_jointAlg {r : ℕ} (hr : r ≤ 1) (n : ℕ) : Subsingleton (JointAlg r n) := by
  refine ⟨fun M N => funext fun ℓ => ?_⟩
  obtain ⟨_ | ℓ, hℓ⟩ := ℓ
  · exact Subsingleton.elim (α := Matrix (Path r n 0) (Path r n 0) ℂ) _ _
  · omega

/-- **The two inclusions agree.** The isomorphisms `jointAlg` take `JonesRep.jointSucc`, by which a
matrix on walks of `n` steps acts on the first `n` of `n + 1` steps, to the inclusion
`Published.PathAlgebra.StringAlgebra.incl` of the string algebra of level `n` in that of level
`n + 1`. -/
theorem jointSucc {m n : ℕ} (M : JointAlg (m + 2) n) :
    jointAlg m (n + 1) (JonesRep.jointSucc M) =
      StringAlgebra.incl (dynkinTypeA (m + 1)) n (jointAlg m n M) := by
  funext w
  ext ⟨⟨a, i⟩, ξ⟩ ⟨⟨b, j⟩, η⟩
  have edge {a : Fin (m + 1)} (i : Fin ((dynkinTypeA (m + 1)).adj a w)) :
      (a.succ : ℕ) + 1 = w.succ ∨ (w.succ : ℕ) + 1 = a.succ :=
    (neighbours i).imp (congrArg Nat.succ) (congrArg Nat.succ)
  by_cases h : a = b
  · subst h
    obtain rfl : i = j := (subsingleton_edge a w).elim i j
    exact (jointSucc_extend_same M (x := w.succ) (Nat.succ_ne_zero _) a.succ.2 (walk n a ξ)
      (walk n a η) (edge i) (edge i)).trans
      (Matrix.blockDiagonal'_apply_eq
        (fun e : (Σ v : Fin (m + 1), Fin ((dynkinTypeA (m + 1)).adj v w)) => jointAlg m n M e.1)
        ⟨a, i⟩ ξ η).symm
  · exact (jointSucc_extend_of_ne M (x := w.succ) (Nat.succ_ne_zero _)
      (fun h' => h (Fin.ext (Nat.succ.inj h'))) (walk n a ξ) (walk n b η) (edge i)
      (edge j)).trans (Matrix.blockDiagonal'_apply_ne
        (fun e : (Σ v : Fin (m + 1), Fin ((dynkinTypeA (m + 1)).adj v w)) => jointAlg m n M e.1)
        (k := ⟨a, i⟩) (k' := ⟨b, j⟩) ξ η fun h' => h (congrArg Sigma.fst h')).symm

end Published.Links.StringAlgebra
