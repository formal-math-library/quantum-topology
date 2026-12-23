import Canon.Lemmas.HigherFusion.WalkerWang.Double.Curves

/-!
# The transfer of a string in the doubled graph

A selected curve passes in the doubled graph the copies of the vertices that it passes in the
graph, so the states of its vertices correspond, and every step of the end has the same matrix.

## Main definitions

* `HigherFusion.WalkerWang.frontVertexEquiv`: the vertices of a selected curve and their copies.
* `HigherFusion.WalkerWang.frontStateEquiv`: the states on which the steps act.

## Main results

* `HigherFusion.WalkerWang.transferMatrix_doubledCurves`: the transfer matrix is the old one.
-/

open CombinatorialMapB FusionTheory LatticeConjectures

-- the states and junctions on which the steps act need a larger search for instances
set_option synthInstance.maxSize 1024

namespace HigherFusion.WalkerWang

universe u

/-- A product of reindexed matrices is the reindexed product. -/
theorem reverse_prod_map_submatrix {n m α R : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] [CommSemiring R] (e : m ≃ n) (f : α → Matrix n n R) :
    ∀ l : List α, (l.map fun a => (f a).submatrix e e).reverse.prod =
      (l.map f).reverse.prod.submatrix e e
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      reverse_prod_map_submatrix e f l, Matrix.submatrix_mul_equiv]

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [DecidableEq V] [DecidableEq E] {Γ : CombinatorialMapB D V E F} {P : Type*}
  {L : PlaquetteCurves Γ P} {Pr : P → Prop} {b : {dir : E → D // Γ.IsBranching dir}}
  {U : Finset V} (hU : ∀ r, Pr r → L.plaquetteVertices r ⊆ U) (T : FusionTheory M)
  (B : T.Braiding)
include hU

omit [DecidableEq E] in
/-- A selected curve passes the copies of its vertices, none of the mirror. -/
theorem mem_plaquetteVertices_doubledCurves (r : {r // Pr r}) (w : V × Bool) :
    w ∈ (doubledCurves b hU).plaquetteVertices r ↔
      w.1 ∈ L.plaquetteVertices r.1 ∧ w.2 = false := by
  simp only [PlaquetteCurves.plaquetteVertices, List.mem_toFinset, List.mem_map,
    ← map_loop_doubledCurves (b := b) hU r, exists_exists_and_eq_and]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [(doubledPoint_spec hU x).1]
    exact ⟨⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨⟨x, hx, hv⟩, hs⟩
    refine ⟨x, hx, ?_⟩
    rw [(doubledPoint_spec hU x).1]
    exact Prod.ext hv hs.symm

/-- The copy of a vertex of a selected curve. -/
def frontVertexEquiv (r : {r // Pr r}) :
    L.plaquetteVertices r.1 ≃ (doubledCurves b hU).plaquetteVertices r where
  toFun v := ⟨(v.1, false), (mem_plaquetteVertices_doubledCurves hU r _).2 ⟨v.2, rfl⟩⟩
  invFun w := ⟨w.1.1, ((mem_plaquetteVertices_doubledCurves hU r _).1 w.2).1⟩
  left_inv _ := rfl
  right_inv w := Subtype.ext
    (Prod.ext rfl ((mem_plaquetteVertices_doubledCurves hU r _).1 w.2).2.symm)

variable (b) in
/-- The states of the vertices and junctions on which the steps of a selected curve act. -/
def frontStateEquiv (r : {r // Pr r}) :
    ((doubledCurves b hU).plaquetteVertices r → Σ a b c, T.V a b c) ×
        ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ≃
      (L.plaquetteVertices r.1 → Σ a b c, T.V a b c) ×
        ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :=
  Equiv.prodCongr (Equiv.arrowCongr (frontVertexEquiv hU r).symm (Equiv.refl _)) (Equiv.refl _)

omit [DecidableEq E] in
/-- A reindexed state reads the copy of its vertex. -/
theorem frontStateEquiv_apply (r : {r // Pr r})
    (X : ((doubledCurves b hU).plaquetteVertices r → Σ a b c, T.V a b c) ×
      ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))) :
    frontStateEquiv b hU T r X = (fun v => X.1 (frontVertexEquiv hU r v), X.2) :=
  rfl

omit [DecidableEq E] hU in
/-- A slide in the copy of the graph. -/
theorem slideMatrix_front (hΓ : Γ.IsTrivalent) (s : M) (d : D) :
    T.slideMatrix (doubled b U hΓ) (doubledBranching b U hΓ) s (d, false) =
      T.slideMatrix Γ b s d := by
  have ho : (doubledBranching b U hΓ).1 ((doubled b U hΓ).edge (d, false)) = (d, false) ↔
      b.1 (Γ.edge d) = d :=
    (doubleDir_doubleEdge_eq_iff d false).trans (by simp [Xor])
  simp only [slideMatrix, show (doubled b U hΓ).rot (d, false) = (Γ.rot d, false) from rfl,
    doubled_isRoot_iff, ho]

omit [DecidableEq E] hU in
/-- A swing in the copy of the graph. -/
theorem crossMatrix_front (hΓ : Γ.IsTrivalent) (s : M) (d : D) (top back : Bool) :
    T.crossMatrix B (doubled b U hΓ) (doubledBranching b U hΓ) s (d, false) top back =
      T.crossMatrix B Γ b s d top back := by
  have ho : (doubledBranching b U hΓ).1 ((doubled b U hΓ).edge (d, false)) = (d, false) ↔
      b.1 (Γ.edge d) = d :=
    (doubleDir_doubleEdge_eq_iff d false).trans (by simp [Xor])
  simp only [crossMatrix, ho]

omit [DecidableEq E] in
/-- A step of the end in the copy of the graph has the old matrix. -/
theorem stepMatrix_doubledCurves (r : {r // Pr r}) (s : M) (σ : LoopStep D) :
    (doubledCurves b hU).stepMatrix T B (doubledBranching b U L.trivalent) r s (frontStep σ) =
      (L.stepMatrix T B b r.1 s σ).submatrix (frontStateEquiv b hU T r)
        (frontStateEquiv b hU T r) := by
  ext X' X
  rw [Matrix.submatrix_apply, frontStateEquiv_apply, frontStateEquiv_apply]
  have h1 : X'.1 = X.1 ↔ (fun v => X'.1 (frontVertexEquiv hU r v)) =
      fun v => X.1 (frontVertexEquiv hU r v) :=
    ⟨fun h => by rw [h], fun h => funext ((frontVertexEquiv hU r).surjective.forall.2
      (congrFun h))⟩
  rcases σ with (d | ⟨d, top, back⟩) | top | ⟨down, above⟩
  · simp only [frontStep, Sum.map_inl, PlaquetteCurves.stepMatrix, Matrix.of_apply,
      slideMatrix_front]
    by_cases hd : Γ.vert d ∈ L.plaquetteVertices r.1
    · rw [dif_pos hd]
      refine (dif_pos ((mem_plaquetteVertices_doubledCurves hU r
        (Γ.vert d, false)).2 ⟨hd, rfl⟩)).trans ?_
      refine if_congr (and_congr_left fun _ => ?_) rfl rfl
      refine (frontVertexEquiv hU r).surjective.forall.trans (forall_congr' fun v => ?_)
      rw [show (⟨(doubled b U L.trivalent).vert (d, false), _⟩ :
        (doubledCurves b hU).plaquetteVertices r) = frontVertexEquiv hU r ⟨Γ.vert d, hd⟩
          from rfl,
        (frontVertexEquiv hU r).injective.ne_iff]
    · rw [dif_neg hd]
      exact dif_neg fun h =>
        hd ((mem_plaquetteVertices_doubledCurves hU r (Γ.vert d, false)).1 h).1
  · simp only [frontStep, Sum.map_inl, Sum.map_inr, PlaquetteCurves.stepMatrix, Matrix.of_apply,
      crossMatrix_front]
    exact if_congr (and_congr_left fun _ => h1) rfl rfl
  · simp only [frontStep, Sum.map_inr, id_eq, PlaquetteCurves.stepMatrix, Matrix.smul_apply,
      Matrix.one_apply]
    exact congrArg _ (if_congr ((frontStateEquiv b hU T r).injective.eq_iff (a := X')).symm rfl rfl)
  · simp only [frontStep, Sum.map_inr, id_eq, PlaquetteCurves.stepMatrix, Matrix.of_apply]
    exact if_congr h1 rfl rfl

/-- **The transfer matrix of a selected curve is the old one.** -/
theorem transferMatrix_doubledCurves (r : {r // Pr r}) (s : M) :
    (doubledCurves b hU).transferMatrix T B (doubledBranching b U L.trivalent) r s =
      (L.transferMatrix T B b r.1 s).submatrix (frontStateEquiv b hU T r)
        (frontStateEquiv b hU T r) := by
  rw [PlaquetteCurves.transferMatrix, PlaquetteCurves.transferMatrix, loopSteps_doubledCurves,
    List.map_map, ← reverse_prod_map_submatrix]
  simp only [Function.comp_def, stepMatrix_doubledCurves]

end HigherFusion.WalkerWang
