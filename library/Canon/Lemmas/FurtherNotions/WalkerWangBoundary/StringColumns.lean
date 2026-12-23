/-
Orthonormal columns of the transfer matrix of a string.
-/
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.StringMatrix

/-!
# The columns of the transfer matrix of a string

The matrix of a visit has orthonormal columns at the states and junctions that fit together. Every
non-zero entry leads to a state and a junction that fit at the next visit, so the product of the
matrices of successive visits has orthonormal columns too.

## Main definitions

* `FurtherNotions.WalkerWang.MeetsColumns`: a list of matrices meets orthonormal columns alone.

## Main results

* `FurtherNotions.WalkerWang.conjTranspose_mul_prod_liftAt`: their product has orthonormal columns.
* `FurtherNotions.WalkerWang.conjTranspose_mul_stringTransfer`: the columns of a string.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherNotions.WalkerWang

open CombinatorialMapB FusionTheory Matrix

universe u

section Abstract

variable {ι S J : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Fintype J]
  [DecidableEq J]

/-- Along the matrices `l`, each acting on one member of the family `X` and the index `j`, every
matrix has an orthonormal column at the member and the index that it meets. -/
def MeetsColumns (X : ι → S) : J → List (ι × Matrix (S × J) (S × J) ℂ) → Prop
  | _, [] => True
  | j, K :: l => (∀ y, (K.2ᴴ * K.2) (X K.1, j) y = if (X K.1, j) = y then 1 else 0) ∧
      ∀ y' j', K.2 (y', j') (X K.1, j) ≠ 0 → MeetsColumns X j' l

omit [Fintype ι] [DecidableEq ι] in
/-- The condition on the columns concerns the members at which the matrices act. -/
theorem MeetsColumns.congr : ∀ {l : List (ι × Matrix (S × J) (S × J) ℂ)} {X X' : ι → S} {j : J},
    (∀ K ∈ l, X K.1 = X' K.1) → MeetsColumns X j l → MeetsColumns X' j l
  | [], _, _, _, _, _ => trivial
  | K :: l, X, X', j, h, hj => by
    have h0 := h K (List.mem_cons_self ..)
    refine ⟨h0 ▸ hj.1, fun y' j' hne => ?_⟩
    exact MeetsColumns.congr (fun K' hK' => h K' (List.mem_cons_of_mem _ hK'))
      (hj.2 y' j' (h0 ▸ hne))

/-- A product of matrices at different members has an orthonormal column where each of them meets
one. -/
theorem conjTranspose_mul_prod_liftAt : ∀ {l : List (ι × Matrix (S × J) (S × J) ℂ)},
    (l.map Prod.fst).Nodup → ∀ {X : ι → S} {j : J}, MeetsColumns X j l → ∀ y,
      (((l.map fun K => liftAt K.1 K.2).reverse.prod)ᴴ *
        (l.map fun K => liftAt K.1 K.2).reverse.prod) (X, j) y = if (X, j) = y then 1 else 0
  | [], _, X, j, _, y => by simp [Matrix.one_apply]
  | K :: l, hl, X, j, hj, y => by
    rw [List.map_cons, List.nodup_cons] at hl
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (liftAt K.1 K.2)]
    have hlift : ((liftAt K.1 K.2)ᴴ * liftAt K.1 K.2) (X, j) y = if (X, j) = y then 1 else 0 := by
      have hstar : (liftAt K.1 K.2)ᴴ = liftAt K.1 (K.2ᴴ) := by
        ext ⟨X', j'⟩ ⟨X, j⟩
        simp only [conjTranspose_apply, liftAt, Matrix.of_apply, apply_ite star, star_zero]
        exact if_congr ⟨fun h u hu => (h u hu).symm, fun h u hu => (h u hu).symm⟩ rfl rfl
      rw [hstar, ← liftAt_mul, liftAt, Matrix.of_apply, hj.1]
      obtain ⟨Y, k⟩ := y
      simp only [Prod.mk.injEq]
      split_ifs with h1 h2 h3 h3
      · rfl
      · exact absurd ⟨funext fun u => if hu : u = K.1 then hu ▸ h2.1 else h1 u hu, h2.2⟩ h3
      · exact absurd ⟨congrFun h3.1 _, h3.2⟩ h2
      · rfl
      · exact absurd (fun u _ => congrFun (‹X = Y ∧ j = k›).1 u) h1
      · rfl
    rw [← hlift, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun Z _ => ?_
    by_cases hZ : liftAt K.1 K.2 Z (X, j) = 0
    · simp [conjTranspose_apply, hZ]
    have hZ' : (∀ u, u ≠ K.1 → Z.1 u = X u) ∧ K.2 (Z.1 K.1, Z.2) (X K.1, j) ≠ 0 := by
      rw [liftAt, Matrix.of_apply] at hZ
      split_ifs at hZ with h
      · exact ⟨h, hZ⟩
      · exact absurd rfl hZ
    rw [Matrix.mul_apply]
    have hcol := conjTranspose_mul_prod_liftAt hl.2
      ((hj.2 _ _ hZ'.2).congr fun K' hK' => (hZ'.1 K'.1 fun h => hl.1 (h ▸
        List.mem_map_of_mem hK')).symm)
    simp [hcol]

end Abstract

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {B : T.Braiding} {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} {L : Γ.PlaquetteSystem P} {p : P} {m : ℕ}

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The transfer matrix of a string has an orthonormal column at the states of a configuration and
each junction that shows the label of the first edge. -/
theorem conjTranspose_mul_stringTransfer (hm : m < L.visitCount p) {s : M}
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} {X : stringVertices L p m → Σ a b c, T.V a b c}
    (hX : AreStates b L p m c X) {ψ : Σ a b c, T.V a b c} (hs : ψ.1 = s)
    (hψ : T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)) =
      junctionOld (entryAlong Γ b L (L.start p)) ψ) (y) :
    ((stringTransfer B b L p m s)ᴴ * stringTransfer B b L p m s) (X, ψ) y =
      if (X, ψ) = y then 1 else 0 := by
  have hw := bijective_stringVertices hm
  let w : Fin m → stringVertices L p m := fun i => ⟨_, vert_mem_stringVertices i.isLt⟩
  let l : List (stringVertices L p m × Matrix ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c))
      ((Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) ℂ) :=
    List.ofFn fun i : Fin m => (w i, T.visitMatrix B Γ b L s (L.entryPoint p i))
  have hl : stringTransfer B b L p m s = (l.map fun K => liftAt K.1 K.2).reverse.prod := by
    rw [stringTransfer, List.map_ofFn]
    rfl
  have hnd : (l.map Prod.fst).Nodup := by
    rw [List.map_ofFn]
    exact List.nodup_ofFn.2 hw.1
  have hmeet : ∀ n k (hk : k + n = m) (j : Σ a b c, T.V a b c), j.1 = s →
      T.dartLabel Γ c (b.1 (Γ.edge (L.entryPoint p k).1)) =
        junctionOld (entryAlong Γ b L (L.entryPoint p k)) j →
      MeetsColumns X j (List.ofFn fun i : Fin n => (w ⟨k + i, by omega⟩,
        T.visitMatrix B Γ b L s (L.entryPoint p (k + i)))) := by
    intro n
    induction n with
    | zero => exact fun _ _ _ _ _ => trivial
    | succ n ih =>
      intro k hk j hj hlab
      rw [List.ofFn_succ]
      have hx := L.entryPoint_mem_loop p k
      have hx0 := L.entryPoint_side p k
      have hlab' : ∀ d, Γ.vert d = Γ.vert (L.entryPoint p k).1 →
          stateLabel Γ b.1 (X (w ⟨k, by omega⟩)) d = T.dartLabel Γ c (b.1 (Γ.edge d)) :=
        fun d hd => congrFun (congrArg Prod.fst (hX (w ⟨k, by omega⟩))) ⟨d, hd⟩
      refine ⟨fun y => ?_, fun y' j' hne => ?_⟩
      · have h := isUnitaryAtVisits (B := B) (b := b) L.trivalent p _ hx hx0 s
          (X (w ⟨k, by omega⟩)) j y.1 y.2 hj ((hlab' _ rfl).trans hlab)
        simpa [Matrix.mul_apply, Prod.ext_iff] using h
      · obtain ⟨-, hj', -, ho⟩ := labels_of_visitMatrix_ne_zero L.trivalent hx hx0 hne
        have h := ih (k + 1) (by omega) j' hj' (by
          rw [← edge_exitPoint_eq, ← hlab' _ (L.vert_exitPoint hx0), L.entryPoint_succ,
            ← exitAlong_eq_entryAlong_nextEntry hx0]
          exact ho)
        simpa [add_assoc, add_comm, add_left_comm] using h
  rw [hl]
  refine conjTranspose_mul_prod_liftAt hnd ?_ y
  have := hmeet m 0 (zero_add m) ψ hs hψ
  simpa [l] using this

end FurtherNotions.WalkerWang
