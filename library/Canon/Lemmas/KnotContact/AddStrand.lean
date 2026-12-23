import Canon.Lemmas.NgDGA.BraidTwist
import Canon.Lemmas.Braid.Stabilisation

/-!
# Adding a straight strand to a twist

When a braid is read on one more strand its twist restricts to that of the braid on the old cords,
its matrices get a last row and column of the identity, and on a cord to or from the new strand it
is given by the left or the right matrix.
-/

noncomputable section

namespace KnotContact

open NgDGA

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The cords on the strands read among the cords on one more strand. -/
def cordEmb : CordAlg R (Fin n) →ₐ[R] CordAlg R (Fin (n + 1)) :=
  FreeAlgebra.lift R fun p => FreeAlgebra.ι R
    ⟨(p.1.1.castSucc, p.1.2.castSucc), (Fin.castSucc_injective n).ne p.2⟩

/-- The embedding on a cord. -/
@[simp]
theorem cordEmb_ι (p : OffDiag (Fin n)) :
    cordEmb (FreeAlgebra.ι R p) = FreeAlgebra.ι R
      (⟨(p.1.1.castSucc, p.1.2.castSucc), (Fin.castSucc_injective n).ne p.2⟩ : OffDiag _) :=
  FreeAlgebra.lift_ι_apply ..

/-- A square matrix with one more row and column, those of the identity. -/
def addStrand {S : Type*} [Zero S] [One S] (M : Matrix (Fin n) (Fin n) S) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) S := fun i j =>
  Fin.lastCases (Fin.lastCases 1 (fun _ => 0) j) (fun i => Fin.lastCases 0 (M i) j) i

section

variable {S : Type*} [Ring S] (M N : Matrix (Fin n) (Fin n) S) (i j : Fin n)

/-- An old entry of the extended matrix. -/
@[simp]
theorem addStrand_castSucc_castSucc : addStrand M i.castSucc j.castSucc = M i j := by
  simp [addStrand]

/-- The new column of the extended matrix. -/
@[simp]
theorem addStrand_castSucc_last : addStrand M i.castSucc (Fin.last n) = 0 := by
  simp [addStrand]

/-- The new row of the extended matrix. -/
@[simp]
theorem addStrand_last_castSucc : addStrand M (Fin.last n) j.castSucc = 0 := by
  simp [addStrand]

/-- The new diagonal entry of the extended matrix. -/
@[simp]
theorem addStrand_last_last : addStrand M (Fin.last n) (Fin.last n) = 1 := by
  simp [addStrand]

/-- Extending keeps products. -/
theorem addStrand_mul : addStrand (M * N) = addStrand M * addStrand N := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

/-- Extending commutes with ring maps. -/
theorem addStrand_map {T F : Type*} [Ring T] [FunLike F S T] [RingHomClass F S T] (f : F) :
    (addStrand M).map f = addStrand (M.map f) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

end

/-- The twist `T` extends the twist `t` by a straight last strand. -/
structure Extends (T : Twist R (Fin (n + 1))) (t : Twist R (Fin n)) : Prop where
  /-- It is valid for the weight with all entries one. -/
  valid : T.IsValid (Weight.unit R (Fin (n + 1)))
  /-- On old cords it is the old twist. -/
  cord : T.φ.comp cordEmb = cordEmb.comp t.φ
  /-- The left matrix gets the row and column of the identity. -/
  left : T.L = addStrand (t.L.map cordEmb)
  /-- The right matrix gets the row and column of the identity. -/
  right : T.R' = addStrand (t.R'.map cordEmb)

/-- Extensions multiply. -/
theorem Extends.mul {S T : Twist R (Fin (n + 1))} {s t : Twist R (Fin n)} (hS : Extends S s)
    (hT : Extends T t) : Extends (S * T) (s * t) := by
  have h : ∀ M : Matrix (Fin n) (Fin n) (CordAlg R (Fin n)),
      (M.map cordEmb).map S.φ = (M.map s.φ).map cordEmb := fun M => by
    ext i j
    simp only [Matrix.map_apply, ← AlgHom.comp_apply, hS.cord]
  refine ⟨hS.valid.mul hT.valid, ?_, ?_, ?_⟩
  · rw [Twist.mul_φ, Twist.mul_φ, AlgHom.comp_assoc, hT.cord, ← AlgHom.comp_assoc, hS.cord,
      AlgHom.comp_assoc]
  · rw [Twist.mul_L, Twist.mul_L, hS.left, hT.left, addStrand_map, h, Matrix.map_mul,
      addStrand_mul]
  · rw [Twist.mul_R', Twist.mul_R', hS.right, hT.right, addStrand_map, h, Matrix.map_mul,
      addStrand_mul]

/-- The identity extends the identity. -/
theorem extends_one : Extends (R := R) (1 : Twist R (Fin (n + 1))) 1 := by
  refine ⟨Twist.isValid_one _, rfl, ?_, ?_⟩ <;> ext i j <;>
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Matrix.one_apply, Fin.castSucc_inj, (Fin.castSucc_lt_last _).ne,
      (Fin.castSucc_lt_last _).ne']

/-- A crossing of old strands extends. -/
theorem extends_swapTwist {p q : Fin n} (h : p ≠ q) :
    Extends (swapTwist R ((Fin.castSucc_injective n).ne h)) (swapTwist R h) := by
  have hsw : ∀ x : Fin n, Equiv.swap p.castSucc q.castSucc x.castSucc =
      (Equiv.swap p q x).castSucc := fun x =>
    ((Fin.castSucc_injective n).swap_apply p q x)
  have hlast : Equiv.swap p.castSucc q.castSucc (Fin.last n) = Fin.last n :=
    Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_lt_last p).ne' (Fin.castSucc_lt_last q).ne'
  refine ⟨swapTwist_isValid_unit _, ?_, ?_, ?_⟩
  · ext ⟨⟨i, j⟩, hij⟩
    simp only [swapTwist, Function.comp_apply, AlgHom.comp_apply, cordEmb_ι,
      FreeAlgebra.lift_ι_apply, swapVal, Fin.castSucc_inj, hsw]
    split_ifs <;> simp
  · ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [swapTwist, swapMat, hsw, hlast, apply_ite cordEmb, Fin.castSucc_inj,
        (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']
  · ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [swapTwist, swapMat, hsw, hlast, apply_ite cordEmb, Fin.castSucc_inj,
        (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']

/-- A scaling of the old strands extends. -/
theorem extends_scaleTwist (v : Fin n → Rˣ) :
    Extends (scaleTwist (Fin.snoc v 1 : Fin (n + 1) → Rˣ)) (scaleTwist v) := by
  refine ⟨scaleTwist_isValid _ _, ?_, ?_, ?_⟩
  · ext ⟨⟨i, j⟩, hij⟩
    simp [scaleTwist]
  · ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [scaleTwist, Matrix.diagonal_apply, Fin.castSucc_inj,
        (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']
  · ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [scaleTwist, Matrix.diagonal_apply, Fin.castSucc_inj,
        (Fin.castSucc_lt_last _).ne, (Fin.castSucc_lt_last _).ne']

/-- The twist of a braid read on one more strand extends the twist of the braid. -/
theorem extends_braidTwist (β : Braid.BraidGroup n) :
    Extends (braidTwist R (n + 1) (Braid.BraidGroup.inclSucc n β) : Twist R (Fin (n + 1)))
      (braidTwist R n β : Twist R (Fin n)) := by
  induction β using braid_induction with
  | h1 => simpa using extends_one
  | hmul a b ha hb => simpa using ha.mul hb
  | hσ i =>
    rw [Braid.BraidGroup.inclSucc_σ, braidTwist_σ, braidTwist_σ]
    exact extends_swapTwist (p := (⟨i.val, by omega⟩ : Fin n)) (q := ⟨i.val + 1, by omega⟩)
      (by simp [Fin.ext_iff])
  | hσ' i =>
    rw [map_inv, map_inv, map_inv, Braid.BraidGroup.inclSucc_σ, braidTwist,
      Braid.BraidGroup.lift_σ, braidTwist, Braid.BraidGroup.lift_σ]
    exact extends_swapTwist (p := (⟨i.val + 1, by omega⟩ : Fin n)) (q := ⟨i.val, by omega⟩)
      (by simp [Fin.ext_iff])

/-- An extension on a cord to the new strand, by the left matrix. -/
theorem Extends.to_last {T : Twist R (Fin (n + 1))} {t : Twist R (Fin n)} (h : Extends T t)
    (i : Fin n) :
    T.φ (FreeAlgebra.ι R (⟨(i.castSucc, Fin.last n), (Fin.castSucc_lt_last i).ne⟩ : OffDiag _)) =
      ∑ j, cordEmb (t.L i j) *
        FreeAlgebra.ι R (⟨(j.castSucc, Fin.last n), (Fin.castSucc_lt_last j).ne⟩ : OffDiag _) := by
  have := congrFun (congrFun h.valid.mapA i.castSucc) (Fin.last n)
  simp only [Matrix.map_apply, Matrix.mul_apply, h.left, h.right, Fin.sum_univ_castSucc] at this
  simpa [Weight.mA, Weight.unit, weighted, (Fin.castSucc_lt_last _).ne] using this

/-- An extension on a cord from the new strand, by the right matrix. -/
theorem Extends.from_last {T : Twist R (Fin (n + 1))} {t : Twist R (Fin n)} (h : Extends T t)
    (j : Fin n) :
    T.φ (FreeAlgebra.ι R (⟨(Fin.last n, j.castSucc), (Fin.castSucc_lt_last j).ne'⟩ : OffDiag _)) =
      ∑ i, FreeAlgebra.ι R (⟨(Fin.last n, i.castSucc), (Fin.castSucc_lt_last i).ne'⟩ : OffDiag _) *
        cordEmb (t.R' i j) := by
  have := congrFun (congrFun h.valid.mapA (Fin.last n)) j.castSucc
  simp only [Matrix.map_apply, Matrix.mul_apply, h.left, h.right, Fin.sum_univ_castSucc] at this
  simpa [Weight.mA, Weight.unit, weighted, (Fin.castSucc_lt_last _).ne'] using this

end KnotContact
