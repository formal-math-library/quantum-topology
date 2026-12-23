/-
Woronowicz's conditions on the fundamental matrix of a compact matrix quantum group.
-/
import Canon.Lemmas.SharedLemmas.CStarAlgebra.Restriction
import Canon.Published.CompactQuantumGroup.CorepMatrix
import Canon.Published.CompactQuantumGroup.FundamentalMatrix

/-!
# Woronowicz's conditions on a fundamental matrix

A matrix over a C*-algebra with a comultiplication generates a compact matrix quantum group exactly
when it is a unitary corepresentation with an invertible transpose.

## Main results

* `Published.Links.FundamentalMatrix.tensorMap_tmul`: the value of `f ⊗ g` at `a ⊗ b`.
* `Published.Links.FundamentalMatrix.isFundamentalMatrix_iff`: the conditions.
-/

open CStarMinTensor Published.CompactQuantumGroup
open scoped _root_.CStarAlgebra

universe u

namespace Published.Links.FundamentalMatrix

variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]

/-- The tensor product `f ⊗ g` sends `a ⊗ b` to `f a ⊗ g b`. -/
theorem tensorMap_tmul {A' B' : Type u} [CStarAlgebra A'] [CStarAlgebra B'] (f : A →⋆ₐ[ℂ] A')
    (g : B →⋆ₐ[ℂ] B') (a : A) (b : B) :
    CStarAlgebra.tensorMap f g (tmul a b) = tmul (f a) (g b) := by
  simp [CStarAlgebra.tensorMap, swap_tmul, mapRight_tmul]

/-- The two constructions of `f ⊗ f` agree. -/
theorem tensorMap_eq_mapSquare (f : B →⋆ₐ[ℂ] A) (x : CStarMinTensor B B) :
    CStarAlgebra.tensorMap f f x = SharedLemmas.mapSquare f x := by
  let T (φ : CStarMinTensor B B →⋆ₐ[ℂ] CStarMinTensor A A) :
      CStarMinTensor B B →L[ℂ] CStarMinTensor A A := ⟨φ.toAlgHom.toLinearMap, map_continuous φ⟩
  exact DFunLike.congr_fun (clm_ext fun a b => (tensorMap_tmul f f a b).trans
    (SharedLemmas.mapSquare_tmul f a b).symm : T (CStarAlgebra.tensorMap f f) =
      T (SharedLemmas.mapSquare f)) x

variable {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {n : ℕ} {v : Matrix (Fin n) (Fin n) A}

/-- The conditions hold for a fundamental matrix. -/
theorem conditions (h : IsFundamentalMatrix Δ v) :
    v ∈ unitary (Matrix (Fin n) (Fin n) A) ∧ IsCorepMatrix Δ v ∧ IsUnit v.transpose := by
  obtain ⟨G, f, -, rfl, hf⟩ := h
  have hs : star (G.fund.map f) = (star G.fund).map f := Matrix.ext fun i j => (map_star f _).symm
  have h1 : (1 : Matrix (Fin n) (Fin n) G.carrier).map f = 1 :=
    Matrix.map_one f (map_zero f) (map_one f)
  have hu := Unitary.mem_iff.1 G.fund_mem_unitary
  refine ⟨Unitary.mem_iff.2 ⟨?_, ?_⟩, fun i j => ?_,
    G.isUnit_transpose.map f.toAlgHom.toRingHom.mapMatrix⟩
  · exact (congrArg (· * G.fund.map f) hs).trans
      (Matrix.map_mul.symm.trans ((congrArg (Matrix.map · f) hu.1).trans h1))
  · exact (congrArg (G.fund.map f * ·) hs).trans
      (Matrix.map_mul.symm.trans ((congrArg (Matrix.map · f) hu.2).trans h1))
  · rw [Matrix.map_apply, hf, G.comul_fund, map_sum]
    exact Finset.sum_congr rfl fun k _ => tensorMap_tmul f f _ _

/-- The conditions suffice: the comultiplication restricts to the C*-subalgebra that the entries
generate. -/
theorem isFundamentalMatrix_of_conditions [Nontrivial A]
    (hu : v ∈ unitary (Matrix (Fin n) (Fin n) A)) (hc : IsCorepMatrix Δ v)
    (ht : IsUnit v.transpose) : IsFundamentalMatrix Δ v := by
  set s : Set A := Set.range fun p : Fin n × Fin n => v p.1 p.2
  set S := (StarAlgebra.adjoin ℂ s).topologicalClosure
  have hS : IsClosed (S : Set A) := StarSubalgebra.isClosed_topologicalClosure _
  have hv (i j : Fin n) : v i j ∈ S :=
    StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ s ⟨(i, j), rfl⟩)
  let w : Matrix (Fin n) (Fin n) S := Matrix.of fun i j => ⟨v i j, hv i j⟩
  obtain ⟨δ, hδ⟩ := SharedLemmas.exists_comul_restrict Δ S le_rfl (s := s) (by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    refine ⟨∑ k, tmul (w i k) (w k j), ?_⟩
    exact (map_sum _ _ _).trans ((Finset.sum_congr rfl fun k _ =>
      SharedLemmas.mapSquare_tmul _ _ _).trans (hc i j).symm))
  have hm : Function.Injective fun x : Matrix (Fin n) (Fin n) S => x.map S.subtype :=
    Matrix.map_injective Subtype.val_injective
  have h1 : (1 : Matrix (Fin n) (Fin n) S).map S.subtype = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have hwd : Dense (StarAlgebra.adjoin ℂ (Set.range fun p : Fin n × Fin n => w p.1 p.2) :
      Set S) := by
    refine Subtype.dense_iff.2 fun a ha => closure_mono ?_ ha
    refine StarAlgebra.adjoin_le (S := (StarAlgebra.adjoin ℂ _).map S.subtype) ?_
    rintro _ ⟨p, rfl⟩
    exact ⟨w p.1 p.2, StarAlgebra.subset_adjoin ℂ _ ⟨p, rfl⟩, rfl⟩
  have hwc (i j : Fin n) : δ (w i j) = ∑ k, tmul (w i k) (w k j) :=
    SharedLemmas.mapSquare_injective (ι := S.subtype) (fun _ => rfl) (by
      rw [hδ, map_sum]
      simp only [SharedLemmas.mapSquare_tmul]
      exact hc i j)
  let G : CompactMatrixQuantumGroup.{u} n :=
    { carrier := S
      nontrivial := S.subtype.toRingHom.domain_nontrivial
      fund := w
      fund_mem_unitary := Unitary.mem_iff.2
        ⟨hm (Matrix.map_mul.trans ((Unitary.mem_iff.1 hu).1.trans h1.symm)),
          hm (Matrix.map_mul.trans ((Unitary.mem_iff.1 hu).2.trans h1.symm))⟩
      isUnit_transpose := SharedLemmas.isUnit_of_map_subtype S ht
      dense_adjoin := hwd
      comul := δ
      comul_fund := hwc }
  exact ⟨G, S.subtype, Subtype.val_injective, rfl, fun a =>
    (hδ a).symm.trans (tensorMap_eq_mapSquare S.subtype _).symm⟩

/-- **Woronowicz's conditions.** A square matrix over an algebra that is not zero is the fundamental
matrix of a compact matrix quantum group exactly when it is unitary, a corepresentation, and its
transpose is invertible. -/
theorem isFundamentalMatrix_iff [Nontrivial A] :
    IsFundamentalMatrix Δ v ↔
      v ∈ unitary (Matrix (Fin n) (Fin n) A) ∧ IsCorepMatrix Δ v ∧ IsUnit v.transpose :=
  ⟨conditions, fun h => isFundamentalMatrix_of_conditions h.1 h.2.1 h.2.2⟩

end Published.Links.FundamentalMatrix
