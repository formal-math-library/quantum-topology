import Canon.Lemmas.FloerAnalysis.GLUA.ChainClasses
import Canon.Published2.JuxtaposeChain

/-!
# Chains of Whitney disks

The proofs juxtapose a chain of classes of Whitney disks with the brackets set from the left, the
official notion with the brackets set from the right. Both give the same class.

## Main results

* `Published2.Links.Floer.juxtapose_assoc`: juxtaposition is associative.
* `Published2.Links.Floer.juxtaposeChain_eq`: the two juxtapositions of a chain are equal.
-/

open HeegaardFloer FloerAnalysis

namespace Published2.Links.Floer

variable {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X}

/-- The start and the end of a Whitney disk lie in both subsets. -/
theorem mem_inter_of_isWhitneyDisk {x y : X} {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    (hu : IsWhitneyDisk Tα Tβ x y u) : x ∈ Tα ∩ Tβ ∧ y ∈ Tα ∩ Tβ := by
  have h (ζ : ℂ) (h1 : ‖ζ‖ = 1) (h0 : ζ.re = 0) :
      u ⟨ζ, mem_closedBall_zero_iff.2 h1.le⟩ ∈ Tα ∩ Tβ :=
    ⟨hu.2.2.1 _ h1 h0.ge, hu.2.2.2 _ h1 h0.le⟩
  exact ⟨hu.1 ⟨-Complex.I, by simp⟩ rfl ▸ h _ (by simp) (by simp),
    hu.2.1 ⟨Complex.I, by simp⟩ rfl ▸ h _ (by simp) (by simp)⟩

/-- Juxtaposition of classes of Whitney disks is associative. -/
theorem juxtapose_assoc {x y z w : X} (φ : WhitneyClass Tα Tβ x y) (ψ : WhitneyClass Tα Tβ y z)
    (χ : WhitneyClass Tα Tβ z w) :
    juxtapose (juxtapose φ ψ) χ = juxtapose φ (juxtapose ψ χ) := by
  obtain ⟨u, -⟩ := Quot.exists_rep φ
  obtain ⟨v, -⟩ := Quot.exists_rep χ
  have hu := mem_inter_of_isWhitneyDisk u.2
  have hv := mem_inter_of_isWhitneyDisk v.2
  apply (WhitneyPath.classEquiv hu.1 hv.2).injective
  rw [classEquiv_juxtapose hu.1 hv.1 hv.2, classEquiv_juxtapose hu.1 hu.2 hv.1,
    classEquiv_juxtapose hu.1 hu.2 hv.2, classEquiv_juxtapose hu.2 hv.1 hv.2,
    Path.Homotopic.Quotient.trans_assoc]

/-- The juxtaposition `FloerAnalysis.GLUA.juxtaposeChain` of a chain of classes of Whitney disks is
the official one, for every chain in every space and any two subsets. -/
theorem juxtaposeChain_eq {m : ℕ} (y : Fin (m + 2) → X)
    (ψ : ∀ i : Fin (m + 1), WhitneyClass Tα Tβ (y i.castSucc) (y i.succ)) :
    GLUA.juxtaposeChain y ψ = Published2.Floer.juxtaposeChain ψ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    refine (congrArg (juxtapose · (ψ (Fin.last (m + 1))))
      (ih (fun j => y j.castSucc) fun i => ψ i.castSucc)).trans ?_
    clear ih
    induction m with
    | zero => rfl
    | succ m ih =>
      exact (juxtapose_assoc (ψ 0) _ _).trans
        (congrArg (juxtapose (ψ 0)) (ih (fun j => y j.succ) fun i => ψ i.succ))

end Published2.Links.Floer
