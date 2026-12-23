/-
The action of the symmetric groups from trivial full turns.
-/
import Canon.Lemmas.Lasagna.CableBraid.Reduction.ComponentLoops
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidFrames
import Canon.Lasagna.CabledHomology
import Mathlib.GroupTheory.Perm.Sign

/-!
# The symmetric groups act on the homology of a cable

If the braid cobordisms of the full turns of neighbouring strands act trivially, the map of a
braid cobordism depends on the permutation only, and these maps are an action of the product of
the symmetric groups.

## Main results

* `Lasagna.nonempty_path_conf`: every permutation is that of a braid.
* `Lasagna.Theory.factorsThroughSymmetricGroups_of_neighbourTwist`: the criterion.
-/

open scoped DirectSum
open Metric Set Function
open ConfigurationSpace (natTuple)

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The permutations that some path realises. -/
def reachablePerms (k : (Fin m → ℕ) × (Fin m → ℕ)) : Submonoid (CablePerm k) where
  carrier := {σ | Nonempty (Path (1 : CablePerm k).conf σ.conf)}
  mul_mem' := fun {σ₂ σ₁} ⟨p₂⟩ ⟨p₁⟩ =>
    ⟨p₁.trans ((p₂.map (confRelabel σ₁).continuous).cast (confRelabel_one_conf σ₁)
      (confRelabel_conf σ₁ σ₂).symm)⟩
  one_mem' := ⟨Path.refl _⟩

theorem mem_reachablePerms_of_onStrands_eq_swap {l : Fin m} {a b : Strand k} {τ : CablePerm k}
    (ha : a.1 = l) (hb : b.1 = l) (h : a.rank + 1 = b.rank)
    (hτ : τ.onStrands = Equiv.swap a b) : τ ∈ reachablePerms k := by
  have hlt := Strand.rank_lt hb
  let i : Fin (k.2 l + k.1 l - 1) := ⟨a.rank, by omega⟩
  have e1 : Strand.atRank l (lineFst i) = a := Strand.atRank_rank ha
  have e2 : Strand.atRank l (lineSnd i) = b := by
    rw [show lineSnd i = (⟨b.rank, Strand.rank_lt hb⟩ : Fin _) from Fin.ext h]
    exact Strand.atRank_rank hb
  have e : τ.conf = componentEmbed l (swapLabels i (natTuple _)) := by
    rw [componentEmbed_swapLabels i (by rw [e1, e2, hτ]), componentEmbed_natTuple,
      confRelabel_conf, one_mul]
  exact ⟨((lineHalfTurn i).map (componentEmbed l).continuous).cast
    (componentEmbed_natTuple l).symm e⟩

/-- Every permutation of the copies keeping the directions is that of a path. -/
theorem nonempty_path_conf (σ : CablePerm k) : Nonempty (Path (1 : CablePerm k).conf σ.conf) := by
  have hgen : ∀ {n : ℕ} (f : Equiv.Perm (Fin n) →* CablePerm k),
      (∀ x y : Fin n, x.val + 1 = y.val → f (Equiv.swap x y) ∈ reachablePerms k) →
      ∀ p, f p ∈ reachablePerms k := by
    intro n f hf p
    obtain rfl | ⟨n, rfl⟩ : n = 0 ∨ ∃ n', n = n' + 1 := by rcases n with _ | n <;> simp
    · rw [Subsingleton.elim p 1, map_one]
      exact one_mem _
    have hp : p ∈ (⊤ : Submonoid (Equiv.Perm (Fin (n + 1)))) := Submonoid.mem_top p
    rw [← Equiv.Perm.mclosure_swap_castSucc_succ] at hp
    refine (Submonoid.closure_le.2 ?_ : _ ≤ (reachablePerms k).comap f) hp
    rintro _ ⟨i, rfl⟩
    exact hf _ _ (by simp)
  have hl : ∀ (l : Fin m) (p : Equiv.Perm (Fin (k.1 l)) × Equiv.Perm (Fin (k.2 l))),
      Pi.mulSingle l p ∈ reachablePerms k := by
    intro l p
    rw [show p = (p.1, 1) * (1, p.2) by simp, Pi.mulSingle_mul]
    refine mul_mem
      (hgen ((MonoidHom.mulSingle _ l).comp (MonoidHom.inl _ _)) (fun x y hxy => ?_) p.1)
      (hgen ((MonoidHom.mulSingle _ l).comp (MonoidHom.inr _ _)) (fun x y hxy => ?_) p.2)
    · exact mem_reachablePerms_of_onStrands_eq_swap (a := ⟨l, Sum.inl x⟩) (b := ⟨l, Sum.inl y⟩)
        rfl rfl (by simp [Strand.rank]; omega) (onStrands_mulSingle_swap_inl l x y)
    · exact mem_reachablePerms_of_onStrands_eq_swap (a := ⟨l, Sum.inr y⟩) (b := ⟨l, Sum.inr x⟩)
        rfl rfl (by simp [Strand.rank]; omega)
        (by rw [Equiv.swap_comm x y]; exact onStrands_mulSingle_swap_inr l y x)
  suffices h : ∀ S : Finset (Fin m), ((fun l => if l ∈ S then σ l else 1) : CablePerm k) ∈
      reachablePerms k by
    have := h Finset.univ
    simp only [Finset.mem_univ, if_true] at this
    exact this
  intro S
  induction S using Finset.induction_on with
  | empty => exact (reachablePerms k).one_mem
  | @insert l S hS ih =>
    have e : ((fun l' => if l' ∈ insert l S then σ l' else 1) : CablePerm k) =
        Pi.mulSingle l (σ l) * fun l' => if l' ∈ S then σ l' else 1 := funext fun l' => by
      rcases eq_or_ne l' l with rfl | hne
      · simp [hS]
      · simp [hne]
    rw [e]
    exact mul_mem (hl l (σ l)) ih

namespace Theory

variable {A : Theory.{v} R N} {T : Knot.Tube L}

/-- **The criterion.**  If the full turns of neighbours act trivially in all bidegrees, the braid
action on the homology of the cable factors through the symmetric groups. -/
theorem factorsThroughSymmetricGroups_of_neighbourTwist
    (h : ∀ (l : Fin m) (i : Fin (k.2 l + k.1 l - 1)) (d : ℤ × ℤ),
      A.classMap T (Path.Homotopic.Quotient.mk (neighbourTwist l i)) d = LinearMap.id) :
    A.FactorsThroughSymmetricGroups T k := by
  have hloop := classMap_eq_id_of_neighbourTwist (A := A) (T := T) h
  let q : (σ : CablePerm k) → Path.Homotopic.Quotient (1 : CablePerm k).conf σ.conf := fun σ =>
    Path.Homotopic.Quotient.mk (nonempty_path_conf σ).some
  have hind : ∀ {σ : CablePerm k} (p : Path.Homotopic.Quotient (1 : CablePerm k).conf σ.conf) d,
      A.classMap T p d = A.classMap T (q σ) d := fun {σ} p d => by
    have e : (p.trans (q σ).symm).trans (q σ) = p := by
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    rw [← e, classMap_loop_trans, hloop, LinearMap.comp_id]
  have hmul : ∀ (σ₂ σ₁ : CablePerm k) d, A.classMap T (q (σ₂ * σ₁)) d =
      (A.classMap T (q σ₂) d).comp (A.classMap T (q σ₁) d) := fun σ₂ σ₁ d => by
    rw [← classMap_trans]
    exact (hind _ d).symm
  have hone : ∀ d, A.classMap T (q 1) d = LinearMap.id := fun d => hloop _ d
  let act : CablePerm k → ∀ d : ℤ × ℤ, A.space (cable T k) d ≃ₗ[R] A.space (cable T k) d :=
    fun σ d => LinearEquiv.ofLinearMap (A.classMap T (q σ) d) (A.classMap T (q σ⁻¹) d)
      (by rw [← hmul, mul_inv_cancel, hone]) (by rw [← hmul, inv_mul_cancel, hone])
  refine ⟨MonoidHom.mk' act fun σ₂ σ₁ => funext fun d => LinearEquiv.ext fun v =>
    LinearMap.congr_fun (hmul σ₂ σ₁ d) v, fun b E hE d v => ?_⟩
  refine (diagramValue_eq_classMap b.isBraidPath rfl hE.isBraidDiagram d v).trans ?_
  rw [hind]
  rfl

end Theory

end Lasagna

end
