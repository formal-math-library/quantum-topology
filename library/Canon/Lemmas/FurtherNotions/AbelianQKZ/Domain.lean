/-
The domains of the canonical solutions of the abelian qKZ equations.
-/
import Canon.Lemmas.FurtherNotions.AbelianQKZ.Zones
import Canon.QuantumGroup.Yangian.MeromorphicTensor.Statements.AbelianQKZ

/-!
# The domains of a permutation

The domains `qkzDomain ħ ε σ M` shrink as the bound `M` grows.  The points of a family are in the
domain of every bound in the end exactly if the real parts of the definition tend to infinity.

## Main definitions

* `qkzZone ħ ε σ`: the filter of the domains.

## Main results

* `AbelianQKZ.eventually_qkzZone`: what holds in the zone holds in the domain of some bound.
* `AbelianQKZ.tendsto_qkzZone_iff`: the families that tend to infinity in the zone.
-/

open Filter Topology

noncomputable section

namespace FurtherNotions

variable {n : ℕ}

/-- The asymptotic zone of the permutation `σ`: the filter of the domains `qkzDomain ħ ε σ M`. -/
abbrev qkzZone (ħ : ℂ) (ε : Bool) (σ : Equiv.Perm (Fin n)) : Filter (Fin n → ℂ) :=
  ⨅ M, 𝓟 (qkzDomain ħ ε σ M)

namespace AbelianQKZ

variable {ħ : ℂ} {ε : Bool} {σ : Equiv.Perm (Fin n)}

/-- The domains shrink as the bound grows. -/
theorem antitone_qkzDomain : Antitone (qkzDomain ħ ε σ) := fun _ _ h _ hs i j hij =>
  ⟨h.trans_lt (hs i j hij).1, fun h' => h.trans_lt ((hs i j hij).2 h')⟩

/-- What holds in the zone holds in the domain of some bound. -/
theorem eventually_qkzZone {p : (Fin n → ℂ) → Prop} :
    (∀ᶠ s in qkzZone ħ ε σ, p s) ↔ ∃ M, ∀ s ∈ qkzDomain ħ ε σ M, p s := by
  exact (hasBasis_iInf_principal antitone_qkzDomain.directed_ge).eventually_iff.trans (by simp)

/-- A family of points tends to infinity in the zone exactly if the real parts do. -/
theorem tendsto_qkzZone_iff {α : Type*} {l : Filter α} {f : α → Fin n → ℂ} :
    Tendsto f l (qkzZone ħ ε σ) ↔ ∀ i j, σ.symm i < σ.symm j →
      Tendsto (fun a => (f a i - f a j).re) l atTop ∧
        ((if i < j then 1 else -1) * (if ε then 1 else -1) * ħ.re < 0 →
          Tendsto (fun a => ((f a i - f a j) / (-Complex.I * ħ.im * ħ)).re) l atTop) := by
  have key (g : α → ℝ) : Tendsto g l atTop ↔ ∀ M, ∀ᶠ a in l, M < g a :=
    ⟨fun h => h.eventually_gt_atTop, fun h => tendsto_atTop.2 fun M => (h M).mono fun _ => le_of_lt⟩
  simp only [tendsto_iInf, tendsto_principal, qkzDomain, Set.mem_ofPred_eq, eventually_all,
    eventually_and, key]
  exact ⟨fun h i j hij => ⟨fun M => (h M i j hij).1, fun h' M => (h M i j hij).2 h'⟩,
    fun h M i j hij => ⟨(h i j hij).1 M, fun h' => (h i j hij).2 h' M⟩⟩

end AbelianQKZ

end FurtherNotions

end
