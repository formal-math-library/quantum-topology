/-
Powers of primitive elements in a side of genus two.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.AnnulusSweep.Setting
import Canon.Published3.Heegaard.PrimitivePower
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv

/-!
# Powers of primitive elements in a side of genus two

`Manifold3.SeifertIsotopy.IsPrimitivePowerIn T γ k` is stated for a loop `γ` of a manifold that runs
in a part `T` of it, and asks that the group of `T` is free of rank two.  Apart from that it is the
notion `Published3.IsPrimitivePower` for the loop in `T`.

## Main results

* `Published3.Links.PrimitivePower.isPrimitivePowerIn_iff`: the two notions agree for the loops in a
  part whose group is free of rank two.
* `Published3.Links.PrimitivePower.isPrimitivePowerIn_iff_exists`: the same for each loop and part.
-/

open FundamentalGroup Manifold3.SeifertIsotopy

namespace Published3.Links.PrimitivePower

/-- **A loop `σ` in a part `T` with free group of rank two is the `k`-th power of a member of a
basis in the sense of `IsPrimitivePowerIn` exactly if it is one in the sense of
`Published3.IsPrimitivePower`.** -/
theorem isPrimitivePowerIn_iff {M : Type} [TopologicalSpace M] {T : Set M} (σ : C(Circle, T))
    (hT : Nonempty (FundamentalGroup T (σ 1) ≃* FreeGroup (Fin 2))) (k : ℤ) :
    IsPrimitivePowerIn T (fun ζ => (σ ζ : M)) k ↔ Published3.IsPrimitivePower σ k := by
  constructor
  · rintro ⟨τ, hτ, e, he⟩
    obtain rfl : τ = σ := ContinuousMap.ext fun ζ => Subtype.ext (hτ ζ)
    refine ⟨e.symm (.of 0), ⟨Fin 2, .ofRepr e, 0, rfl⟩, ?_⟩
    rw [← map_zpow, ← he, e.symm_apply_apply]
    exact representsLoop_circleClass τ
  · rintro ⟨g, ⟨ι, b, i, rfl⟩, h⟩
    obtain ⟨e⟩ := hT
    obtain ⟨c, hc⟩ := isConj_iff.1 (h.isConj (representsLoop_circleClass σ))
    -- the basis has two members, and is renumbered so that the given one is the first
    let u : ι ≃ Fin 2 := Equiv.ofFreeGroupEquiv (b.repr.symm.trans e)
    let v : ι ≃ Fin 2 := u.trans (Equiv.swap (u i) 0)
    refine ⟨σ, fun _ => rfl, ((b.map (MulAut.conj c)).reindex v).repr, ?_⟩
    have hv : (b.map (MulAut.conj c)).reindex v 0 = c * b i * c⁻¹ := by
      rw [FreeGroupBasis.reindex_apply, show v.symm 0 = i from v.symm_apply_eq.2 (by simp [v]),
        FreeGroupBasis.map_apply, MulAut.conj_apply]
    rw [← hc, ← conj_zpow, ← hv, map_zpow, FreeGroupBasis.repr_apply_coe]

/-- **A loop is the `k`-th power of a member of a basis in the part `T` exactly if it runs in `T`,
the group of `T` is free of rank two, and the loop in `T` is one in the sense of
`Published3.IsPrimitivePower`.** -/
theorem isPrimitivePowerIn_iff_exists {M : Type} [TopologicalSpace M] {T : Set M} {γ : Circle → M}
    {k : ℤ} : IsPrimitivePowerIn T γ k ↔ ∃ σ : C(Circle, T), (∀ ζ, (σ ζ : M) = γ ζ) ∧
      Nonempty (FundamentalGroup T (σ 1) ≃* FreeGroup (Fin 2)) ∧
        Published3.IsPrimitivePower σ k := by
  constructor
  · rintro ⟨σ, hσ, e, he⟩
    exact ⟨σ, hσ, ⟨e⟩, (isPrimitivePowerIn_iff σ ⟨e⟩ k).1 ⟨σ, fun _ => rfl, e, he⟩⟩
  · rintro ⟨σ, hσ, hT, h⟩
    obtain rfl : (fun ζ => (σ ζ : M)) = γ := funext hσ
    exact (isPrimitivePowerIn_iff σ hT k).2 h

end Published3.Links.PrimitivePower
