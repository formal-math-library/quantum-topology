/-
Generation by reflections for forms with integral values on the coroots.
-/
import Canon.Lemmas.InvariantTheory.Reflection.Generation
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Reflections with integral pairings

A finite group acts linearly over a field of characteristic zero, permuting a finite family of
linear forms, and contains a reflection for each of them.  If the forms take integral values on the
coroots and only the unit fixes a point at which all forms take nonzero integral values, the
reflections generate the group: the orbits of the coroots and of such a point span a rational
subspace to which the argument over an ordered field applies.

## Main results

* `Representation.closure_reflections_eq_top_of_integral`: the statement.
-/

noncomputable section

namespace Representation

/-- **Generation by reflections** over a field of characteristic zero, for forms with integral
values on the coroots. -/
theorem closure_reflections_eq_top_of_integral {k V G ι : Type*} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [Group G] [Finite G] [Finite ι] (ρ : Representation k G V)
    (α : ι → Module.Dual k V) (c : ι → V) (s : ι → G) (hc : ∀ i, α i (c i) = 2)
    (hs : ∀ i v, ρ (s i) v = v - α i v • c i) (hperm : ∀ g i, ∃ j, α i ∘ₗ ρ g = α j)
    (hint : ∀ i j, ∃ n : ℤ, α i (c j) = n) {y₀ : V}
    (hy₀ : ∀ i, ∃ n : ℤ, n ≠ 0 ∧ α i y₀ = n)
    (hfree : ∀ g y, (∀ i, ∃ n : ℤ, n ≠ 0 ∧ α i y = n) → ρ g y = y → g = 1) :
    Subgroup.closure (Set.range s) = ⊤ := by
  classical
  let _ : Module ℚ V := Module.compHom V (algebraMap ℚ k)
  have : IsScalarTower ℚ k V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hqv : ∀ (q : ℚ) (v : V), q • v = (q : k) • v := fun q v => by
    rw [← algebraMap_smul k q v, eq_ratCast]
  let T : Set V := Set.range fun p : G × Option ι => ρ p.1 (p.2.elim y₀ c)
  let V₀ : Submodule ℚ V := Submodule.span ℚ T
  have : FiniteDimensional ℚ V₀ := FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  have hT : ∀ o : Option ι, o.elim y₀ c ∈ V₀ := fun o =>
    Submodule.subset_span ⟨(1, o), by simp⟩
  have hst : ∀ g : G, ∀ v ∈ V₀, ρ g v ∈ V₀ := by
    intro g v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨p, rfl⟩ := hv
      exact Submodule.subset_span ⟨(g * p.1, p.2), by simp [map_mul]⟩
    | zero => simp
    | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
    | smul q v _ hv => rw [hqv, map_smul, ← hqv]; exact Submodule.smul_mem _ q hv
  have hrat : ∀ i, ∀ v ∈ V₀, ∃ q : ℚ, α i v = q := by
    intro i v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨⟨g, o⟩, rfl⟩ := hv
      obtain ⟨j, hj⟩ := hperm g i
      obtain ⟨n, hn⟩ : ∃ n : ℤ, α j (o.elim y₀ c) = n := by
        cases o with
        | none => exact ⟨(hy₀ j).choose, (hy₀ j).choose_spec.2⟩
        | some l => exact hint j l
      exact ⟨n, by rw [← LinearMap.comp_apply, hj, hn, Rat.cast_intCast]⟩
    | zero => exact ⟨0, by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨a, ha⟩ := hv
      obtain ⟨b, hb⟩ := hw
      exact ⟨a + b, by rw [map_add, ha, hb, Rat.cast_add]⟩
    | smul q v _ hv =>
      obtain ⟨a, ha⟩ := hv
      exact ⟨q * a, by rw [hqv, map_smul, ha, smul_eq_mul, Rat.cast_mul]⟩
  choose val hval using fun i (v : V₀) => hrat i v v.2
  let α₀ : ι → Module.Dual ℚ V₀ := fun i =>
    { toFun := val i
      map_add' := fun v w => Rat.cast_injective (α := k) <| by
        rw [Rat.cast_add, ← hval, ← hval, ← hval, Submodule.coe_add, map_add]
      map_smul' := fun q v => Rat.cast_injective (α := k) <| by
        rw [RingHom.id_apply, smul_eq_mul, Rat.cast_mul, ← hval, ← hval, Submodule.coe_smul, hqv,
          map_smul, smul_eq_mul] }
  have hα₀ : ∀ i v, (α₀ i v : k) = α i (v : V) := fun i v => (hval i v).symm
  let ρ₀ : Representation ℚ G V₀ :=
    { toFun := fun g => ((ρ g).restrictScalars ℚ).restrict (hst g)
      map_one' := LinearMap.ext fun v => Subtype.ext <| by simp
      map_mul' := fun g h => LinearMap.ext fun v => Subtype.ext <| by
        change ρ (g * h) (v : V) = ρ g (ρ h (v : V))
        rw [map_mul, Module.End.mul_apply] }
  have hρ₀ : ∀ g v, ((ρ₀ g v : V₀) : V) = ρ g (v : V) := fun _ _ => rfl
  refine closure_reflections_eq_top ρ₀ α₀ (fun i => ⟨c i, hT (some i)⟩) s ?_ ?_ ?_ ?_ ?_
  · intro i
    apply Rat.cast_injective (α := k)
    rw [hα₀, hc, Rat.cast_ofNat]
  · intro i v
    refine Subtype.ext ?_
    rw [hρ₀, hs, Submodule.coe_sub, Submodule.coe_smul, hqv, hα₀]
  · intro g i
    obtain ⟨j, hj⟩ := hperm g i
    refine ⟨j, LinearMap.ext fun v => Rat.cast_injective (α := k) ?_⟩
    rw [hα₀, LinearMap.comp_apply, hα₀, hρ₀, ← LinearMap.comp_apply, hj]
  · refine ⟨⟨y₀, hT none⟩, fun i h => ?_⟩
    obtain ⟨n, hn, hni⟩ := hy₀ i
    have h' := (hα₀ i ⟨y₀, hT none⟩).symm
    rw [h, Rat.cast_zero] at h'
    exact hn (Int.cast_eq_zero.1 (hni.symm.trans h'))
  · intro g y hy hgy
    have := Fintype.ofFinite ι
    let N : ℕ := ∏ i, (α₀ i y).den
    have hN : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (α₀ i y).den_nz
    refine hfree g ((N : k) • (y : V)) (fun i => ?_) ?_
    · obtain ⟨m, hm⟩ : (α₀ i y).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hnum : (α₀ i y).num ≠ 0 := Rat.num_ne_zero.2 (hy i)
      have hm0 : m ≠ 0 := fun h => hN (by rw [hm, h, mul_zero])
      refine ⟨(α₀ i y).num * m, mul_ne_zero hnum (Int.natCast_ne_zero.2 hm0), ?_⟩
      rw [map_smul, ← hα₀, smul_eq_mul, hm]
      conv_lhs => rw [Rat.cast_def]
      have hd : ((α₀ i y).den : k) ≠ 0 := Nat.cast_ne_zero.2 (α₀ i y).den_nz
      push_cast
      field_simp
    · rw [map_smul, ← hρ₀, hgy]

end Representation
