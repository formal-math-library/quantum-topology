/-
The weights, the form and the simple roots of a power of a reductive group: lemmas.
-/
import Canon.FurtherTheory.PowerDatum
import Canon.QuantumGroup.HadicWeightRep

/-!
# The data of a power of a group

The form and the simple roots of a power of a reductive group are again those of a reductive group.
-/

open QuantumGroup

namespace FurtherTheory

variable {V : Type*} {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥}

theorem comp_single [DecidableEq V] (v : V) (l : Module.Dual ℂ (V → 𝔥)) :
    l ∘ₗ LinearMap.single ℂ (fun _ => 𝔥) v = factorWeight v l := by
  rw [factorWeight, LinearMap.dualMap_apply']
  congr!

theorem factorWeight_apply [DecidableEq V] (v : V) (l : Module.Dual ℂ (V → 𝔥)) (x : 𝔥) :
    factorWeight v l x = l (Pi.single v x) := by
  rw [← comp_single]
  rfl

theorem mem_powerLattice {l : Module.Dual ℂ (V → 𝔥)} :
    l ∈ powerLattice V Λ ↔ ∀ v, factorWeight v l ∈ Λ := by
  simp [powerLattice, AddSubgroup.mem_iInf]

theorem powerForm_apply [Fintype V] (l m : Module.Dual ℂ (V → 𝔥)) :
    powerForm V B l m = ∑ v, B (factorWeight v l) (factorWeight v m) := by
  rw [powerForm, Subsingleton.elim (Fintype.ofFinite V) inferInstance]
  simp only [LinearMap.sum_apply, LinearMap.BilinForm.comp_apply]

theorem powerRoot_apply (p : V × ι) (x : V → 𝔥) : powerRoot V α p x = α p.2 (x p.1) :=
  rfl

/-- A weight of the group on the factor at `v`, restricted to the factor at `u`. -/
theorem factorWeight_comp_proj [DecidableEq V] (u v : V) (l : Module.Dual ℂ 𝔥) :
    factorWeight u (l ∘ₗ LinearMap.proj v) = if u = v then l else 0 := by
  refine LinearMap.ext fun x => ?_
  rw [factorWeight_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  split_ifs with h
  · rw [h, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne' h, map_zero, LinearMap.zero_apply]

/-- The form of a weight of the group on the factor at `v` with another weight. -/
theorem powerForm_comp_proj [Finite V] (v : V) (l : Module.Dual ℂ 𝔥)
    (m : Module.Dual ℂ (V → 𝔥)) :
    powerForm V B (l ∘ₗ LinearMap.proj v) m = B l (factorWeight v m) := by
  classical
  have := Fintype.ofFinite V
  rw [powerForm_apply, Finset.sum_eq_single_of_mem v (Finset.mem_univ v) fun u _ hu => ?_,
    factorWeight_comp_proj, if_pos rfl]
  rw [factorWeight_comp_proj, if_neg hu, map_zero, LinearMap.zero_apply]

instance [Finite V] [IsCartanForm B α] : IsCartanForm (powerForm V B) (powerRoot V α) where
  isSymm := by
    have := Fintype.ofFinite V
    refine ⟨fun l m => ?_⟩
    rw [powerForm_apply, powerForm_apply]
    exact Finset.sum_congr rfl fun v _ => (IsCartanForm.isSymm (α := α)).eq _ _
  linearIndependent := by
    classical
    refine .of_comp (LinearMap.pi factorWeight) ((linearIndependent_equiv'
      (Equiv.sigmaEquivProd V ι) (funext fun p => funext fun v => ?_)).1
        (Pi.linearIndependent_single (fun _ => α) fun _ => IsCartanForm.linearIndependent B))
    exact (factorWeight_comp_proj v p.1 (α p.2)).trans (Pi.single_apply _ _ _).symm
  root_self_ne_zero p := by
    classical
    rw [powerRoot, powerForm_comp_proj, factorWeight_comp_proj, if_pos rfl]
    exact IsCartanForm.root_self_ne_zero p.2
  exists_coroot p := by
    classical
    obtain ⟨h, hh⟩ := IsCartanForm.exists_coroot (B := B) (α := α) p.2
    refine ⟨Pi.single p.1 h, fun γ => ?_⟩
    rw [powerRoot, powerForm_comp_proj, powerForm_comp_proj, factorWeight_comp_proj, if_pos rfl, hh,
      factorWeight_apply]
  cartan_nonpos := by
    classical
    rintro ⟨u, i⟩ ⟨v, j⟩ hij
    rw [powerRoot, powerRoot, powerForm_comp_proj, powerForm_comp_proj, factorWeight_comp_proj,
      factorWeight_comp_proj, if_pos rfl]
    split_ifs with h
    · exact IsCartanForm.cartan_nonpos i j fun h' => hij (Prod.ext h h')
    · exact ⟨0, by simp⟩

instance [Fact (∀ i, α i ∈ Λ)] : Fact (∀ p, powerRoot V α p ∈ powerLattice V Λ) :=
  ⟨fun p => mem_powerLattice.2 fun v => by
    classical
    rw [powerRoot, factorWeight_comp_proj]
    split_ifs
    exacts [Fact.out (p := ∀ i, α i ∈ Λ) p.2, zero_mem Λ]⟩

end FurtherTheory
