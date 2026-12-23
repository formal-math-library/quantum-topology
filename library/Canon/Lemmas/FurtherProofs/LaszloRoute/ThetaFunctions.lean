/-
Holomorphic sections over the moduli space correspond to vacua.
-/
import Canon.Lemmas.FurtherProofs.LaszloVacuum.HasVacua

/-!
# Theta functions and vacua

Every holomorphic section over the moduli space is the section of exactly one vacuum.  This is the
identification of theta functions with vacua.

## Main results

* `LaszloRoute.IsComparison.exists_linearEquiv`: the correspondence of sections and vacua.
* `LaszloRoute.IsComparison.exists_isThetaIdentification`: the identification.
-/

noncomputable section

open scoped MatrixGroups
open FurtherTheory.Faithful FlatConnection QuantumRep.SUn

namespace LaszloRoute

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {k : ℕ+}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
  {κ : Q.Total → List (RootFactor N) → ℂ}

/-- The values of an irreducible representation at the generators. -/
theorem holonomy_of_eq_value (ρ : IrreducibleRep g N 0) :
    (fun x => ρ.holonomy (FreeGroup.of x)) = Rep.value ρ.1 :=
  funext fun x => by rw [IrreducibleRep.holonomy, FreeGroup.lift_apply_of, Rep.value]

/-- Holomorphic sections correspond to vacua. -/
theorem IsComparison.exists_linearEquiv (hκ : IsComparison Q hN h hh κ) (k : ℕ+) :
    ∃ e : Q.verlindeFibre k h hh ≃ₗ[ℂ] vacuaFibre hN k (mirrorMarking h),
      ∀ s, IsSectionOf hN k h κ (e s).1 s.1 := by
  choose! f hf hfu using LaszloVacuum.hasVacua hκ k
  have hu : ∀ (s : Q.verlindeFibre k h hh) φ, φ ∈ vacuaFibre hN k (mirrorMarking h) →
      IsSectionOf hN k h κ φ s.1 → φ = f s.1 := fun s φ h1 h2 => hfu s.1 s.2 φ ⟨h1, h2⟩
  let e : Q.verlindeFibre k h hh →ₗ[ℂ] vacuaFibre hN k (mirrorMarking h) :=
    { toFun := fun s => ⟨f s.1, (hf s.1 s.2).1⟩
      map_add' := fun s s' => Subtype.ext (hu (s + s') _ (Submodule.add_mem _ (hf s.1 s.2).1
        (hf s'.1 s'.2).1) ((hf s.1 s.2).2.add (hf s'.1 s'.2).2)).symm
      map_smul' := fun a s => Subtype.ext (hu (a • s) _ (Submodule.smul_mem _ a (hf s.1 s.2).1)
        ((hf s.1 s.2).2.smul a)).symm }
  refine ⟨LinearEquiv.ofBijective e ⟨fun s s' hs => Subtype.ext ?_, fun φ => ?_⟩,
    fun s => (hf s.1 s.2).2⟩
  · have h1 := (hf s.1 s.2).2
    rw [show f s.1 = f s'.1 from congrArg Subtype.val hs] at h1
    exact h1.unique (hf s'.1 s'.2).2 hh
  · obtain ⟨s, hs, hsφ⟩ := hκ.exists_isSectionOf φ.2
    exact ⟨⟨s, hs⟩, Subtype.ext (hu ⟨s, hs⟩ φ.1 φ.2 hsφ).symm⟩

/-- **The identification of theta functions with vacua** that a comparison gives. -/
theorem IsComparison.exists_isThetaIdentification (hκ : IsComparison Q hN h hh κ) (k : ℕ+) :
    ∃ e : Q.verlindeFibre k h hh ≃ₗ[ℂ] vacua hN k (mirrorMarking h),
      Q.IsThetaIdentification hN k h hh e ∧
        ∀ s, IsSectionOf hN k h κ (vacuaForm hN k (mirrorMarking h) (e s)) s.1 := by
  obtain ⟨e, he⟩ := hκ.exists_linearEquiv k
  refine ⟨e, fun ρ w hw p hp s => ?_, he⟩
  rw [holonomy_of_eq_value] at hw
  have hp' : Q.proj p.1 = Rep.toModuli ρ.1 := congrArg Subtype.val hp
  change s.1 p = 0 ↔ (e s).1 (loopOrbitVector hN k w) = 0
  rw [he s ρ.1 w p hw hp', mul_eq_zero, or_iff_right (pow_ne_zero _ (hκ.ne_zero _ w _ hw hp'))]

/-- The sections of a basis of the vacua are a basis of the holomorphic sections. -/
theorem IsComparison.exists_sections (hκ : IsComparison Q hN h hh κ) {ι : Type*}
    {F : ι → Module.Dual ℂ (vacuumModule hN k)} (hF : LinearIndependent ℂ F)
    (hFs : Submodule.span ℂ (Set.range F) = vacuaFibre hN k (mirrorMarking h)) :
    ∃ s : ι → IrrTotal Q → ℂ,
      (∀ i, s i ∈ Q.verlindeFibre k h hh ∧ IsSectionOf hN k h κ (F i) (s i)) ∧
        LinearIndependent ℂ s ∧ Q.verlindeFibre k h hh ≤ Submodule.span ℂ (Set.range s) := by
  obtain ⟨e, he⟩ := hκ.exists_linearEquiv k
  let b := (Module.Basis.span hF).map ((LinearEquiv.ofEq _ _ hFs).trans e.symm)
  refine ⟨fun i => (b i).1, fun i => ⟨(b i).2, ?_⟩,
    b.linearIndependent.map' (Q.verlindeFibre k h hh).subtype (Submodule.ker_subtype _),
      fun s hs => ?_⟩
  · have h1 : (e (b i)).1 = F i := by simp [b, Module.Basis.span_apply]
    exact h1 ▸ he (b i)
  · have h1 := b.mem_span ⟨s, hs⟩
    have h2 := Submodule.mem_map_of_mem (f := (Q.verlindeFibre k h hh).subtype) h1
    rwa [Submodule.map_span, ← Set.range_comp] at h2

end LaszloRoute

end
