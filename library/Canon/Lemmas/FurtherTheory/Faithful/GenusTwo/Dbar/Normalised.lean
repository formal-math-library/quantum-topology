/-
Meromorphic automorphic functions with one pole and a given value.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Combination
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Solvability

/-!
# Automorphic functions with one pole and a given value

If the meromorphic automorphic functions with at most a simple pole at `q` are determined by their
values at `p`, then by counting dimensions all values occur.

## Main results

* `FurtherTheory.Faithful.exists_isMeromorphicData_apply_eq_one`
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
  [FiniteDimensional ℂ A] {ι : Γ →* SL(2, ℝ)} {j : Γ → ℂ → A} {p q : ℂ}

/-- **All values occur** at a point that determines the meromorphic automorphic functions with at
most a simple pole at `q`. -/
theorem exists_isMeromorphicData_apply_eq_one (hj : IsFactor ι j)
    (hjh : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet) (h : IsProperCocompact ι)
    (hp : p ∈ upperHalfPlaneSet) (hq : q ∈ upperHalfPlaneSet)
    (hdual : ∀ φ, IsDualForm ι j φ → φ q = 0 → ∀ z ∈ upperHalfPlaneSet, φ z = 0)
    (hzero : ∀ V c, IsMeromorphicData ι j V (fun _ : Unit => q) (fun _ => c) →
      average ι j (poleFunction V (fun _ : Unit => q) fun _ => c) p = 0 → c = 0)
    {H : Submodule ℂ A} (hH : ∀ a ∈ H, ∃ u, IsAutomorphic ι j u ∧
      DifferentiableOn ℂ u upperHalfPlaneSet ∧ u p = a)
    (hdim : Module.finrank ℂ A ≤
      Module.finrank ℂ (residueSpace ι j q) + Module.finrank ℂ H) :
    ∃ V c, IsMeromorphicData ι j V (fun _ : Unit => q) (fun _ => c) ∧
      average ι j (poleFunction V (fun _ : Unit => q) fun _ => c) p = 1 := by
  have := FiniteDimensional.complete ℂ A
  have hH' : ∀ a ∈ H, ∃ V, IsMeromorphicData ι j V (fun _ : Unit => q) (fun _ => 0) ∧
      average ι j (poleFunction V (fun _ : Unit => q) fun _ => 0) p = a := fun a ha => by
    obtain ⟨u, hu, hud, rfl⟩ := hH a ha
    obtain ⟨V, hV, hVu⟩ := hu.exists_isMeromorphicData hud hj hjh h fun _ : Unit => hq
    exact ⟨V, hV, hVu p hp⟩
  let G : Submodule ℂ (A × A) :=
    { carrier := {d | ∃ V, IsMeromorphicData ι j V (fun _ : Unit => q) (fun _ => d.2) ∧
        average ι j (poleFunction V (fun _ : Unit => q) fun _ => d.2) p = d.1}
      add_mem' := by
        rintro d e ⟨V, hV, hVp⟩ ⟨W, hW, hWp⟩
        exact ⟨_, (hV.add hW h).1, ((hV.add hW h).2 p hp).trans (congrArg₂ (· + ·) hVp hWp)⟩
      zero_mem' := hH' 0 H.zero_mem
      smul_mem' := by
        rintro c d ⟨V, hV, hVp⟩
        have e1 : ∀ a : A, c • a = a * algebraMap ℂ A c := fun a => by
          rw [Algebra.smul_def, Algebra.commutes]
        have h1 := hV.mul_const h (algebraMap ℂ A c)
        refine ⟨fun y => V y * algebraMap ℂ A c, ?_, ?_⟩
        · simpa only [Prod.smul_snd, e1] using h1.1
        · simpa only [Prod.smul_snd, Prod.smul_fst, e1, hVp] using h1.2 p hp }
  have hG : ∀ d, d ∈ G ↔ ∃ V, IsMeromorphicData ι j V (fun _ : Unit => q) (fun _ => d.2) ∧
      average ι j (poleFunction V (fun _ : Unit => q) fun _ => d.2) p = d.1 := fun _ => Iff.rfl
  set f : G →ₗ[ℂ] A := (LinearMap.fst ℂ A A).comp G.subtype
  set r : G →ₗ[ℂ] A := (LinearMap.snd ℂ A A).comp G.subtype
  have h1 : Function.Injective f := (injective_iff_map_eq_zero f).2 fun d hd => by
    obtain ⟨V, hV, hVp⟩ := (hG d).1 d.2
    exact Subtype.ext (Prod.ext hd (hzero V _ hV (hVp.trans hd)))
  have h2 : residueSpace ι j q ≤ LinearMap.range r := fun c hc => by
    obtain ⟨V, hV⟩ := exists_isMeromorphicData_of_residue hj hjh h hq hdual hc
    exact ⟨⟨(average ι j (poleFunction V (fun _ : Unit => q) fun _ => c) p, c), V, hV, rfl⟩, rfl⟩
  have h3 : Module.finrank ℂ H ≤ Module.finrank ℂ (LinearMap.ker r) := by
    let g : H →ₗ[ℂ] LinearMap.ker r :=
      { toFun := fun a => ⟨⟨(a, 0), hH' a a.2⟩, rfl⟩
        map_add' := fun a b => by ext <;> simp
        map_smul' := fun a b => by ext <;> simp }
    exact LinearMap.finrank_le_finrank_of_injective (f := g) fun a b hab =>
      Subtype.ext (congrArg (fun d => d.1.1.1) hab)
  have h4 : LinearMap.range f = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rw [LinearMap.finrank_range_of_inj h1, ← r.finrank_range_add_finrank_ker]
    exact hdim.trans (add_le_add (Submodule.finrank_mono h2) h3)
  obtain ⟨d, hd⟩ := LinearMap.range_eq_top.1 h4 1
  obtain ⟨V, hV, hVp⟩ := (hG d).1 d.2
  exact ⟨V, _, hV, hVp.trans hd⟩

/-- **The holomorphic automorphic functions of a self-dual factor**: there are as many as the
conditions on a residue. -/
theorem exists_submodule_of_selfDual {T : Module.Dual ℂ A →ₗ[ℂ] A} (hT : Function.Injective T)
    (hφT : ∀ φ, IsDualForm ι j φ → IsAutomorphic ι j fun z => T (φ z))
    (hpq : ∀ φ, IsDualForm ι j φ → (φ p = 0 ↔ φ q = 0)) :
    ∃ H : Submodule ℂ A, (∀ a ∈ H, ∃ u, IsAutomorphic ι j u ∧
      DifferentiableOn ℂ u upperHalfPlaneSet ∧ u p = a) ∧ Module.finrank ℂ A ≤
        Module.finrank ℂ (residueSpace ι j q) + Module.finrank ℂ H := by
  let G : Submodule ℂ (Module.Dual ℂ A × Module.Dual ℂ A) :=
    { carrier := {d | ∃ φ, IsDualForm ι j φ ∧ (φ q : A →ₗ[ℂ] ℂ) = d.1 ∧ (φ p : A →ₗ[ℂ] ℂ) = d.2}
      add_mem' := by
        rintro d e ⟨φ, hφ, h1, h2⟩ ⟨ψ, hψ, h3, h4⟩
        refine ⟨fun z => φ z + ψ z, ⟨fun a => (hφ.differentiableOn a).add (hψ.differentiableOn a),
          fun γ z hz a => ?_⟩, congrArg₂ (· + ·) h1 h3, congrArg₂ (· + ·) h2 h4⟩
        simp only [add_apply, mul_add, hφ.deriv_mul γ z hz a, hψ.deriv_mul γ z hz a]
      zero_mem' := ⟨fun _ => 0, ⟨fun _ => differentiableOn_const 0, by simp⟩, rfl, rfl⟩
      smul_mem' := by
        rintro c d ⟨φ, hφ, h1, h2⟩
        refine ⟨fun z => c • φ z, ⟨fun a => (hφ.differentiableOn a).const_smul c,
          fun γ z hz a => ?_⟩, congrArg (c • ·) h1, congrArg (c • ·) h2⟩
        simp only [smul_apply, mul_smul_comm, hφ.deriv_mul γ z hz a] }
  set f : G →ₗ[ℂ] Module.Dual ℂ A := (LinearMap.fst ℂ _ _).comp G.subtype
  set g : G →ₗ[ℂ] Module.Dual ℂ A := (LinearMap.snd ℂ _ _).comp G.subtype
  have h0 : ∀ {φ : A →L[ℂ] ℂ}, (φ : A →ₗ[ℂ] ℂ) = 0 ↔ φ = 0 := fun {φ} =>
    ⟨fun h => ContinuousLinearMap.ext fun a => LinearMap.congr_fun h a, fun h => by rw [h]; rfl⟩
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun d hd => by
    obtain ⟨φ, hφ, h1, h2⟩ := d.2
    exact Subtype.ext (Prod.ext hd (h2.symm.trans (h0.2 ((hpq φ hφ).2 (h0.1 (h1.trans hd))))))
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun d hd => by
    obtain ⟨φ, hφ, h1, h2⟩ := d.2
    exact Subtype.ext (Prod.ext (h1.symm.trans (h0.2 ((hpq φ hφ).1 (h0.1 (h2.trans hd))))) hd)
  refine ⟨LinearMap.range (T.comp g), ?_, ?_⟩
  · rintro _ ⟨⟨d, φ, hφ, h1, h2⟩, rfl⟩
    exact ⟨fun z => T (φ z), hφT φ hφ, hφ.differentiableOn_linearMap T, congrArg T h2⟩
  · have h1 : residueSpace ι j q = (LinearMap.range f).dualCoannihilator := by
      refine Submodule.ext fun c => Iff.trans ?_ (Submodule.mem_dualCoannihilator c).symm
      refine ⟨?_, fun hc φ hφ => hc _ ⟨⟨(φ q, φ p), φ, hφ, rfl, rfl⟩, rfl⟩⟩
      rintro hc _ ⟨⟨d, φ, hφ, h2, -⟩, rfl⟩
      exact (LinearMap.congr_fun h2 c).symm.trans (hc φ hφ)
    have hTg : Function.Injective (T.comp g) := hT.comp hg
    rw [h1, LinearMap.finrank_range_of_inj hTg, ← LinearMap.finrank_range_of_inj hf,
      add_comm, Subspace.finrank_add_finrank_dualCoannihilator_eq]

end FurtherTheory.Faithful

end
