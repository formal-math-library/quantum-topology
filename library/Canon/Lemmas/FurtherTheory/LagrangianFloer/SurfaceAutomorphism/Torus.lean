/-
Automorphisms of the fundamental group of a closed surface of genus one.
-/
import Canon.Lemmas.FloerAnalysis.CLS.SmallGenus
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FundamentalGroup.TorusMonomial
import Canon.Lemmas.Topology.TorusLoop

/-!
# Automorphisms of the fundamental group of a torus

The fundamental group of the torus is `ℤ²`, an automorphism of which is an invertible integer
matrix, and such a matrix acts on `Circle × Circle` by a pair of monomials.  So every automorphism
of the fundamental group of a closed surface of genus one comes from a homeomorphism that fixes the
base point.

## Main results

* `FurtherTheory.LagrangianFloer.exists_units_matrix_mulAut`: the matrix of an automorphism.
* `FurtherTheory.LagrangianFloer.exists_homeomorph_map_eq_of_torus`: the homeomorphism.
-/

open FundamentalGroup Multiplicative Torus

namespace FurtherTheory.LagrangianFloer

/-- Every automorphism of `ℤ²` is given by an invertible integer matrix. -/
theorem exists_units_matrix_mulAut (φ : MulAut (Multiplicative ℤ × Multiplicative ℤ)) :
    ∃ A : (Matrix (Fin 2) (Fin 2) ℤ)ˣ, ∀ u : Multiplicative ℤ × Multiplicative ℤ,
      φ u = (u.1 ^ A.1 0 0 * u.2 ^ A.1 0 1, u.1 ^ A.1 1 0 * u.2 ^ A.1 1 1) := by
  have key (ψ : MulAut (Multiplicative ℤ × Multiplicative ℤ)) :
      ∃ A : Matrix (Fin 2) (Fin 2) ℤ, ∀ u : Multiplicative ℤ × Multiplicative ℤ,
        ψ u = (u.1 ^ A 0 0 * u.2 ^ A 0 1, u.1 ^ A 1 0 * u.2 ^ A 1 1) := by
    refine ⟨!![toAdd (ψ (ofAdd 1, 1)).1, toAdd (ψ (1, ofAdd 1)).1;
      toAdd (ψ (ofAdd 1, 1)).2, toAdd (ψ (1, ofAdd 1)).2], fun u => ?_⟩
    have hu : u = (ofAdd 1, 1) ^ toAdd u.1 * (1, ofAdd 1) ^ toAdd u.2 := by
      refine Prod.ext (toAdd.injective ?_) (toAdd.injective ?_) <;> simp
    conv_lhs => rw [hu, map_mul, map_zpow, map_zpow]
    refine Prod.ext (toAdd.injective ?_) (toAdd.injective ?_) <;> simp <;> ring
  have comp {ψ χ : MulAut (Multiplicative ℤ × Multiplicative ℤ)} {A B : Matrix (Fin 2) (Fin 2) ℤ}
      (hA : ∀ u, ψ u = (u.1 ^ A 0 0 * u.2 ^ A 0 1, u.1 ^ A 1 0 * u.2 ^ A 1 1))
      (hB : ∀ u, χ u = (u.1 ^ B 0 0 * u.2 ^ B 0 1, u.1 ^ B 1 0 * u.2 ^ B 1 1))
      (h : ∀ u, ψ (χ u) = u) : A * B = 1 := by
    have h₁ := h (ofAdd 1, 1)
    have h₂ := h (1, ofAdd 1)
    rw [hB, hA, Prod.ext_iff, ← toAdd.injective.eq_iff, ← toAdd.injective.eq_iff] at h₁ h₂
    simp only [one_zpow, mul_one, one_mul, toAdd_mul, toAdd_zpow, toAdd_ofAdd, toAdd_one,
      smul_eq_mul] at h₁ h₂
    rw [A.eta_fin_two, B.eta_fin_two, Matrix.mul_fin_two, Matrix.one_fin_two]
    congr! <;> linarith
  obtain ⟨A, hA⟩ := key φ
  obtain ⟨B, hB⟩ := key φ⁻¹
  exact ⟨⟨A, B, comp hA hB (MulAut.apply_inv_self _ φ), comp hB hA (MulAut.inv_apply_self _ φ)⟩, hA⟩

/-- **Automorphisms of the group of a torus come from homeomorphisms**: every automorphism of the
fundamental group of a closed surface of genus one is induced by a homeomorphism that fixes the
base point. -/
theorem exists_homeomorph_map_eq_of_torus {S : Type*} [TopologicalSpace S]
    (hS : Surface.IsOfType S 1 0 0) {x : S} (φ : MulAut (FundamentalGroup S x)) :
    ∃ (f : S ≃ₜ S) (hx : f x = x), ∀ a, mapOfEq (f : C(S, S)) hx a = φ a := by
  obtain ⟨F⟩ := FloerAnalysis.SmallGenus.nonempty_homeomorph_standard hS
  -- a homeomorphism onto `Circle × Circle` that carries `x` to the neutral element
  let G := F.trans Surface.torusHomeomorphStandard.symm
  let e := G.trans (Homeomorph.mulLeft (G x)⁻¹)
  have he : (e : C(S, Circle × Circle)) x = (1, 1) := inv_mul_cancel (G x)
  -- the group of `S` in winding numbers
  have hb : Function.Bijective (mapOfEq (e : C(S, Circle × Circle)) he) :=
    bijective_mapOfEq_of_homotopicRel _ (e.symm : C(Circle × Circle, S)) he
      ((congrArg e.symm he).symm.trans (e.symm_apply_apply x))
      (by rw [e.symm_comp_toContinuousMap]; exact .refl _)
      (by rw [e.toContinuousMap_comp_symm]; exact .refl _)
  let θ := (MulEquiv.ofBijective _ hb).trans (torusEquiv 1 1)
  obtain ⟨A, hA⟩ := exists_units_matrix_mulAut (θ.symm.trans (φ.trans θ))
  -- the monomials of the matrix
  let m := monomialMap A.1
  have hm : m (1, 1) = (1, 1) := by simp [m, monomialMap_apply]
  have hT (y : Circle × Circle) (h : m (1, 1) = y) (α : FundamentalGroup (Circle × Circle) (1, 1)) :
      torusEquiv y.1 y.2 (mapOfEq m h α) =
        ((torusEquiv 1 1 α).1 ^ A.1 0 0 * (torusEquiv 1 1 α).2 ^ A.1 0 1,
          (torusEquiv 1 1 α).1 ^ A.1 1 0 * (torusEquiv 1 1 α).2 ^ A.1 1 1) := by
    subst h
    rw [mapOfEq_rfl_apply]
    exact torusEquiv_map_monomial m _ _ _ _ (fun _ _ => rfl) 1 1 α
  let f := e.trans ((monomialHomeo A).trans e.symm)
  have hc : (e : C(S, Circle × Circle)).comp (f : C(S, S)) = m.comp (e : C(S, Circle × Circle)) :=
    ContinuousMap.ext fun s => e.apply_symm_apply _
  have hf : f x = x := e.injective ((DFunLike.congr_fun hc x).trans
    ((congrArg m he).trans (hm.trans he.symm)))
  refine ⟨f, hf, fun a => θ.injective ?_⟩
  have h := DFunLike.congr_fun (mapOfEq_comp (f : C(S, S)) _ hf he ((congrArg e hf).trans he)) a
  simp only [hc] at h
  rw [← mapOfEq_comp _ m he hm] at h
  calc θ (mapOfEq (f : C(S, S)) hf a)
      = torusEquiv 1 1 (mapOfEq m hm (mapOfEq (e : C(S, Circle × Circle)) he a)) :=
        congrArg (torusEquiv 1 1) h
    _ = (θ.symm.trans (φ.trans θ)) (θ a) := (hT _ hm _).trans (hA _).symm
    _ = θ (φ a) := congrArg (fun b => θ (φ b)) (θ.symm_apply_apply a)

end FurtherTheory.LagrangianFloer
