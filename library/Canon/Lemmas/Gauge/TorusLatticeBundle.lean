/-
Three-space over the three-torus, as a principal bundle for the integral lattice.
-/
import Canon.Lemmas.Gauge.DiscreteBundle
import Canon.Lemmas.Gauge.TorusUnitsBundle

/-!
# The lattice bundle over the three-torus

Three-space is a principal bundle over the torus `ℝ³/ℤ³` for the lattice `ℤ³`, in two ways: a
vector of the lattice acts by adding it or by subtracting it.  The two have the same total space,
projection and flat connection.

* `Gauge.TorusLattice.bundle`: the two bundles.
* `Gauge.TorusLattice.not_exists_equivariant`: no equivariant diffeomorphism between them lies over
  a diffeomorphism of the torus that keeps the coordinate framing.
-/

open MulOpposite Set
open scoped Manifold ContDiff
open Manifold (FlatTorus)

noncomputable section

namespace Gauge.TorusLattice

open PrincipalBundle TorusQuaternion

/-- The integral lattice of three-space, written multiplicatively. -/
def Lattice : Type := Multiplicative (FlatTorus.projHom 3).ker

instance : CommGroup Lattice :=
  inferInstanceAs (CommGroup (Multiplicative (FlatTorus.projHom 3).ker))

instance : TopologicalSpace Lattice :=
  inferInstanceAs (TopologicalSpace (Multiplicative (FlatTorus.projHom 3).ker))

instance : DiscreteTopology Lattice :=
  haveI := FlatTorus.discreteTopology_ker_projHom 3
  inferInstanceAs (DiscreteTopology (Multiplicative (FlatTorus.projHom 3).ker))

instance : ChartedSpace (Fin 0 → ℝ) Lattice := ChartedSpace.ofDiscreteTopology

instance : LieGroup 𝓘(ℝ, Fin 0 → ℝ) ∞ Lattice :=
  { IsManifold.of_discreteTopology (𝕜 := ℝ) (E := Fin 0 → ℝ) (M := Lattice) ∞ with
    contMDiff_mul := contMDiff_of_discreteTopology
    contMDiff_inv := contMDiff_of_discreteTopology }

/-- A vector of the lattice. -/
def vec (g : Lattice) : R3 := (Multiplicative.toAdd (α := (FlatTorus.projHom 3).ker) g : R3)

theorem vec_mul (g h : Lattice) : vec (g * h) = vec g + vec h := rfl

theorem vec_injective : Function.Injective vec := Subtype.val_injective

theorem proj_add_vec (x : R3) (c : ℤˣ) (g : Lattice) :
    FlatTorus.proj (x + (c : ℤ) • vec g) = FlatTorus.proj x := by
  have h : FlatTorus.projHom 3 (x + (c : ℤ) • vec g) = FlatTorus.projHom 3 x := by
    rw [map_add, map_zsmul, show FlatTorus.projHom 3 (vec g) = 0 from
      (Multiplicative.toAdd (α := (FlatTorus.projHom 3).ker) g).2, smul_zero, add_zero]
  exact h

/-- Two points over one point of the torus differ by one vector of the lattice. -/
theorem existsUnique_vec {x y : R3} (c : ℤˣ) (h : FlatTorus.proj x = FlatTorus.proj y) :
    ∃! g : Lattice, x + (c : ℤ) • vec g = y := by
  have hc (z : R3) : (c : ℤ) • (c : ℤ) • z = z := by
    rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
  have h0 : (c : ℤ) • (y - x) ∈ (FlatTorus.projHom 3).ker := by
    rw [AddMonoidHom.mem_ker, map_zsmul, map_sub, FlatTorus.projHom_apply, FlatTorus.projHom_apply,
      h, sub_self, smul_zero]
  refine ⟨Multiplicative.ofAdd (⟨_, h0⟩ : (FlatTorus.projHom 3).ker), ?_, fun g hg => ?_⟩
  · change x + (c : ℤ) • (c : ℤ) • (y - x) = y
    rw [hc, add_sub_cancel]
  · refine vec_injective ?_
    change vec g = (c : ℤ) • (y - x)
    rw [← hg, add_sub_cancel_left, hc]

/-- The lattice acts on three-space by translations, with the sign `c`. -/
@[reducible]
def action (c : ℤˣ) : MulAction Latticeᵐᵒᵖ R3 where
  smul g x := x + (c : ℤ) • vec g.unop
  one_smul x := by
    change x + (c : ℤ) • (0 : R3) = x
    rw [smul_zero, add_zero]
  mul_smul a b x := by
    change x + (c : ℤ) • (vec b.unop + vec a.unop) = x + (c : ℤ) • vec b.unop + (c : ℤ) • vec a.unop
    rw [smul_add, add_assoc]

/-- Three-space over the torus, where a vector of the lattice is added or subtracted. -/
def bundle (c : ℤˣ) : PrincipalBundle.{0} Lattice T3 :=
  letI := action c
  haveI : ContinuousSMul Latticeᵐᵒᵖ R3 :=
    ⟨continuous_prod_of_discrete_left.mpr fun g =>
      show Continuous fun x : R3 => x + (c : ℤ) • vec g.unop from
        continuous_id.add continuous_const⟩
  ofIsCoveringMap FlatTorus.proj (isCoveringMap_flatTorus_proj 3) FlatTorus.proj_surjective
    (fun g x => proj_add_vec x c g.unop)
    (fun x y h => by
      obtain ⟨g, hg, hu⟩ := existsUnique_vec c h
      exact ⟨op g, hg, fun a ha => unop_injective (hu a.unop ha)⟩)

instance (c : ℤˣ) : ChartedSpace R3 (bundle c).E := inferInstanceAs (ChartedSpace R3 R3)

instance (c : ℤˣ) : IsManifold (𝓡 3) ∞ (bundle c).E := inferInstanceAs (IsManifold (𝓡 3) ∞ R3)

theorem isSmooth_bundle (c : ℤˣ) : (bundle c).IsSmooth (𝓡 3) 𝓘(ℝ, Fin 0 → ℝ) (𝓡 3) :=
  isSmooth_of_isLocalDiffeomorph (FlatTorus.isLocalDiffeomorph_proj ∞) fun g =>
    show ContMDiff (𝓡 3) (𝓡 3) ∞ fun x : R3 => x + (c : ℤ) • vec g from
      (contDiff_id.add contDiff_const).contMDiff

/-- The only connection form, zero. -/
def form (c : ℤˣ) (p : (bundle c).E) :
    TangentSpace (𝓡 3) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, Fin 0 → ℝ) Lattice :=
  (0 : R3 →L[ℝ] (Fin 0 → ℝ))

theorem form_mem (c : ℤˣ) :
    form c ∈ (bundle c).connections 𝓘(ℝ, Fin 0 → ℝ) (𝓡 3) (isSmooth_bundle c) :=
  ⟨(contMDiff_const (c := (0 : Fin 0 → ℝ))).congr fun _ =>
      Subsingleton.elim (α := Fin 0 → ℝ) _ _,
    fun _ _ _ => Subsingleton.elim (α := Fin 0 → ℝ) _ _,
    fun _ _ => Subsingleton.elim (α := Fin 0 → ℝ) _ _⟩

/-- **The two bundles differ.**  A diffeomorphism of three-space over a diffeomorphism of the torus
that keeps the coordinate framing is a translation, so it does not turn the addition of vectors of
the lattice into their subtraction. -/
theorem not_exists_equivariant {φ : T3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ T3} {Φ : R3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ R3}
    (hf : ∀ x v, framing (φ x) v = mfderiv (𝓡 3) (𝓡 3) φ x (framing x v))
    (hp : ∀ p, FlatTorus.proj (Φ p) = φ (FlatTorus.proj p)) :
    ¬ ∀ (g : Lattice) p, Φ (p + vec g) = Φ p - vec g := by
  intro h
  have hd (p : R3) : DifferentiableAt ℝ Φ p :=
    (Φ.contMDiff.contDiff.differentiable (by simp)) p
  have h1 (p : R3) : fderiv ℝ Φ p = ContinuousLinearMap.id ℝ R3 := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h2 := mfderiv_comp_apply p
      ((FlatTorus.contMDiff_proj 1 (Φ p)).mdifferentiableAt one_ne_zero)
      (Φ.mdifferentiable (by simp) p) v
    have h3 := mfderiv_comp_apply p (φ.mdifferentiable (by simp) (FlatTorus.proj p))
      ((FlatTorus.contMDiff_proj 1 p).mdifferentiableAt one_ne_zero) v
    rw [FlatTorus.mfderiv_proj, show (FlatTorus.proj ∘ Φ : R3 → T3) = φ ∘ FlatTorus.proj from
      funext hp, h3, FlatTorus.mfderiv_proj, mfderiv_eq_fderiv] at h2
    exact h2.symm.trans (hf (FlatTorus.proj p) v).symm
  have h4 := is_const_of_fderiv_eq_zero (f := fun q => Φ q - q) (𝕜 := ℝ)
    (fun p => (hd p).fun_sub differentiableAt_fun_id) fun p => by
      have h5 := fderiv_fun_sub (hd p) (differentiableAt_fun_id (𝕜 := ℝ) (x := p))
      rw [h1, fderiv_fun_id, sub_self] at h5
      exact h5
  obtain ⟨g, hg⟩ := @exists_ne _ (FlatTorus.nontrivial_ker_projHom 2) 1
  refine hg (vec_injective (?_ : vec g = 0))
  have h6 : Φ (0 + vec g) - (0 + vec g) = Φ 0 - 0 := h4 _ _
  rw [h g 0, zero_add, sub_zero, sub_sub, sub_eq_self, ← two_smul ℝ] at h6
  exact (smul_eq_zero_iff_right two_ne_zero).1 h6

end Gauge.TorusLattice

end
