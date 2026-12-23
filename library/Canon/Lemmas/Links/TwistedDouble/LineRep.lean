/-
Projective representations of dimension one.
-/
import Canon.Lemmas.Links.TwistedDouble.InvariantSubspace
import Canon.TensorCat.Simples
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Projective representations of dimension one

A function `μ` from a group `L` to the units of a field with `μ x μ y = ψ (x, y) μ (x y)` is a
`ψ`-projective representation of dimension one, `Published.TwistedDouble.lineRep μ h`. Two of them are
isomorphic only if they are equal (`Published.TwistedDouble.eq_of_lineRep_iso`). If `L` is commutative
and `ψ` is symmetric, then every simple `ψ`-projective representation over an algebraically closed
field is of this form (`Published.TwistedDouble.exists_iso_lineRep`).
-/

universe w u₁

open CategoryTheory RepresentationTheory

noncomputable section

namespace Published.TwistedDouble

variable {k : Type w} [Field k] {L : Type u₁} [Group L] {ψ : L → L → kˣ}

/-- The projective representation of dimension one in which `x` acts as the scalar `μ x`. -/
def lineRep (μ : L → kˣ) (h : ∀ x y, μ x * μ y = ψ x y * μ (x * y)) :
    TwistedFDRep.Obj.{w, u₁, w} k L ψ :=
  .mk k (fun x => Units.map (algebraMap k (Module.End k k)).toMonoidHom (μ x)) fun x y =>
    LinearMap.ext fun c => by
      change (μ x : k) * ((μ y : k) * c) = (ψ x y : k) * ((μ (x * y) : k) * c)
      rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, h]

theorem ρ_lineRep_apply (μ : L → kˣ) (h : ∀ x y, μ x * μ y = ψ x y * μ (x * y)) (x : L)
    (c : (lineRep μ h).V) : ((lineRep μ h).ρ x : _ →ₗ[k] _) c = (μ x : k) • c :=
  rfl

instance simple_lineRep (μ : L → kˣ) (h : ∀ x y, μ x * μ y = ψ x y * μ (x * y)) :
    Simple (lineRep μ h) :=
  simple_projective_iff.2 ⟨inferInstanceAs (Nontrivial k), fun N _ => eq_bot_or_eq_top (α := Ideal k) N⟩

/-- Isomorphic projective representations of dimension one are given by the same scalars. -/
theorem eq_of_lineRep_iso {μ μ' : L → kˣ} {h : ∀ x y, μ x * μ y = ψ x y * μ (x * y)}
    {h' : ∀ x y, μ' x * μ' y = ψ x y * μ' (x * y)} (f : lineRep μ h ≅ lineRep μ' h') : μ = μ' := by
  let F : k →ₗ[k] k := TwistedFDRep.toLinearMap f.hom
  let F' : k →ₗ[k] k := TwistedFDRep.toLinearMap f.inv
  have hF : F' (F 1) = 1 :=
    LinearMap.congr_fun (congrArg TwistedFDRep.toLinearMap f.hom_inv_id) (1 : k)
  have h0 : F 1 ≠ 0 := fun h0 => one_ne_zero (α := k) (by rw [← hF, h0, map_zero])
  funext x
  have hx : F ((μ x : k) * 1) = (μ' x : k) * F 1 :=
    LinearMap.congr_fun (TwistedFDRep.toLinearMap_comp_ρ f.hom x) (1 : k)
  rw [← smul_eq_mul (μ x : k), map_smul, smul_eq_mul] at hx
  exact Units.ext (mul_right_cancel₀ h0 hx)

/-- If the operators of a simple projective representation over an algebraically closed field commute,
then they are scalars. -/
theorem exists_ρ_eq_smul [IsAlgClosed k] (V : TwistedFDRep.Obj.{w, u₁, w} k L ψ) [Simple V]
    (hV : ∀ x y, (V.ρ x : V.V →ₗ[k] V.V) ∘ₗ (V.ρ y : V.V →ₗ[k] V.V) =
      (V.ρ y : V.V →ₗ[k] V.V) ∘ₗ (V.ρ x : V.V →ₗ[k] V.V)) (x : L) :
    ∃ c : kˣ, ∀ v, (V.ρ x : V.V →ₗ[k] V.V) v = (c : k) • v := by
  obtain ⟨h₁, h₂⟩ := (simple_projective_iff (X := V)).1 inferInstance
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (V.ρ x : V.V →ₗ[k] V.V)
  have hx (v : V.V) : (V.ρ x : V.V →ₗ[k] V.V) v = c • v := by
    rw [← Module.End.mem_eigenspace_iff, (h₂ (Module.End.eigenspace _ c) fun y w hw => ?_).resolve_left hc]
    · exact Submodule.mem_top
    · rw [Module.End.mem_eigenspace_iff] at hw ⊢
      refine (LinearMap.congr_fun (hV x y) w).trans ?_
      rw [LinearMap.comp_apply, hw, map_smul]
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv⟩ := exists_ne (0 : V.V)
    exact hv ((V.ρ x).toLinearEquiv.injective ((hx v).trans ((zero_smul k v).trans (map_zero _).symm)))
  exact ⟨Units.mk0 c hc0, hx⟩

/-- If `L` is commutative and `ψ` is symmetric, then a simple `ψ`-projective representation of `L` over
an algebraically closed field has dimension one. -/
theorem exists_iso_lineRep [IsAlgClosed k] (hL : ∀ x y : L, x * y = y * x)
    (hψ : ∀ x y, ψ x y = ψ y x) (V : TwistedFDRep.Obj.{w, u₁, w} k L ψ) [Simple V] :
    ∃ (μ : L → kˣ) (h : ∀ x y, μ x * μ y = ψ x y * μ (x * y)), Nonempty (V ≅ lineRep μ h) := by
  choose μ hμ using exists_ρ_eq_smul V fun x y => by rw [V.map_mul, V.map_mul, hL x y, hψ x y]
  obtain ⟨h₁, h₂⟩ := (simple_projective_iff (X := V)).1 inferInstance
  obtain ⟨v, hv⟩ := exists_ne (0 : V.V)
  have hspan : Submodule.span k {v} = ⊤ := (h₂ _ fun x w hw => by
    rw [hμ]
    exact Submodule.smul_mem _ _ hw).resolve_left fun h0 => hv (Submodule.span_singleton_eq_bot.1 h0)
  have hmul (x y : L) : μ x * μ y = ψ x y * μ (x * y) := by
    have h := LinearMap.congr_fun (V.map_mul x y) v
    rw [LinearMap.comp_apply, LinearMap.smul_apply, hμ, hμ, hμ, smul_smul, smul_smul] at h
    exact Units.ext (smul_left_injective k hv h)
  let φ : V.V ≃ₗ[k] k :=
    ((LinearEquiv.toSpanNonzeroSingleton k V.V v hv).trans (LinearEquiv.ofTop _ hspan)).symm
  exact ⟨μ, hmul, ⟨projIsoMk (X := V) (Y := lineRep μ hmul) φ fun x w =>
    (congrArg φ (hμ x w)).trans (map_smul φ _ w)⟩⟩

/-- The simple `ψ`-projective representations of a commutative group `L` over an algebraically closed
field, for a symmetric `ψ`, are classified by the functions `μ` with `μ x μ y = ψ (x, y) μ (x y)`. -/
def lineEquiv [IsAlgClosed k] (hL : ∀ x y : L, x * y = y * x) (hψ : ∀ x y, ψ x y = ψ y x) :
    {μ : L → kˣ // ∀ x y, μ x * μ y = ψ x y * μ (x * y)} ≃
      TensorCat.SimpleClass (TwistedFDRep.Obj.{w, u₁, w} k L ψ) :=
  .ofBijective (fun μ => TensorCat.SimpleClass.mk (lineRep μ.1 μ.2)) <| by
    constructor
    · intro μ μ' h
      obtain ⟨f⟩ : Nonempty (lineRep μ.1 μ.2 ≅ lineRep μ'.1 μ'.2) := Quotient.exact h
      exact Subtype.ext (eq_of_lineRep_iso f)
    · intro a
      obtain ⟨⟨V, hV⟩, rfl⟩ := a.exists_rep
      obtain ⟨μ, h, ⟨f⟩⟩ := exists_iso_lineRep hL hψ V
      exact ⟨⟨μ, h⟩, Quotient.sound ⟨f.symm⟩⟩

end Published.TwistedDouble
