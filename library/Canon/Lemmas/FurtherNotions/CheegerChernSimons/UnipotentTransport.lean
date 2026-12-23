/-
Path transports with values in a subgroup on the paths of a subspace.
-/
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Lemmas.FurtherNotions.FlatFamilies.Potentials
import Canon.Ptolemy.BoundaryUnipotent

/-!
# Transports that are unipotent on a subspace

Let `ρ` be a representation of the fundamental group of a path-connected space that takes the
subgroup of every path component of a subset `A` into a conjugate of a subgroup `N`. Then `ρ` is
the holonomy of a path transport whose values on the paths inside `A` lie in `N`. So a
boundary-unipotent representation of a manifold comes from a map of pairs from the manifold and its
boundary to the classifying spaces of `SL(n, ℂ)` and of its group `N` of upper unitriangular
matrices.

## Main results

* `PathTransport.exists_mem_of_peripheral`: the transport, for any group and subgroup.
* `FundamentalGroup.IsUnipotentOn.exists_pathTransport`: the case of unipotent representations.
-/

open MulOpposite Matrix

universe u v

namespace PathTransport

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- On a path-connected space every representation of the fundamental group is the holonomy of a
path transport, a loop going to the value on the reversed loop: the transport is covariant, while
the product of the fundamental group runs the right factor first. -/
theorem exists_apply_eq_symm [PathConnectedSpace X] {x₀ : X} (ρ : FundamentalGroup X x₀ →* G) :
    ∃ τ : PathTransport X G, ∀ γ : Path x₀ x₀,
      τ.toFun γ = ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ.symm)) := by
  obtain ⟨τ, hτ⟩ := exists_loopHom_eq_id x₀
  refine ⟨τ.map (ρ.comp (MulEquiv.inv' (FundamentalGroup X x₀)).symm.toMonoidHom), fun γ => ?_⟩
  have e : τ.toFun γ = op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
    rw [← loopHom_apply, hτ, MonoidHom.id_apply]
  show ρ (unop (τ.toFun γ))⁻¹ = _
  rw [e]
  rfl

/-- A path transport that takes the loops of every path component of `A`, at one point of the
component, into a conjugate of `N` has a gauge transform with values in `N` on all paths of `A`. -/
theorem exists_gauge_mem (τ : PathTransport X G) (A : Set X) (N : Subgroup G)
    (h : ∀ a : A, ∃ g : G, ∀ l : Path a a,
      g⁻¹ * τ.toFun (l.map continuous_subtype_val) * g ∈ N) :
    ∃ φ : X → G, ∀ {x y : X} (γ : Path x y), (∀ t, γ t ∈ A) → (τ.gauge φ).toFun γ ∈ N := by
  classical
  choose g hg using h
  let b : A → A := fun x => (Quotient.mk (pathSetoid A) x).out
  have hj : ∀ x, Joined (b x) x := fun x => Quotient.mk_out (s := pathSetoid A) x
  refine ⟨fun x => if hx : x ∈ A then
    (τ.toFun ((hj ⟨x, hx⟩).somePath.map continuous_subtype_val))⁻¹ * g (b ⟨x, hx⟩) else 1,
    fun {x y} γ hγ => ?_⟩
  have hx : x ∈ A := γ.source ▸ hγ 0
  have hy : y ∈ A := γ.target ▸ hγ 1
  let l : Path (⟨x, hx⟩ : A) ⟨y, hy⟩ :=
    ⟨⟨fun t => ⟨γ t, hγ t⟩, γ.continuous.subtype_mk _⟩, Subtype.ext γ.source,
      Subtype.ext γ.target⟩
  have hb : b ⟨y, hy⟩ = b ⟨x, hx⟩ :=
    congrArg Quotient.out (Quotient.sound (s := pathSetoid A) ⟨l.symm⟩)
  rw [gauge_toFun, dif_pos hx, dif_pos hy]
  have key : ∀ c, c = b ⟨x, hx⟩ → ∀ q : Path c ⟨y, hy⟩,
      ((τ.toFun ((hj ⟨x, hx⟩).somePath.map continuous_subtype_val))⁻¹ * g (b ⟨x, hx⟩))⁻¹ *
        τ.toFun γ * ((τ.toFun (q.map continuous_subtype_val))⁻¹ * g c) ∈ N := by
    rintro _ rfl q
    have e := hg _ (((hj ⟨x, hx⟩).somePath.trans l).trans q.symm)
    rw [Path.map_trans, Path.map_trans, map_trans, map_trans, ← Path.map_symm, toFun_symm] at e
    convert e using 1
    have : l.map continuous_subtype_val = γ := rfl
    rw [this]
    group
  exact key _ hb _

/-- Let `ρ` be a representation of the fundamental group of a path-connected space that takes every
subgroup carried by `A` into a conjugate of `N`. Then `ρ` is, up to conjugation, the holonomy of a
path transport with values in `N` on the paths of `A`. -/
theorem exists_mem_of_peripheral [PathConnectedSpace X] {x₀ : X} (ρ : FundamentalGroup X x₀ →* G)
    (A : Set X) (N : Subgroup G)
    (h : ∀ (a : A) (γ : Path (a : X) x₀), ∃ P : G,
      ∀ z ∈ FundamentalGroup.peripheralSubgroupB A a γ, P⁻¹ * ρ z * P ∈ N) :
    ∃ τ : PathTransport X G,
      (∀ {x y : X} (γ : Path x y), (∀ t, γ t ∈ A) → τ.toFun γ ∈ N) ∧
      ∃ a, ∀ γ : Path x₀ x₀, τ.toFun γ =
        a * ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ.symm)) * a⁻¹ := by
  obtain ⟨τ, hτ⟩ := exists_apply_eq_symm ρ
  obtain ⟨φ, hφ⟩ := τ.exists_gauge_mem A N fun a => by
    let δ : Path (a : X) x₀ := PathConnectedSpace.somePath _ _
    obtain ⟨P, hP⟩ := h a δ
    refine ⟨τ.toFun δ * P, fun l => ?_⟩
    have e := hP _ ((FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop A a δ _).2
      ⟨l.symm, rfl⟩)
    have e' : ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (δ.symm.trans ((l.symm.map continuous_subtype_val).trans δ)))) =
        (τ.toFun δ)⁻¹ * (τ.toFun (l.map continuous_subtype_val) * τ.toFun δ) := by
      rw [← toFun_symm, ← map_trans, ← map_trans, hτ]
      congr 2
      simp only [Path.trans_symm, Path.symm_symm, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.trans_assoc]
    rw [e'] at e
    convert e using 1
    group
  refine ⟨τ.gauge φ, hφ, (φ x₀)⁻¹, fun γ => ?_⟩
  rw [gauge_toFun, hτ, inv_inv]

end PathTransport

namespace FundamentalGroup

/-- A representation of the fundamental group of a path-connected space in `SL(n, ℂ)` that is
unipotent on `A` is, up to conjugation, the holonomy of a path transport with upper unitriangular
values on the paths of `A`. -/
theorem IsUnipotentOn.exists_pathTransport {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    {A : Set X} {x₀ : X} {n : ℕ} {ρ : FundamentalGroup X x₀ →* SpecialLinearGroup (Fin n) ℂ}
    (hρ : IsUnipotentOn A ρ) :
    ∃ τ : PathTransport X (SpecialLinearGroup (Fin n) ℂ),
      (∀ {x y : X} (γ : Path x y), (∀ t, γ t ∈ A) →
        τ.toFun γ ∈ Ptolemy.unipotentSubgroup n) ∧
      ∃ a, ∀ γ : Path x₀ x₀,
        τ.toFun γ = a * ρ (fromPath (Path.Homotopic.Quotient.mk γ.symm)) * a⁻¹ :=
  PathTransport.exists_mem_of_peripheral ρ A _ hρ

end FundamentalGroup
