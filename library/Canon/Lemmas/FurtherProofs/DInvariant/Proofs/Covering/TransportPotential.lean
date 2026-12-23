import Canon.Lemmas.Covering.Existence
import Mathlib.AlgebraicTopology.SimplicialObject.Basic

/-!
# Potentials of a path transport

A *potential* of a path transport `τ` with values in a group `G` on a subset `P` of the space is
a function `u` to `G` such that the transport of every path inside `P`, from `a` to `b`, is
`(u a)⁻¹ * u b`: on `P` the transport is the gauge transform by `u` of the trivial one.

* `FurtherProofs.DInvariant.PathTransport.IsPotentialOn`: the potentials of a path transport on a
  subset.
* `FurtherProofs.DInvariant.PathTransport.IsPotentialOn.exists_const_mul`: two potentials on a
  path-connected subset differ by a constant factor on the left.
* `FurtherProofs.DInvariant.PathTransport.IsPotentialOn.iUnion`: a function which is a potential
  on each of a family of open subsets is a potential on their union. -/

open Set Topology unitInterval

universe u v

namespace FurtherProofs.DInvariant.PathTransport

open _root_.PathTransport

open FurtherProofs.DInvariant

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- The function `u` is a potential of the path transport `τ` on the set `P`: the transport of
every path from `a` to `b` which stays inside `P` is `(u a)⁻¹ * u b`. -/
def IsPotentialOn (τ : PathTransport X G) (P : Set X) (u : X → G) : Prop :=
  ∀ ⦃a b : X⦄ (γ : Path a b), (∀ t, γ t ∈ P) → τ.toFun γ = (u a)⁻¹ * u b

namespace IsPotentialOn

variable {τ : PathTransport X G} {P Q : Set X} {u u' : X → G}

/-- A potential on a set is a potential on every smaller set. -/
theorem mono (h : τ.IsPotentialOn P u) (hQ : Q ⊆ P) : τ.IsPotentialOn Q u :=
  fun _ _ γ hγ => h γ fun t => hQ (hγ t)

/-- A function which agrees on `P` with a potential on `P` is a potential on `P`. -/
theorem congr (h : τ.IsPotentialOn P u) (hu : EqOn u u' P) : τ.IsPotentialOn P u' := by
  intro a b γ hγ
  have ha : a ∈ P := by simpa using hγ 0
  have hb : b ∈ P := by simpa using hγ 1
  rw [h γ hγ, hu ha, hu hb]

/-- The product of a constant, on the left, and a potential is a potential. -/
theorem const_mul (h : τ.IsPotentialOn P u) (c : G) : τ.IsPotentialOn P fun x => c * u x := by
  intro a b γ hγ
  rw [h γ hγ]
  group

/-- Two potentials on a path-connected set differ by a constant factor on the left. -/
theorem exists_const_mul (h : τ.IsPotentialOn P u) (h' : τ.IsPotentialOn P u')
    (hP : IsPathConnected P) : ∃ c : G, ∀ x ∈ P, u' x = c * u x := by
  obtain ⟨x₀, hx₀, hj⟩ := hP
  refine ⟨u' x₀ * (u x₀)⁻¹, fun x hx => ?_⟩
  have e := (h (hj hx).somePath (hj hx).somePath_mem).symm.trans
    (h' (hj hx).somePath (hj hx).somePath_mem)
  rw [mul_assoc, e, mul_inv_cancel_left]

/-- A function which is a potential on each of a family of open sets is a potential on their
union. -/
theorem iUnion {ι : Type*} {P : ι → Set X} (hP : ∀ i, IsOpen (P i))
    (h : ∀ i, τ.IsPotentialOn (P i) u) : τ.IsPotentialOn (⋃ i, P i) u := by
  intro a b γ hγ
  have hc₁ : ∀ i, IsOpen (γ ⁻¹' P i) := fun i => (hP i).preimage γ.continuous
  have hc₂ : (univ : Set I) ⊆ ⋃ i, γ ⁻¹' P i := fun t _ => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hγ t)
    exact mem_iUnion.2 ⟨i, hi⟩
  obtain ⟨t, ht0, htmono, ⟨n, hn⟩, ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hc₁ hc₂
  have key : ∀ m, τ.toFun (γ.subpath 0 (t m)) = (u (γ 0))⁻¹ * u (γ (t m)) := by
    intro m
    induction m with
    | zero => rw [ht0, Path.subpath_self, map_refl, inv_mul_cancel]
    | succ m ih =>
      obtain ⟨i, hi⟩ := ht m
      have hm : τ.toFun (γ.subpath (t m) (t (m + 1))) =
          (u (γ (t m)))⁻¹ * u (γ (t (m + 1))) := by
        refine h i _ fun s => ?_
        have hmem : γ.subpath (t m) (t (m + 1)) s ∈ range (γ.subpath (t m) (t (m + 1))) :=
          ⟨s, rfl⟩
        rw [Path.range_subpath_of_le γ _ _ (htmono (Nat.le_succ m))] at hmem
        obtain ⟨r, hr, hrs⟩ := hmem
        rw [← hrs]
        exact hi hr
      rw [← τ.map_subpath_mul γ 0 (t m) (t (m + 1)), ih, hm, mul_assoc, mul_inv_cancel_left]
  have h1 := key n
  rw [hn n le_rfl, Path.subpath_zero_one, map_cast] at h1
  rw [h1]
  simp

end IsPotentialOn

end FurtherProofs.DInvariant.PathTransport
