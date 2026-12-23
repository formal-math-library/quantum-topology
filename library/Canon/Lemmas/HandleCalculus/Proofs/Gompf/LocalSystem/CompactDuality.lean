/-
Cochains near a compact set whose cap products with a fundamental chain are null.
-/
import Canon.Bridge.Proofs.TopManifold.LefschetzModTwo
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Push

/-!
# Duality at a compact set

Near a closed subset `P` of a compact manifold a cocycle is a coboundary as soon as its cap product
with a fundamental chain bounds modulo the chains that miss `P`.

## Main results

* `Canon.EdgeTwist.eventually_exists_sub_coboundary_mem`: duality for a twist of an open subset.
* `Canon.EdgeTwist.eventually_exists_eq_coboundary`: duality for constant coefficients.
-/

open Finsupp Set Filter Topology

noncomputable section

namespace Canon.EdgeTwist

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {R : Type} [CommRing R]
  {W B P : Set X} {n k j : ℕ}

omit [T2Space X] [CompactSpace X] in
/-- A chain of one degree that misses a set does so among the chains of all degrees. -/
theorem inclDegree_mem_offChains_of_awayChains {c : TwistedChains W R j}
    (hc : c ∈ awayChains R (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' P) j) :
    inclDegree j c ∈ offChains R W B P := by
  classical
  rw [mem_awayChains_iff] at hc
  intro p hp
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp)
  exact hc σ hσ

variable (θ : EdgeTwist W R) {μ : TwistedChains X R (n + 1)} (hW : IsOpen W)
  (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n)

/-- **Duality at a compact set.**  Where the cone of capping is acyclic on a closed set `P`, a
cochain which is a cocycle near `P`, and whose cap product with a late subdivision of the
fundamental chain bounds modulo the chains missing `P`, is a coboundary near `P`. -/
theorem eventually_exists_sub_coboundary_mem (hP : IsClosed P)
    (hac : (θ.capTheory μ hW hμ).IsAcyclicOn P) (h : k + 1 + j = n + 1)
    {φ : SingularSimplex W (k + 1) → R}
    (hφ : φ ∈ locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ Wᶜ (k + 1))
    (hφP : θ.inv.coboundary (k + 1) φ ∈
      locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ P (k + 2)) :
    ∀ᶠ r in atTop, ∀ w : TwistedChains W R (j + 1),
      θ.cap h φ (restrictChain R W (n + 1) (subdivisions μ r)) - θ.boundary j w ∈
          awayChains R (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' P) j →
        ∃ ψ ∈ locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ Wᶜ k,
          φ - θ.inv.coboundary k ψ ∈
            locallyZero R ⟨Subtype.val, continuous_subtype_val⟩ P (k + 1) := by
  have hΦ : extendDegree (k + 1) φ ∈ coneCochains R W :=
    ⟨extendDegree_mem_totalZero hφ, k + 1, fun p hp => extendDegree_apply_of_ne φ hp.ne'⟩
  have hΦP : θ.inv.totalCoboundary (alternate (extendDegree (k + 1) φ)) ∈ totalZero R W P := by
    rw [alternate_extendDegree, map_smul, totalCoboundary_extendDegree]
    exact Submodule.smul_mem _ _ (extendDegree_mem_totalZero hφP)
  obtain ⟨r₀, hr₀⟩ := θ.eventually_coneDefect_mem (c := 0) hW hμ hP hΦ
    (by rw [Prod.fst_zero, zero_sub]; exact neg_mem hΦP)
  filter_upwards [eventually_ge_atTop r₀] with r hr w hw
  obtain ⟨z, hz⟩ := θ.exists_coneSeq_eq (μ := μ) (extendDegree (k + 1) φ) (-inclDegree (j + 1) w) r
  have h0 : ∀ s, θ.coneSeq μ 0 s = 0 := fun s => by
    simp [coneSeq, totalCap_zero, show alternate (0 : AnySimplex W → R) = 0 from map_zero _]
  have hdef : ∀ s, θ.coneDefect μ 0 (extendDegree (k + 1) φ, z) s =
      -(θ.totalBoundary (θ.coneSeq μ (extendDegree (k + 1) φ, z) s) +
        θ.totalCap (n + 1) (extendDegree (k + 1) φ) (subdivisions μ s)) := fun s => by
    rw [coneDefect, h0]
    abel
  have hmem : θ.coneDefect μ 0 (extendDegree (k + 1) φ, z) r ∈ offChains R W B P := by
    rw [hdef, hz, map_neg, totalBoundary_inclDegree_succ, totalCap_extendDegree θ h, neg_add_eq_sub,
      ← map_sub]
    exact neg_mem (inclDegree_mem_offChains_of_awayChains hw)
  obtain ⟨d, hd, hd', -⟩ := hac (extendDegree (k + 1) φ, z) ⟨hΦ, hΦP, by
    filter_upwards [eventually_ge_atTop r] with s hs
    have := hr₀ z P subset_rfl r hr s hs hmem
    rw [hdef] at this
    exact neg_mem_iff.1 this⟩
  refine ⟨fun σ => alternate d.1 ⟨k, σ⟩, component_mem_locallyZero (alternate_mem_totalZero hd.1),
    ?_⟩
  have := component_mem_locallyZero (k := k + 1) hd'
  refine (congrArg (· ∈ locallyZero R _ P (k + 1)) (funext fun σ => ?_)).mp this
  simp only [Pi.sub_apply, extendDegree_apply, totalCoboundary_succ]

/-- The points of a space as points of its largest subset. -/
def toUniv (X : Type) [TopologicalSpace X] : C(X, (univ : Set X)) :=
  ⟨fun x => ⟨x, trivial⟩, by fun_prop⟩

omit [T2Space X] [CompactSpace X] in
/-- Restricting chains to the largest subset keeps them. -/
theorem restrictChain_univ (c : TwistedChains X R n) :
    restrictChain R univ n c = pushTwisted R (toUniv X) n c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ r =>
    rw [← Finsupp.smul_single_one σ r, map_smul, map_smul, pushTwisted_single]
    exact congrArg (r • ·) (restrictChain_incl ((toUniv X).comp σ) 1)

omit [T2Space X] [CompactSpace X] in
/-- The coboundary of a cochain with constant coefficients, restricted to a subset. -/
theorem coboundary_trivial_comp {Y : Type} [TopologicalSpace Y] (f : C(Y, X))
    (φ : SingularSimplex X k → R) (σ : SingularSimplex Y (k + 1)) :
    (EdgeTwist.trivial Y R).coboundary k (fun τ => φ (f.comp τ)) σ =
      (EdgeTwist.trivial X R).coboundary k φ (f.comp σ) := by
  simp only [coboundary_apply, trivial_height]
  rfl

/-- **Duality at a closed set**, for constant coefficients on a closed manifold. -/
theorem eventually_exists_eq_coboundary {μ : TwistedChains X R (n + 1)}
    (hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R ∅ n) (hP : IsClosed P)
    (hac : ((EdgeTwist.trivial (univ : Set X) R).capTheory μ isOpen_univ hμ).IsAcyclicOn P)
    (h : k + 1 + j = n + 1) {φ : SingularSimplex X (k + 1) → R}
    (hφ : ∀ x ∈ P, ∃ U ∈ 𝓝 x, ∀ σ : SingularSimplex X (k + 2), range σ ⊆ U →
      (EdgeTwist.trivial X R).coboundary (k + 1) φ σ = 0) :
    ∀ᶠ r in atTop, IsRelNull ∅ P ((EdgeTwist.trivial X R).cap h φ (subdivisions μ r)) →
      ∃ ψ : SingularSimplex X k → R, ∀ x ∈ P, ∃ U ∈ 𝓝 x, ∀ σ : SingularSimplex X (k + 1),
        range σ ⊆ U → φ σ = (EdgeTwist.trivial X R).coboundary k ψ σ := by
  let ι : C((univ : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  have key := eventually_exists_sub_coboundary_mem (EdgeTwist.trivial (univ : Set X) R)
    isOpen_univ hμ hP hac h (φ := fun σ => φ (ι.comp σ)) (fun x hx => absurd trivial hx)
    (fun x hx => by
      obtain ⟨U, hU, h'⟩ := hφ x hx
      refine ⟨U, hU, fun σ hσ => ?_⟩
      rw [trivial_inv, coboundary_trivial_comp]
      exact h' _ hσ)
  filter_upwards [key] with r hr ⟨w, hw⟩
  obtain ⟨ψ, -, hψ⟩ := hr (pushTwisted R (toUniv X) (j + 1) w) (by
    rw [restrictChain_univ, cap_pushTwisted, ← boundary_pushTwisted, ← map_sub]
    exact pushTwisted_mem_awayChains _ (fun _ hx => hx) (fun _ hx => hx) hw)
  refine ⟨fun σ => ψ ((toUniv X).comp σ), fun x hx => ?_⟩
  obtain ⟨U, hU, h'⟩ := hψ x hx
  refine ⟨U, hU, fun σ hσ => ?_⟩
  have := h' ((toUniv X).comp σ) hσ
  rw [Pi.sub_apply, sub_eq_zero, trivial_inv, ← coboundary_trivial_comp] at this
  exact this

end Canon.EdgeTwist
