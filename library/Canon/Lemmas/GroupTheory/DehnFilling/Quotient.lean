/-
The quotient by the rotations of a rotation family of a hyperbolic group is hyperbolic.
-/
import Canon.GroupTheory.WordHyperbolic
import Canon.Lemmas.GroupTheory.DehnFilling.OrbitGraph
import Canon.Lemmas.GroupTheory.Quasiconvex.Walks
import Canon.Lemmas.GroupTheory.WordHyperbolicAction.Quasiconvex
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The Cayley graph of a filled group

For a normal subgroup `K` of `G` acting by left multiplication, the orbit graph of a Cayley graph
of `G` is the Cayley graph of `G ⧸ K`.

## Main results

* `DehnFilling.orbitGraphIso`: the isomorphism.
* `DehnFilling.IsRotationFamily.isWordHyperbolic_quotient`: the quotient of a group with a
  hyperbolic word metric by the rotations of a rotation family is word-hyperbolic.
-/

open Pointwise MulAction
open SimpleGraph (mulCayley mulCayley_adj connected_mulCayley)

namespace DehnFilling

variable {G : Type*} [Group G] (K : Subgroup G) [K.Normal] (S : Set G)

/-- Orbits of a normal subgroup acting by left multiplication are its cosets. -/
noncomputable def orbitEquivQuotient : orbitRel.Quotient K G ≃ G ⧸ K :=
  Quotient.congrRight fun a b => by
    rw [orbitRel_apply, mem_orbit_iff, QuotientGroup.leftRel_apply]
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩
      change (k * b)⁻¹ * b ∈ K
      simpa [mul_assoc] using Subgroup.Normal.conj_mem' ‹K.Normal› k⁻¹ (inv_mem hk) b
    · intro h
      refine ⟨⟨a * b⁻¹, ?_⟩, inv_mul_cancel_right a b⟩
      simpa [mul_assoc] using Subgroup.Normal.conj_mem ‹K.Normal› _ (inv_mem h) b

/-- The orbit graph of a Cayley graph under a normal subgroup is the Cayley graph of the
quotient. -/
noncomputable def orbitGraphIso :
    (mulCayley S).map (Quotient.mk (orbitRel K G)) ≃g
      mulCayley ((QuotientGroup.mk : G → G ⧸ K) '' S) where
  toEquiv := orbitEquivQuotient K
  map_rel_iff' {a b} := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    change (mulCayley _).Adj (QuotientGroup.mk x : G ⧸ K) (QuotientGroup.mk y) ↔ _
    have key : ∀ x y : G, (QuotientGroup.mk x : G ⧸ K) = QuotientGroup.mk y →
        Quotient.mk (orbitRel K G) x = Quotient.mk (orbitRel K G) y :=
      fun x y h => (orbitEquivQuotient K).injective h
    have hinv : ∀ x y : G, Quotient.mk (orbitRel K G) x = Quotient.mk (orbitRel K G) y →
        (QuotientGroup.mk x : G ⧸ K) = QuotientGroup.mk y :=
      fun x y h => congrArg (orbitEquivQuotient K) h
    rw [mulCayley_adj, SimpleGraph.map_adj']
    constructor
    · rintro ⟨hne, h⟩
      refine ⟨fun he => hne (hinv x y he), ?_⟩
      rcases h with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
      · refine ⟨x, x * s, (mulCayley_adj S _ _).2 ⟨fun h' => hne ?_, Or.inl (by simpa using hs)⟩,
          rfl, key _ _ (by rw [QuotientGroup.mk_mul, he, mul_inv_cancel_left])⟩
        rw [h', QuotientGroup.mk_mul, he, mul_inv_cancel_left]
      · refine ⟨y * s, y, (mulCayley_adj S _ _).2 ⟨fun h' => hne ?_, Or.inr (by simpa using hs)⟩,
          key _ _ (by rw [QuotientGroup.mk_mul, he, mul_inv_cancel_left]), rfl⟩
        conv_rhs => rw [← h', QuotientGroup.mk_mul, he, mul_inv_cancel_left]
    · rintro ⟨hne, u, v, huv, hu, hv⟩
      refine ⟨fun he => hne (key _ _ he), ?_⟩
      rw [← hinv _ _ hu, ← hinv _ _ hv]
      exact ((mulCayley_adj S u v).1 huv).2.imp (fun h => ⟨_, h, by simp⟩) fun h => ⟨_, h, by simp⟩

variable {K S} [PseudoMetricSpace G] [IsIsometricSMul G G]

/-- The quotient of a group with a hyperbolic word metric by the rotations of a rotation family
with large translation and cocompact rotation groups is word-hyperbolic. -/
theorem IsRotationFamily.isWordHyperbolic_quotient {ι : Type*} [MulAction G ι] {Y : ι → Set G}
    {π : ι → G → G} {N : ι → Subgroup G} {C L δ D : ℝ} (hF : IsRotationFamily Y π N C L)
    (hS : S.Finite) (hSg : Subgroup.closure S = ⊤)
    (hdist : ∀ a b : G, dist a b = ((mulCayley S).dist a b : ℝ))
    (hδ : ∀ x y z w : G, dist x z + dist y w ≤
      max (dist x y + dist z w) (dist x w + dist y z) + δ) (hδ0 : 0 ≤ δ)
    (hL : 400 * C + 12 * δ + 5 ≤ L)
    (hD : ∀ i, ∀ y ∈ Y i, ∀ z ∈ Y i, ∃ h ∈ N i, dist z (h • y) ≤ D)
    (hK : K = ⨆ i, N i) : Group.IsWordHyperbolic (G ⧸ K) := by
  obtain ⟨k, hk⟩ := hF.exists_isCentredHyperbolic_orbitGraph (connected_mulCayley hSg) hdist
    (fun g u v h => (SimpleGraph.mulCayleyTranslate S g).map_rel_iff.2 h) hδ hδ0 hL hD hK
  refine (Group.isWordHyperbolic_iff_exists_isCentredHyperbolic _).2
    ⟨_, hS.image _, ?_, k, hk.of_iso (orbitGraphIso K S)⟩
  change Subgroup.closure (QuotientGroup.mk' K '' S) = ⊤
  rw [← MonoidHom.map_closure, hSg,
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective K)]

end DehnFilling
