/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Type
import Canon.Lemmas.Gauge.FlatHolonomy.ProductBundle
import Canon.Lemmas.Surface.StandardGenerators.Existence

/-!
# Flat connections on the product bundle modulo the gauge group

Let `S` be a compact connected oriented surface with boundary and `G` a compact connected Lie group.
The flat connections on `S × G` with holonomies in given conjugacy classes round the boundary
circles, modulo the gauge group of the smooth maps `S → G`, form the space of the conjugacy classes
of homomorphisms of the fundamental group with values in these classes on the boundary loops.

## Main results

* `FlatConnection.boundaryHolonomyModuli.exists_isQuotientMap_trivial`
-/

open PrincipalBundle Set Topology
open CharacterVariety (HomConj)
open scoped Manifold ContDiff

namespace FlatConnection

attribute [local instance] PrincipalBundle.trivialChartedSpace PrincipalBundle.isManifold_trivial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G] [ConnectedSpace G] [ContinuousMul G]
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {x : S}

/-- The group of a surface with boundary has generators with the surface relation, one of them for
each boundary circle and at least one. -/
theorem RunsRoundBoundary.exists_isPresentedBySurfaceRelation {ι : Type*} [Nonempty ι]
    {ℓ : ι → FundamentalGroup.Concat S x} (hℓ : RunsRoundBoundary (𝓡∂ 2) ℓ) :
    ∃ (g r : ℕ) (a b : Fin g → FundamentalGroup.Concat S x)
      (c : Fin (r + 1) → FundamentalGroup.Concat S x),
      Surface.IsPresentedBySurfaceRelation a b c := by
  obtain ⟨-, o, γ, -, -, hγ, -⟩ := hℓ
  obtain ⟨g, hS⟩ := FarFloer.Contact.exists_isOfType_of_orientation o
  generalize Nat.card _ = n at hS
  obtain ⟨a, b, c, h, γ', -, -, hγ', -⟩ :=
    (⟨o, hS⟩ : Surface.CompactOriented S g n).exists_presentedBySurfaceRelation_boundary x
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨k, -⟩ := mem_iUnion.1 ((hγ.trans hγ'.symm).subset (mem_iUnion.2 ⟨j, mem_range_self 0⟩))
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero k.pos.ne'
  exact ⟨g, r, a, b, c, h⟩

attribute [local instance] Goldman.homConjTopology

/-- **The moduli space as a quotient by the gauge group.**  On the product bundle `S × G` over a
compact surface with boundary take the flat connections with holonomies in the classes `C` round
the boundary circles, with the smooth topology.  The holonomy is a quotient map of this space onto
the conjugacy classes of homomorphisms with values in `C` on the boundary loops, and two connections
have the same image if and only if a gauge transformation `(s, a) ↦ (s, u s * a)`, for a smooth map
`u : S → G`, carries one to the other. -/
theorem boundaryHolonomyModuli.exists_isQuotientMap_trivial {ι : Type*} [Nonempty ι]
    {ℓ : ι → FundamentalGroup.Concat S x} (hℓ : RunsRoundBoundary (𝓡∂ 2) ℓ)
    (C : ι → ConjClasses G) :
    ∃ f : {Θ : (trivial S G).flatConnections I ((𝓡∂ 2).prod I) (isSmooth_trivial (𝓡∂ 2) I S G) //
        ∃ φ, FlatBundle.HasHolonomy ⟨trivial S G, isSmooth_trivial (𝓡∂ 2) I S G, Θ.1, Θ.2⟩ x φ ∧
          ∀ j, ConjClasses.mk (φ (ℓ j)) = C j} → boundaryHolonomyModuli ℓ C,
      @IsQuotientMap _ _ (.induced (fun Θ p => .ofSubsingleton ℝ _ E (0 : Fin 1) (Θ.1.1 p))
        (Manifold.smoothFormTopology ((𝓡∂ 2).prod I) (trivial S G).E E 1)) _ f ∧
      (∀ Θ φ, FlatBundle.HasHolonomy ⟨trivial S G, isSmooth_trivial (𝓡∂ 2) I S G, Θ.1.1, Θ.1.2⟩
        x φ → (f Θ).1 = HomConj.mk φ) ∧
      ∀ Θ Θ', f Θ = f Θ' ↔ ∃ u : S → G, ContMDiff (𝓡∂ 2) I ∞ u ∧ ∀ (p : S × G) v,
        Θ'.1.1 (p.1, u p.1 * p.2) (mfderiv ((𝓡∂ 2).prod I) ((𝓡∂ 2).prod I)
          (fun p : S × G => (p.1, u p.1 * p.2)) p v) = Θ.1.1 p v := by
  let J := (𝓡∂ 2).prod I
  let hP := isSmooth_trivial (𝓡∂ 2) I S G
  let _ := Goldman.homTopology (FundamentalGroup.Concat S x) G
  let _ : TopologicalSpace ((trivial S G).flatConnections I J hP) :=
    .induced (fun Θ p => .ofSubsingleton ℝ (TangentSpace J p) E (0 : Fin 1) (Θ.1 p))
      (Manifold.smoothFormTopology J (trivial S G).E E 1)
  obtain ⟨g, r, a, b, c, h⟩ := hℓ.exists_isPresentedBySurfaceRelation
  obtain ⟨e, he⟩ := GaugeModuli.exists_homeomorph.{0} (n := 2) (I := I) (G := G) x
  let X (Θ : (trivial S G).flatConnections I J hP) : FlatBundle.{0} (𝓡∂ 2) I G S :=
    ⟨trivial S G, hP, Θ.1, Θ.2⟩
  let F (Θ : (trivial S G).flatConnections I J hP) : HomConj (FundamentalGroup.Concat S x) G :=
    e.symm (Quot.mk _ (X Θ))
  have hF' : ∀ Θ φ, (X Θ).HasHolonomy x φ → F Θ = HomConj.mk φ := fun Θ φ hφ =>
    e.symm_apply_eq.2 ((he _ φ).1 ⟨_, rfl, hφ⟩).symm
  have hF : ∀ Θ φ, (X Θ).HasHolonomy x φ ↔ F Θ = HomConj.mk φ := fun Θ φ => by
    obtain ⟨ψ, hψ⟩ := (X Θ).exists_hasHolonomy x
    rw [hψ.iff_homConj_eq, hF' Θ ψ hψ, eq_comm]
  have hFc : Continuous F := e.symm.continuous.comp <| by
    refine continuous_iff_coinduced_le.2 ?_
    exact le_iSup_of_le (trivial S G) (le_iSup_of_le _ (le_iSup_of_le _ (le_iSup_of_le hP le_rfl)))
  have hFo : IsOpenMap F := fun U hU => by
    refine isOpen_coinduced.2 (isOpen_iff_mem_nhds.2 ?_)
    rintro φ₀ ⟨Θ, hΘ, hφ₀⟩
    filter_upwards [((hF Θ φ₀).2 hφ₀).eventually_exists hU hΘ] with φ ⟨Θ', hΘ', hφ⟩
    exact ⟨Θ', hΘ', hF' Θ' φ hφ⟩
  have hFs : Function.Surjective F := fun q => by
    obtain ⟨Θ, hΘ⟩ := GaugeModuli.exists_trivial h (e q)
    exact ⟨Θ, e.symm_apply_eq.2 hΘ⟩
  have hmem : ∀ Θ, (∃ φ, (X Θ).HasHolonomy x φ ∧ ∀ j, ConjClasses.mk (φ (ℓ j)) = C j) ↔
      F Θ ∈ boundaryHolonomyModuli ℓ C := fun Θ =>
    exists_congr fun φ => and_congr_left' ((hF Θ φ).trans eq_comm)
  refine ⟨fun Θ => ⟨F Θ.1, (hmem Θ.1).1 Θ.2⟩, Eq.mp (congrArg (@IsQuotientMap _ _ · _ _)
      induced_compose) (IsOpenMap.isQuotientMap ?_ ((hFc.comp continuous_subtype_val).subtype_mk _)
        fun q => ?_), fun Θ φ hφ => hF' _ φ hφ, fun Θ Θ' => ⟨fun heq => ?_, ?_⟩⟩
  · rintro _ ⟨U, hU, rfl⟩
    refine ⟨F '' U, hFo U hU, Set.ext fun q => ⟨fun ⟨Θ, hΘ, hq⟩ => ?_, ?_⟩⟩
    · exact ⟨⟨Θ, (hmem Θ).2 (hq ▸ q.2)⟩, hΘ, Subtype.ext hq⟩
    · rintro ⟨Θ, hΘ, rfl⟩
      exact ⟨Θ.1, hΘ, rfl⟩
  · obtain ⟨Θ, hΘ⟩ := hFs q.1
    exact ⟨⟨Θ, (hmem Θ).2 (hΘ ▸ q.2)⟩, Subtype.ext hΘ⟩
  · obtain ⟨φ, hφ⟩ := (X Θ.1).exists_hasHolonomy x
    have hφ' : (X Θ'.1).HasHolonomy x φ :=
      (hF _ _).2 ((congrArg Subtype.val heq).symm.trans (hF' _ φ hφ))
    obtain ⟨Φ, hp, hs, hΦ⟩ := FlatBundle.isGaugeEquivalent_of_hasHolonomy hφ hφ'
    let Ψ : S × G → S × G := Φ
    have hΨ : ∀ s a, Ψ (s, a) = (s, (Ψ (s, 1)).2 * a) := fun s a => by
      have h1 : Ψ (s, 1 * a) = ((Ψ (s, 1)).1, (Ψ (s, 1)).2 * a) := hs a (s, (1 : G))
      rw [one_mul, show (Ψ (s, 1)).1 = s from hp (s, (1 : G))] at h1
      exact h1
    refine ⟨fun s => (Ψ (s, 1)).2, contMDiff_snd.comp
      (Φ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)), fun p v => ?_⟩
    rw [← show Ψ = fun p => (p.1, (Ψ (p.1, 1)).2 * p.2) from funext fun p => hΨ p.1 p.2]
    exact (congrArg (fun q => Θ'.1.1 q _) (hΨ p.1 p.2).symm).trans (hΦ p v)
  · rintro ⟨u, hu, huΘ⟩
    have hm : ∀ {w : S → G}, ContMDiff (𝓡∂ 2) I ∞ w →
        ContMDiff J J ∞ fun p : S × G => (p.1, w p.1 * p.2) := fun hw =>
      contMDiff_fst.prodMk ((hw.comp contMDiff_fst).mul contMDiff_snd)
    let Φ : (S × G) ≃ₘ⟮J, J⟯ (S × G) :=
      { toFun := fun p => (p.1, u p.1 * p.2)
        invFun := fun p => (p.1, (u p.1)⁻¹ * p.2)
        left_inv := fun p => by simp
        right_inv := fun p => by simp
        contMDiff_toFun := hm hu
        contMDiff_invFun := hm hu.inv }
    exact Subtype.ext (congrArg e.symm (Quot.sound ⟨Φ, fun p => rfl,
      fun a p => Prod.ext rfl (mul_assoc _ _ _).symm, huΘ⟩))

end FlatConnection
