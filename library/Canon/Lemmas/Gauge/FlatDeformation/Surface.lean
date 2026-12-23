/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Covering.TransportConj
import Canon.Lemmas.Covering.TransportConstant
import Canon.Lemmas.Covering.TransportOfLoops
import Canon.Lemmas.Gauge.FlatDeformation.Transport
import Canon.Lemmas.Gauge.FlatHolonomy.ExistsSection
import Canon.Lemmas.Surface.StandardGenerators.BoundaryNeighbourhood

/-!
# Deformations of a flat connection that are constant near the boundary

A smooth family of homomorphisms of the fundamental group of a compact surface, which stays in the
conjugacy classes of the boundary loops, is locally the holonomy of a smooth family of flat
connections that is constant near the boundary.

## Main result

* `PrincipalBundle.exists_flatConnections_of_boundary_conj`
-/

open Bundle MulOpposite Set Filter Topology
open FundamentalGroup (Concat)
open scoped Manifold ContDiff

noncomputable section

universe u

namespace PrincipalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [T2Space G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [PathConnectedSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {P : PrincipalBundle.{u} G S} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E] {hP : P.IsSmooth (𝓡∂ 2) I I'} {r : ℕ} {x : S} {ℓ : Fin r → Concat S x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Deformations constant near the boundary.**  Let `ρ` be a smooth family of homomorphisms of
the fundamental group of a surface through the holonomy of `Θ₀`, conjugate on each boundary loop to
a constant one.  Near `v₀` it is, up to a smooth conjugation, the holonomy of a smooth family of
flat connections through `Θ₀` that is constant near the boundary. -/
theorem exists_flatConnections_of_boundary_conj
    (hℓ : ∃ γ : Fin r → ℝ → S, (∀ j, Surface.IsPositiveBoundaryCircle o (γ j)) ∧
      (Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
      (⋃ j, range (γ j)) = (𝓡∂ 2).boundary S ∧
      ∀ j, ∃ (p : Path x (γ j 0)) (l : Path (γ j 0) (γ j 0)),
        (∀ t : unitInterval, l t = γ j t) ∧ ℓ j = Concat.mk (p.trans (l.trans p.symm)))
    {Θ₀ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}
    (hΘ₀ : Θ₀ ∈ P.flatConnections I I' hP) {q : S → P.E} (hq : ∀ y, P.proj (q y) = y)
    {τ₀ : PathTransport S G} (hτ₀ : IsFlatTransport (𝓡∂ 2) I' Θ₀ q τ₀) {ρ : V → Concat S x →* G}
    (hρ : ∀ γ, ContMDiff 𝓘(ℝ, V) I ∞ fun v => ρ v γ) {v₀ : V} (hρ₀ : ρ v₀ = τ₀.loopHom x)
    {n : V → Fin r → G} (hn : ∀ j, ContMDiff 𝓘(ℝ, V) I ∞ fun v => n v j) (hn₀ : ∀ j, n v₀ j = 1)
    (hc : ∀ v j, ρ v (ℓ j) = n v j * ρ v₀ (ℓ j) * (n v j)⁻¹) :
    ∃ (Θ : V → ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G) (O : Set S) (k : V → G),
      (∀ v, Θ v ∈ P.flatConnections I I' hP) ∧
      ContMDiff (𝓘(ℝ, V).prod I'.tangent) 𝓘(ℝ, E) ∞
        (fun z : V × TangentBundle I' P.E => @id E (Θ z.1 z.2.1 z.2.2)) ∧ Θ v₀ = Θ₀ ∧
      IsOpen O ∧ (𝓡∂ 2).boundary S ⊆ O ∧ (∀ v p, P.proj p ∈ O → Θ v p = Θ₀ p) ∧
      ContMDiff 𝓘(ℝ, V) I ∞ k ∧ ∀ᶠ v in 𝓝 v₀, ∀ τ, IsFlatTransport (𝓡∂ 2) I' (Θ v) q τ →
        ∀ γ, ρ v γ = k v * τ.loopHom x γ * (k v)⁻¹ := by
  obtain ⟨γ, hγ, hd, hU, hp⟩ := hℓ
  choose p l hl hpl using hp
  obtain ⟨N, hN, hbN, hNj, hNp⟩ := Surface.exists_boundaryNeighbourhood hγ hd hU
  obtain ⟨τ, hτv₀, hτloop, hτform⟩ := τ₀.exists_family_of_loops (C := Unit) (x := fun _ => x)
    (fun y => ⟨(), PathConnectedSpace.joined x y, fun _ _ => rfl⟩) (fun v _ => ρ v) v₀
    fun _ p => by rw [hρ₀]; rfl
  have hτs : ∀ a b (δ : Path a b), ContMDiff 𝓘(ℝ, V) I ∞ fun v => (τ v).toFun δ := fun a b δ => by
    obtain ⟨-, g, l, r, h⟩ := hτform a b δ
    simp only [h]
    exact ((contMDiff_const (c := l)).mul (hρ g)).mul (contMDiff_const (c := r))
  -- the transports along the loops near the boundary are conjugate
  let m : V → Fin r → G := fun v j => ((τ v).toFun (p j))⁻¹ * n v j * τ₀.toFun (p j)
  have hm : ∀ v j (δ : Path (γ j 0) (γ j 0)), (∀ t, δ t ∈ N) →
      (τ v).toFun δ = m v j * τ₀.toFun δ * (m v j)⁻¹ := fun v j δ hδ => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hNp j (l j) (hl j) δ hδ)
    have hz : ∀ T : PathTransport S G, T.toFun δ = T.toFun (l j) ^ k := fun T => by
      rw [← T.loopHom_apply, ← T.loopHom_apply, ← hk, op_zpow, map_zpow]
    have hlv : ∀ v, ρ v (ℓ j) =
        (τ v).toFun (p j) * (τ v).toFun (l j) * ((τ v).toFun (p j))⁻¹ := fun v => by
      rw [hpl]
      refine (hτloop v () _).symm.trans ?_
      rw [PathTransport.map_trans, PathTransport.map_trans, PathTransport.toFun_symm, mul_assoc]
    have e := hc v j
    rw [hlv, hlv, hτv₀] at e
    have h1 : (τ v).toFun (l j) = m v j * τ₀.toFun (l j) * (m v j)⁻¹ := by
      rw [mul_inv_eq_iff_eq_mul, ← eq_inv_mul_iff_mul_eq] at e
      rw [e]
      simp only [m]
      group
    rw [hz, hz, h1, conj_zpow]
  obtain ⟨h, hh, hhform⟩ := PathTransport.exists_gauge_eq_on (τ := τ) (τ₀ := τ₀) hNj hm
  have hhs : ∀ y, ContMDiff 𝓘(ℝ, V) I ∞ fun v => h v y := fun y => by
    rcases hhform y with h1 | ⟨c, r, hr⟩
    · simp only [h1]
      exact contMDiff_const
    · simp only [hr]
      exact ((hτs _ _ r).inv.mul (((hτs _ _ (p c)).inv.mul (hn c)).mul
        (contMDiff_const (c := τ₀.toFun (p c))))).mul (contMDiff_const (c := τ₀.toFun r))
  have hh₀ : h v₀ = fun _ => 1 := funext fun y => by
    rcases hhform y with h1 | ⟨c, r, hr⟩
    · exact h1 v₀
    · rw [hr, hτv₀]
      simp only [m, hn₀, hτv₀]
      group
  obtain ⟨u, hu, hbu, huN⟩ := normal_exists_closure_subset
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := S) (n := ∞) (by simp)) hN hbN
  have hτ₀' : (τ v₀).gauge (h v₀) = τ₀ := by rw [hτv₀, hh₀, PathTransport.gauge_one]
  obtain ⟨Θ, hΘ, hΘs, hΘv₀, hΘK, -, hev⟩ := exists_flatConnections_of_transport (hQ := hP) hΘ₀ hq
    (fun y => by
      obtain ⟨U, s, hs, hy, -⟩ := exists_isHorizontalSection hΘ₀ (q y)
      exact ⟨U, s, by rwa [hq] at hy, hs⟩)
    (τ := fun v => (τ v).gauge (h v)) (v₀ := v₀) (hτ₀'.symm ▸ hτ₀)
    (fun a b δ => ((hhs a).inv.mul (hτs a b δ)).mul (hhs b)) (finite_singleton x) isClosed_closure
    hN huN fun v a b δ hδ => by rw [hh v a b δ hδ, hτ₀']
  refine ⟨Θ, u, fun v => h v x, hΘ, hΘs, hΘv₀, hu, hbu,
    fun v p hp => hΘK v p (interior_maximal subset_closure hu hp), hhs x, ?_⟩
  filter_upwards [hev] with v hv T hT z
  obtain ⟨h', hx, rfl⟩ := hv T hT
  obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective z.unop
  obtain rfl : Concat.mk δ = z := congrArg op hδ
  show _ = h v x * ((h' x)⁻¹ * ((h v x)⁻¹ * (τ v).toFun δ * h v x) * h' x) * (h v x)⁻¹
  rw [hx x rfl, hτloop v () δ]
  show ρ v (Concat.mk δ) = h v x * (1⁻¹ * ((h v x)⁻¹ * ρ v (Concat.mk δ) * h v x) * 1) * (h v x)⁻¹
  group

end PrincipalBundle
