/-
Complex structures without spheres through given divisors are joined by families of such.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.SphereFree.GeneralPosition
import Canon.Lemmas.FurtherTheory.FloerNaturality.SphereFree.Positions
import Canon.Lemmas.Surface.DiscType

/-!
# Chains of sphere-free complex structures

On a closed surface of genus `d` let finitely many tuples of `d` distinct points be given.  A
complex structure is sphere-free when the divisors of these tuples in the symmetric product meet
no holomorphic sphere but the constant ones.  This holds when the points are in general position.
Such positions of the points are dense and connected for every structure, they remain such for
nearby structures, and a position that is only sphere-free is left by them along a complex line.
So any two sphere-free structures are joined by a chain of smooth families of such structures.

## Main definitions

* `FurtherTheory.FloerNaturality.MarkedSurface.IsSphereFree`: sphere-free complex structures.
* `FurtherTheory.FloerNaturality.MarkedSurface.IsJoined`: structures joined by a smooth family.

## Main results

* `FurtherTheory.FloerNaturality.MarkedSurface.eqvGen_isJoined`: the chain.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Relation RiemannSurface FloerAnalysis FloerAnalysis.Diag Metric

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

namespace MarkedSurface

section Definitions

variable [Nonempty S]

/-- The complex structure is *sphere-free* at the tuples `C` of points: every holomorphic sphere in
the symmetric product (two entire maps that agree under `z ↦ 1/z`) through the divisor of a tuple
is constant. -/
def IsSphereFree (X : MarkedSurface S) (C : Set (Fin d → S)) : Prop :=
  ∀ c ∈ C, ∀ u v : ℂ → SymmetricProductSpace X.Carrier d,
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v →
    (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) → u 0 = SymmetricProductSpace.mk (X.map ∘ c) →
    ∀ z, u z = u 0

/-- A smooth family of structures that are sphere-free at `C` leads from `X` to `Y`. -/
def IsJoined (C : Set (Fin d → S)) (X Y : MarkedSurface S) : Prop :=
  ∃ Z : ℝ → MarkedSurface S, IsSurfaceFamily univ (fun t => (Z t).map) ∧ Z 0 = X ∧ Z 1 = Y ∧
    ∀ t, (Z t).IsSphereFree C

end Definitions

/-- The tuples `C` of points are in general position for the structure. -/
def IsGeneral (X : MarkedSurface S) (C : Set (Fin d → S)) : Prop :=
  ∀ c ∈ C, IsInGeneralPosition (X.map ∘ c)

variable [CompactSpace S] [ConnectedSpace S]

instance (X : MarkedSurface S) : CompactSpace X.Carrier :=
  X.map.toHomeomorph.compactSpace

instance (X : MarkedSurface S) : ConnectedSpace X.Carrier :=
  X.map.surjective.connectedSpace X.map.continuous

/-- The holomorphic forms of all complex structures have the dimension of the genus. -/
theorem finrank_holomorphicOneForms (hS : Surface.IsOfType S d 0 0) (X : MarkedSurface S) :
    Module.finrank ℂ (holomorphicOneForms X.Carrier) = d :=
  finrank_holomorphicOneForms_of_isOfType (hS.of_homeomorph X.map.toHomeomorph)

/-- No spheres pass through the divisors of points in general position. -/
theorem IsGeneral.isSphereFree (hS : Surface.IsOfType S d 0 0) {X : MarkedSurface S}
    {C : Set (Fin d → S)} (h : X.IsGeneral C) : X.IsSphereFree C :=
  fun c hc _ _ hu hv huv h0 =>
    (h c hc).eq_apply_zero (X.finrank_holomorphicOneForms hS) hu hv huv h0

end MarkedSurface

namespace IsPushFamily

variable [RiemannSurface S] {ι : Type*} [Fintype ι] {m : ι → S} {ρ : ℝ}
  {Φ : (ι → ℂ) → S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S} (hΦ : IsPushFamily m ρ Φ)
include hΦ

/-- A smooth family of sphere-free structures arises from one of structures by moving the points
smoothly. -/
theorem isJoined_push [Nonempty S] {C : Set (Fin d → S)} {X : ℝ → MarkedSurface S}
    (hX : IsSurfaceFamily univ fun t => (X t).map) {γ : ℝ → ι → ℂ} (hγ : ContDiff ℝ ∞ γ)
    (h : ∀ t, (hΦ.push (X t) (γ t)).IsSphereFree C) :
    MarkedSurface.IsJoined C (hΦ.push (X 0) (γ 0)) (hΦ.push (X 1) (γ 1)) :=
  ⟨fun t => hΦ.push (X t) (γ t), hX.precomp (ψ := fun t => Φ (γ t))
    (hΦ.contMDiff.comp ((hγ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)).contMDiffOn
    fun t _ => hΦ.isOrientationPreservingOn (γ t), rfl, rfl, h⟩

variable [CompactSpace S] [ConnectedSpace S] (hS : Surface.IsOfType S d 0 0)
  {C : Set (Fin d → S)} (hC : ∀ c ∈ C, Injective c) (hCm : ∀ c ∈ C, ∃ c' : Fin d → ι, m ∘ c' = c)
include hS hC hCm

/-- The positions that are general for a structure are dense. -/
theorem exists_isGeneral_push (X : MarkedSurface S) {v₀ : ι → ℂ} (hv₀ : v₀ ∈ ball 0 ρ)
    {N : Set (ι → ℂ)} (hN : N ∈ 𝓝 v₀) : ∃ v ∈ N, v ∈ ball 0 ρ ∧ (hΦ.push X v).IsGeneral C := by
  obtain ⟨e, B, Ξ, hB, -, hsub, hΞ, hbox, hev⟩ := hΦ.exists_box X hv₀
  obtain ⟨w₀, hw₀, rfl⟩ := hev.self_of_nhds
  obtain ⟨w, hw, hgood⟩ := exists_mem_goodPositions (C := {c : Fin d → ι | m ∘ c ∈ C})
    (X.finrank_holomorphicOneForms hS) hsub (fun c hc => (hC _ hc).of_comp)
    (hΞ.continuousOn.isOpen_inter_preimage (isOpen_setOf_forall_mem_box fun i => (hB i).1)
      isOpen_interior) ⟨w₀, hw₀, mem_interior_iff_mem_nhds.2 hN⟩ fun w hw => hw.1
  refine ⟨Ξ w, interior_subset hw.2, (hbox w hw.1).1, fun c hc => ?_⟩
  obtain ⟨c, rfl⟩ := hCm c hc
  show IsInGeneralPosition fun k => X.map (Φ (Ξ w) (m (c k)))
  simp only [(hbox w hw.1).2]
  exact hgood.2 c hc

/-- Near every position all sphere-free ones are joined. -/
theorem exists_mem_nhds_eqvGen (X : MarkedSurface S) {v₀ : ι → ℂ} (hv₀ : v₀ ∈ ball 0 ρ) :
    ∃ N ∈ 𝓝 v₀, ∀ a ∈ N, ∀ b ∈ N, (hΦ.push X a).IsSphereFree C → (hΦ.push X b).IsSphereFree C →
      EqvGen (MarkedSurface.IsJoined C) (hΦ.push X a) (hΦ.push X b) := by
  obtain ⟨e, B, Ξ, hB, hne, hsub, hΞ, hbox, hev⟩ := hΦ.exists_box X hv₀
  set C' : Set (Fin d → ι) := {c | m ∘ c ∈ C}
  have hC' : ∀ c ∈ C', Injective c := fun c hc => (hC _ hc).of_comp
  have hd := X.finrank_holomorphicOneForms hS
  set β := Module.finBasisOfFinrankEq ℂ (holomorphicOneForms X.Carrier) hd
  have hBc : Convex ℝ {w : ι → ℂ | ∀ i, w i ∈ B i} := fun p hp q hq s t hs ht hst i =>
    (hB i).2 (hp i) (hq i) hs ht hst
  have hgood : ∀ w ∈ goodPositions e B C', (hΦ.push X (Ξ w)).IsSphereFree C := fun w hw =>
    MarkedSurface.IsGeneral.isSphereFree hS fun c hc => by
      obtain ⟨c, rfl⟩ := hCm c hc
      show IsInGeneralPosition fun k => X.map (Φ (Ξ w) (m (c k)))
      simp only [(hbox w hw.1).2]
      exact hw.2 c hc
  -- segments of sphere-free positions
  have hseg : ∀ p q : ι → ℂ, (∀ i, p i ∈ B i) → (∀ i, q i ∈ B i) →
      (∀ s ∈ Icc (0 : ℝ) 1, (hΦ.push X (Ξ (p + s • (q - p)))).IsSphereFree C) →
      MarkedSurface.IsJoined C (hΦ.push X (Ξ p)) (hΦ.push X (Ξ q)) := fun p q hp hq h => by
    have hs : ∀ t, Real.smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
      ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
    simpa using hΦ.isJoined_push (C := C) (X := fun _ => X)
      (X.isSurfaceFamily_const univ) (γ := fun t => Ξ (p + Real.smoothTransition t • (q - p)))
      (hΞ.comp_contDiff (contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const))
        fun t => hBc.add_smul_sub_mem hp hq (hs t)) fun t => h _ (hs t)
  -- good positions are joined
  have hpc := isPathConnected_goodPositions hd hB hne hsub hC'
  have hgg : ∀ p ∈ goodPositions e B C', ∀ q ∈ goodPositions e B C',
      EqvGen (MarkedSurface.IsJoined C) (hΦ.push X (Ξ p)) (hΦ.push X (Ξ q)) := fun p hp q hq => by
    refine hpc.isConnected.isPreconnected.induction₂ (fun p q =>
      EqvGen (MarkedSurface.IsJoined C) (hΦ.push X (Ξ p)) (hΦ.push X (Ξ q))) (fun x hx => ?_)
      (fun _ _ _ _ _ _ => .trans _ _ _) (fun _ _ _ _ => .symm _ _) hp hq
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1
      (isOpen_goodPositions (C := C') β (fun i => (hB i).1) hsub) x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with y hy
    exact .rel _ _ (hseg x y hx.1 (hball hy).1 fun s hs => hgood _ (hball
      ((convex_ball x r).add_smul_sub_mem (mem_ball_self hr) hy hs)))
  -- sphere-free positions are joined to good ones
  have hfg : ∀ p, (∀ i, p i ∈ B i) → (hΦ.push X (Ξ p)).IsSphereFree C →
      ∃ q ∈ goodPositions e B C', MarkedSurface.IsJoined C (hΦ.push X (Ξ p)) (hΦ.push X (Ξ q)) :=
    fun p hp hfp => by
    obtain ⟨q₀, hq₀⟩ := hpc.nonempty
    obtain ⟨ε, hε, hline⟩ := exists_forall_add_smul_mem_goodPositions β hB hsub hp hq₀
    have hq := hline ε ⟨hε, le_rfl⟩
    refine ⟨_, hq, hseg p _ hp hq.1 fun s hs => ?_⟩
    rw [add_sub_cancel_left, smul_smul]
    rcases hs.1.eq_or_lt with rfl | hs0
    · simpa using hfp
    · exact hgood _ (hline _ ⟨mul_pos hs0 hε, mul_le_of_le_one_left hε.le hs.2⟩)
  refine ⟨_, hev, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hfp hfq
  obtain ⟨p', hp', h1⟩ := hfg p hp hfp
  obtain ⟨q', hq', h2⟩ := hfg q hq hfq
  exact (EqvGen.rel _ _ h1).trans _ _ _ ((hgg p' hp' q' hq').trans _ _ _ (.symm _ _ (.rel _ _ h2)))

/-- All sphere-free positions for one structure are joined. -/
theorem eqvGen_push (X : MarkedSurface S) {a b : ι → ℂ} (ha : a ∈ ball 0 ρ) (hb : b ∈ ball 0 ρ)
    (hfa : (hΦ.push X a).IsSphereFree C) (hfb : (hΦ.push X b).IsSphereFree C) :
    EqvGen (MarkedSurface.IsJoined C) (hΦ.push X a) (hΦ.push X b) := by
  have h := (convex_ball (0 : ι → ℂ) ρ).isPreconnected.induction₂' (fun x y =>
    ∀ᶠ a in 𝓝 x, ∀ᶠ b in 𝓝 y, (hΦ.push X a).IsSphereFree C → (hΦ.push X b).IsSphereFree C →
      EqvGen (MarkedSurface.IsJoined C) (hΦ.push X a) (hΦ.push X b))
    (fun x hx => ?_) (fun x y z _ hy _ hxy hyz => ?_) ha hb
  · exact h.self_of_nhds.self_of_nhds hfa hfb
  · obtain ⟨N, hN, h⟩ := hΦ.exists_mem_nhds_eqvGen hS hC hCm X hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_mem_nhds_iff.2 hN)] with y hy
    constructor
    · filter_upwards [hN] with a ha
      filter_upwards [hy] with b hb using h a ha b hb
    · filter_upwards [hy] with a ha
      filter_upwards [hN] with b hb using h a ha b hb
  · filter_upwards [hxy] with a ha
    obtain ⟨b, ⟨h1, h2⟩, -, hb⟩ := hΦ.exists_isGeneral_push hS hC hCm X hy (ha.and hyz)
    have hb' := hb.isSphereFree hS
    filter_upwards [h2] with c hc hfa hfc using (h1 hfa hb').trans _ _ _ (hc hb' hfc)

/-- All sphere-free positions for the structures of a smooth family are joined. -/
theorem eqvGen_push_family (hρ : 0 < ρ) {X : ℝ → MarkedSurface S}
    (hX : IsSurfaceFamily univ fun t => (X t).map) (s t : ℝ) {a b : ι → ℂ} (ha : a ∈ ball 0 ρ)
    (hb : b ∈ ball 0 ρ) (hfa : (hΦ.push (X s) a).IsSphereFree C)
    (hfb : (hΦ.push (X t) b).IsSphereFree C) :
    EqvGen (MarkedSurface.IsJoined C) (hΦ.push (X s) a) (hΦ.push (X t) b) := by
  refine isPreconnected_univ.induction₂ (fun s t => ∀ a ∈ ball (0 : ι → ℂ) ρ,
    ∀ b ∈ ball (0 : ι → ℂ) ρ, (hΦ.push (X s) a).IsSphereFree C →
      (hΦ.push (X t) b).IsSphereFree C →
      EqvGen (MarkedSurface.IsJoined C) (hΦ.push (X s) a) (hΦ.push (X t) b))
    (fun s _ => ?_) (fun s t u _ _ _ hst htu a ha b hb hfa hfb => ?_)
    (fun s t _ _ h a ha b hb hfa hfb => (h b hb a ha hfb hfa).symm) (mem_univ s) (mem_univ t)
    a ha b hb hfa hfb
  · obtain ⟨v, -, hv, hgood⟩ :=
      hΦ.exists_isGeneral_push hS hC hCm (X s) (mem_ball_self hρ) univ_mem
    have hfin : C.Finite := (finite_range fun c : Fin d → ι => m ∘ c).subset hCm
    have hev : ∀ᶠ t in 𝓝 s, (hΦ.push (X t) v).IsGeneral C := hfin.eventually_all.2 fun c hc =>
      eventually_isInGeneralPosition (a := fun _ => Φ v ∘ c) hX.hasFamilyCharts
        (fun t => (X t).finrank_holomorphicOneForms hS) continuousAt_const
        ((Φ v).injective.comp (hC c hc)) (hgood c hc)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s hr)] with t ht a ha b hb hfa hfb
    have hpath := hΦ.isJoined_push (C := C) (γ := fun _ => v)
      (hX.comp (B' := univ) (c := fun u => s + Real.smoothTransition u • (t - s))
        (contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)).contDiffOn
          (mapsTo_univ _ _)) contDiff_const fun u => (hball _
            ((convex_ball s r).add_smul_sub_mem (mem_ball_self hr) ht
              ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩)).isSphereFree hS
    simp only [Real.smoothTransition.zero, Real.smoothTransition.one, zero_smul, add_zero, one_smul,
      add_sub_cancel] at hpath
    exact (hΦ.eqvGen_push hS hC hCm (X s) ha hv hfa (hgood.isSphereFree hS)).trans _ _ _
      ((EqvGen.rel _ _ hpath).trans _ _ _ (hΦ.eqvGen_push hS hC hCm (X t) hv hb
        ((hball t ht).isSphereFree hS) hfb))
  · obtain ⟨v, -, hv, hgood⟩ :=
      hΦ.exists_isGeneral_push hS hC hCm (X t) (mem_ball_self hρ) univ_mem
    have hfree := hgood.isSphereFree hS
    exact (hst a ha v hv hfa hfree).trans _ _ _ (htu v hv b hb hfree hfb)

end IsPushFamily

/-- **Sphere-free complex structures are joined by a chain of smooth families of such.** -/
theorem MarkedSurface.eqvGen_isJoined [RiemannSurface S] [Nonempty S]
    (hS : Surface.IsOfType S d 0 0) {C : Set (Fin d → S)} (hC : C.Finite)
    (hinj : ∀ c ∈ C, Injective c) {X Y : MarkedSurface S} (hX : X.IsSphereFree C)
    (hY : Y.IsSphereFree C) : EqvGen (MarkedSurface.IsJoined C) X Y := by
  have := hS.compactSpace
  have := hS.connectedSpace
  have := (hC.biUnion fun c _ => finite_range c).fintype
  have hCm : ∀ c ∈ C, ∃ c' : Fin d → ↥(⋃ c ∈ C, range c), Subtype.val ∘ c' = c := fun c hc =>
    ⟨fun k => ⟨c k, mem_biUnion hc (mem_range_self k)⟩, rfl⟩
  obtain ⟨ρ, Φ, hρ, hΦ⟩ := exists_isPushFamily (m := ((↑) : ↥(⋃ c ∈ C, range c) → S))
    Subtype.val_injective
  obtain ⟨v, -, hv, hgood⟩ := hΦ.exists_isGeneral_push hS hinj hCm (MarkedSurface.refl S)
    (mem_ball_self hρ) univ_mem
  have key : ∀ X : MarkedSurface S, X.IsSphereFree C →
      EqvGen (MarkedSurface.IsJoined C) X (hΦ.push (MarkedSurface.refl S) v) := fun X hX => by
    have hcone : IsSurfaceFamily univ fun t => (X.cone t).map :=
      (MarkedSurface.isSurfaceFamily_cone (X := fun _ : ℝ => X)
        (X.isSurfaceFamily_const univ)).comp (c := fun t : ℝ => ((0 : ℝ), t))
          (contDiff_const.prodMk contDiff_id).contDiffOn fun t _ => ⟨mem_univ _, mem_univ _⟩
    have h := hΦ.eqvGen_push_family hS hinj hCm hρ hcone 1 0 (mem_ball_self hρ) hv
    rw [X.cone_one, X.cone_zero, hΦ.push_zero] at h
    exact h hX (hgood.isSphereFree hS)
  exact (key X hX).trans _ _ _ ((key Y hY).symm _ _)

end FurtherTheory.FloerNaturality
