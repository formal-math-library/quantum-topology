/-
The boundary of a chain which represents an orientation, seen from one side of the point.
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.SeamCycle

/-!
# The outward convention at a point off the boundary

Let two chains of an open set `A` represent the same class at a point `x₀` of `A`, and let their
boundaries be sums of chains in an open set `L` and chains in an open set `N`, where `L` and `N`
cover `A` off `x₀`.  A map of `L` to a manifold `P` which takes a value `q` only off `N` carries
the two parts in `L` to chains with the same class at `q`.  For a cone over a simplex of `P` this
gives the sign: outward normal first.

## Main results

* `FurtherNotions.PantsBundle.linearCombination_eq_of_homologousRel`.
* `FurtherNotions.PantsBundle.linearCombination_eq_of_isLocalCycleAt`.
* `FurtherNotions.PantsBundle.isLocalCycleAt_push_of_isLocalCycleAt`.
-/

open CategoryTheory Simplicial Opposite Module Set Function AlgebraicTopology Topology
open BordismPresentation.SignatureLayer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PantsBundle

/-- Two chains of `A` with the same class at `x₀` whose boundaries lie in `L` and `N` have, in a
space to which `L` maps, the same class at a point which is taken only off `N`. -/
theorem linearCombination_eq_of_homologousRel {X P : Type} [TopologicalSpace X] [T1Space X]
    [TopologicalSpace P] {A L N : Set X} {x₀ : X} (hA : IsOpen A) (hL : IsOpen L) (hN : IsOpen N)
    (hx₀ : x₀ ∈ A) (hcov : A \ {x₀} ⊆ L ∪ N) (pr : C(L, P)) {q : P}
    (hpr : ∀ x : L, (x : X) ∈ N → pr x ≠ q) {m : ℕ} {ψ : singularCochain P ℝ m}
    (hψ : singularCoboundary ℝ P ℝ m ψ = 0) (hψq : IsVanishingOn ψ {q}ᶜ)
    {a a' : singularChain X (m + 1)} (ha : a ∈ singularChainsIn X A (m + 1))
    (ha' : a' ∈ singularChainsIn X A (m + 1)) (h : HomologousRel {x₀}ᶜ a a')
    {d d' : singularChain L m} {r r' : singularChain X m} (hr : r ∈ singularChainsIn X N m)
    (hr' : r' ∈ singularChainsIn X N m)
    (hd : singularChainBoundary X (m + 1) a =
      singularChainPush m ((ContinuousMap.id X).restrict L) d + r)
    (hd' : singularChainBoundary X (m + 1) a' =
      singularChainPush m ((ContinuousMap.id X).restrict L) d' + r') :
    Finsupp.linearCombination ℤ ψ (singularChainPush m pr d) =
      Finsupp.linearCombination ℤ ψ (singularChainPush m pr d') := by
  let ι : C(L, X) := (ContinuousMap.id X).restrict L
  let ιA : C(A, X) := (ContinuousMap.id X).restrict A
  let Ψ₀ : singularCochain X ℝ m := singularCochainExtend ℝ ℝ m ι (singularCochainMap ℝ ℝ m pr ψ)
  have hΨι : singularCochainMap ℝ ℝ m ι Ψ₀ = singularCochainMap ℝ ℝ m pr ψ :=
    singularCochainMap_singularCochainExtend (R := ℝ) m ι Subtype.val_injective _
  have hΨL : IsVanishingOn (singularCoboundary ℝ X ℝ m Ψ₀) L := by
    refine (singularCochainMap_restrict_eq_zero_iff ℝ).1 ?_
    rw [singularCochainMap_singularCoboundary, hΨι, ← singularCochainMap_singularCoboundary, hψ,
      map_zero]
  have hΨN : IsVanishingOn Ψ₀ N := by
    intro σ hσ
    by_cases hσL : ∀ t, SingularSimplex.toMap σ t ∈ L
    · obtain ⟨τ, rfl⟩ := exists_map_restrict_eq σ hσL
      rw [show Ψ₀ _ = _ from singularCochainExtend_apply_map m ι Subtype.val_injective _ τ,
        singularCochainMap_apply]
      refine hψq _ fun t => ?_
      change SingularSimplex.toMap (singularSimplexMap m pr τ) t ≠ q
      rw [toMap_singularSimplexMap]
      have ht := hσ t
      rw [toMap_map_restrict] at ht
      exact hpr _ ht
    · refine singularCochainExtend_apply_of_not_exists m ι _ σ ?_
      rintro ⟨τ, rfl⟩
      exact hσL fun t => by
        rw [toMap_map_restrict]
        exact Subtype.prop _
  obtain ⟨Ψ, hΨ, hΨL', hΨN'⟩ := exists_isVanishingOn_coboundary_union hL hN Ψ₀ hΨL
    (hΨN.singularCoboundary ℝ)
  -- the coboundary, cut off outside `A`
  let Θ₀ : singularCochain X ℝ (m + 1) := singularCochainExtend ℝ ℝ (m + 1) ιA
    (singularCochainMap ℝ ℝ (m + 1) ιA (singularCoboundary ℝ X ℝ m Ψ))
  have hΘι : singularCochainMap ℝ ℝ (m + 1) ιA Θ₀ =
      singularCochainMap ℝ ℝ (m + 1) ιA (singularCoboundary ℝ X ℝ m Ψ) :=
    singularCochainMap_singularCochainExtend (R := ℝ) (m + 1) ιA Subtype.val_injective _
  have hΘA : IsVanishingOn (Θ₀ - singularCoboundary ℝ X ℝ m Ψ) A := by
    refine (singularCochainMap_restrict_eq_zero_iff ℝ).1 ?_
    rw [map_sub, hΘι, sub_self]
  have hΘ0 : IsVanishingOn Θ₀ {x₀}ᶜ := by
    intro σ hσ
    by_cases hσA : ∀ t, SingularSimplex.toMap σ t ∈ A
    · have h1 := hΘA σ hσA
      rw [Pi.sub_apply, sub_eq_zero] at h1
      rw [h1]
      exact hΨ σ fun t => hcov ⟨hσA t, hσ t⟩
    · refine singularCochainExtend_apply_of_not_exists (m + 1) ιA _ σ ?_
      rintro ⟨τ, rfl⟩
      exact hσA fun t => by
        rw [toMap_map_restrict]
        exact Subtype.prop _
  obtain ⟨Θ, hΘ, hΘA', hΘ0'⟩ := exists_isVanishingOn_coboundary_union hA
    (isOpen_compl_singleton (x := x₀)) Θ₀ (by
      refine (singularCochainMap_restrict_eq_zero_iff ℝ).1 ?_
      rw [singularCochainMap_singularCoboundary]
      refine (congrArg _ hΘι).trans ?_
      rw [← singularCochainMap_singularCoboundary, singularCoboundary_singularCoboundary,
        map_zero]) (hΘ0.singularCoboundary ℝ)
  have hΘd : singularCoboundary ℝ X ℝ (m + 1) Θ = 0 := by
    refine isVanishingOn_univ_iff.1 (hΘ.mono fun x _ => ?_)
    by_cases hx : x = x₀
    · exact Or.inl (hx ▸ hx₀)
    · exact Or.inr hx
  have hΘx : IsVanishingOn Θ {x₀}ᶜ := by
    have h1 := hΘ0'.add hΘ0
    rwa [sub_add_cancel] at h1
  -- the value of the cut off coboundary on a chain
  have key : ∀ (a : singularChain X (m + 1)) (d : singularChain L m) (r : singularChain X m),
      a ∈ singularChainsIn X A (m + 1) → r ∈ singularChainsIn X N m →
      singularChainBoundary X (m + 1) a = singularChainPush m ι d + r →
        Finsupp.linearCombination ℤ Θ a = Finsupp.linearCombination ℤ ψ
          (singularChainPush m pr d) := by
    intro a d r ha hr hd
    have h1 : Finsupp.linearCombination ℤ Θ a = Finsupp.linearCombination ℤ Θ₀ a := by
      rw [← sub_eq_zero, ← linearCombination_sub_cochain, hΘA'.linearCombination_eq_zero ha]
    have h2 : Finsupp.linearCombination ℤ Θ₀ a =
        Finsupp.linearCombination ℤ (singularCoboundary ℝ X ℝ m Ψ) a := by
      rw [← sub_eq_zero, ← linearCombination_sub_cochain, hΘA.linearCombination_eq_zero ha]
    have h3 : ∀ (T : Set X) (c : singularChain X m), IsVanishingOn (Ψ - Ψ₀) T →
        c ∈ singularChainsIn X T m →
          Finsupp.linearCombination ℤ Ψ c = Finsupp.linearCombination ℤ Ψ₀ c := fun T c hT hc => by
      rw [← sub_eq_zero, ← linearCombination_sub_cochain, hT.linearCombination_eq_zero hc]
    rw [h1, h2, linearCombination_singularCoboundary_eq (R := ℝ), hd, map_add,
      h3 L (singularChainPush m ι d) hΨL' ⟨d, rfl⟩, h3 N r hΨN' hr,
      hΨN.linearCombination_eq_zero hr, add_zero,
      ← linearCombination_singularCochainMap_eq (R := ℝ), hΨι,
      linearCombination_singularCochainMap_eq (R := ℝ)]
  rw [← key a d r ha hr hd, ← key a' d' r' ha' hr' hd']
  exact (h.linearCombination_eq hΘx hΘd)

/-- **Outward normal first.**  Let `κ` carry chains of `[0, ∞) × P` which represent the orientation
opposite to the product one at the height `s` over `q` to chains which represent the orientation of
`X`.  A chain of `A` which represents it there has a boundary whose part in `L` has, in `P`, the
class at `q` of the orientation of `P`. -/
theorem linearCombination_eq_of_isLocalCycleAt
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    {o : Manifold.Orientation I P}
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {X : Type} [TopologicalSpace X] [T1Space X] [ChartedSpace H' X] [IsManifold J 1 X]
    {oX : Manifold.Orientation J X} {m : ℕ} (hm : finrank ℝ E = m) (hm' : finrank ℝ E' = m + 1)
    {q : P} {s : ℝ} (hs : 0 < s) (κ : C(EuclideanHalfSpace 1 × P, X))
    (hκ : ∀ e, Manifold.IsLocalCycleAt (-(BordismB.halfLine.prod o)) e (Manifold.halfLineMk s, q) →
      Manifold.IsLocalCycleAt oX (singularChainPush (m + 1) κ e) (κ (Manifold.halfLineMk s, q)))
    (hx : J.IsInteriorPoint (κ (Manifold.halfLineMk s, q)))
    {A L N : Set X} (hA : IsOpen A) (hL : IsOpen L) (hN : IsOpen N)
    (hcov : A \ {κ (Manifold.halfLineMk s, q)} ⊆ L ∪ N) (hκA : ∀ p, κ p ∈ A)
    (hκL : ∀ x, κ (Manifold.halfLineMk 0, x) ∈ L)
    (hκN : ∀ p : EuclideanHalfSpace 1 × P, ¬ (Manifold.halfLineCoord p.1 ≤ s ∧ p.2 = q) → κ p ∈ N)
    (pr : C(L, P)) (hpr : ∀ x : L, (x : X) ∈ N → pr x ≠ q) {ψ : singularCochain P ℝ m}
    (hψ : singularCoboundary ℝ P ℝ m ψ = 0) (hψq : IsVanishingOn ψ {q}ᶜ)
    {y : singularChain P m} (hy : Manifold.IsLocalCycleAt o y q)
    {a : singularChain X (m + 1)} (ha : a ∈ singularChainsIn X A (m + 1))
    (hloc : Manifold.IsLocalCycleAt oX a (κ (Manifold.halfLineMk s, q)))
    {d : singularChain L m} {r : singularChain X m} (hr : r ∈ singularChainsIn X N m)
    (hd : singularChainBoundary X (m + 1) a =
      singularChainPush m ((ContinuousMap.id X).restrict L) d + r) :
    Finsupp.linearCombination ℤ ψ (singularChainPush m pr d) =
      Finsupp.linearCombination ℤ ψ (singularChainPush m (pr.comp
        ⟨fun x => ⟨κ (Manifold.halfLineMk 0, x), hκL x⟩,
          (κ.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩) y) := by
  obtain ⟨τ, σ, c, hτy, hσ, hface, hfaces⟩ := exists_cone o hm hy hs
  let κ₀ : C(P, L) := ⟨fun x => ⟨κ (Manifold.halfLineMk 0, x), hκL x⟩,
    (κ.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hκ₀ : ∀ x, x ≠ q → pr (κ₀ x) ≠ q := fun x hx =>
    hpr _ (hκN _ fun h => hx h.2)
  let face : Fin (m + 2) → singularChain (EuclideanHalfSpace 1 × P) m := fun i =>
    Finsupp.single ((TopCat.toSSet.obj (TopCat.of (EuclideanHalfSpace 1 × P))).δ i σ) c
  have hface0 : singularChainPush m κ (face 0) =
      singularChainPush m ((ContinuousMap.id X).restrict L)
        (singularChainPush m κ₀ (Finsupp.single τ c)) := by
    rw [← singularChainPush_comp, singularChainPush_single, singularChainPush_single]
    congr 1
    refine SingularSimplex.ext_toMap fun t => ?_
    rw [toMap_singularSimplexMap, toMap_singularSimplexMap]
    exact congrArg κ (hface t)
  have hbd : singularChainBoundary X (m + 1) (singularChainPush (m + 1) κ (Finsupp.single σ c)) =
      singularChainPush m ((ContinuousMap.id X).restrict L)
        (singularChainPush m κ₀ (Finsupp.single τ c)) +
      ∑ i : Fin (m + 1), (-1 : ℤ) ^ ((i : ℕ) + 1) • singularChainPush m κ (face i.succ) := by
    rw [singularChainBoundary_singularChainPush, ← hface0]
    refine (congrArg _ (singularChainBoundary_single_succ _ σ c)).trans ?_
    rw [map_sum, Fin.sum_univ_succ]
    refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun i _ => ?_)
    · rw [Fin.val_zero, pow_zero, one_smul]
      rfl
    · rw [map_smul, Fin.val_succ]
      rfl
  have key := linearCombination_eq_of_homologousRel hA hL hN (hκA _) hcov pr hpr hψ hψq ha
    (a' := singularChainPush (m + 1) κ (Finsupp.single σ c))
    (singularChainPush_mem_singularChainsIn_of_forall _ κ hκA _)
    (Manifold.IsLocalCycleAt.homologousRel hm' hx hloc (hκ _ hσ)) hr
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (singularChainPush_mem_singularChainsIn m κ (S := {p | Manifold.halfLineCoord p.1 ≤ s ∧
        p.2 = q}ᶜ) (fun p hp => hκN p hp) (single_mem_singularChainsIn_of_forall_mem _
          (hfaces i.succ (Fin.succ_ne_zero i)) c))) hd hbd
  rw [key, ← singularChainPush_comp]
  obtain ⟨w, u, hu, hw⟩ := hτy
  exact HomologousRel.linearCombination_eq hψq hψ ⟨singularChainPush _ (pr.comp κ₀) w,
    singularChainPush _ (pr.comp κ₀) u, singularChainPush_mem_singularChainsIn _ (pr.comp κ₀)
      (S := {q}ᶜ) (T := {q}ᶜ) (fun x hx => hκ₀ x hx) hu, by
    rw [singularChainBoundary_singularChainPush]
    rw [show singularChainBoundary P (m + 1) w = _ from hw, map_sub, map_sub]
    rfl⟩

/-- The part in `L` of the boundary of a chain which represents the orientation of `X` represents
the orientation of `P`, when the map of `L` to `P` undoes the bottom of `κ` near the point. -/
theorem isLocalCycleAt_push_of_isLocalCycleAt
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace H P] [IsManifold I ∞ P]
    {o : Manifold.Orientation I P}
    {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {X : Type} [TopologicalSpace X] [T1Space X] [ChartedSpace H' X] [IsManifold J 1 X]
    {oX : Manifold.Orientation J X} {m : ℕ} (hm : finrank ℝ E = m + 1)
    (hm' : finrank ℝ E' = m + 1 + 1) {q : P} (hq : I.IsInteriorPoint q) {s : ℝ} (hs : 0 < s)
    (κ : C(EuclideanHalfSpace 1 × P, X))
    (hκ : ∀ e, Manifold.IsLocalCycleAt (-(BordismB.halfLine.prod o)) e (Manifold.halfLineMk s, q) →
      Manifold.IsLocalCycleAt oX (singularChainPush (m + 1 + 1) κ e) (κ (Manifold.halfLineMk s, q)))
    (hx : J.IsInteriorPoint (κ (Manifold.halfLineMk s, q)))
    {A L N : Set X} (hA : IsOpen A) (hL : IsOpen L) (hN : IsOpen N)
    (hcov : A \ {κ (Manifold.halfLineMk s, q)} ⊆ L ∪ N) (hκA : ∀ p, κ p ∈ A)
    (hκL : ∀ x, κ (Manifold.halfLineMk 0, x) ∈ L)
    (hκN : ∀ p : EuclideanHalfSpace 1 × P, ¬ (Manifold.halfLineCoord p.1 ≤ s ∧ p.2 = q) → κ p ∈ N)
    (pr : C(L, P)) (hpr : ∀ x : L, (x : X) ∈ N → pr x ≠ q)
    (hid : ∀ᶠ x in 𝓝 q, pr ⟨κ (Manifold.halfLineMk 0, x), hκL x⟩ = x)
    {a : singularChain X (m + 1 + 1)} (ha : a ∈ singularChainsIn X A (m + 1 + 1))
    (hloc : Manifold.IsLocalCycleAt oX a (κ (Manifold.halfLineMk s, q)))
    {d : singularChain L (m + 1)} {r : singularChain X (m + 1)}
    (hr : r ∈ singularChainsIn X N (m + 1))
    (hd : singularChainBoundary X (m + 1 + 1) a =
      singularChainPush (m + 1) ((ContinuousMap.id X).restrict L) d + r)
    (hdq : singularChainPush m pr (singularChainBoundary L (m + 1) d) ∈ singularChainsIn P {q}ᶜ m) :
    Manifold.IsLocalCycleAt o (singularChainPush (m + 1) pr d) q := by
  let g : C(P, P) := pr.comp ⟨fun x => ⟨κ (Manifold.halfLineMk 0, x), hκL x⟩,
    (κ.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hgq : g q = q := hid.self_of_nhds
  have hge : (id : P → P) =ᶠ[𝓝 q] g := by
    filter_upwards [hid] with x hx
    exact hx.symm
  obtain ⟨y, -, hy⟩ := Manifold.exists_forall_isLocalCycleAt o hm (isCompact_singleton (x := q))
    fun x hx => (show x = q from hx) ▸ hq
  have hgy : Manifold.IsLocalCycleAt o (singularChainPush (m + 1) g y) (g q) :=
    (hy q rfl).push hm g hq (hgq.symm ▸ hq) (mdifferentiableAt_id.congr_of_eventuallyEq hge.symm)
      ((Manifold.Orientation.preservesAt_id o q).congr_of_eventuallyEq hge) fun x hx => by
        by_contra hxq
        exact hpr ⟨κ (Manifold.halfLineMk 0, x), hκL x⟩ (hκN _ fun h => hxq h.2) (hx.trans hgq)
  rw [hgq] at hgy
  obtain ⟨ψ, hψ, hψq, hψ1⟩ := hgy.exists_cocycle_isVanishingOn_compl_singleton hm hq
  have key := linearCombination_eq_of_isLocalCycleAt hm hm' hs κ hκ hx hA hL hN hcov hκA hκL hκN pr
    hpr hψ hψq (hy q rfl) ha hloc hr hd
  refine Manifold.IsLocalCycleAt.of_linearCombination_eq_one hm hm (ContinuousMap.id P) hq hq
    mdifferentiableAt_id (Manifold.Orientation.preservesAt_id o q) (fun _ h => h) ?_ hψ hψq hgy
    hψ1 ?_
  · rw [singularChainBoundary_singularChainPush]
    exact hdq
  · rw [← singularChainPush_comp]
    exact key.trans hψ1

end FurtherNotions.PantsBundle
