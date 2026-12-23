/-
Fixed stable maps that consist of discs alone.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.JoinIso

/-!
# Fixed maps without a closed part

The discs `t ↦ (t^(Q μ_j), t^(P μ_j), 0)` are stable maps to the resolved conifold by themselves in
three cases: one disc, one disc whose centre is marked, and two discs with a node at their centres.
These maps have genus `0` and degree `0`.  The circle fixes them, and their automorphisms are the
rotations of the discs.

## Main definitions

* `GromovWitten.FixedMaps.discs`: the maps.

## Main results

* `GromovWitten.FixedMaps.isIso_smul_discs_iff`
* `GromovWitten.FixedMaps.toModuli_discs_mem_fixedLocus`
* `GromovWitten.FixedMaps.card_automorphisms_discs`
-/

open BorderedRiemannSurface Canon.Models CayleyDisc FloerTheory.BorderedNice Set
open SkeinsOnBranes StableMappingClass.Moduli
open scoped ContDiff Manifold

attribute [local instance] RiemannSphereOnePoint.sphereChartedSpace
  RiemannSphereOnePoint.sphere_isManifold RiemannSphereOnePoint.sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

local instance : ChartedSpace ℂ Empty := ChartedSpace.empty _ _

local instance : RiemannSurface Empty where
  __ := (inferInstance : IsManifold 𝓘(ℂ) ⊤ Empty)

/-- A disc with at most one marked point, its centre, or two discs with a node at their centres. -/
def discCurve {h n : ℕ} (h0 : 0 < h) (hn : h + n ≤ 2) : BorderedCurve h n where
  closed := Empty
  bordered := DiscFamily (Fin h)
  loop := discLoop
  isBoundaryLoops := isBoundaryLoops_discLoop h
  exists_loop := exists_discLoop_mem
  nodes := h - 1
  node k := (.inr (discCentre ⟨k, by omega⟩), .inr (discCentre ⟨k + 1, by omega⟩))
  mark i := .inr (discCentre ⟨i, by omega⟩)
  injective_special := by
    have hc {i j : Fin h} (hij : (Sum.inr (discCentre i) : Empty ⊕ DiscFamily (Fin h)) =
        .inr (discCentre j)) : i.1 = j.1 :=
      congrArg Fin.val (DiscFamily.mk_eq_mk.1 (Sum.inr_injective hij)).1
    rintro (⟨k, b⟩ | i) (⟨l, c⟩ | j) hp
    · obtain rfl : k = l := Fin.ext (by omega)
      cases b <;> cases c
      · rfl
      · exact absurd (hc hp) (by simp)
      · exact absurd (hc hp) (by simp)
      · rfl
    · exact absurd k.2 (by have := j.2; omega)
    · exact absurd l.2 (by have := i.2; omega)
    · exact congrArg Sum.inr (Fin.ext (by omega))
  ne_loop j t := by
    have hc (i : Fin h) : (Sum.inr (discCentre i) : Empty ⊕ DiscFamily (Fin h)) ≠
        .inr (discLoop j t) := Sum.inr_injective.ne (discCentre_ne_discLoop i j t)
    rintro ⟨⟨k, _ | _⟩ | i, hp⟩
    exacts [hc _ hp, hc _ hp, hc _ hp]

variable {P Q h n : ℕ} {μ : Fin h → ℕ}

/-- The discs `t ↦ (t^(Q μ_j), t^(P μ_j), 0)` as a stable map by themselves. -/
def discs (ε : ℝ) (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j) (h0 : 0 < h) (hn : h + n ≤ 2) :
    BorderedMap P Q ε 0 n 0 μ where
  curve := discCurve h0 hn
  coord := Sum.elim Empty.elim (discCoord P Q μ)
  base _ := ((0 : ℂ) : OnePoint ℂ)
  connected := by
    let φ (j : Fin h) (q : Surface) : (discCurve h0 hn).Glued :=
      Quot.mk _ (.inr (DiscFamily.mk j q))
    have hφ (j) : Continuous (φ j) :=
      continuous_quot_mk.comp (continuous_inr.comp (DiscFamily.isOpenEmbedding_mk j).continuous)
    have hφ' (j q r) : φ j q ∈ connectedComponent (φ j r) :=
      (isPreconnected_range (hφ j)).subset_connectedComponent (mem_range_self r) (mem_range_self q)
    refine connectedSpace_iff_connectedComponent.2 ⟨φ ⟨0, h0⟩ ⟨0, by simp⟩, eq_univ_of_forall ?_⟩
    rintro ⟨x | p⟩
    · exact x.elim
    · obtain ⟨⟨_ | j, hj⟩, q, rfl⟩ := DiscFamily.exists_mk_eq p
      · exact hφ' _ q _
      · obtain rfl : j = 0 := by omega
        have h1 : φ ⟨0, h0⟩ ⟨0, by simp⟩ = φ ⟨1, hj⟩ ⟨0, by simp⟩ :=
          Quot.sound ⟨⟨0, show 0 < h - 1 by omega⟩, rfl⟩
        rw [h1]
        exact hφ' _ q _
  genus_eq := by
    obtain ⟨h1, h2⟩ := finsum_genus_sum_discFamily (.refl (Empty ⊕ DiscFamily (Fin h)))
    have h3 : (∑ᶠ K : ConnectedComponents (Empty ⊕ DiscFamily (Fin h)),
        Surface.genus {x // ConnectedComponents.mk x = K}) + (h - 1) + 1 =
          0 + Nat.card (ConnectedComponents (Empty ⊕ DiscFamily (Fin h))) := by
      have : IsEmpty (ConnectedComponents Empty) := Function.Surjective.isEmpty
        ConnectedComponents.surjective_coe
      rw [h1, h2, finsum_of_isEmpty, Nat.card_of_isEmpty]
      omega
    exact h3
  coord_closed := fun x => x.elim
  coord_bordered := isHolomorphicMap_discCoord P Q μ
  base_closed := fun x => x.elim
  base_bordered := isHolomorphicMap_discFamily (fun _ => mdifferentiable_const) fun _ _ => rfl
  mem_conifold := by
    rintro (x | p)
    · exact x.elim
    · refine ⟨fun h => (OnePoint.coe_ne_infty _ h).elim, fun ζ h => ?_⟩
      obtain rfl := OnePoint.coe_injective (X := ℂ) h
      exact ⟨(mul_zero _).symm, (mul_zero _).symm⟩
  node_eq k := ⟨(discCoord_discCentre hP hQ hμ _).trans (discCoord_discCentre hP hQ hμ _).symm, rfl⟩
  boundary j := by
    obtain ⟨H, h1, h2, h3, h4⟩ := exists_homotopy_discCoord P Q μ ε j
    exact ⟨H, h1, h2, fun t => ⟨0, rfl, h3 t⟩, h4⟩
  degree := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds (OnePoint.infty_ne_coe (0 : ℂ)))]
      with q hq
    rw [preimage_const_of_notMem (mem_singleton_iff.not.2 hq.symm), ncard_empty]
  stable := by
    rintro (x | p) hp
    · exact x.elim
    · obtain ⟨q, hq, h1⟩ := exists_discCoord_ne (Q := Q) hP hμ p
      exact absurd (hp (.inr q) ((isPreconnected_connectedComponent.image _
        continuous_inr.continuousOn).subset_connectedComponent
          (mem_image_of_mem _ mem_connectedComponent) (mem_image_of_mem _ hq))).1 h1

variable {ε : ℝ} {hP : 0 < P} {hQ : 0 < Q} {hμ : ∀ j, 0 < μ j} {h0 : 0 < h} {hn : h + n ≤ 2}

/-- **The isomorphisms** of such a map, turned by `c`, to itself are rotations of the discs by roots
of `c`. -/
theorem isIso_smul_discs_iff (hPQ : P.Coprime Q) (c : Circle)
    {e : RiemannSurface.Biholomorph Empty Empty}
    {e' : DiscFamily (Fin h) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ DiscFamily (Fin h)} :
    BorderedMap.IsIso (c • discs ε hP hQ hμ h0 hn) (discs ε hP hQ hμ h0 hn) e e' ↔
      ∃ ζ : Fin h → Circle, (∀ j, ζ j ^ μ j = c) ∧ e' = turnDiscsDiffeo ζ := by
  refine ⟨fun ⟨_, _, _, h1, h2⟩ =>
    (forall_discCoord_eq_iff hPQ hμ).1 ⟨h1, fun p => (h2 (.inr p)).1⟩, ?_⟩
  rintro ⟨ζ, hζ, rfl⟩
  have h1 := (forall_discCoord_eq_iff hPQ hμ).2 ⟨ζ, hζ, rfl⟩
  have h2 (j) : turnDiscsDiffeo ζ (discCentre j) = discCentre j :=
    congrArg (DiscFamily.mk j) (val_injective (mul_zero _))
  refine ⟨isBiholomorphism_turnDiscs ζ, ?_, fun i => congrArg Sum.inr (h2 _), h1.1, ?_⟩
  · refine (range_comp _ _).symm.trans (congrArg range (funext fun k => ?_))
    exact congrArg₂ (fun a b => s(a, b)) (congrArg Sum.inr (h2 _)) (congrArg Sum.inr (h2 _))
  · rintro (x | p)
    · exact x.elim
    · exact ⟨h1.2 p, congrArg _ (mul_zero _).symm⟩

/-- The circle fixes these maps. -/
theorem toModuli_discs_mem_fixedLocus (hPQ : P.Coprime Q) :
    (discs ε hP hQ hμ h0 hn).toModuli ∈ BorderedMap.fixedLocus P Q ε 0 n 0 μ := fun c => by
  choose ζ hζ using fun j => exists_circle_pow_eq (hμ j) c
  exact BorderedMap.toModuli_eq_iff.2
    ⟨biholRefl Empty, _, (isIso_smul_discs_iff hPQ c).2 ⟨ζ, hζ, rfl⟩⟩

/-- **The number of automorphisms.**  A disc of winding `μ_j` contributes its `μ_j` rotations. -/
theorem card_automorphisms_discs (hPQ : P.Coprime Q) :
    Nat.card (discs ε hP hQ hμ h0 hn).automorphisms = ∏ j, μ j := by
  let G (p : ∀ j, {ζ : Circle // ζ ^ μ j = 1}) : (discs ε hP hQ hμ h0 hn).automorphisms :=
    ⟨(Equiv.refl Empty).sumCongr (turnDiscsDiffeo fun j => (p j).1).toEquiv, biholRefl Empty, _,
      BorderedMap.isIso_one_smul_iff.1 ((isIso_smul_discs_iff hPQ 1).2 ⟨_, fun j => (p j).2, rfl⟩),
        rfl⟩
  have hG : Function.Bijective G := by
    refine ⟨fun p q hpq => ?_, ?_⟩
    · have h1 (x) := Equiv.congr_fun (congrArg Subtype.val hpq) x
      have h2 : (fun j => (p j).1) = fun j => (q j).1 :=
        turnDiscs_injective (funext fun x => Sum.inr_injective (h1 (.inr x)))
      exact funext fun j => Subtype.ext (congrFun h2 j)
    · rintro ⟨_, e, e', he, rfl⟩
      obtain ⟨ζ, hζ, rfl⟩ := (isIso_smul_discs_iff hPQ 1).1 (BorderedMap.isIso_one_smul_iff.2 he)
      refine ⟨fun j => ⟨ζ j, hζ j⟩, Subtype.ext (Equiv.ext ?_)⟩
      rintro (x | p)
      exacts [x.elim, rfl]
  rw [← Nat.card_congr (.ofBijective G hG), card_turns hμ]

end GromovWitten.FixedMaps
