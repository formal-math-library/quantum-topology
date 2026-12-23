/-
Surfaces in the same stratum have the same lists.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Assemble
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Composite
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.LabelSwap
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Orientation
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Transport
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Coordinate
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Rims

/-!
# Surfaces in the same stratum

A homeomorphism of surfaces that keeps the orientation carries the list of the first surface to a
list of the second.  Isomorphic surfaces lie in the same stratum, so that the strata are subsets of
the moduli space.

## Main results

* `FurtherNotions.SurfaceStrata.SameStratum.presents`: the list.
* `FurtherNotions.SurfaceStrata.sameStratum_of_iso`: isomorphic surfaces.
-/

open ComplementaryLemmas.GluingStage ChainFactorization Filter Set Topology

noncomputable section

namespace FurtherNotions.SurfaceStrata

attribute [local instance] BorderedNodalSurface.compactSpace

/-- The inverse of a homeomorphism of the circle that keeps the orientation keeps it, too. -/
theorem isIncreasing_symm {ψ : Circle ≃ₜ Circle} (h : IsIncreasing ψ) : IsIncreasing ψ.symm := by
  obtain ⟨f, hf, hc, hψ⟩ := h
  have hper : ∀ t, f t + 2 * Real.pi ≤ f (t + 2 * Real.pi) := fun t => by
    have h1 : Circle.exp (f (t + 2 * Real.pi)) = Circle.exp (f t) := by
      rw [← hψ, ← hψ, Circle.exp_add, Circle.exp_two_pi, mul_one]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have h2 := hf (lt_add_of_pos_right t Real.two_pi_pos)
    have h3 : 0 < m := by
      by_contra! h3
      have h4 : (m : ℝ) ≤ 0 := by exact_mod_cast h3
      nlinarith [Real.two_pi_pos]
    have h4 : (1 : ℝ) ≤ m := by exact_mod_cast h3
    nlinarith [Real.two_pi_pos]
  have hsurj : Function.Surjective f := by
    refine hc.surjective (tendsto_atTop_atTop_of_monotone hf.monotone fun b => ?_)
      (tendsto_atBot_atBot_of_monotone hf.monotone fun b => ?_)
    · have key : ∀ k : ℕ, f 0 + k * (2 * Real.pi) ≤ f (k * (2 * Real.pi)) := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          have := hper (k * (2 * Real.pi))
          push_cast
          rw [add_one_mul]
          linarith
      obtain ⟨k, hk⟩ := exists_nat_gt ((b - f 0) / (2 * Real.pi))
      rw [div_lt_iff₀ Real.two_pi_pos] at hk
      exact ⟨k * (2 * Real.pi), by linarith [key k]⟩
    · have key : ∀ k : ℕ, f (-(k * (2 * Real.pi))) ≤ f 0 - k * (2 * Real.pi) := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          have := hper (-((k + 1 : ℕ) * (2 * Real.pi)))
          rw [show -(((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi = -(k * (2 * Real.pi)) by
            push_cast; ring] at this
          push_cast at this ⊢
          linarith
      obtain ⟨k, hk⟩ := exists_nat_gt ((f 0 - b) / (2 * Real.pi))
      rw [div_lt_iff₀ Real.two_pi_pos] at hk
      exact ⟨-(k * (2 * Real.pi)), by linarith [key k]⟩
  let e := hf.orderIsoOfSurjective f hsurj
  refine ⟨e.symm, e.symm.strictMono, e.symm.continuous, fun t => ?_⟩
  rw [Homeomorph.symm_apply_eq, hψ]
  exact congrArg Circle.exp (e.apply_symm_apply t).symm

variable {L : Type*} {α β : OpenClosedBoundary L} {S T : BorderedNodalSurface α β}
  {l : CellList α β}

/-- The cut of an annulus lies in the surface. -/
theorem cut_subset_surface (c : Fin β.numClosed) : cut S c ⊆ S.coords.surface := by
  rintro _ ⟨Φ, ⟨⟨Ψ, hΦ⟩, -⟩, t, ht, rfl⟩
  refine (hΦ.bijOn.mapsTo ?_).2
  change ‖(t : ℂ)‖ ∈ Icc (1 : ℝ) 2
  rwa [Complex.norm_of_nonneg (zero_le_one.trans ht.1)]

/-- On a free boundary circle without special points the label is constant. -/
theorem label_eq_label {i : Fin S.holes} (hi : i ∉ range S.closedOut)
    (h : ∀ s, (place S s).1 ≠ i) (ζ η : Circle) : S.label (i, ζ) = S.label (i, η) := by
  have h1 : IsLocallyConstant fun ζ => S.label (i, ζ) := (IsLocallyConstant.iff_eventually_eq _).2
    fun ζ => S.label_locallyConstant i ζ hi fun ⟨s, hs⟩ => h s (congrArg Prod.fst hs)
  exact h1.apply_eq_of_preconnectedSpace ζ η

/-- The brane after each point of a free boundary circle without special points is its label. -/
theorem eq_label_of_after {i : Fin S.holes} (hi : i ∉ range S.closedOut)
    (h : ∀ s, (place S s).1 ≠ i) {ζ : Circle} {b : L} (hb : After (fun η => S.label (i, η)) ζ b)
    (η : Circle) : b = S.label (i, η) :=
  hb.unique (Eventually.of_forall fun _ => label_eq_label hi h _ _)

/-- The map of the points of the boundary circles. -/
abbrev rimMap {m n : ℕ} (σ : Fin m ≃ Fin n) (ψ : Fin m → Circle ≃ₜ Circle) (p : Fin m × Circle) :
    Fin n × Circle :=
  (σ p.1, ψ p.1 p.2)

/-- A homeomorphism that shows that two surfaces lie in the same stratum. -/
structure StratumMap (S T : BorderedNodalSurface α β) where
  /-- The homeomorphism. -/
  toFun : S.carrier → T.carrier
  /-- Its inverse. -/
  invFun : T.carrier → S.carrier
  /-- The bijection of the holes. -/
  σ : Fin S.holes ≃ Fin T.holes
  /-- The homeomorphisms of the boundary circles. -/
  ψ : Fin S.holes → Circle ≃ₜ Circle
  /-- The bijection of the nodes. -/
  τ : Fin S.nodes ≃ Fin T.nodes
  pieceMap : PieceMap False S.coords.surface T.coords.surface toFun invFun
  isIncreasing : ∀ i, ¬ S.IsExceptionalAnnulus i → IsIncreasing (ψ i)
  boundaryParam : ∀ i ζ, toFun (S.coords.boundaryParam i ζ) = T.coords.boundaryParam (σ i) (ψ i ζ)
  node : ∀ k, T.node (τ k) = (rimMap σ ψ (S.node k).1, rimMap σ ψ (S.node k).2) ∨
    T.node (τ k) = (rimMap σ ψ (S.node k).2, rimMap σ ψ (S.node k).1)
  closedOut : ∀ c, T.closedOut c = σ (S.closedOut c)
  closedMark : ∀ c, T.closedMark c = ψ (S.closedOut c) (S.closedMark c)
  image_cut : ∀ c, toFun '' cut S c = cut T c
  openIn : ∀ o, T.openIn o = rimMap σ ψ (S.openIn o)
  openOut : ∀ o, T.openOut o = rimMap σ ψ (S.openOut o)
  label : ∀ p, p.1 ∉ range S.closedOut → p ∉ range (place S) →
    T.label (rimMap σ ψ p) = S.label p

theorem sameStratum_iff : SameStratum S T ↔ Nonempty (StratumMap S T) :=
  ⟨fun ⟨Φ, Ψ, σ, ψ, τ, h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨⟨Φ, Ψ, σ, ψ, τ, h1, h2, h3, h4,
    fun c => (h5 c).1, fun c => (h5 c).2.1, fun c => (h5 c).2.2, h6, h7, h8⟩⟩,
  fun ⟨M⟩ => ⟨M.toFun, M.invFun, M.σ, M.ψ, M.τ, M.pieceMap, M.isIncreasing, M.boundaryParam, M.node,
    fun c => ⟨M.closedOut c, M.closedMark c, M.image_cut c⟩, M.openIn, M.openOut, M.label⟩⟩

namespace StratumMap

variable (M : StratumMap S T)

theorem rimMap_injective : Function.Injective (rimMap M.σ M.ψ) := by
  rintro ⟨i, ζ⟩ ⟨j, η⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain rfl := M.σ.injective h1
  exact Prod.ext rfl ((M.ψ i).injective h2)

open Classical in
/-- The bijection of the special points. -/
def special : Special S ≃ Special T :=
  .sumCongr (.refl _) (.sumCongr (.refl _) (.prodShear M.τ fun k =>
    if T.node (M.τ k) = (rimMap M.σ M.ψ (S.node k).1, rimMap M.σ M.ψ (S.node k).2) then .refl Bool
      else Equiv.boolNot))

/-- The branches of a node go to those of its image. -/
theorem special_node (k : Fin S.nodes) :
    (∀ b, M.special (.inr (.inr (k, b))) = .inr (.inr (M.τ k, b))) ∧
        T.node (M.τ k) = (rimMap M.σ M.ψ (S.node k).1, rimMap M.σ M.ψ (S.node k).2) ∨
      (∀ b, M.special (.inr (.inr (k, b))) = .inr (.inr (M.τ k, !b))) ∧
        T.node (M.τ k) = (rimMap M.σ M.ψ (S.node k).2, rimMap M.σ M.ψ (S.node k).1) := by
  by_cases h : T.node (M.τ k) = (rimMap M.σ M.ψ (S.node k).1, rimMap M.σ M.ψ (S.node k).2)
  · exact .inl ⟨fun b => by simp [special, h], h⟩
  · exact .inr ⟨fun b => by simp [special, h], (M.node k).resolve_left h⟩

theorem place_special (s : Special S) : place T (M.special s) = rimMap M.σ M.ψ (place S s) := by
  rcases s with o | o | ⟨k, b⟩
  · exact M.openIn o
  · exact M.openOut o
  · rcases M.special_node k with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> cases b <;>
      simp [place, BorderedNodalSurface.specialPoints, h']

theorem joins_node {slot : Special S → ℕ} {k : Fin S.nodes}
    {x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)}
    (h : Joins x (slot (.inr (.inr (k, true)))) (slot (.inr (.inr (k, false))))) :
    Joins x (slot (M.special.symm (.inr (.inr (M.τ k, true)))))
      (slot (M.special.symm (.inr (.inr (M.τ k, false))))) := by
  rcases M.special_node k with ⟨h1, -⟩ | ⟨h1, -⟩
  · rwa [← h1, ← h1, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · have h2 := h1 false
    have h3 := h1 true
    rw [Bool.not_false] at h2
    rw [Bool.not_true] at h3
    rw [← h2, ← h3, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact h.symm

/-- Holes of one component go to holes of one component. -/
theorem mem_component_iff {i j : Fin S.holes} :
    T.coords.point (M.σ j) ∈ connectedComponent (T.coords.point (M.σ i)) ↔
      S.coords.point j ∈ connectedComponent (S.coords.point i) := by
  have hp := M.pieceMap.piece (M.boundaryParam i 1)
  rw [← boundaryParam_mem_piece_iff (ζ := M.ψ j 1), ← boundaryParam_mem_piece_iff (ζ := 1),
    ← M.boundaryParam j 1]
  refine ⟨fun h => ?_, fun h => hp.bijOn.mapsTo h⟩
  have := hp.bijOn_symm.mapsTo h
  rwa [M.pieceMap.invOn.1 (boundaryParam_mem_surface _ _ _)] at this

theorem mem_range_closedOut_iff {i : Fin S.holes} :
    M.σ i ∈ range T.closedOut ↔ i ∈ range S.closedOut := by
  simp [M.closedOut]

theorem isExceptionalAnnulus_iff {i : Fin S.holes} :
    T.IsExceptionalAnnulus (M.σ i) ↔ S.IsExceptionalAnnulus i := by
  have hp := M.pieceMap.piece (M.boundaryParam i 1)
  let e : ComponentHole S.coords i ≃ ComponentHole T.coords (M.σ i) :=
    M.σ.subtypeEquiv fun j => M.mem_component_iff.symm
  refine and_congr (hasGenus_iff_of_homeo e (fun j => M.ψ j) hp.bijOn hp.invOn hp.continuousOn
    hp.continuousOn_symm (fun j => M.boundaryParam j) 0) (and_congr ?_ ?_)
  · rw [← Nat.card_congr e]
  · rw [← M.σ.forall_congr_right]
    refine forall_congr' fun j => imp_congr M.mem_component_iff (and_congr
      (not_congr M.mem_range_closedOut_iff) ?_)
    rw [← M.special.forall_congr_right]
    refine forall_congr' fun s => not_congr ?_
    have := congrArg Prod.fst (M.place_special s)
    exact (Eq.congr_left this).trans M.σ.apply_eq_iff_eq

/-- The label after a point of a free boundary. -/
theorem after {brane : Fin S.holes → Circle → L} {i : Fin S.holes} (hi : i ∉ range S.closedOut)
    (h : ∀ ζ, After (fun η => S.label (i, η)) ζ (brane i ζ)) (ζ : Circle) :
    After (fun η => T.label (M.σ i, η)) (M.ψ i ζ) (brane i ζ) := by
  have hl (η : Circle) (hη : (i, (M.ψ i).symm η) ∉ range (place S)) :
      T.label (M.σ i, η) = S.label (i, (M.ψ i).symm η) := by
    rw [← M.label _ hi hη, rimMap, Homeomorph.apply_symm_apply]
  by_cases hex : S.IsExceptionalAnnulus i
  · have hs := (hex.2.2 i mem_connectedComponent).2
    refine Eventually.of_forall fun t => ?_
    beta_reduce
    rw [hl _ fun ⟨s, h'⟩ => hs s (congrArg Prod.fst h'), ← eq_label_of_after hi hs (h ζ)]
  · have h1 : After ((fun η => S.label (i, η)) ∘ (M.ψ i).symm) (M.ψ i ζ) (brane i ζ) :=
      After.comp (isIncreasing_symm (M.isIncreasing i hex)) (by
        rw [Homeomorph.symm_apply_apply]
        exact h ζ)
    have hfin : {η | (i, (M.ψ i).symm η) ∈ range (place S)}.Finite :=
      (finite_range _).preimage fun η _ η' _ h => (M.ψ i).symm.injective (Prod.ext_iff.1 h).2
    have h2 : ∀ᶠ η in 𝓝[≠] M.ψ i ζ, (i, (M.ψ i).symm η) ∉ range (place S) := by
      have h3 := (hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        (show M.ψ i ζ ∈ ({η | (i, (M.ψ i).symm η) ∈ range (place S)} \ {M.ψ i ζ})ᶜ from
          fun h => h.2 rfl)
      filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with η hη hη' h
      exact hη ⟨h, hη'⟩
    filter_upwards [h1, (tendsto_mul_exp _).eventually h2] with t ht ht'
    rw [hl _ ht']
    exact ht

/-- The list of special points on a boundary circle. -/
theorem isRim {i : Fin S.holes} {ζ : Circle} {w : List (Special S)} (hψ : IsIncreasing (M.ψ i))
    (h : IsRim S i ζ w) : IsRim T (M.σ i) (M.ψ i ζ) (w.map M.special) := by
  have hp {s : Special S} (hs : s ∈ w) :
      place T (M.special s) = (M.σ i, M.ψ i (place S s).2) := by
    rw [M.place_special, rimMap, (h.2 s).1 hs]
  refine ⟨List.pairwise_map.2 (h.1.imp_of_mem fun {s t} hs ht hst => ?_), fun s => ?_⟩
  · rw [hp hs, hp ht]
    exact (angleDiff_lt_iff hψ _ _ _).2 hst
  · obtain ⟨s, rfl⟩ := M.special.surjective s
    rw [List.mem_map_of_injective M.special.injective, h.2, M.place_special]
    exact M.σ.apply_eq_iff_eq.symm

/-- The cut of an annulus ends at the corresponding point. -/
theorem isCutEnd {c : Fin β.numClosed} {i : Fin S.holes} {ζ : Circle} (h : IsCutEnd S c i ζ) :
    IsCutEnd T c (M.σ i) (M.ψ i ζ) := by
  obtain ⟨h1, h2, Φ, hΦ, h3⟩ := h
  have hne : M.σ i ≠ T.closedOut c := by
    rw [M.closedOut]
    exact M.σ.injective.ne h2
  refine ⟨fun j => ?_, hne, ?_⟩
  · obtain ⟨j, rfl⟩ := M.σ.surjective j
    rw [M.mem_component_iff, h1, M.closedOut, M.σ.apply_eq_iff_eq, M.σ.apply_eq_iff_eq]
  · have h4 : M.toFun (Φ 2) ∈ cut T c := M.image_cut c ▸
      mem_image_of_mem _ ⟨Φ, hΦ, 2, ⟨one_le_two, le_rfl⟩, by norm_num⟩
    rw [h3, M.boundaryParam] at h4
    obtain ⟨Φ', hΦ', t, ht, h5⟩ := h4
    refine ⟨Φ', hΦ', ?_⟩
    rcases ht.1.eq_or_lt with rfl | ht1
    · rw [Complex.ofReal_one, hΦ'.2] at h5
      exact (disjoint_left.1 (T.coords.pairwise_disjoint hne) (boundaryParam_mem_disc _ _ _)
        (h5 ▸ boundaryParam_mem_disc _ _ _)).elim
    rcases ht.2.eq_or_lt with rfl | ht2
    · exact_mod_cast h5
    obtain ⟨⟨Ψ', hΨ'⟩, -⟩ := hΦ'
    have h6 : (t : ℂ) ∈ interior ring := by
      refine mem_interior.2 ⟨norm ⁻¹' Ioo 1 2, preimage_mono Ioo_subset_Icc_self,
        isOpen_Ioo.preimage continuous_norm, ?_⟩
      rw [mem_preimage, Complex.norm_of_nonneg (zero_le_one.trans ht.1)]
      exact ⟨ht1, ht2⟩
    exact (boundaryParam_notMem_interior T.coords (M.σ i) (M.ψ i ζ)
      (h5 ▸ interior_mono inter_subset_right (hΨ'.mapsTo_interior h6))).elim

theorem rimMap_symm (p : Fin S.holes × Circle) :
    rimMap M.σ.symm (fun j => (M.ψ (M.σ.symm j)).symm) (rimMap M.σ M.ψ p) = p := by
  simp [rimMap]

theorem rimMap_surjective : Function.Surjective (rimMap M.σ M.ψ) := fun q =>
  ⟨rimMap M.σ.symm (fun j => (M.ψ (M.σ.symm j)).symm) q, by simp [rimMap]⟩

theorem mem_range_place_iff {p : Fin S.holes × Circle} :
    rimMap M.σ M.ψ p ∈ range (place T) ↔ p ∈ range (place S) := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨s, rfl⟩ := M.special.surjective s
    exact ⟨s, M.rimMap_injective (by rw [← M.place_special, hs])⟩
  · rintro ⟨s, rfl⟩
    exact ⟨M.special s, M.place_special s⟩

/-- The inverse. -/
def symm : StratumMap T S where
  toFun := M.invFun
  invFun := M.toFun
  σ := M.σ.symm
  ψ j := (M.ψ (M.σ.symm j)).symm
  τ := M.τ.symm
  pieceMap := M.pieceMap.symm
  isIncreasing j hj := isIncreasing_symm <| M.isIncreasing _ fun h => hj <| by
    rwa [← M.isExceptionalAnnulus_iff, M.σ.apply_symm_apply] at h
  boundaryParam j η := by
    obtain ⟨⟨i, ζ⟩, h⟩ := M.rimMap_surjective (j, η)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    rw [← M.boundaryParam, M.pieceMap.invOn.1 (boundaryParam_mem_surface _ _ _)]
    simp
  node k := by
    obtain ⟨k, rfl⟩ := M.τ.surjective k
    rw [M.τ.symm_apply_apply]
    rcases M.node k with h | h <;> rw [h, M.rimMap_symm, M.rimMap_symm]
    exacts [.inl rfl, .inr rfl]
  closedOut c := by rw [M.closedOut, M.σ.symm_apply_apply]
  closedMark c := by simp [M.closedOut, M.closedMark]
  image_cut c := by
    rw [← M.image_cut]
    exact (M.pieceMap.invOn.1.mono (cut_subset_surface c)).image_image
  openIn o := by rw [M.openIn, M.rimMap_symm]
  openOut o := by rw [M.openOut, M.rimMap_symm]
  label q h1 h2 := by
    obtain ⟨p, rfl⟩ := M.rimMap_surjective q
    rw [M.rimMap_symm, M.label p (fun h => h1 (M.mem_range_closedOut_iff.2 h))
      fun h => h2 (M.mem_range_place_iff.2 h)]

theorem boundsDisc {i : Fin S.holes} (h : BoundsDisc S.coords i) : BoundsDisc T.coords (M.σ i) := by
  have hp := M.pieceMap.piece (M.boundaryParam i 1)
  refine boundsDisc_of_homeo h (fun j hj => ?_) hp.bijOn hp.invOn hp.continuousOn
    hp.continuousOn_symm (M.boundaryParam i)
  obtain ⟨j, rfl⟩ := M.σ.surjective j
  exact congrArg M.σ (h.2 j (M.mem_component_iff.1 hj))

variable (slot : Special S → ℕ) (brane : Fin S.holes → Circle → L)

/-- The numbers of the special points of the image. -/
def slots : Special T → ℕ := slot ∘ M.special.symm

/-- The branes that follow the points of the image. -/
def branes (j : Fin T.holes) (η : Circle) : L := brane (M.σ.symm j) ((M.ψ (M.σ.symm j)).symm η)

theorem branes_apply (i : Fin S.holes) (ζ : Circle) :
    M.branes brane (M.σ i) (M.ψ i ζ) = brane i ζ := by
  simp [branes]

theorem letter_special (s : Special S) :
    letter T (M.slots slot) (M.branes brane) (M.special s) = letter S slot brane s := by
  rw [letter, M.place_special, M.branes_apply, slots, Function.comp_apply,
    M.special.symm_apply_apply, letter]

theorem map_letter (w : List (Special S)) :
    (w.map M.special).map (letter T (M.slots slot) (M.branes brane)) =
      w.map (letter S slot brane) := by
  rw [List.map_map]
  exact List.map_congr_left fun s _ => M.letter_special slot brane s

variable {slot brane}

/-- The items of a component are those of its image. -/
theorem describes
    (h : ∀ i ∉ range S.closedOut, ∀ ζ, After (fun η => S.label (i, η)) ζ (brane i ζ))
    {i : Fin S.holes} {x : CellList α β} (hx : Describes S slot brane i x) :
    Describes T (M.slots slot) (M.branes brane) (M.σ i) x := by
  have hconst (i) (hi : i ∉ range S.closedOut) (hs : ∀ s, (place S s).1 ≠ i) :
      brane i 1 = M.branes brane (M.σ i) 1 := by
    obtain ⟨ζ, hζ⟩ := (M.ψ i).surjective 1
    have h1 := M.branes_apply brane i ζ
    rw [hζ] at h1
    rw [h1, eq_label_of_after hi hs (h i hi ζ) 1, eq_label_of_after hi hs (h i hi 1) 1]
  have hdisc {i} (h1 : BoundsDisc S.coords i) : IsIncreasing (M.ψ i) :=
    M.isIncreasing i fun h2 => by
      obtain ⟨a, b, hab, -⟩ := Nat.card_eq_two_iff.1 h2.2.1
      exact hab (Subtype.ext ((h1.2 a a.2).trans (h1.2 b b.2).symm))
  have hcut {c i ζ} (h1 : IsCutEnd S c i ζ) : IsIncreasing (M.ψ i) :=
    M.isIncreasing i fun h2 => (h2.2.2 _ ((h1.1 _).2 (.inr rfl))).1 ⟨c, rfl⟩
  cases hx with
  | freeDisc h1 hw =>
    obtain ⟨j, hj, hj'⟩ := exists_free_hole S (S.coords.point i)
    rw [h1.2 j hj'] at hj
    rw [hconst i hj fun s hs => List.not_mem_nil ((hw.2 s).2 hs)]
    exact .freeDisc (M.boundsDisc h1) ⟨.nil, (M.isRim (hdisc h1) hw).2⟩
  | disc h1 hw =>
    rw [← M.map_letter]
    exact .disc (M.boundsDisc h1) (M.isRim (hdisc h1) hw)
  | annulus h1 hw hs =>
    rw [← M.map_letter]
    refine .annulus (M.isCutEnd h1) (M.isRim (hcut h1) hw) ?_
    rw [M.place_special, ← hs, ← (hw.2 _).1 List.mem_cons_self]
  | freeAnnulus h1 hw hζ hx =>
    rw [← M.map_letter, ← M.branes_apply brane]
    exact .freeAnnulus (M.isCutEnd h1) (M.isRim (hcut h1) hw)
      (fun h2 => hζ (M.mem_range_place_iff.1 h2)) hx
  | @exceptional _ j _ _ _ h1 hij hj hx =>
    have h2 := h1.2.2 i mem_connectedComponent
    have h3 := h1.2.2 j hj
    rw [hconst i h2.1 h2.2, hconst j h3.1 h3.2]
    exact .exceptional (M.isExceptionalAnnulus_iff.2 h1) (M.σ.injective.ne hij)
      (M.mem_component_iff.2 hj) hx

end StratumMap

theorem SameStratum.symm (h : SameStratum S T) : SameStratum T S :=
  let ⟨M⟩ := sameStratum_iff.1 h
  sameStratum_iff.2 ⟨M.symm⟩

/-- **Surfaces in the same stratum** are presented by the same lists. -/
theorem SameStratum.presents (h : SameStratum S T) (hl : Presents S l) : Presents T l := by
  obtain ⟨M⟩ := sameStratum_iff.1 h
  obtain ⟨R⟩ := hl
  refine ⟨{
    slot := M.slots R.slot
    brane := M.branes R.brane
    hole := R.hole.map M.σ.toEmbedding
    items := R.items ∘ M.σ.symm
    edge := R.edge ∘ M.τ.symm
    nodup := R.nodup
    after := fun j hj η => ?_
    existsUnique_hole := fun x => ?_
    describes := fun j hj => ?_
    joins := fun k => ?_
    eq_sum := ?_ }⟩
  · obtain ⟨⟨i, ζ⟩, h⟩ := M.rimMap_surjective (j, η)
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    have hi : i ∉ range S.closedOut := fun h => hj (M.mem_range_closedOut_iff.2 h)
    rw [M.branes_apply]
    exact M.after hi (R.after i hi) ζ
  · obtain ⟨j, -, hj⟩ := exists_free_hole T x
    obtain ⟨j, rfl⟩ := M.σ.surjective j
    obtain ⟨i, ⟨hi, hi'⟩, h⟩ := R.existsUnique_hole (S.coords.point j)
    rw [connectedComponent_eq hj]
    refine ⟨M.σ i, ⟨Finset.mem_map_of_mem _ hi, M.mem_component_iff.2 hi'⟩, ?_⟩
    rintro _ ⟨hk, hk'⟩
    obtain ⟨k, hk'', rfl⟩ := Finset.mem_map.1 hk
    exact congrArg M.σ (h k ⟨hk'', M.mem_component_iff.1 hk'⟩)
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hj
    change Describes T _ _ (M.σ i) (R.items (M.σ.symm (M.σ i)))
    rw [M.σ.symm_apply_apply]
    exact M.describes R.after (R.describes i hi)
  · obtain ⟨k, rfl⟩ := M.τ.surjective k
    rw [Function.comp_apply, M.τ.symm_apply_apply]
    exact M.joins_node (R.joins k)
  · have h1 (o) : M.special.symm (.inl o) = .inl o := M.special.symm_apply_eq.2 rfl
    have h2 (o) : M.special.symm (.inr (.inl o)) = .inr (.inl o) := M.special.symm_apply_eq.2 rfl
    simp only [R.eq_sum, Finset.sum_map, StratumMap.slots, Function.comp_apply, h1, h2,
      Equiv.coe_toEmbedding, Equiv.symm_apply_apply,
      M.τ.symm.sum_comp fun k => ({R.edge k} : Multiset _)]

/-- Isomorphic surfaces lie in the same stratum. -/
theorem sameStratum_of_iso (h : S.Iso T) : SameStratum S T := by
  obtain ⟨Φ, Ψ, σ, ψ, τ, hb, hi, hc, hc', hd, hbd, hnode, hclosed, hin, hout, hl⟩ := h
  have hm : PieceMap False S.coords.surface T.coords.surface Φ Ψ := ⟨hb, hi, hc, hc', False.elim⟩
  have hp (i) (hn : ¬ S.IsExceptionalAnnulus i) :
      PieceMap True (piece S.coords i) (piece T.coords (σ i)) Φ Ψ := by
    refine { hm.piece (hbd i 1) with mdifferentiableOn := fun _ => hd.mono fun x hx => ?_ }
    refine ⟨interior_mono inter_subset_right hx, fun h1 => hn ?_⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h1
    exact isExceptionalAnnulus_of_mem hj
      ((connectedComponent_eq (interior_subset hx).1).trans (connectedComponent_eq hxj).symm)
  refine ⟨Φ, Ψ, σ, ψ, τ, hm, fun i h => isIncreasing_of_pieceMap (hp i h) (hbd i), hbd, hnode,
    fun c => ⟨(hclosed c).1, (hclosed c).2, ?_⟩, hin, hout, hl⟩
  have hpc := hp (S.closedOut c) fun h => (h.2.2 _ mem_connectedComponent).1 ⟨c, rfl⟩
  rw [← (hclosed c).1] at hpc
  have h1 : Φ (S.coords.boundaryParam (S.closedOut c) (S.closedMark c)) =
      T.coords.boundaryParam (T.closedOut c) (T.closedMark c) := by
    rw [hbd, (hclosed c).1, (hclosed c).2]
  refine (image_subset_iff.2 ?_).antisymm fun x hx => ?_
  · rintro _ ⟨F, ⟨⟨G, hF⟩, h2⟩, t, ht, rfl⟩
    exact ⟨Φ ∘ F, ⟨⟨_, hpc.comp hF⟩, by rw [Function.comp_apply, h2, h1]⟩, t, ht, rfl⟩
  · have h3 := hi.2 (cut_subset_surface c hx)
    obtain ⟨F, ⟨⟨G, hF⟩, h2⟩, t, ht, rfl⟩ := hx
    refine ⟨_, ⟨Ψ ∘ F, ⟨⟨_, hpc.symm.comp hF⟩, ?_⟩, t, ht, rfl⟩, h3⟩
    rw [Function.comp_apply, h2, ← h1, hi.1 (boundaryParam_mem_surface _ _ _)]

end FurtherNotions.SurfaceStrata
