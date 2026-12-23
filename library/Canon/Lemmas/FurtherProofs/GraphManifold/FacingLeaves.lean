/-
Actions on the leaves of a foliation, seen from below a leaf.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafAutomorphism
import Canon.Lemmas.FurtherProofs.GraphManifold.SideFunctions
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Order.Group.Action.End
import Mathlib.Data.Finite.Sum
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup

/-!
# Functions on a group that acts on the leaves of a foliation

A group acts cocompactly on the universal cover of a foliated manifold.  Two leaves that cannot be
separated from above cut off two disjoint regions, and what lies below a leaf close above them is
close to one of these regions.  A function on the group that changes only along half lines of
elements that fix both leaves therefore has one value at all ends of their common stabiliser, if the
directions of the half lines are chosen well.

## Main definitions

* `LeafOrder.lowerSide ℓ a`: what lies on the leaf `a` or below it.
* `LeafOrder.IsLeafAction ρ ℓ`: a cocompact action on a foliated space.

## Main statements

* `exists_invariant_isOpen`: disjoint invariant closed sets have disjoint invariant neighbourhoods.
* `LeafOrder.IsLeafAction.exists_sign`: functions on the group have one value at the ends of the
  stabiliser of two facing leaves.
-/

open Set Filter Topology
open scoped Pointwise

namespace FurtherProofs.GraphManifold

universe u

variable {E G : Type*} [TopologicalSpace E] [Group G] [MulAction G E]

/-- **Disjoint invariant closed sets have disjoint invariant neighbourhoods.** -/
theorem exists_invariant_isOpen [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E]
    [ContinuousConstSMul G E] [ProperlyDiscontinuousSMul G E] {A B : Set E} (hA : IsClosed A)
    (hB : IsClosed B) (hAB : Disjoint A B) (hGA : ∀ g : G, g • A = A) (hGB : ∀ g : G, g • B = B) :
    ∃ O O' : Set E, IsOpen O ∧ IsOpen O' ∧ Disjoint O O' ∧ A ⊆ O ∧ B ⊆ O' ∧
      (∀ g : G, g • O = O) ∧ ∀ g : G, g • O' = O' := by
  let π : E → Quotient (MulAction.orbitRel G E) := Quotient.mk _
  have hπ : IsOpenQuotientMap π :=
    ⟨Quotient.mk_surjective, continuous_quotient_mk', isOpenMap_quotient_mk'_mul⟩
  have : T2Space (Quotient (MulAction.orbitRel G E)) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  have : LocallyCompactSpace (Quotient (MulAction.orbitRel G E)) := hπ.locallyCompactSpace
  have : SecondCountableTopology (Quotient (MulAction.orbitRel G E)) :=
    ContinuousConstSMul.secondCountableTopology
  have hpre {C : Set E} (hC : ∀ g : G, g • C = C) : π ⁻¹' (π '' C) = C := by
    refine (subset_preimage_image π C).antisymm' ?_
    rintro y ⟨z, hz, hzy⟩
    obtain ⟨g, rfl⟩ := Quotient.exact hzy
    rw [← hC g⁻¹]
    exact mem_inv_smul_set_iff.2 hz
  have hcl {C : Set E} (hC : ∀ g : G, g • C = C) (h : IsClosed C) : IsClosed (π '' C) := by
    rwa [← hπ.isQuotientMap.isClosed_preimage, hpre hC]
  have hinv (U : Set (Quotient (MulAction.orbitRel G E))) (g : G) : g • π ⁻¹' U = π ⁻¹' U := by
    ext y
    rw [mem_smul_set_iff_inv_smul_mem, mem_preimage, mem_preimage,
      show π (g⁻¹ • y) = π y from Quotient.sound ⟨g⁻¹, rfl⟩]
  obtain ⟨U, U', hU, hU', hAU, hBU, h⟩ := normal_separation (hcl hGA hA) (hcl hGB hB) <| by
    rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
    refine disjoint_left.1 hAB hy ?_
    rw [← hpre hGB]
    exact ⟨z, hz, hzy⟩
  exact ⟨π ⁻¹' U, π ⁻¹' U', hU.preimage hπ.continuous, hU'.preimage hπ.continuous, h.preimage π,
    image_subset_iff.1 hAU, image_subset_iff.1 hBU, hinv U, hinv U'⟩

namespace LeafOrder

variable {L : Type u} [PartialOrder L]

/-- The points on the leaf `a` and below it, where `ℓ` sends a point to its leaf. -/
def lowerSide (ℓ : E → L) (a : L) : Set E := {y | ¬ Above a (ℓ y)}

/-- The group `G` acts cocompactly on the space `E` and, by `ρ`, on the order `L` of the leaves of a
foliation of `E`, and the map `ℓ` sends a point to its leaf.  The lower sides of the leaves are
simply connected. -/
structure IsLeafAction (ρ : G →* (L ≃o L)) (ℓ : E → L) : Prop where
  map_smul : ∀ g y, ℓ (g • y) = ρ g (ℓ y)
  isOpen_lt : ∀ a, IsOpen {y | a < ℓ y}
  isOpen_gt : ∀ a, IsOpen {y | ℓ y < a}
  exists_lt_lt : ∀ y, ∃ a b, a < ℓ y ∧ ℓ y < b
  eventually_cmp : ∀ y, ∀ᶠ z in 𝓝 y, Cmp (ℓ y) (ℓ z)
  simplyConnectedSpace : ∀ a, SimplyConnectedSpace (lowerSide ℓ a)
  locallyPathConnectedSpace : ∀ a, LocallyPathConnectedSpace (lowerSide ℓ a)
  exists_isCompact : ∃ D : Set E, IsCompact D ∧ ∀ y, ∃ γ : G, y ∈ γ • D

/-- What lies above the leaf `p`, but not above any larger leaf. -/
private def besides (ℓ : E → L) (p : L) : Set E :=
  {y | Above p (ℓ y) ∧ ∀ w, p < w → ¬ Above w (ℓ y)}

variable [IsLeafOrder L] {ρ : G →* (L ≃o L)} {ℓ : E → L} {a b p q : L}

omit [TopologicalSpace E] in
theorem lowerSide_mono (h : a ≤ b) : lowerSide ℓ a ⊆ lowerSide ℓ b := fun _ hy h' => hy (h'.of_le h)

/-- The part above a leaf is open. -/
theorem isOpen_above (h : IsOpen {y | a < ℓ y}) (hℓ : ∀ y, ∀ᶠ z in 𝓝 y, Cmp (ℓ y) (ℓ z)) :
    IsOpen {y | Above a (ℓ y)} := by
  rw [isOpen_iff_eventually]
  intro y hy
  by_cases hay : a < ℓ y
  · filter_upwards [h.mem_nhds hay] with z hz using above_of_lt hz
  · filter_upwards [hℓ y] with z hz
    by_contra h'
    exact hay (le_and_lt_of_cmp hz.symm h' hy).2

namespace IsLeafAction

theorem smul_lowerSide (hℓ : IsLeafAction ρ ℓ) (g : G) (a : L) :
    g • lowerSide ℓ a = lowerSide ℓ (ρ g a) := by
  ext y
  rw [mem_smul_set_iff_inv_smul_mem, lowerSide, lowerSide, mem_ofPred_eq, mem_ofPred_eq,
    hℓ.map_smul, ← above_map (ρ g), ← RelIso.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    RelIso.one_apply]

theorem isOpen_above (hℓ : IsLeafAction ρ ℓ) (a : L) : IsOpen {y | Above a (ℓ y)} :=
  LeafOrder.isOpen_above (hℓ.isOpen_lt a) hℓ.eventually_cmp

theorem isClosed_lowerSide (hℓ : IsLeafAction ρ ℓ) (a : L) : IsClosed (lowerSide ℓ a) :=
  (hℓ.isOpen_above a).isClosed_compl

private theorem smul_mem_besides (hℓ : IsLeafAction ρ ℓ) {g : G} (hg : ρ g p = p) {y : E}
    (hy : y ∈ besides ℓ p) : g • y ∈ besides ℓ p := by
  rw [← hg]
  refine ⟨?_, fun w hw => ?_⟩ <;> rw [hℓ.map_smul]
  · exact (above_map _).2 hy.1
  · obtain ⟨w, rfl⟩ := (ρ g).surjective w
    exact mt (above_map _).1 (hy.2 w ((ρ g).lt_iff_lt.1 hw))

private theorem isClosed_besides (hℓ : IsLeafAction ρ ℓ) (p : L) : IsClosed (besides ℓ p) := by
  rw [← isOpen_compl_iff, isOpen_iff_eventually]
  intro y hy
  by_cases h : ∃ w, p < w ∧ Above w (ℓ y)
  · obtain ⟨w, hpw, hw⟩ := h
    filter_upwards [(hℓ.isOpen_above w).mem_nhds hw] with z hz h
    exact h.2 w hpw hz
  · have hy' : ¬ Above p (ℓ y) := fun h' => hy ⟨h', fun w hw hw' => h ⟨w, hw, hw'⟩⟩
    filter_upwards [hℓ.eventually_cmp y] with z hz h'
    obtain ⟨w, hpw, hwz⟩ := exists_between (le_and_lt_of_cmp hz hy' h'.1).2
    exact h'.2 w hpw (above_of_lt hwz)

/-- Below a leaf close above `p`, a compact set lies near what is below `p` and what is above `p`
but not above any larger leaf. -/
private theorem exists_inter_subset (hℓ : IsLeafAction ρ ℓ) (ha : p < a) {C U : Set E}
    (hC : IsCompact C) (hU : IsOpen U) (hpU : lowerSide ℓ p ⊆ U)
    (hpU' : besides ℓ p ⊆ U) :
    ∃ w, p < w ∧ lowerSide ℓ w ∩ C ⊆ U := by
  have : Nonempty (Ioi p) := ⟨⟨a, ha⟩⟩
  let W (w : Ioi p) : Set E := {y | Above w.1 (ℓ y)}
  have hd : Directed (· ⊆ ·) W := fun v w =>
    let ⟨z, hz, hzv, hzw⟩ := IsLeafOrder.exists_le_le v.2 w.2
    ⟨⟨z, hz⟩, fun y hy => Above.of_le hy hzv, fun y hy => Above.of_le hy hzw⟩
  obtain ⟨⟨w, hw⟩, h⟩ := (hC.diff hU).elim_directed_cover W (fun w => hℓ.isOpen_above w.1)
    (fun y hy => by_contra fun h => hy.2 (hpU' ⟨by_contra fun hy' => hy.2 (hpU hy'), fun w hw hw' =>
      h (mem_iUnion.2 ⟨⟨w, hw⟩, hw'⟩)⟩)) hd
  exact ⟨w, hw, fun y hy => by_contra fun hy' => hy.1 (h ⟨hy.2, hy'⟩)⟩

/-- If powers of `h` move everything below `p` or `q`, then the same holds for all translates of a
compact set by powers of `h` at once. -/
private theorem exists_forall_inter_subset (hℓ : IsLeafAction ρ ℓ) [ContinuousConstSMul G E]
    (hpq : Facing p q) {h : G}
    (hh : ∀ x, ∃ N : ℤ, ∀ n ≥ N, ¬ Above p (ρ (h ^ (-n)) x) ∧ ¬ Above q (ρ (h ^ n) x)) {C U : Set E}
    (hC : IsCompact C) (hU : IsOpen U) (hpU : lowerSide ℓ p ⊆ U)
    (hpU' : besides ℓ p ⊆ U) (hqU : lowerSide ℓ q ⊆ U) :
    ∃ w, p < w ∧ ∀ m : ℤ, lowerSide ℓ w ∩ h ^ m • C ⊆ U := by
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ n ≥ N, ∀ y ∈ C,
      h ^ (-n) • y ∈ lowerSide ℓ p ∧ h ^ n • y ∈ lowerSide ℓ q := by
    refine hC.induction_on ⟨0, by simp⟩ (fun s t hst ⟨N, hN⟩ => ⟨N, fun n hn y hy =>
      hN n hn y (hst hy)⟩) (fun s t ⟨N, hN⟩ ⟨M, hM⟩ => ⟨max N M, fun n hn y hy => hy.elim
        (hN n ((le_max_left N M).trans hn) y) (hM n ((le_max_right N M).trans hn) y)⟩) fun y _ => ?_
    obtain ⟨-, b, -, hb⟩ := hℓ.exists_lt_lt y
    obtain ⟨N, hN⟩ := hh b
    refine ⟨_, mem_nhdsWithin_of_mem_nhds ((hℓ.isOpen_gt b).mem_nhds hb), N, fun n hn z hz =>
      ⟨fun h' => (hN n hn).1 ?_, fun h' => (hN n hn).2 ?_⟩⟩ <;> rw [hℓ.map_smul] at h'
    exacts [h'.mono ((ρ _).monotone hz.le), h'.mono ((ρ _).monotone hz.le)]
  obtain ⟨-, a, ha, -⟩ := hpq
  obtain ⟨w, hw, h'⟩ := hℓ.exists_inter_subset ha ((finite_Icc (-N) N).isCompact_biUnion fun m _ =>
    hC.smul (h ^ m)) hU hpU hpU'
  refine ⟨w, hw, fun m => ?_⟩
  rintro _ ⟨hy, y, hyC, rfl⟩
  by_cases hm : m ∈ Icc (-N) N
  · exact h' ⟨hy, mem_biUnion hm ⟨y, hyC, rfl⟩⟩
  rcases le_total N m with h₁ | h₁
  · exact hqU (hN m h₁ y hyC).2
  · have h₂ : N ≤ -m := by
      by_contra h₂
      exact hm ⟨by omega, h₁⟩
    have h₃ := (hN (-m) h₂ y hyC).1
    rw [neg_neg] at h₃
    exact hpU h₃

end IsLeafAction

/-- Finitely many automorphisms that fix `p` move a leaf close above `p` up or down. -/
private theorem exists_forall_cmp {ι : Type*} [Finite ι] {g : ι → L ≃o L} (hg : ∀ i, g i p = p)
    (ha : p < a) : ∃ w, p < w ∧ w ≤ a ∧ ∀ i, Cmp w (g i w) := by
  have : Nonempty (Ioi p) := ⟨⟨a, ha⟩⟩
  have hd : Directed (· ≥ ·) (Subtype.val : Ioi p → L) := fun v w =>
    let ⟨z, hz, hzv, hzw⟩ := IsLeafOrder.exists_le_le v.2 w.2
    ⟨⟨z, hz⟩, hzv, hzw⟩
  obtain ⟨⟨z, hz⟩, h⟩ := hd.finite_le fun i : ι =>
    (⟨(g i).symm a, (g i).lt_symm_apply.2 ((hg i).trans_lt ha)⟩ : Ioi p)
  obtain ⟨w, hw, hwz, hwa⟩ := IsLeafOrder.exists_le_le hz ha
  refine ⟨w, hw, hwa, fun i => cmp_of_mem_Icc ⟨hw.le, hwa⟩ ⟨?_, ?_⟩⟩
  · exact (hg i).ge.trans ((g i).monotone hw.le)
  · exact (g i).le_symm_apply.1 (hwz.trans (h i))

omit [IsLeafOrder L] in
/-- Some power `±1` of `g` moves `a` up. -/
private theorem exists_le_zpow {g : G} (h : Cmp a (ρ g a)) : ∃ e : ℤˣ, a ≤ ρ (g ^ (e : ℤ)) a := by
  rcases h with h | h
  · exact ⟨1, by simpa using h⟩
  · refine ⟨-1, ?_⟩
    simpa using (ρ g⁻¹).monotone h

variable [T2Space E] [LocallyCompactSpace E] [SecondCountableTopology E] [PreconnectedSpace E]
  [ContinuousConstSMul G E] [ProperlyDiscontinuousSMul G E]

/-- **Functions on the group have one value at the ends of the stabiliser of two facing leaves.**
The elements `c k` and `d i` fix the leaves `p` and `q`, and powers of `h` move everything below `p`
or below `q`.  For each choice of signs there is a function on `G` that changes only along half
lines of the elements `c k`, in the directions of the signs.  For one choice of signs the function
has the same value on all lines of the elements `d i` on which it is constant. -/
theorem IsLeafAction.exists_sign (hℓ : IsLeafAction ρ ℓ) (hpq : Facing p q) {h : G}
    (hh : ∀ x, ∃ N : ℤ, ∀ n ≥ N, ¬ Above p (ρ (h ^ (-n)) x) ∧ ¬ Above q (ρ (h ^ n) x))
    {κ ι : Type*} [Finite κ] [Finite ι] {c : κ → G} {d : ι → G} (hc : ∀ k, Commute (c k) h)
    (hcp : ∀ k, ρ (c k) p = p ∧ ρ (c k) q = q) (hdp : ∀ i, ρ (d i) p = p ∧ ρ (d i) q = q)
    (hcd : ∀ i k (n j m : ℤ), d i ^ n = c k ^ j * h ^ m → n = 0) {χ : (κ → ℤˣ) → G → ℤ}
    (hχ : ∀ ε s, ∃ Φ : Set G, Φ.Finite ∧ ∀ γ, χ ε (γ * s) ≠ χ ε γ →
      ∃ k, ∃ j : ℕ, ∃ m : ℤ, ∃ f ∈ Φ, γ = (c k ^ (ε k : ℤ)) ^ j * h ^ m * f) :
    ∃ ε, ∀ i i' γ γ' v v', (∀ n : ℤ, χ ε (d i ^ n * γ) = v) →
      (∀ n : ℤ, χ ε (d i' ^ n * γ') = v') → v = v' := by
  obtain ⟨D, hD, hcov⟩ := hℓ.exists_isCompact
  have hS : {s : G | (s • D ∩ D).Nonempty}.Finite :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image hD hD
  choose Φ hΦ hχ using hχ
  let F : Set G := ⋃ ε, ⋃ s ∈ {s : G | (s • D ∩ D).Nonempty}, Φ ε s
  have hF : F.Finite := finite_iUnion fun ε => hS.biUnion fun s _ => hΦ ε s
  have hFχ {ε γ} (hγ : γ ∈ changes D (χ ε)) :
      ∃ k, ∃ j : ℕ, ∃ m : ℤ, ∃ f ∈ F, γ = (c k ^ (ε k : ℤ)) ^ j * h ^ m * f := by
    obtain ⟨s, hs, hγ⟩ := hγ
    obtain ⟨k, j, m, f, hf, h⟩ := hχ ε s γ hγ
    exact ⟨k, j, m, f, mem_iUnion.2 ⟨ε, mem_biUnion hs hf⟩, h⟩
  let K : Subgroup G := (MulAction.stabilizer (L ≃o L) p).comap ρ
  have : ContinuousConstSMul K E := ⟨fun g => continuous_const_smul g.1⟩
  have hK (g : K) : g • besides ℓ p ⊆ besides ℓ p := by
    rintro _ ⟨y, hy, rfl⟩
    exact hℓ.smul_mem_besides g.2 hy
  obtain ⟨O, O', hO, hO', hOO', hpO, hpO', hKO, hKO'⟩ := exists_invariant_isOpen (G := K)
    (hℓ.isClosed_lowerSide p) (hℓ.isClosed_besides p) (disjoint_left.2 fun y hy hy' => hy hy'.1)
    (fun g => (hℓ.smul_lowerSide g.1 p).trans (congrArg _ g.2))
    fun g => (hK g).antisymm (subset_smul_set_iff.2 (hK g⁻¹))
  have hqR : lowerSide ℓ q ⊆ besides ℓ p := fun y hy => ⟨hpq.above_of_not_above hy, fun w hw h' =>
    let ⟨_, _, hv, hvw⟩ := hpq.exists_le hw
    hy (h'.of_le (hv.le.trans hvw))⟩
  obtain ⟨a, ha, hsub⟩ := hℓ.exists_forall_inter_subset hpq hh
    (hF.isCompact_biUnion fun f _ => hD.smul f) (hO.union hO') (hpO.trans subset_union_left)
    (hpO'.trans subset_union_right) ((hqR.trans hpO').trans subset_union_right)
  obtain ⟨w, hw, hwa, hcmp⟩ := exists_forall_cmp (g := fun i => ρ (Sum.elim c d i))
    (Sum.forall.2 ⟨fun k => (hcp k).1, fun i => (hdp i).1⟩) ha
  have hqw : q ≤ w := let ⟨_, _, hv, hvw⟩ := hpq.exists_le hw; hv.le.trans hvw
  choose ε hε using fun k => exists_le_zpow (hcmp (.inl k))
  have hlow {g : G} {x : L} (h : x ≤ ρ g x) : g⁻¹ • lowerSide ℓ x ⊆ lowerSide ℓ x := by
    rw [hℓ.smul_lowerSide, map_inv]
    exact lowerSide_mono ((ρ g).symm_apply_le.2 h)
  have hpow {g : G} {x : L} (h : x ≤ ρ g x) (j : ℕ) : x ≤ ρ (g ^ j) x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, map_mul, RelIso.mul_apply]
      exact ih.trans ((ρ _).monotone h)
  have hfix {g : G} {x : L} (h : ρ g x = x) (n : ℤ) : ρ (g ^ n) x = x :=
    ((MulAction.stabilizer (L ≃o L) x).comap ρ).zpow_mem h n
  have := hℓ.simplyConnectedSpace
  have := hℓ.locallyPathConnectedSpace
  have hconn (x : L) : IsConnected (lowerSide ℓ x) :=
    (isPathConnected_iff_pathConnectedSpace.2 inferInstance).isConnected
  obtain ⟨s, hs⟩ := exists_forall_eventually_eq (χ := χ ε) hD hcov (fun y =>
      let ⟨N, hN, hyN⟩ := exists_compact_mem_nhds y
      ⟨N, hyN, ProperlyDiscontinuousSMul.finite_disjoint_inter_image hD hN⟩)
    hO hO' hOO' (hconn p) (lowerSide_mono hw.le) hpO (hconn q) (lowerSide_mono hqw)
    (hqR.trans hpO') fun γ hγ y ⟨hy, hyw⟩ => by
      obtain ⟨k, j, m, f, hf, rfl⟩ := hFχ hγ
      have hK : (c k ^ (ε k : ℤ)) ^ j ∈ K := K.pow_mem (K.zpow_mem (hcp k).1 _) j
      rw [mul_smul, mul_smul, mem_smul_set_iff_inv_smul_mem] at hy
      rw [← hKO ⟨_, hK⟩, ← hKO' ⟨_, hK⟩]
      exact (hsub m ⟨lowerSide_mono hwa (hlow (hpow (hε k) j) (smul_mem_smul_set hyw)),
        smul_set_mono (subset_biUnion_of_mem hf) hy⟩).imp mem_smul_set_iff_inv_smul_mem.2
          mem_smul_set_iff_inv_smul_mem.2
  have key (i : ι) (γ : G) (v : ℤ) (hv : ∀ n : ℤ, χ ε (d i ^ n * γ) = v) : v = s := by
    obtain ⟨e, he⟩ := exists_le_zpow (hcmp (.inr i))
    have hch (γ : G) : ∀ᶠ j : ℕ in atTop, ((d i ^ (e : ℤ)) ^ j)⁻¹ * γ ∉ changes D (χ ε) := by
      have h (k : κ) (f : G) : {j : ℕ | ∃ a : ℕ, ∃ m : ℤ,
          ((d i ^ (e : ℤ)) ^ j)⁻¹ * γ = (c k ^ (ε k : ℤ)) ^ a * h ^ m * f}.Subsingleton := by
        rintro j₁ ⟨a₁, m₁, h₁⟩ j₂ ⟨a₂, m₂, h₂⟩
        have h₃ : d i ^ (e * (j₂ - j₁) : ℤ) = c k ^ (ε k * (a₁ - a₂) : ℤ) * h ^ (m₁ - m₂) := by
          calc _ = ((d i ^ (e : ℤ)) ^ j₁)⁻¹ * γ * (((d i ^ (e : ℤ)) ^ j₂)⁻¹ * γ)⁻¹ := by group
            _ = c k ^ (ε k * a₁ : ℤ) * (h ^ (m₁ - m₂) * c k ^ (-(ε k * a₂) : ℤ)) := by
              rw [h₁, h₂]
              group
            _ = _ := by
              rw [← ((hc k).zpow_zpow _ _).eq]
              group
        have h₄ := (mul_eq_zero.1 (hcd i k _ _ _ h₃)).resolve_left e.ne_zero
        omega
      have h' := finite_iUnion fun k : κ => hF.biUnion fun f _ => (h k f).finite
      rw [← Nat.cofinite_eq_atTop]
      filter_upwards [h'.compl_mem_cofinite] with j hj hγ
      obtain ⟨k, a, m, f, hf, h⟩ := hFχ hγ
      exact hj (mem_iUnion.2 ⟨k, mem_biUnion hf ⟨a, m, h⟩⟩)
    obtain ⟨j, hj⟩ := (hs (d i ^ (e : ℤ)) (hlow he) (hlow (hfix (hdp i).1 e).ge)
      (hlow (hfix (hdp i).2 e).ge) hch γ).exists
    rw [← hj, ← zpow_natCast, ← zpow_mul, ← zpow_neg, hv]
  exact ⟨ε, fun i i' γ γ' v v' h h' => (key i γ v h).trans (key i' γ' v' h').symm⟩

end LeafOrder

end FurtherProofs.GraphManifold
