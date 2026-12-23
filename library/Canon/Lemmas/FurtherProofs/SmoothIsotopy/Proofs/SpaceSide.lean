/-
Compact sides of functions on space with open neighbourhoods that retract to them are rigid.
-/
import Canon.Lemmas.FurtherProofs.SmoothIsotopy.Proofs.EscapeBalls
import Canon.Manifold3.Waldhausen.Proofs

/-!
# Rigidity of compact sides in space

A compact side whose function still bounds a compact set a little below zero is a retract of a
slightly larger open side.  So Waldhausen's theorems apply to it: a homeomorphism that fixes the
path classes of the edge is isotopic to the identity relative to the edge, and a homotopy
equivalence of sides which is a homeomorphism of the edges can be replaced by a homeomorphism of the
sides.

## Main results

* `FurtherProofs.SmoothIsotopy.exists_retraction`;
* `FurtherProofs.SmoothIsotopy.isIsotopicallyRigid`;
* `FurtherProofs.SmoothIsotopy.exists_homeomorph_of_segment`.
-/

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.SmoothIsotopy

open Canon Canon.Chartwise

/-- Euclidean 3-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {h k : E3 → ℝ}

/-- A compact side whose function bounds a compact set below zero as well is a retract of a slightly
larger open side. -/
theorem exists_retraction (hh : IsCompactSide h) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hc : IsCompact {x | -κ₀ ≤ h x}) :
    ∃ κ > 0, ∃ ρ : C({x | -κ < h x}, {x | 0 ≤ h x}), ∀ a : {x | -κ < h x},
      (a : E3) ∈ {x | 0 ≤ h x} → (ρ a : E3) = a := by
  have hcont := hh.contMDiff.continuous
  obtain ⟨ε, r, c, hε, hce, hr, hrc, hmid⟩ := hh.exists_slab_retraction
  have hzc : {x | h x = 0} ⊆ range c := fun x hx => ⟨(⟨x, hx⟩, _), hmid ⟨x, hx⟩⟩
  have hK : IsCompact ({x | -κ₀ ≤ h x ∧ h x ≤ 0} \ range c) :=
    (hc.inter_right (isClosed_le hcont continuous_const)).diff hce.isOpen_range
  obtain ⟨κ, hκ, hκκ₀, hmin⟩ : ∃ κ > 0, κ ≤ κ₀ ∧
      ∀ x ∈ {x | -κ₀ ≤ h x ∧ h x ≤ 0} \ range c, h x ≤ -κ := by
    rcases ({x | -κ₀ ≤ h x ∧ h x ≤ 0} \ range c).eq_empty_or_nonempty with he | hne
    · exact ⟨κ₀, hκ₀, le_rfl, fun x hx => absurd (he ▸ hx) (notMem_empty x)⟩
    obtain ⟨m, hm, hle⟩ := hK.exists_isMaxOn hne hcont.continuousOn
    have hneg : h m < 0 := lt_of_le_of_ne hm.1.2 fun h0 => hm.2 (hzc h0)
    exact ⟨-h m, neg_pos.2 hneg, by linarith [hm.1.1], fun x hx => by simpa using hle hx⟩
  have hnear : ∀ x, -κ < h x → h x ≤ 0 → x ∈ range c := fun x h1 h2 =>
    by_contra fun hx => (hmin x ⟨⟨by linarith, h2⟩, hx⟩).not_gt h1
  have hr0 : ∀ x, -κ < h x → h x ≤ 0 → h (r x) = 0 := fun x h1 h2 => by
    obtain ⟨⟨s, t⟩, rfl⟩ := hnear x h1 h2
    rw [(hrc s t).1]
    exact s.2
  have hrid : ∀ x, h x = 0 → r x = x := fun x hx => by
    have h1 := (hrc ⟨x, hx⟩ ⟨0, by simp⟩).1
    rwa [hmid ⟨x, hx⟩] at h1
  let f : {x | -κ < h x} → E3 := fun a => if 0 ≤ h a then a else r a
  have hf : Continuous f := by
    refine continuous_if_le continuous_const (hcont.comp continuous_subtype_val)
      continuous_subtype_val.continuousOn ?_ fun a ha => (hrid a ha.symm).symm
    exact hr.continuousOn.comp continuous_subtype_val.continuousOn fun a ha => hnear a a.2 ha
  have hf0 : ∀ a, f a ∈ {x | 0 ≤ h x} := fun a => by
    by_cases ha : 0 ≤ h a
    · simpa only [f, if_pos ha]
    · simp only [f, if_neg ha]
      exact (hr0 a a.2 (not_le.1 ha).le).ge
  exact ⟨κ, hκ, ⟨fun a => ⟨f a, hf0 a⟩, hf.subtype_mk _⟩, fun a ha => if_pos ha⟩

/-- **Uniqueness.** A compact side whose function bounds a compact set below zero as well is
isotopically rigid if spheres bound balls above each height. -/
theorem isIsotopicallyRigid (hh : IsCompactSide h) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hc : IsCompact {x | -κ₀ ≤ h x}) (hb : ∀ κ : ℝ, SpheresBoundBalls {x | -κ < h x}) :
    IsIsotopicallyRigid h := by
  obtain ⟨κ, hκ, ρ, hρ⟩ := exists_retraction hh hκ₀ hc
  have hb0 : SpheresBoundBalls {x | 0 < h x} := by simpa using hb 0
  exact isIsotopicallyRigid_of_chains (standardOrientation 3)
    (fun _ _ _ _ hval hbd hinv hk hkc hkb hπ hS hinj hmeet _ hf =>
      hk.exists_isIsotopicToIdRel_image_eq (standardOrientation 3) hkc hval hbd hinv hkb hπ hS hinj
        hmeet hf)
    (not_forall_isStageChain (isOpen_lt continuous_const hh.contMDiff.continuous) (hb κ)) hh hb0
    (fun x (hx : 0 ≤ h x) => show -κ < h x by linarith) (.of_retraction ρ hρ) hh.ne_univ

section

variable {A M A' M' : Type*} [TopologicalSpace A] [TopologicalSpace M] [TopologicalSpace A']
  [TopologicalSpace M']

/-- A path between points at which a homotopy to the identity rests is homotopic to its image. -/
theorem map_cast_eq_of_homotopicRel {φ : C(M, M)} {S : Set M}
    (K : φ.HomotopicRel (ContinuousMap.id M) S) {x y : M} (hx : x ∈ S) (hy : y ∈ S)
    (γ : Path.Homotopic.Quotient x y) :
    (γ.map φ).cast (K.fst_eq_snd hx).symm (K.fst_eq_snd hy).symm = γ := by
  induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
  obtain ⟨K⟩ := K
  refine Path.Homotopic.Quotient.eq.2 ⟨⟨⟨⟨fun q => K (q.1, p q.2), by fun_prop⟩, fun t => ?_,
    fun t => ?_⟩, fun s t ht => ?_⟩⟩
  · exact K.apply_zero (p t)
  · exact K.apply_one (p t)
  · rcases ht with rfl | rfl
    · simpa using K.eq_snd s hx
    · simpa using K.eq_snd s hy

/-- Maps of two spaces that are inverse to each other up to homotopies resting on the boundaries
match the classes of paths between boundary points. -/
theorem nonempty_boundaryPathIso {i : C(A, M)} {i' : C(A', M')} {b : C(A, A')} {F : C(M, M')}
    {G : C(M', M)} (hF : ∀ a, F (i a) = i' (b a)) (hG : ∀ a, G (i' (b a)) = i a)
    (hGF : (G.comp F).HomotopicRel (ContinuousMap.id M) (range i))
    (hFG : (F.comp G).HomotopicRel (ContinuousMap.id M') (range i')) :
    Nonempty (BoundaryPathIso i i' b) := by
  refine ⟨⟨fun x y => ⟨fun γ => (γ.map F).cast (hF x).symm (hF y).symm,
    fun δ => (δ.map G).cast (hG x).symm (hG y).symm, fun γ => ?_, fun δ => ?_⟩,
    fun x y z γ δ => ?_, fun x y α => ?_⟩⟩
  · refine Eq.trans ?_ (map_cast_eq_of_homotopicRel hGF (mem_range_self x) (mem_range_self y) γ)
    induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
    rfl
  · refine Eq.trans ?_
      (map_cast_eq_of_homotopicRel hFG (mem_range_self (b x)) (mem_range_self (b y)) δ)
    induction δ using Path.Homotopic.Quotient.ind with | mk p => ?_
    rfl
  · induction γ using Path.Homotopic.Quotient.ind with | mk p => ?_
    induction δ using Path.Homotopic.Quotient.ind with | mk q => ?_
    refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs <;> rfl
  · induction α using Path.Homotopic.Quotient.ind with | mk p => ?_
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hF (p t)))

end

/-- A map of a side of space which is joined to the identity by segments in the side that are points
at the edge is homotopic to the identity relative to the edge. -/
theorem homotopicRel_of_segment {φ : C({x // 0 ≤ k x}, {x // 0 ≤ k x})}
    (h0 : ∀ x : {x // 0 ≤ k x}, k x = 0 → φ x = x)
    (hs : ∀ x : {x // 0 ≤ k x}, ∀ z ∈ segment ℝ (φ x : E3) x, 0 ≤ k z) :
    φ.HomotopicRel (ContinuousMap.id _) (range (edgeIncl k)) := by
  refine ⟨⟨⟨⟨fun q => ⟨AffineMap.lineMap (φ q.2 : E3) q.2 (q.1 : ℝ), hs q.2 _ ?_⟩, ?_⟩,
    fun x => ?_, fun x => ?_⟩, fun t x hx => ?_⟩⟩
  · rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ q.1.2
  · refine Continuous.subtype_mk ?_ _
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  · exact Subtype.ext (by simp)
  · exact Subtype.ext (by simp)
  · obtain ⟨a, rfl⟩ := hx
    refine Subtype.ext ?_
    simp [h0 (edgeIncl k a) a.2]

/-- **Existence.** Two maps of space which carry the sides of `k` and of `h` into each other, the
edges included, and are inverse to each other up to segments in the sides that are points at the
edges, give a homeomorphism of the sides that agrees with the first map on the edge. -/
theorem exists_homeomorph_of_segment (hh : IsCompactSide h) {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (hc : IsCompact {x | -κ₀ ≤ h x}) (hb : ∀ κ : ℝ, SpheresBoundBalls {x | -κ < h x})
    (hk : IsCompactSide k) (hkb : SpheresBoundBalls {x | 0 < k x}) {f g : E3 → E3}
    (hf : Continuous f) (hg : Continuous g) (hfk : ∀ x, 0 ≤ k x → 0 ≤ h (f x))
    (hgh : ∀ x, 0 ≤ h x → 0 ≤ k (g x)) (hf0 : ∀ x, k x = 0 → h (f x) = 0 ∧ g (f x) = x)
    (hg0 : ∀ x, h x = 0 → k (g x) = 0 ∧ f (g x) = x)
    (hgf : ∀ x, 0 ≤ k x → ∀ z ∈ segment ℝ (g (f x)) x, 0 ≤ k z)
    (hfg : ∀ x, 0 ≤ h x → ∀ z ∈ segment ℝ (f (g x)) x, 0 ≤ h z) :
    ∃ H : {x // 0 ≤ k x} ≃ₜ {x // 0 ≤ h x}, ∀ x : {x // 0 ≤ k x}, k x = 0 → (H x : E3) = f x := by
  obtain ⟨κ, hκ, ρ, hρ⟩ := exists_retraction hh hκ₀ hc
  have hb0 : SpheresBoundBalls {x | 0 < h x} := by simpa using hb 0
  let F : C({x // 0 ≤ k x}, {x // 0 ≤ h x}) := ⟨fun x => ⟨f x, hfk x x.2⟩, by fun_prop⟩
  let G : C({x // 0 ≤ h x}, {x // 0 ≤ k x}) := ⟨fun x => ⟨g x, hgh x x.2⟩, by fun_prop⟩
  let b : {x // k x = 0} ≃ₜ {x // h x = 0} :=
    { toFun := fun x => ⟨f x, (hf0 x x.2).1⟩
      invFun := fun x => ⟨g x, (hg0 x x.2).1⟩
      left_inv := fun x => Subtype.ext (hf0 x x.2).2
      right_inv := fun x => Subtype.ext (hg0 x x.2).2
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨Θ⟩ := nonempty_boundaryPathIso (i := edgeIncl k) (i' := edgeIncl h)
    (b := (b : C({x // k x = 0}, {x // h x = 0}))) (F := F) (G := G) (fun _ => rfl)
    (fun a => Subtype.ext (hf0 a a.2).2)
    (homotopicRel_of_segment (fun x hx => Subtype.ext (hf0 x hx).2) fun x => hgf x x.2)
    (homotopicRel_of_segment (fun x hx => Subtype.ext (hg0 x hx).2) fun x => hfg x x.2)
  obtain ⟨H, hH, -⟩ := isPeripherallyRigid_of_discsRetreat (M := E3) (standardOrientation 3)
    (isOpen_lt continuous_const hh.contMDiff.continuous) (hb κ) hh hb0
    (fun x (hx : 0 ≤ h x) => show -κ < h x by linarith) (.of_retraction ρ hρ) k hk hkb hk.ne_univ b
    Θ
  exact ⟨H, fun x hx => congrArg Subtype.val (hH ⟨x, hx⟩)⟩

end FurtherProofs.SmoothIsotopy

end
