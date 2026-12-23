/-
The family of arcs of an isotopy that ends in a braid.
-/
import Canon.Lemmas.Knot.TangleClosure.ArcFamily
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# From an isotopy of tangles to a family of arcs

## Main results

* `Knot.BalancedTangle.IsBraid.circle_isEmpty`: a braid has no closed components.
* `Knot.ArcFamily.exists_of_isMovedTo`: a tangle to which a braid is moved, the ends moving in any
  way, followed by an isotopy fixing the boundary, is the end of a family of upward arcs that begins
  monotone.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace Knot

variable {n c : ℕ}

namespace BalancedTangle

/-- A braid has no closed components. -/
theorem IsBraid.circle_isEmpty {B : BalancedTangle n c} (hB : B.IsBraid) : c = 0 := by
  by_contra h
  obtain ⟨j⟩ : Nonempty (Fin c) := ⟨⟨0, Nat.pos_of_ne_zero h⟩⟩
  have hd : Differentiable ℝ fun t => B.circle j t :=
    (B.circle_contDiff j).differentiable (by simp)
  have hd2 : ∀ t, HasDerivAt (fun t => (B.circle j t).2) (deriv (B.circle j) t).2 t := fun t =>
    (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t (hd t).hasDerivAt
  obtain ⟨t, -, ht⟩ := exists_hasDerivAt_eq_zero zero_lt_one
    (fun t _ => (hd2 t).continuousAt.continuousWithinAt)
    (by simpa using (congrArg Prod.snd (B.circle_periodic j 0)).symm) fun t _ => hd2 t
  exact hB.2.2 j t ht

/-- The velocity of an arc, seen within `[0, 1]`. -/
theorem derivWithin_arc (T : BalancedTangle n c) (i : Fin n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (T.arc i) (Icc 0 1) t = deriv (T.arc i) t :=
  ((T.arc_contDiff i).differentiable (by simp) t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

/-- The points of a tangle without closed components are those of its arcs. -/
theorem carrier_eq_iUnion (T : BalancedTangle n 0) :
    T.carrier = ⋃ i, T.arc i '' Icc (0 : ℝ) 1 := by
  simp [carrier]

/-- A smooth family of tangles is a motion of arcs. -/
theorem isArcMotion_family (F : ℝ → BalancedTangle n c)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2) :
    IsArcMotion fun u i t => (F u).arc i t where
  contDiffOn i := (hF i).contDiffOn
  derivWithin_ne_zero u i t ht := by
    show derivWithin ((F u).arc i) _ t ≠ 0
    rw [derivWithin_arc _ i ht]
    exact (F u).arc_deriv_ne_zero i t ht
  injective u := (F u).arc_injective
  mem_openCylinder u := (F u).arc_mem_openCylinder
  zero_mem u := (F u).arc_zero_mem
  one_mem u := (F u).arc_one_mem
  zero_transverse u i := by
    show (derivWithin ((F u).arc i) _ 0).2 ≠ 0
    rw [derivWithin_arc _ i (left_mem_Icc.2 zero_le_one)]
    exact (F u).arc_zero_transverse i
  one_transverse u i := by
    show (derivWithin ((F u).arc i) _ 1).2 ≠ 0
    rw [derivWithin_arc _ i (right_mem_Icc.2 zero_le_one)]
    exact (F u).arc_one_transverse i

/-- A smooth family of tangles, whose ends may move in any way, runs from `T` to `T'`. -/
def IsMovedTo (T T' : BalancedTangle n c) : Prop :=
  ∃ F : ℝ → BalancedTangle n c,
    (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2) ∧
    (∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).circle j p.2) ∧
    (F 0).carrier = T.carrier ∧ (F 1).carrier = T'.carrier

/-- An isotopy, in which the ends keep their order, is a chain of smooth families. -/
theorem Isotopic.eqvGen_isMovedTo {T T' : BalancedTangle n c} (h : T.Isotopic T') :
    Relation.EqvGen IsMovedTo T T' :=
  h.mono fun _ _ ⟨F, ha, hc, h0, h1, _⟩ => ⟨F, ha, hc, h0, h1⟩

end BalancedTangle

/-- A height function with nowhere vanishing derivative from `0` to `1` has positive derivative. -/
theorem derivWithin_pos_of_ne_zero {h : ℝ → ℝ} (hh : DifferentiableOn ℝ h (Icc 0 1))
    (h0 : h 0 = 0) (h1 : h 1 = 1) (hne : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin h (Icc 0 1) t ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < derivWithin h (Icc 0 1) t := by
  obtain ⟨s, hs, hs'⟩ := exists_hasDerivAt_eq_slope h (derivWithin h (Icc 0 1)) zero_lt_one
    hh.continuousOn fun x hx => (hh x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc 0 1)
    (fun x hx => (hh x hx).hasDerivWithinAt) hne with hlt | hgt
  · have := hlt s (Ioo_subset_Icc_self hs)
    rw [hs', h0, h1] at this
    norm_num at this
  · exact hgt t ht

namespace ArcFamily

/-- The height along an arc of a family, within `[0, 1]`. -/
theorem derivWithin_height (α : ArcFamily n) (u : ℝ) (i : Fin n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun x => (α.arc u i x).2) (Icc 0 1) t = (derivWithin (α.arc u i) (Icc 0 1) t).2 :=
  ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
    ((α.isArcMotion.contDiffOn_arc u i).differentiableOn (by simp)
      t ht).hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

/-- **A braid is a family of monotone upward arcs, constant in time.** -/
theorem exists_of_isBraid {B : BalancedTangle n 0} (hB : B.IsBraid) :
    ∃ α : ArcFamily n, α.carrier 1 = B.carrier ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < (derivWithin (α.arc 0 i) (Icc 0 1) t).2 := by
  have hends : ∀ i, (B.arc i 0).2 = 0 ∧ (B.arc i 1).2 = 1 ∨
      (B.arc i 0).2 = 1 ∧ (B.arc i 1).2 = 0 := by
    intro i
    have hd : ∀ t, HasDerivAt (fun t => (B.arc i t).2) (deriv (B.arc i) t).2 t := fun t =>
      (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t
        ((B.arc_contDiff i).differentiable (by simp) t).hasDerivAt
    have hne : (B.arc i 0).2 ≠ (B.arc i 1).2 := fun he => by
      obtain ⟨t, ht, ht0⟩ := exists_hasDerivAt_eq_zero zero_lt_one
        (fun t _ => (hd t).continuousAt.continuousWithinAt) he fun t _ => hd t
      exact hB.2.1 i t (Ioo_subset_Icc_self ht) ht0
    rcases (B.arc_zero_mem i).2 with h0 | h0 <;> rcases (B.arc_one_mem i).2 with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · exact Or.inl ⟨h0, h1⟩
    · exact Or.inr ⟨h0, h1⟩
    · exact absurd (h0.trans h1.symm) hne
  set φ : Fin n → ℝ → ℝ := fun i t => if (B.arc i 0).2 = 0 then t else 1 - t with hφ
  have hφc : ∀ i, φ i = id ∨ φ i = fun t => 1 - t := fun i => by
    by_cases h : (B.arc i 0).2 = 0
    · exact Or.inl (funext fun t => by simp [hφ, h])
    · exact Or.inr (funext fun t => by simp [hφ, h])
  have hder : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, derivWithin (φ i) (Icc 0 1) t ≠ 0 := fun i t ht => by
    rcases hφc i with h | h <;> rw [h]
    · rw [derivWithin_id _ _ (uniqueDiffOn_Icc zero_lt_one t ht)]
      exact one_ne_zero
    · rw [((hasDerivAt_id' t).const_sub 1).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one t ht)]
      norm_num
  have hmaps : ∀ i, MapsTo (φ i) (Icc 0 1) (Icc (0 : ℝ) 1) := fun i t ht => by
    rcases hφc i with h | h <;> rw [h]
    · exact ht
    · exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hm : IsArcMotion fun (_ : ℝ) i t => B.arc i (φ i t) :=
    (BalancedTangle.isArcMotion_family (fun _ => B)
      fun i => (B.arc_contDiff i).comp contDiff_snd).reparam (π := id) Function.injective_id
      (fun i => by
        rcases hφc i with h | h <;> rw [h]
        exacts [contDiffOn_id, (contDiff_const.sub contDiff_id).contDiffOn])
      hmaps (fun i => by
        rcases hφc i with h | h <;> rw [h] <;> intro a _ b _ hab
        exacts [hab, by simpa using hab])
      hder (fun i => by rcases hφc i with h | h <;> simp [h])
  let α : ArcFamily n := ⟨_, hm,
    fun _ i => by rcases hends i with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [hφ, h0, h1],
    fun _ i => by rcases hends i with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [hφ, h0, h1]⟩
  refine ⟨α, ?_, fun i t ht => ?_⟩
  · rw [B.carrier_eq_iUnion]
    refine iUnion_congr fun i => ?_
    show (fun t => B.arc i (φ i t)) '' Icc (0 : ℝ) 1 = _
    rw [← image_image (g := B.arc i)]
    congr 1
    rcases hφc i with h | h <;> rw [h]
    · exact image_id _
    · simp
  · rw [← α.derivWithin_height 0 i ht]
    refine derivWithin_pos_of_ne_zero (h := fun x => (α.arc 0 i x).2) (fun s hs =>
      ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
        ((α.isArcMotion.contDiffOn_arc 0 i).differentiableOn (by simp)
          s hs).hasDerivWithinAt).differentiableWithinAt)
      (α.height_zero 0 i) (α.height_one 0 i) (fun s hs => ?_) ht
    rw [α.derivWithin_height 0 i hs]
    show (derivWithin (fun t => B.arc i (φ i t)) (Icc 0 1) s).2 ≠ 0
    rw [derivWithin_comp_curve ((B.arc_contDiff i).differentiable (by simp) _)
      (by rcases hφc i with h | h <;> rw [h] <;> fun_prop) (fun _ _ => rfl) hs, Prod.smul_snd]
    exact smul_ne_zero (hder i s hs) (hB.2.1 i _ (hmaps i hs))

/-- A family ending at a tangle is prolonged along smooth families of tangles. -/
theorem exists_extend_of_isMovedTo {T T' : BalancedTangle n 0}
    (h : Relation.EqvGen BalancedTangle.IsMovedTo T T') :
    ∀ α : ArcFamily n, (α.carrier 1 = T.carrier →
      ∃ β : ArcFamily n, β.arc 0 = α.arc 0 ∧ β.carrier 1 = T'.carrier) ∧
      (α.carrier 1 = T'.carrier →
      ∃ β : ArcFamily n, β.arc 0 = α.arc 0 ∧ β.carrier 1 = T.carrier) := by
  induction h with
  | rel S S' hS =>
    obtain ⟨F, hF, -, h0, h1⟩ := hS
    intro α
    refine ⟨fun hα => ?_, fun hα => ?_⟩
    · obtain ⟨β, hβ0, hβ1⟩ := α.exists_extend (BalancedTangle.isArcMotion_family F hF)
        (fun i => (F 0).arc_contDiff i) (fun i => (F 0).arc_deriv_ne_zero i)
        (fun i => eqOn_refl _ _) (by rw [hα, ← h0, BalancedTangle.carrier_eq_iUnion])
      exact ⟨β, hβ0, by rw [hβ1, ← BalancedTangle.carrier_eq_iUnion, h1]⟩
    · obtain ⟨β, hβ0, hβ1⟩ := α.exists_extend (BalancedTangle.isArcMotion_family
          (fun u => F (1 - u)) fun i => (hF i).comp (f := fun p : ℝ × ℝ => (1 - p.1, p.2))
            ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))
        (fun i => (F 1).arc_contDiff i) (fun i => (F 1).arc_deriv_ne_zero i)
        (fun i => by simp [eqOn_refl]) (by rw [hα, ← h1, BalancedTangle.carrier_eq_iUnion])
      refine ⟨β, hβ0, ?_⟩
      rw [hβ1, sub_self, ← BalancedTangle.carrier_eq_iUnion, h0]
  | refl S => exact fun α => ⟨fun hα => ⟨α, rfl, hα⟩, fun hα => ⟨α, rfl, hα⟩⟩
  | symm S S' _ ih => exact fun α => (ih α).symm
  | trans S S' S'' _ _ ih ih' =>
    intro α
    refine ⟨fun hα => ?_, fun hα => ?_⟩
    · obtain ⟨β, hβ0, hβ1⟩ := (ih α).1 hα
      obtain ⟨δ, hδ0, hδ1⟩ := (ih' β).1 hβ1
      exact ⟨δ, hδ0.trans hβ0, hδ1⟩
    · obtain ⟨β, hβ0, hβ1⟩ := (ih' α).2 hα
      obtain ⟨δ, hδ0, hδ1⟩ := (ih β).2 hβ1
      exact ⟨δ, hδ0.trans hβ0, hδ1⟩

end ArcFamily

/-- The derivative within `[0, 1]` of a curve composed with a map of the cylinder. -/
theorem derivWithin_comp_cylinder {t : ℝ} {f : ℂ × ℝ → ℂ × ℝ} (hf : ContDiffOn ℝ ∞ f cylinder)
    {a : ℝ → ℂ × ℝ} (ha : DifferentiableWithinAt ℝ a (Icc 0 1) t)
    (hmaps : MapsTo a (Icc 0 1) cylinder) (ht : t ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun x => f (a x)) (Icc 0 1) t =
      fderivWithin ℝ f cylinder (a t) (derivWithin a (Icc 0 1) t) :=
  ((hf.differentiableOn (by simp) _ (hmaps ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
    ha.hasDerivWithinAt hmaps).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

/-- A map of the cylinder that fixes an end disc pointwise fixes the horizontal velocities at its
points. -/
theorem fderivWithin_horizontal {g : ℂ × ℝ → ℂ × ℝ} (hg : ContDiffOn ℝ ∞ g cylinder)
    (hfix : ∀ x ∈ cylinder \ openCylinder, g x = x) {p : ℂ × ℝ} (hp : p ∈ endDiscs) (w : ℂ) :
    fderivWithin ℝ g cylinder p (w, 0) = (w, 0) := by
  set c : ℝ → ℂ × ℝ := fun x => (p.1 + x • w, p.2) with hc
  have hcd : HasDerivAt c (w, 0) 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add p.1).prodMk
      (hasDerivAt_const (0 : ℝ) p.2)
    rw [one_smul] at h
    exact h
  have hc0 : c 0 = p := by simp [hc]
  have hcont : Continuous fun x : ℝ => p.1 + x • w := by fun_prop
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hcont.continuousAt.preimage_mem_nhds
    ((isOpen_ball (x := (0 : ℂ)) (ε := (1 : ℝ))).mem_nhds (by simpa using hp.1) :
      ball (0 : ℂ) 1 ∈ 𝓝 (p.1 + (0 : ℝ) • w)))
  have hend : ∀ x ∈ ball (0 : ℝ) r, c x ∈ endDiscs := fun x hx => ⟨hball hx, hp.2⟩
  have hcomp := ((hg.differentiableOn (by simp) p
    (endDiscs_subset_cylinder hp)).hasFDerivWithinAt).comp_hasDerivWithinAt_of_eq (0 : ℝ)
    hcd.hasDerivWithinAt (fun x hx => endDiscs_subset_cylinder (hend x hx)) hc0.symm
  have hcat : HasDerivAt (g ∘ c) (fderivWithin ℝ g cylinder p (w, 0)) 0 :=
    hcomp.hasDerivAt (ball_mem_nhds 0 hr)
  refine hcat.unique (hcd.congr_of_eventuallyEq ?_)
  filter_upwards [ball_mem_nhds (0 : ℝ) hr] with x hx
  exact hfix _ ⟨endDiscs_subset_cylinder (hend x hx),
    fun h => notMem_endDiscs_of_mem_openCylinder h (hend x hx)⟩

/-- An isotopy of the cylinder fixing the boundary moves the arcs of a tangle in a motion. -/
theorem isArcMotion_ambient (T : BalancedTangle n c) {H : (ℂ × ℝ) × ℝ → ℂ × ℝ}
    (hH : ContDiffOn ℝ ∞ H (cylinder ×ˢ Icc (0 : ℝ) 1))
    (hdiff : ∀ u ∈ Icc (0 : ℝ) 1,
      BalancedTangle.IsCylinderDiffeomorphism fun x => H (x, u))
    (hbd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ cylinder \ openCylinder, H (x, u) = x) :
    IsArcMotion fun u i t => H (T.arc i t, Real.smoothTransition u) := by
  have hsI : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hmem : ∀ i, MapsTo (T.arc i) (Icc 0 1) cylinder := fun i t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact endDiscs_subset_cylinder (T.arc_zero_mem i)
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · exact endDiscs_subset_cylinder (T.arc_one_mem i)
    obtain ⟨hz, hh⟩ := T.arc_mem_openCylinder i t ⟨h0, h1⟩
    exact ⟨ball_subset_closedBall hz, Ioo_subset_Icc_self hh⟩
  have hend : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ endDiscs, H (p, u) = p := fun u hu p hp =>
    hbd u hu p ⟨endDiscs_subset_cylinder hp, fun h => notMem_endDiscs_of_mem_openCylinder h hp⟩
  have hd : ∀ i t, DifferentiableWithinAt ℝ (T.arc i) (Icc 0 1) t := fun i t =>
    ((T.arc_contDiff i).differentiable (by simp) t).differentiableWithinAt
  have hγd : ∀ u i, DifferentiableOn ℝ
      (fun t => H (T.arc i t, Real.smoothTransition u)) (Icc 0 1) := fun u i =>
    ((hdiff _ (hsI u)).1.comp (T.arc_contDiff i).contDiffOn (hmem i)).differentiableOn (by simp)
  have key : ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ g : ℂ × ℝ → ℂ × ℝ, ContDiffOn ℝ ∞ g cylinder ∧
      (∀ x ∈ cylinder \ openCylinder, g x = x) ∧
      deriv (T.arc i) t = fderivWithin ℝ g cylinder (H (T.arc i t, Real.smoothTransition u))
        (derivWithin (fun t => H (T.arc i t, Real.smoothTransition u)) (Icc 0 1) t) := by
    intro u i t ht
    obtain ⟨hh, hhm, g, hg, -, hinv⟩ := hdiff _ (hsI u)
    refine ⟨g, hg, fun x hx => ?_, ?_⟩
    · have := hinv.1 hx.1
      simp only [hbd _ (hsI u) x hx] at this
      exact this
    · rw [← derivWithin_comp_cylinder hg (hγd u i t ht) (fun s hs => hhm (hmem i hs)) ht,
        derivWithin_congr (fun s hs => hinv.1 (hmem i hs)) (hinv.1 (hmem i ht)),
        T.derivWithin_arc i ht]
  have htrans : ∀ u i, ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t ∈ endDiscs → (deriv (T.arc i) t).2 ≠ 0 →
      (derivWithin (fun t => H (T.arc i t, Real.smoothTransition u)) (Icc 0 1) t).2 ≠ 0 := by
    intro u i t ht hp hne h0
    obtain ⟨g, hg, hgfix, hgd⟩ := key u i t ht
    rw [hend _ (hsI u) _ hp] at hgd
    have hhor := fderivWithin_horizontal hg hgfix hp
      (derivWithin (fun t => H (T.arc i t, Real.smoothTransition u)) (Icc 0 1) t).1
    rw [show derivWithin (fun t => H (T.arc i t, Real.smoothTransition u)) (Icc 0 1) t =
      ((derivWithin (fun t => H (T.arc i t, Real.smoothTransition u)) (Icc 0 1) t).1, (0 : ℝ))
      from Prod.ext rfl h0, hhor] at hgd
    exact hne (congrArg Prod.snd hgd)
  refine ⟨fun i => ?_, fun u i t ht h0 => ?_, fun u i i' t ht t' ht' he => ?_, fun u i t ht => ?_,
    fun u i => ?_, fun u i => ?_,
    fun u i => htrans u i 0 (left_mem_Icc.2 zero_le_one) (T.arc_zero_mem i) (T.arc_zero_transverse i),
    fun u i => htrans u i 1 (right_mem_Icc.2 zero_le_one) (T.arc_one_mem i) (T.arc_one_transverse i)⟩
  · exact hH.comp (f := fun p : ℝ × ℝ => (T.arc i p.2, Real.smoothTransition p.1))
      (((T.arc_contDiff i).comp contDiff_snd).prodMk
        (Real.smoothTransition.contDiff.comp contDiff_fst)).contDiffOn
      fun p hp => ⟨hmem i hp.2, hsI _⟩
  · obtain ⟨g, -, -, hgd⟩ := key u i t ht
    rw [h0, map_zero] at hgd
    exact T.arc_deriv_ne_zero i t ht hgd
  · obtain ⟨-, -, g, -, -, hinv⟩ := hdiff _ (hsI u)
    exact T.arc_injective i i' t ht t' ht'
      ((hinv.1 (hmem i ht)).symm.trans ((congrArg g he).trans (hinv.1 (hmem i' ht'))))
  · obtain ⟨-, hhm, g, -, -, hinv⟩ := hdiff _ (hsI u)
    have hx := hmem i (Ioo_subset_Icc_self ht)
    by_contra hno
    have hy := hhm hx
    have hfix := hbd _ (hsI u) _ ⟨hy, hno⟩
    have hxy : H (T.arc i t, Real.smoothTransition u) = T.arc i t :=
      (hinv.1 hy).symm.trans ((congrArg g hfix).trans (hinv.1 hx))
    exact hno (hxy.symm ▸ T.arc_mem_openCylinder i t ht)
  · rw [hend _ (hsI u) _ (T.arc_zero_mem i)]
    exact T.arc_zero_mem i
  · rw [hend _ (hsI u) _ (T.arc_one_mem i)]
    exact T.arc_one_mem i

/-- **A tangle to which a braid is moved, followed by an isotopy fixing the boundary, is the end of
a family of upward arcs that begins monotone.** -/
theorem ArcFamily.exists_of_isMovedTo {T T' B : BalancedTangle n 0} (hB : B.IsBraid)
    (hT : Relation.EqvGen BalancedTangle.IsMovedTo B T) (hT' : T.IsotopicRelBoundary T') :
    ∃ α : ArcFamily n, α.carrier 1 = T'.carrier ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < (derivWithin (α.arc 0 i) (Icc 0 1) t).2 := by
  obtain ⟨α, hα1, hα0⟩ := ArcFamily.exists_of_isBraid hB
  obtain ⟨β, hβ0, hβ1⟩ := (ArcFamily.exists_extend_of_isMovedTo hT α).1 hα1
  obtain ⟨H, hH, hdiff, hid, hbd, hend⟩ := hT'
  have hm := isArcMotion_ambient T hH hdiff hbd
  obtain ⟨δ, hδ0, hδ1⟩ := β.exists_extend hm T.arc_contDiff T.arc_deriv_ne_zero
    (fun i t ht => by
      simp only [Real.smoothTransition.zero]
      refine hid _ ?_
      rcases eq_or_lt_of_le ht.1 with rfl | h0
      · exact endDiscs_subset_cylinder (T.arc_zero_mem i)
      rcases eq_or_lt_of_le ht.2 with rfl | h1
      · exact endDiscs_subset_cylinder (T.arc_one_mem i)
      obtain ⟨hz, hh⟩ := T.arc_mem_openCylinder i t ⟨h0, h1⟩
      exact ⟨ball_subset_closedBall hz, Ioo_subset_Icc_self hh⟩)
    (by rw [hβ1, T.carrier_eq_iUnion])
  refine ⟨δ, ?_, ?_⟩
  · rw [hδ1, ← hend, T.carrier_eq_iUnion, image_iUnion]
    exact iUnion_congr fun i => by simp [image_image, Real.smoothTransition.one]
  · rw [hδ0, hβ0]
    exact hα0

end Knot
