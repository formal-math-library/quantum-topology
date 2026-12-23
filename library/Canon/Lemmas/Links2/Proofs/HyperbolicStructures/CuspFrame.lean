/-
Neighbourhoods of a cusp of a complete hyperbolic structure in a coordinate of the cusp.
-/
import Canon.Hyperbolic.GeneralizedDehnSurgery
import Canon.Lemmas.Hyperbolic.CuspSlope

/-!
# Neighbourhoods of a cusp

In a coordinate of a cusp its group is a lattice of translations.  An open subset of `H³` that only
the group of the cusp does not move off itself, and whose translates cover a horoball about the
cusp, contains such a horoball.

## Main definitions

* `Published2.Links.HyperbolicStructures.IsCuspFrame`: a coordinate of a cusp.

## Main statements

* `Published2.Links.HyperbolicStructures.IsCuspFrame.smul_mem_of_forall_exists`
* `Published2.Links.HyperbolicStructures.IsCuspFrame.exists_forall_lt_inv_smul_t`
-/

open Set Topology Filter
open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups

noncomputable section

namespace Published2.Links.HyperbolicStructures

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- In the coordinate `g` the covering transformations `m` and `l` are the translations by `a` and
`b`, which generate the group of a cusp. -/
structure IsCuspFrame (m l : S.Γ) (g : SL(2, ℂ)) (a b : ℂ) : Prop where
  linearIndependent : LinearIndependent ℝ ![a, b]
  apply_fst : ∀ p, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • shift a p
  apply_snd : ∀ p, (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • shift b p
  mem_closure : ∀ γ ∈ S.Γ, (γ '' horoball g ∩ horoball g).Nonempty →
    γ ∈ Subgroup.closure
      {(m : UpperHalfSpace ≃ᵢ UpperHalfSpace), (l : UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- The generators of a cusp are those with a coordinate. -/
theorem isCuspGenerators_iff {m l : S.Γ} :
    S.IsCuspGenerators m l ↔ ∃ g a b, IsCuspFrame m l g a b :=
  exists₃_congr fun _ _ _ =>
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, fun h => ⟨h.1, h.2, h.3, h.4⟩⟩

/-- A continuous function on a connected set that does not take the value `c` and is once less than
`c` is always less than `c`. -/
theorem lt_of_forall_ne {α : Type*} [TopologicalSpace α] {B : Set α} (hB : IsPreconnected B)
    {f : α → ℝ} (hf : ContinuousOn f B) {c : ℝ} (hne : ∀ x ∈ B, f x ≠ c) {y : α} (hy : y ∈ B)
    (hyc : f y < c) {x : α} (hx : x ∈ B) : f x < c := by
  by_contra hxc
  obtain ⟨z, hz, hzc⟩ := hB.intermediate_value hy hx hf ⟨hyc.le, not_lt.1 hxc⟩
  exact hne z hz hzc

/-- A function that two isometries leave invariant is invariant under the group they generate. -/
theorem apply_eq_of_mem_closure {α : Type*} {f : UpperHalfSpace → α}
    {m l γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hm : ∀ p, f (m p) = f p) (hl : ∀ p, f (l p) = f p)
    (hγ : γ ∈ Subgroup.closure {m, l}) (p : UpperHalfSpace) : f (γ p) = f p := by
  induction hγ using Subgroup.closure_induction generalizing p with
  | mem x hx =>
    rcases hx with rfl | rfl
    exacts [hm p, hl p]
  | one => rfl
  | mul x y _ _ hx hy => exact (hx _).trans (hy p)
  | inv x _ hx => rw [← hx, IsometryEquiv.apply_inv_self]

namespace IsCuspFrame

variable {m l : S.Γ} {g : SL(2, ℂ)} {a b : ℂ} (h : IsCuspFrame m l g a b)

include h

/-- The elements that keep a point of the horoball in the horoball are products of powers of the
generators. -/
theorem exists_eq_zpow {γ : S.Γ} {p : UpperHalfSpace} (hp : p ∈ horoball g)
    (hγ : (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p ∈ horoball g) :
    ∃ x y : ℤ, γ = m ^ x * l ^ y := by
  obtain ⟨x, y, hxy⟩ := (mem_closure_pair_iff_exists_zpow_mul_zpow h.apply_fst h.apply_snd).1
    (h.mem_closure γ γ.2 ⟨_, mem_image_of_mem _ hp, hγ⟩)
  exact ⟨x, y, Subtype.ext hxy.symm⟩

/-- Membership in a set that the generators keep is invariant under the group of the cusp. -/
theorem zpow_mem_iff {N : Set UpperHalfSpace}
    (hm : ∀ p, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) p ∈ N ↔ p ∈ N)
    (hl : ∀ p, (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) p ∈ N ↔ p ∈ N) (x y : ℤ)
    (p : UpperHalfSpace) :
    ((m ^ x * l ^ y : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) p ∈ N ↔ p ∈ N :=
  iff_of_eq (apply_eq_of_mem_closure (f := (· ∈ N)) (fun p => propext (hm p))
    (fun p => propext (hl p)) ((mem_closure_pair_iff_exists_zpow_mul_zpow h.apply_fst
      h.apply_snd).2 ⟨x, y, rfl⟩) p)

/-- A continuous function that is invariant under the group of the cusp takes a compact set of
values at the points of an invariant closed set between two heights. -/
theorem isCompact_image {f : UpperHalfSpace → ℝ} (hf : Continuous f)
    (hm : ∀ p, f ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = f p)
    (hl : ∀ p, f ((l : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = f p) {C : Set UpperHalfSpace}
    (hC : IsClosed C) (hCm : ∀ p, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) p ∈ C ↔ p ∈ C)
    (hCl : ∀ p, (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) p ∈ C ↔ p ∈ C) {c : ℝ} (hc : 0 < c) (d : ℝ) :
    IsCompact (f '' {q ∈ C | (g⁻¹ • q).t ∈ Icc c d}) := by
  convert (((isCompact_setOf_norm_z_le_and_t_mem_Icc (‖a‖ + ‖b‖) hc d).image
    (moebius g).continuous).inter_left hC).image hf using 1
  refine Subset.antisymm ?_ (image_mono ?_)
  · rintro _ ⟨q, ⟨hqC, hq⟩, rfl⟩
    obtain ⟨p, rfl⟩ : ∃ p, g • p = q := ⟨_, smul_inv_smul g q⟩
    rw [inv_smul_smul] at hq
    obtain ⟨x, y, hxy⟩ := exists_int_norm_sub_le h.linearIndependent p.z
    have e : ((m ^ (-x) * l ^ (-y) : S.Γ) : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) =
        g • shift ((-x : ℤ) * a + (-y : ℤ) * b) p :=
      zpow_mul_zpow_apply_smul h.apply_fst h.apply_snd (-x) (-y) p
    refine ⟨_, ⟨(h.zpow_mem_iff hCm hCl (-x) (-y) _).2 hqC,
      shift ((-x : ℤ) * a + (-y : ℤ) * b) p, ⟨?_, hq⟩, e.symm⟩,
      apply_eq_of_mem_closure hm hl ((mem_closure_pair_iff_exists_zpow_mul_zpow h.apply_fst
        h.apply_snd).2 ⟨-x, -y, rfl⟩) _⟩
    refine le_trans (le_of_eq (congrArg norm ?_)) hxy
    show p.z + ((-x : ℤ) * a + (-y : ℤ) * b) = _
    push_cast
    ring
  · rintro _ ⟨hqC, p, hp, rfl⟩
    refine ⟨hqC, ?_⟩
    show (g⁻¹ • g • p).t ∈ _
    rw [inv_smul_smul]
    exact hp.2

/-- **The group of a cusp is malnormal**: an element that conjugates a generator into the group of
the cusp belongs to this group. -/
theorem mem_closure_of_conj_mem {γ : S.Γ} (hγ : ∃ x y : ℤ, γ * m * γ⁻¹ = m ^ x * l ^ y) :
    ∃ x y : ℤ, γ = m ^ x * l ^ y := by
  obtain ⟨x, y, hxy⟩ := hγ
  set w : ℂ := x * a + y * b with hw
  have hxy' : ∀ p, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
      ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ (g • p))) =
        g • shift w p := fun p =>
    (congrArg (fun δ : S.Γ => (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p)) hxy).trans
      (zpow_mul_zpow_apply_smul h.apply_fst h.apply_snd x y p)
  have ha : 0 < Complex.normSq a := Complex.normSq_pos.2 (h.linearIndependent.ne_zero 0)
  -- the heights of a point and of its image
  have key : ∀ p, Complex.normSq a * (g⁻¹ • (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p)).t ^ 2 =
      Complex.normSq w * p.t ^ 2 := fun p => by
    set q := g⁻¹ • (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) with hq
    have hgq : g • q = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) := smul_inv_smul _ _
    have h1 : dist (g • p) ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p)) =
        dist (g • q) (g • shift w q) := by
      rw [← hxy' q, hgq, IsometryEquiv.inv_apply_self, IsometryEquiv.dist_eq]
    have h2 := congrArg Real.cosh h1
    rw [h.apply_fst, dist_smul, dist_smul] at h2
    have h3 := (cosh_dist_mk_add p a).symm.trans (h2.trans (cosh_dist_mk_add q w))
    have hp := p.t_pos
    have hq := q.t_pos
    field_simp at h3
    linear_combination h3
  have hw0 : 0 < Complex.normSq w := by
    refine lt_of_le_of_ne (Complex.normSq_nonneg w) fun h0 => ?_
    have h1 := key (UpperHalfSpace.mk 0 1 one_pos)
    rw [← h0, zero_mul] at h1
    exact (mul_pos ha (pow_pos (UpperHalfSpace.t_pos _) 2)).ne' h1
  -- a high point, whose image is high as well
  set T : ℝ := 1 + Complex.normSq a / Complex.normSq w + 1 with hT
  have hT1 : 1 < T := by
    have := div_pos ha hw0
    linarith
  have h1 := key (UpperHalfSpace.mk 0 T (one_pos.trans hT1))
  refine h.exists_eq_zpow (p := g • UpperHalfSpace.mk 0 T (one_pos.trans hT1)) ⟨_, hT1, rfl⟩
    ⟨_, ?_, smul_inv_smul g _⟩
  by_contra hle
  have h2 : (g⁻¹ • (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
      (g • UpperHalfSpace.mk 0 T (one_pos.trans hT1))).t ^ 2 ≤ 1 :=
    pow_le_one₀ (UpperHalfSpace.t_pos _).le (not_lt.1 hle)
  have h3 : Complex.normSq a < Complex.normSq w * T := by
    rw [hT]
    field_simp
    linarith
  have h4 : Complex.normSq w * T < Complex.normSq w * T ^ 2 :=
    mul_lt_mul_of_pos_left (by nlinarith) hw0
  rw [UpperHalfSpace.mk_t] at h1
  nlinarith

/-- **An open neighbourhood of the cusp contains a horoball.** Let `N` be an open set that the group
of the cusp keeps and that every other element of `Γ` moves off itself. If the translates of `N`
cover the points above some height, then `N` contains these points. -/
theorem smul_mem_of_forall_exists {N : Set UpperHalfSpace} (hN : IsOpen N)
    (hm : ∀ p, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) p ∈ N ↔ p ∈ N)
    (hl : ∀ p, (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) p ∈ N ↔ p ∈ N)
    (hsep : ∀ (γ : S.Γ), ∀ p ∈ N, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) p ∈ N →
      ∃ x y : ℤ, γ = m ^ x * l ^ y) {T : ℝ} (hT : 0 ≤ T)
    (hcov : ∀ p, T < p.t → ∃ γ : S.Γ, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) ∈ N)
    {p : UpperHalfSpace} (hp : T < p.t) : g • p ∈ N := by
  set B : Set UpperHalfSpace := (fun p => g • p) '' {p | T < p.t} with hB
  have hmem : ∀ p : UpperHalfSpace, T < p.t → g • p ∈ B := fun p hp => mem_image_of_mem _ hp
  obtain ⟨γ, hγ⟩ : ∃ γ : S.Γ, B ⊆ (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ⁻¹' N := by
    refine (isPreconnected_image_smul_setOf_lt_t g hT).exists_subset_of_subset_iUnion
      ⟨_, hmem p hp⟩ (fun γ => hN.preimage γ.1.continuous) (fun γ δ => ?_) ?_
    · by_cases hd : Disjoint ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ⁻¹' N)
        ((δ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ⁻¹' N)
      · exact Or.inr hd
      obtain ⟨q, hq, hq'⟩ := not_disjoint_iff.1 hd
      obtain ⟨x, y, hxy⟩ := hsep (δ * γ⁻¹) _ hq (by
        show (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
          ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ _) ∈ N
        rwa [IsometryEquiv.inv_apply_self])
      rw [mul_inv_eq_iff_eq_mul] at hxy
      subst hxy
      exact Or.inl (ext fun q => (h.zpow_mem_iff hm hl x y _).symm)
    · rintro _ ⟨q, hq, rfl⟩
      exact mem_iUnion.2 (hcov q hq)
  have h1 : (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) ∈ N := hγ (hmem p hp)
  have h2 : (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
      ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p)) ∈ N := hγ (by
    rw [h.apply_fst]
    exact hmem _ hp)
  obtain ⟨x, y, rfl⟩ := h.mem_closure_of_conj_mem (hsep (γ * m * γ⁻¹) _ h1 (by
    show (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace)
      ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)⁻¹ _)) ∈ N
    rwa [IsometryEquiv.inv_apply_self]))
  exact (h.zpow_mem_iff hm hl x y _).1 h1

/-- **The levels of a neighbourhood of the cusp lie deep in the horoballs.** Let `f` be a continuous
function that is invariant under the group of the cusp and positive on a set `N`, and let the parts
`f < s` of `N` for small `s` be connected and contain horoballs about the cusp. Then every horoball
about the cusp contains one of these parts. -/
theorem exists_forall_lt_inv_smul_t {N : Set UpperHalfSpace} {f : UpperHalfSpace → ℝ}
    (hf : Continuous f) (hm : ∀ p, f ((m : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = f p)
    (hl : ∀ p, f ((l : UpperHalfSpace ≃ᵢ UpperHalfSpace) p) = f p) (hpos : ∀ p ∈ N, 0 < f p)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (hconn : ∀ s ∈ Ioc 0 s₀, IsPreconnected {p ∈ N | f p < s})
    (hdeep : ∀ s ∈ Ioc 0 s₀, ∃ T, ∀ p, T < p.t → g • p ∈ N ∧ f (g • p) < s) (T : ℝ) :
    ∃ s ∈ Ioc 0 s₀, ∀ p ∈ N, f p < s → T < (g⁻¹ • p).t := by
  obtain ⟨T₀, hT₀⟩ := hdeep s₀ ⟨hs₀, le_rfl⟩
  set T' : ℝ := max 0 (max T T₀) + 1 with hT'
  have hT'0 : 0 < T' := by positivity
  have hT'T : T < T' := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (lt_add_one _)
  have hT'T₀ : T₀ < T' := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (lt_add_one _)
  obtain ⟨_, ⟨q, ⟨-, hq⟩, rfl⟩, hmin⟩ := (h.isCompact_image hf hm hl isClosed_univ (by simp)
    (by simp) hT'0 T').exists_isLeast
      ⟨_, g • UpperHalfSpace.mk 0 T' hT'0, ⟨mem_univ _, by simp⟩, rfl⟩
  have hfp : 0 < f q := by
    rw [← smul_inv_smul g q]
    exact hpos _ (hT₀ _ (hT'T₀.trans_le hq.1)).1
  set s : ℝ := min (f q) s₀ with hs
  have hs0 : s ∈ Ioc 0 s₀ := ⟨lt_min hfp hs₀, min_le_right _ _⟩
  have ht : Continuous fun q : UpperHalfSpace => (g⁻¹ • q).t :=
    (continuous_snd.comp continuous_coords).comp (moebius g⁻¹).continuous
  obtain ⟨T₁, hT₁⟩ := hdeep s hs0
  have hmax : 0 < max T₁ T' + 1 := by positivity
  refine ⟨s, hs0, fun q hq hqs => hT'T.trans (neg_lt_neg_iff.1 ?_)⟩
  refine lt_of_forall_ne (hconn s hs0) ht.neg.continuousOn ?_
    (hT₁ (UpperHalfSpace.mk 0 _ hmax) ((le_max_left _ _).trans_lt (lt_add_one _))) ?_ ⟨hq, hqs⟩
  · rintro q ⟨hq, hqs⟩ e
    exact (hqs.trans_le (min_le_left _ _)).not_ge
      (hmin ⟨q, ⟨mem_univ _, (neg_injective e).ge, (neg_injective e).le⟩, rfl⟩)
  · refine neg_lt_neg ?_
    simp only [inv_smul_smul]
    exact (le_max_right _ _).trans_lt (lt_add_one _)

end IsCuspFrame

/-- Let `f` be a continuous function on `H³` that takes small values high above the plane, in the
coordinate `g`, and each small positive value only up to some height. Then it is small at all high
points. -/
theorem exists_forall_lt_of_level {g : SL(2, ℂ)} {f : UpperHalfSpace → ℝ} (hf : Continuous f)
    {s₀ : ℝ} (hs₀ : 0 < s₀) (hlevel : ∀ s ∈ Ioo 0 s₀, ∃ T, ∀ p, f (g • p) = s → p.t ≤ T)
    (hdeep : ∀ T, ∀ s > 0, ∃ p, T < p.t ∧ f (g • p) < s) {s : ℝ} (hs : 0 < s) :
    ∃ T, ∀ p, T < p.t → f (g • p) < s := by
  set s' : ℝ := min s (s₀ / 2) with hs'
  have hs'0 : 0 < s' := lt_min hs (half_pos hs₀)
  obtain ⟨T, hT⟩ := hlevel s' ⟨hs'0, (min_le_right _ _).trans_lt (half_lt_self hs₀)⟩
  obtain ⟨q, hq, hqs⟩ := hdeep (max 0 T) s' hs'0
  refine ⟨max 0 T, fun p hp => lt_of_lt_of_le ?_ (min_le_left s (s₀ / 2))⟩
  refine lt_of_forall_ne (isPreconnected_image_smul_setOf_lt_t g (le_max_left 0 T)) hf.continuousOn
    ?_ (mem_image_of_mem _ hq) hqs (mem_image_of_mem _ hp)
  rintro _ ⟨p, hp, rfl⟩ e
  exact ((le_max_right _ _).trans_lt hp).not_ge (hT p e)

end Published2.Links.HyperbolicStructures

end
