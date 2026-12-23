/-
A space with handles of index two: its fundamental group kills the attaching circles.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.FlowCollar
import Canon.Lemmas.FundamentalGroup.KillsLoop
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Attaching handles of index two

Let a space be the union of a closed copy of `B` and of finitely many disjoint closed copies of
`D × D`, `D` the closed disc, each of which meets the copy of `B` in `∂D × D`.  A homomorphism
from the fundamental group of `B` extends to the space exactly when it kills the attaching
circles, and then in one way.

## Main results

* `FundamentalGroup.IsHandleUnion.exists_monoidHom`: existence of the extension.
* `FundamentalGroup.IsHandleUnion.monoidHom_ext`: uniqueness.
* `FundamentalGroup.IsHandleUnion.killsLoop_comp`: the attaching circles die.
-/

open Set Metric Topology unitInterval MulOpposite VanKampen

noncomputable section

namespace FundamentalGroup

/-- The closed unit disc of `ℂ`. -/
private abbrev 𝔻 : Type := ↥(closedBall (0 : ℂ) 1)

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] {ι : Type*}

/-- The space is the union of a closed copy of `B` and disjoint closed handles `D × D` that meet
it exactly in `∂D × D`, with the attaching circles `att`. -/
structure IsHandleUnion (i : C(B, X)) (e : ι → C(𝔻 × 𝔻, X)) (att : ι → C(Circle, B)) : Prop where
  /-- The copy of `B` is closed. -/
  isClosedEmbedding : IsClosedEmbedding i
  /-- The handles are closed. -/
  isClosedEmbedding_handle : ∀ j, IsClosedEmbedding (e j)
  /-- The copy of `B` and the handles cover the space. -/
  cover : ∀ x, x ∈ range i ∨ ∃ j, x ∈ range (e j)
  /-- A handle meets the copy of `B` over the circle of its first factor. -/
  meet : ∀ j q, e j q ∈ range i ↔ ‖(q.1 : ℂ)‖ = 1
  /-- Different handles are disjoint. -/
  disjoint : ∀ j k q q', e j q = e k q' → j = k
  /-- The attaching circle is the first circle over the centre of the second factor. -/
  attach : ∀ j (a : Circle) (q : 𝔻 × 𝔻), (q.1 : ℂ) = a → (q.2 : ℂ) = 0 → i (att j a) = e j q

/-- A point of the closed disc. -/
def discPoint (z : ℂ) (h : ‖z‖ ≤ 1) : 𝔻 := ⟨z, mem_closedBall_zero_iff.2 h⟩

/-- The push of the first factor towards its circle. -/
def rimPush (s : ℝ) (a : ℂ) : ℂ := (((1 - s) + s / ‖a‖ : ℝ) : ℂ) * a

/-- The push does not leave the punctured disc. -/
theorem norm_rimPush {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {a : ℂ} (ha : a ≠ 0) (ha1 : ‖a‖ ≤ 1) :
    ‖rimPush s a‖ = (1 - s) * ‖a‖ + s ∧ 0 < ‖rimPush s a‖ ∧ ‖rimPush s a‖ ≤ 1 := by
  have hn := norm_pos_iff.2 ha
  have he : ‖rimPush s a‖ = (1 - s) * ‖a‖ + s := by
    rw [rimPush, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (add_nonneg (sub_nonneg.2 h1) (div_nonneg h0 hn.le)), add_mul, div_mul_cancel₀ _ hn.ne']
  refine ⟨he, ?_, ?_⟩ <;> rw [he]
  · rcases h0.eq_or_lt with rfl | hs
    · simpa using hn
    · nlinarith
  · nlinarith

/-- Every loop of the circle at `1` is a power of the standard one. -/
theorem exists_eq_circleClass_zpow (g : FundamentalGroup Circle ((ContinuousMap.id Circle) 1)) :
    ∃ m : ℤ, g = circleClass (ContinuousMap.id Circle) ^ m := by
  refine ⟨Multiplicative.toAdd (Circle.fundamentalGroupEquiv _ g), ?_⟩
  apply (Circle.fundamentalGroupEquiv _).injective
  rw [map_zpow, circleClass, (Circle.fundamentalGroupEquiv_apply_eq_iff
    (circleLoop (ContinuousMap.id Circle)) ⟨fun t => 2 * Real.pi * t, by fun_prop⟩
    (fun t => rfl) 1).2 (by simp)]
  apply Multiplicative.toAdd.injective
  simp

namespace IsHandleUnion

variable {i : C(B, X)} {e : ι → C(𝔻 × 𝔻, X)} {att : ι → C(Circle, B)}

/-- The points off the cores of the handles. -/
def offCores (e : ι → C(𝔻 × 𝔻, X)) : Set X :=
  (⋃ j, e j '' {q | (q.1 : ℂ) = 0})ᶜ

/-- The open part of a handle. -/
def openHandle (e : ι → C(𝔻 × 𝔻, X)) (j : ι) : Set X := e j '' {q | ‖(q.1 : ℂ)‖ < 1}

variable (h : IsHandleUnion i e att)
include h

/-- A point of a handle is off the cores when its first coordinate is not zero. -/
theorem handle_mem_offCores_iff (j : ι) (q : 𝔻 × 𝔻) :
    e j q ∈ offCores e ↔ (q.1 : ℂ) ≠ 0 := by
  refine ⟨fun hm h0 => hm (mem_iUnion.2 ⟨j, q, h0, rfl⟩), fun hq hm => ?_⟩
  obtain ⟨k, q', hq', he⟩ := mem_iUnion.1 hm
  obtain rfl := h.disjoint _ _ _ _ he
  exact hq ((h.isClosedEmbedding_handle _).injective he ▸ hq')

/-- The copy of `B` is off the cores. -/
theorem range_subset_offCores : range i ⊆ offCores e := fun x hx hm => by
  obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hm
  have := (h.meet j q).1 hx
  rw [show (q.1 : ℂ) = 0 from hq, norm_zero] at this
  exact zero_ne_one this

/-- The open parts of the handles are open. -/
theorem isOpen_openHandle [Finite ι] (j : ι) : IsOpen (openHandle e j) := by
  have he : openHandle e j = (range i ∪ ⋃ k ∈ ({j}ᶜ : Set ι), range (e k))ᶜ := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨q, hq, rfl⟩ (hm | hm)
      · exact hq.ne ((h.meet j q).1 hm)
      · obtain ⟨k, hk, q', hq'⟩ := mem_iUnion₂.1 hm
        exact hk (h.disjoint _ _ _ _ hq')
    · rcases h.cover x with hm | ⟨k, q, rfl⟩
      · exact absurd (Or.inl hm) hx
      · by_cases hk : k = j
        · subst hk
          exact ⟨q, (mem_closedBall_zero_iff.1 q.1.2).lt_of_ne fun h1 =>
            hx (Or.inl ((h.meet k q).2 h1)), rfl⟩
        · exact absurd (Or.inr (mem_iUnion₂.2 ⟨k, hk, mem_range_self q⟩)) hx
  rw [he]
  exact (h.isClosedEmbedding.isClosed_range.union ((Set.toFinite _).isClosed_biUnion
    fun k _ => (h.isClosedEmbedding_handle k).isClosed_range)).isOpen_compl

/-- The points off the cores form an open set. -/
theorem isOpen_offCores [Finite ι] : IsOpen (offCores e) :=
  (isClosed_iUnion_of_finite fun j => (h.isClosedEmbedding_handle j).isClosedMap _
    ((isClosed_singleton (x := (0 : ℂ))).preimage
      (continuous_subtype_val.comp continuous_fst))).isOpen_compl

omit h [TopologicalSpace B] in
/-- The points off the cores and the open parts of the handles cover the space. -/
theorem offCores_union : offCores e ∪ ⋃ j, openHandle e j = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : x ∈ offCores e
  · exact Or.inl hx
  · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 (not_not.1 hx)
    exact Or.inr (mem_iUnion.2 ⟨j, q, by
      show ‖(q.1 : ℂ)‖ < 1
      rw [show (q.1 : ℂ) = 0 from hq]
      simp, rfl⟩)

/-- The points off the cores deform onto the copy of `B`, each along the radius of its handle. -/
theorem exists_deformation [Finite ι] : ∃ H : C(↥(offCores e) × I, ↥(offCores e)),
    (∀ x, H (x, 0) = x) ∧ (∀ x, (H (x, 1) : X) ∈ range i) ∧
    (∀ x : ↥(offCores e), (x : X) ∈ range i → ∀ t, H (x, t) = x) ∧
    ∀ (x : ↥(offCores e)) (j : ι) (q : 𝔻 × 𝔻), e j q = x → ∀ (t : I),
      ∃ hn : ‖rimPush t q.1‖ ≤ 1, (H (x, t) : X) = e j (discPoint _ hn, q.2) := by
  classical
  have hne : ∀ (x : ↥(offCores e)) j q, e j q = x.1 → (q.1 : ℂ) ≠ 0 := fun x j q hq =>
    (h.handle_mem_offCores_iff j q).1 (hq ▸ x.2)
  let push : (j : ι) → (q : 𝔻 × 𝔻) → (q.1 : ℂ) ≠ 0 → I → 𝔻 × 𝔻 := fun j q hq t =>
    (discPoint _ (norm_rimPush t.2.1 t.2.2 hq (mem_closedBall_zero_iff.1 q.1.2)).2.2, q.2)
  let F : ↥(offCores e) × I → X := fun p =>
    if hB : (p.1 : X) ∈ range i then p.1
    else e ((h.cover p.1).resolve_left hB).choose (push ((h.cover p.1).resolve_left hB).choose
      ((h.cover p.1).resolve_left hB).choose_spec.choose
      (hne _ _ _ ((h.cover p.1).resolve_left hB).choose_spec.choose_spec) p.2)
  have hFB : ∀ p : ↥(offCores e) × I, (p.1 : X) ∈ range i → F p = p.1 := fun p hp => dif_pos hp
  have hFh : ∀ (p : ↥(offCores e) × I) j q (hq : e j q = p.1),
      F p = e j (push j q (hne _ j q hq) p.2) := fun p j q hq => by
    by_cases hB : (p.1 : X) ∈ range i
    · rw [hFB p hB]
      have h1 := (h.meet j q).1 (hq ▸ hB)
      rw [show push j q (hne _ j q hq) p.2 = q from Prod.ext (Subtype.ext (by
        simp [push, discPoint, rimPush, h1])) rfl, hq]
    · simp only [F, dif_neg hB]
      have hs := ((h.cover p.1).resolve_left hB).choose_spec.choose_spec
      obtain rfl := h.disjoint _ _ _ _ (hs.trans hq.symm)
      obtain rfl := (h.isClosedEmbedding_handle _).injective (hs.trans hq.symm)
      rfl
  have hmem : ∀ p, F p ∈ offCores e := fun p => by
    rcases h.cover p.1 with hB | ⟨j, q, hq⟩
    · rw [hFB p hB]
      exact p.1.2
    · rw [hFh p j q hq, h.handle_mem_offCores_iff]
      exact norm_pos_iff.1 (norm_rimPush p.2.2.1 p.2.2.2 (hne _ j q hq)
        (mem_closedBall_zero_iff.1 q.1.2)).2.1
  -- continuity on the closed pieces
  let piece : Option ι → Set (↥(offCores e) × I) := fun o =>
    {p | (p.1 : X) ∈ o.elim (range i) fun j => range (e j)}
  have hc : Continuous F := by
    refine (locallyFinite_of_finite piece).continuous (eq_univ_of_forall fun p =>
      (h.cover p.1).elim (fun hp => mem_iUnion.2 ⟨none, hp⟩)
        fun ⟨j, hj⟩ => mem_iUnion.2 ⟨some j, hj⟩) ?_ ?_
    · rintro (_ | j)
      · exact h.isClosedEmbedding.isClosed_range.preimage
          (continuous_subtype_val.comp continuous_fst)
      · exact (h.isClosedEmbedding_handle j).isClosed_range.preimage
          (continuous_subtype_val.comp continuous_fst)
    · rintro (_ | j)
      · exact ((continuous_subtype_val.comp continuous_fst).continuousOn).congr hFB
      · refine continuousOn_iff_continuous_domRestrict.2 ?_
        let q : piece (some j) → 𝔻 × 𝔻 := fun p => (show (p.1.1 : X) ∈ range (e j) from p.2).choose
        have hq : ∀ p, e j (q p) = p.1.1.1 := fun p =>
          (show (p.1.1 : X) ∈ range (e j) from p.2).choose_spec
        have hqc : Continuous q := (h.isClosedEmbedding_handle j).isInducing.continuous_iff.2
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).congr
            fun p => (hq p).symm)
        refine ((e j).continuous.comp (((Continuous.mul (Complex.continuous_ofReal.comp
          ((continuous_const.sub (continuous_subtype_val.comp
            (continuous_snd.comp continuous_subtype_val))).add
            ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).div
              (continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp hqc)))
              fun p => norm_ne_zero_iff.2 (hne p.1.1 j _ (hq p)))))
          (continuous_subtype_val.comp (continuous_fst.comp hqc))).subtype_mk fun p =>
            (push j (q p) (hne p.1.1 j _ (hq p)) p.1.2).1.2).prodMk
          (continuous_snd.comp hqc))).congr fun p => (hFh p.1 j (q p) (hq p)).symm
  refine ⟨⟨fun p => ⟨F p, hmem p⟩, hc.subtype_mk _⟩, fun x => Subtype.ext ?_, fun x => ?_,
    fun x hx t => Subtype.ext (hFB (x, t) hx), fun x j q hq t => ⟨_, hFh (x, t) j q hq⟩⟩
  · rcases h.cover x with hB | ⟨j, q, hq⟩
    · exact hFB (x, 0) hB
    · show F (x, 0) = x
      rw [hFh (x, 0) j q hq, ← hq]
      exact congrArg (e j) (Prod.ext (Subtype.ext (by simp [push, discPoint, rimPush])) rfl)
  · show F (x, 1) ∈ range i
    rcases h.cover x with hB | ⟨j, q, hq⟩
    · rw [hFB (x, 1) hB]
      exact hB
    · rw [hFh (x, 1) j q hq, h.meet]
      show ‖rimPush _ _‖ = 1
      rw [(norm_rimPush (1 : I).2.1 (1 : I).2.2 (hne x j q hq)
        (mem_closedBall_zero_iff.1 q.1.2)).1]
      simp

/-- A path in a handle has continuous coordinates. -/
theorem exists_lift {Z : Type*} [TopologicalSpace Z] (j : ι) (f : C(Z, X))
    (hf : ∀ z, f z ∈ range (e j)) : ∃ q : C(Z, 𝔻 × 𝔻), ∀ z, e j (q z) = f z := by
  choose q hq using hf
  exact ⟨⟨q, (h.isClosedEmbedding_handle j).isInducing.continuous_iff.2
    (f.continuous.congr fun z => (hq z).symm)⟩, hq⟩

/-- The circle of radius a half about the core of a handle. -/
def smallCircle (j : ι) : C(Circle, ↥(offCores e)) :=
  ⟨fun a => ⟨e j (discPoint ((1 / 2 : ℝ) * (a : ℂ))
      (by rw [norm_mul, Circle.norm_coe, Complex.norm_real]; norm_num), discPoint 0 (by simp)),
      (h.handle_mem_offCores_iff j _).2 (by simp [discPoint])⟩,
    by unfold discPoint; fun_prop⟩

/-- Off the core the open part of a handle is path connected. -/
theorem exists_path_puncturedHandle (j : ι) {x : X} (hxU : x ∈ offCores e)
    (hx : x ∈ openHandle e j) :
    ∃ p : Path (h.smallCircle j 1 : X) x,
      ∀ t, p t ∈ offCores e ∧ p t ∈ openHandle e j := by
  obtain ⟨q, hq, rfl⟩ := hx
  have hne := (h.handle_mem_offCores_iff j q).1 hxU
  have hq1 : ‖(q.1 : ℂ)‖ < 1 := hq
  let z : I → ℂ := fun t => (((1 - (t : ℝ)) / 2 + t * ‖(q.1 : ℂ)‖ : ℝ) : ℂ) *
    Complex.exp (((t * Complex.arg (q.1 : ℂ) : ℝ) : ℂ) * Complex.I)
  have hz : ∀ t, 0 < ‖z t‖ ∧ ‖z t‖ < 1 := fun t => by
    have h2 := norm_pos_iff.2 hne
    simp only [z, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_eq_abs]
    rw [abs_of_nonneg (by nlinarith [t.2.1, t.2.2])]
    exact ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
  have hw : ∀ t : I, ((t : ℝ) : ℂ) * (q.2 : ℂ) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
      exact mul_le_one₀ t.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 q.2.2))
  refine ⟨⟨⟨fun t => e j (discPoint (z t) (hz t).2.le, ⟨_, hw t⟩), (e j).continuous.comp
    ((Continuous.subtype_mk (by fun_prop) _).prodMk (Continuous.subtype_mk (by fun_prop) _))⟩,
    congrArg (e j) (Prod.ext (Subtype.ext ?_) (Subtype.ext (by simp [discPoint]))),
    congrArg (e j) (Prod.ext (Subtype.ext ?_) (Subtype.ext (by simp)))⟩,
    fun t => ⟨(h.handle_mem_offCores_iff j _).2 (norm_pos_iff.1 (hz t).1), _, (hz t).2, rfl⟩⟩
  · simp [z, discPoint]
  · simp [z, discPoint, Complex.norm_mul_exp_arg_mul_I]

/-- A path inside the open parts of the handles stays in one of them. -/
theorem exists_forall_mem_openHandle [Finite ι] {a c : X} (p : Path a c)
    (hp : ∀ t, p t ∈ ⋃ j, openHandle e j) : ∃ j, ∀ t, p t ∈ openHandle e j := by
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hp 0)
  refine ⟨j, fun t => ?_⟩
  have hcl : IsClosed {t | p t ∈ openHandle e j} := by
    rw [show {t | p t ∈ openHandle e j} = p ⁻¹' (⋃ k ∈ ({j}ᶜ : Set ι), openHandle e k)ᶜ from
      Set.ext fun t => ⟨fun ht hm => by
          obtain ⟨k, hk, q, -, hq⟩ := mem_iUnion₂.1 hm
          obtain ⟨q', -, hq'⟩ := ht
          exact hk (h.disjoint _ _ _ _ (hq.trans hq'.symm)),
        fun ht => by
          obtain ⟨k, hk⟩ := mem_iUnion.1 (hp t)
          by_cases hkj : k = j
          · exact hkj ▸ hk
          · exact absurd (mem_iUnion₂.2 ⟨k, hkj, hk⟩) ht⟩]
    exact (isOpen_biUnion fun k _ => h.isOpen_openHandle k).isClosed_compl.preimage p.continuous
  exact (IsClopen.eq_univ ⟨hcl, (h.isOpen_openHandle j).preimage p.continuous⟩ ⟨0, hj⟩).ge
    (mem_univ t)

/-- Two paths in the open part of one handle with common ends are homotopic in it. -/
theorem homotopic_of_openHandle (j : ι) {a b : X} (p p' : Path a b)
    (hp : ∀ t, p t ∈ openHandle e j) (hp' : ∀ t, p' t ∈ openHandle e j) :
    p.Homotopic p' := by
  have hr : ∀ {x}, x ∈ openHandle e j → x ∈ range (e j) := fun ⟨q, _, hq⟩ => ⟨q, hq⟩
  obtain ⟨q, hq⟩ := h.exists_lift j ⟨p, p.continuous⟩ fun t => hr (hp t)
  obtain ⟨q', hq'⟩ := h.exists_lift j ⟨p', p'.continuous⟩ fun t => hr (hp' t)
  have hmem : ∀ (z : I × I) (f : 𝔻 × 𝔻 → 𝔻), (1 - (z.1 : ℝ)) • (f (q z.2) : ℂ) +
      (z.1 : ℝ) • (f (q' z.2) : ℂ) ∈ closedBall (0 : ℂ) 1 := fun z f =>
    convex_closedBall (0 : ℂ) 1 (f (q z.2)).2 (f (q' z.2)).2 (by linarith [z.1.2.2]) z.1.2.1
      (by ring)
  refine ⟨{
    toFun := fun z => e j (⟨_, hmem z Prod.fst⟩, ⟨_, hmem z Prod.snd⟩)
    continuous_toFun := (e j).continuous.comp
      ((Continuous.subtype_mk (by fun_prop) _).prodMk (Continuous.subtype_mk (by fun_prop) _))
    map_zero_left := fun t => (congrArg (e j)
      (Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)))).trans (hq t)
    map_one_left := fun t => (congrArg (e j)
      (Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)))).trans (hq' t)
    prop' := fun s t ht => ?_ }⟩
  have heq : q t = q' t := (h.isClosedEmbedding_handle j).injective (by
    rw [hq, hq']
    show p t = p' t
    rcases ht with rfl | ht
    · simp
    · rw [mem_singleton_iff] at ht
      simp [ht])
  exact (congrArg (e j) (Prod.ext (Subtype.ext (by simp [heq]; ring))
    (Subtype.ext (by simp [heq]; ring)))).trans (hq t)

/-- A homomorphism that kills the small circle of a handle kills the loops near its core. -/
theorem homFun_eq_one_of_openHandle {G : Type*} [Group G] {u₀ : ↥(offCores e)}
    (ηU : ∀ x : ↥(offCores e), Path u₀ x) (fU : FundamentalGroup ↥(offCores e) u₀ →* G) (j : ι)
    (hkill : KillsLoop fU (h.smallCircle j))
    (ℓ : Path (h.smallCircle j 1) (h.smallCircle j 1))
    (hℓ : ∀ t, (ℓ t : X) ∈ openHandle e j) : homFun ηU fU _ _ ℓ = 1 := by
  obtain ⟨q, hq⟩ := h.exists_lift j
    ⟨fun t => (ℓ t : X), continuous_subtype_val.comp ℓ.continuous⟩
    fun t => by obtain ⟨q, -, hq⟩ := hℓ t; exact ⟨q, hq⟩
  have hne : ∀ t, ((q t).1 : ℂ) ≠ 0 := fun t =>
    (h.handle_mem_offCores_iff j _).1 ((hq t).symm ▸ (ℓ t).2)
  have hend : ∀ t : I, ℓ t = h.smallCircle j 1 →
      ((q t).1 : ℂ) = (1 / 2 : ℝ) ∧ ((q t).2 : ℂ) = 0 := by
    intro t ht
    have := (h.isClosedEmbedding_handle j).injective
      ((hq t).trans ((congrArg Subtype.val ht).trans rfl))
    rw [this]
    simp [discPoint]
  have hγval : ∀ t, (‖((q t).1 : ℂ)‖ : ℂ) * (((q t).1 : ℂ) / ‖((q t).1 : ℂ)‖) = (q t).1 :=
    fun t => mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne t)))
  let γ : Path ((ContinuousMap.id Circle) 1) ((ContinuousMap.id Circle) 1) :=
    { toFun := fun t => ⟨((q t).1 : ℂ) / ‖((q t).1 : ℂ)‖, by
        simp [Submonoid.unitSphere, hne t]⟩
      continuous_toFun := (Continuous.div (by fun_prop) (Complex.continuous_ofReal.comp
        (by fun_prop)) fun t =>
          Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne t))).subtype_mk fun t => by
          simp [Submonoid.unitSphere, hne t]
      source' := Circle.ext (by simp [(hend 0 ℓ.source).1])
      target' := Circle.ext (by simp [(hend 1 ℓ.target).1]) }
  let G₁ : I × I → ℂ := fun z =>
    (((1 - (z.1 : ℝ)) * ‖((q z.2).1 : ℂ)‖ + (z.1 : ℝ) / 2 : ℝ) : ℂ) * (γ z.2 : ℂ)
  have hG₁ : ∀ z, 0 < ‖G₁ z‖ ∧ ‖G₁ z‖ ≤ 1 := fun z => by
    have h1 := mem_closedBall_zero_iff.1 (q z.2).1.2
    have h2 := norm_pos_iff.2 (hne z.2)
    simp only [G₁, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by nlinarith [z.1.2.1, z.1.2.2])]
    exact ⟨by nlinarith [z.1.2.1, z.1.2.2], by nlinarith [z.1.2.1, z.1.2.2]⟩
  have hG₂ : ∀ z : I × I, (1 - (z.1 : ℝ)) • ((q z.2).2 : ℂ) ∈ closedBall (0 : ℂ) 1 :=
    fun z => mem_closedBall_zero_iff.2 (by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 z.1.2.2)]
      exact mul_le_one₀ (by linarith [z.1.2.1]) (norm_nonneg _)
        (mem_closedBall_zero_iff.1 (q z.2).2.2))
  have hhom : ℓ.Homotopic (γ.map (h.smallCircle j).continuous) := by
    refine ⟨{
      toFun := fun z => ⟨e j (discPoint _ (hG₁ z).2, ⟨_, hG₂ z⟩),
        (h.handle_mem_offCores_iff j _).2 (norm_pos_iff.1 (hG₁ z).1)⟩
      continuous_toFun := ((e j).continuous.comp ((Continuous.subtype_mk
        (((Complex.continuous_ofReal.comp (by fun_prop))).mul
          (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))) _).prodMk
        (Continuous.subtype_mk (by fun_prop) _))).subtype_mk _
      map_zero_left := fun t => Subtype.ext ((congrArg (e j) (Prod.ext
        (Subtype.ext ?_) (Subtype.ext (by simp)))).trans (hq t))
      map_one_left := fun t => Subtype.ext (congrArg (e j) (Prod.ext
        (Subtype.ext ?_) (Subtype.ext (by simp [discPoint]))))
      prop' := fun s t ht => Subtype.ext ((congrArg (e j) (Prod.ext
        (Subtype.ext ?_) (Subtype.ext ?_))).trans (hq t)) }⟩
    · show G₁ (0, t) = _
      simp only [G₁, Set.Icc.coe_zero, sub_zero, one_mul, zero_div, add_zero]
      exact hγval t
    · show G₁ (1, t) = ((1 / 2 : ℝ) : ℂ) * (γ t : ℂ)
      simp [G₁]
    · have ht' : ℓ t = h.smallCircle j 1 := by
        rcases ht with rfl | ht
        · exact ℓ.source
        · rw [mem_singleton_iff] at ht; rw [ht]; exact ℓ.target
      show G₁ (s, t) = _
      have hγ1 : (γ t : ℂ) = 1 := by
        show ((q t).1 : ℂ) / ‖((q t).1 : ℂ)‖ = 1
        rw [(hend t ht').1]
        norm_num
      simp only [G₁, hγ1, mul_one, (hend t ht').1, Complex.norm_real, Real.norm_eq_abs]
      norm_num
      ring
    · have ht' : ℓ t = h.smallCircle j 1 := by
        rcases ht with rfl | ht
        · exact ℓ.source
        · rw [mem_singleton_iff] at ht; rw [ht]; exact ℓ.target
      simp [(hend t ht').2]
  rw [homFun_eq_of_homotopic ηU fU _ _ hhom]
  obtain ⟨m, hm⟩ := exists_eq_circleClass_zpow (fromPath (Path.Homotopic.Quotient.mk γ))
  have hconj : ∀ l : Path (h.smallCircle j 1) (h.smallCircle j 1),
      fromPath (Path.Homotopic.Quotient.mk (conjLoop ηU l)) =
        fundamentalGroupMulEquivOfPath (ηU (h.smallCircle j 1)).symm
          (fromPath (Path.Homotopic.Quotient.mk l)) := fun l => by
    rw [fundamentalGroupMulEquivOfPath_apply, Path.symm_symm, conjLoop,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans]
  have hk : fU (fundamentalGroupMulEquivOfPath (ηU (h.smallCircle j 1)).symm
      (circleClass (h.smallCircle j))) = 1 :=
    hkill _ ((representsLoop_mulEquivOfPath_iff _).2 (representsLoop_circleClass _))
  refine congrArg op (((congrArg fU (hconj _)).trans ?_))
  change fU (fundamentalGroupMulEquivOfPath (ηU (h.smallCircle j 1)).symm
    (map (h.smallCircle j) _ (fromPath (Path.Homotopic.Quotient.mk γ)))) = 1
  refine (congrArg (fun z => fU (fundamentalGroupMulEquivOfPath (ηU (h.smallCircle j 1)).symm
    (map (h.smallCircle j) _ z))) hm).trans ?_
  exact ((congrArg fU ((congrArg _ (map_zpow (map (h.smallCircle j) _) _ m)).trans
    (map_zpow (fundamentalGroupMulEquivOfPath (ηU (h.smallCircle j 1)).symm) _ m))).trans
    (map_zpow fU _ m)).trans ((congrArg (· ^ m) hk).trans (one_zpow m))

/-- The attaching circles die in the space. -/
theorem killsLoop_comp {G : Type*} [Group G] {b : B} (φ : FundamentalGroup X (i b) →* G) (j : ι) :
    KillsLoop φ (i.comp (att j)) := by
  refine killsLoop_of_nullhomotopic φ ⟨e j (discPoint 0 (by simp), discPoint 0 (by simp)), ⟨{
    toFun := fun p => e j (discPoint (((1 - p.1 : ℝ) : ℂ) * (p.2 : ℂ)) (by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2)]
      linarith [p.1.2.1]), discPoint 0 (by simp))
    continuous_toFun := (e j).continuous.comp ((Continuous.subtype_mk
      ((Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp
        continuous_fst))).mul (continuous_subtype_val.comp continuous_snd)) _).prodMk
      continuous_const)
    map_zero_left := fun a => (h.attach j a _ (by simp [discPoint]) rfl).symm
    map_one_left := fun a => congrArg (e j) (Prod.ext (Subtype.ext (by simp [discPoint])) rfl) }⟩⟩

variable {G : Type*} [Group G] [Finite ι] [PathConnectedSpace B] {b : B}

/-- **Extension over handles.**  A homomorphism from the fundamental group of `B` that kills the
attaching circles extends to the space. -/
theorem exists_monoidHom (f : FundamentalGroup B b →* G) (hkill : ∀ j, KillsLoop f (att j)) :
    ∃ φ : FundamentalGroup X (i b) →* G, φ.comp (map i b) = f := by
  classical
  set U := offCores e
  set V := ⋃ j, openHandle e j
  obtain ⟨H, hH0, hH1, hHB, hHh⟩ := h.exists_deformation
  -- the retraction to `B`
  let r : C(U, B) := ⟨fun x => h.isClosedEmbedding.isEmbedding.toHomeomorph.symm ⟨_, hH1 x⟩,
    h.isClosedEmbedding.isEmbedding.toHomeomorph.symm.continuous.comp
      ((continuous_subtype_val.comp (H.continuous.comp
        (continuous_id.prodMk continuous_const))).subtype_mk _)⟩
  have hir : ∀ x, i (r x) = (H (x, 1) : X) := fun x =>
    congrArg Subtype.val (h.isClosedEmbedding.isEmbedding.toHomeomorph.apply_symm_apply ⟨_, hH1 x⟩)
  let u₀ : U := ⟨i b, h.range_subset_offCores (mem_range_self b)⟩
  have hr0 : r u₀ = b := h.isClosedEmbedding.injective
    ((hir u₀).trans (congrArg Subtype.val (hHB u₀ (mem_range_self b) 1)))
  let fU : FundamentalGroup U u₀ →* G := f.comp (mapOfEq r hr0)
  have hUpc : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.1
    ((isPathConnected_range i.continuous).of_deformation h.range_subset_offCores H hH0 hH1)
  let ηU : ∀ x : U, Path u₀ x := fun x =>
    if hx : u₀ = x then (Path.refl u₀).cast rfl hx.symm else PathConnectedSpace.somePath u₀ x
  -- the cocycle off the cores
  let ΦU : ∀ a c : X, Path a c → Gᵐᵒᵖ := fun a c p =>
    if hp : ∀ t, p t ∈ U then homFun ηU fU _ _ (p.subtypeMk hp) else 1
  have hΦU : ∀ {a c : X} (p : Path a c) (hp : ∀ t, p t ∈ U),
      ΦU a c p = homFun ηU fU _ _ (p.subtypeMk hp) := fun p hp => dif_pos hp
  have hcU : IsCocycleOn U ΦU := by
    refine ⟨fun p q hp hq => ?_, fun p q hp hq hpq => ?_⟩
    · rw [hΦU p hp, hΦU q hq, hΦU _ (Path.trans_mem hp hq), ← homFun_trans,
        Path.subtypeMk_trans]
    · rw [hΦU p hp, hΦU q hq]
      exact homFun_eq_of_homotopic ηU fU _ _ hpq
  have hβkill : ∀ j, KillsLoop fU (h.smallCircle j) := fun j g hg => by
    refine hkill j _ ?_
    have he : r.comp (h.smallCircle j) = att j := by
      refine ContinuousMap.ext fun a => h.isClosedEmbedding.injective ?_
      obtain ⟨hn, he⟩ := hHh (h.smallCircle j a) j _ rfl 1
      rw [ContinuousMap.comp_apply, hir, he]
      refine (h.attach j a _ ?_ rfl).symm
      simp [discPoint, rimPush, Circle.norm_coe]
    exact he ▸ hg.map_of_eq r hr0
  -- the values at the points of the open handles
  let hh : X → Gᵐᵒᵖ := fun x =>
    if hx : x ∈ U ∧ ∃ j, x ∈ openHandle e j then
      ΦU _ _ (h.exists_path_puncturedHandle hx.2.choose hx.1 hx.2.choose_spec).choose
    else 1
  have hK : ∀ j {a c : X} (p : Path a c), (∀ t, p t ∈ U) → (∀ t, p t ∈ openHandle e j) →
      ΦU a c p = (hh a)⁻¹ * hh c := by
    intro j a c p hpU hpj
    have hval : ∀ x, x ∈ U → x ∈ openHandle e j →
        ∃ q : Path (h.smallCircle j 1 : X) x,
          (∀ t, q t ∈ U ∧ q t ∈ openHandle e j) ∧ hh x = ΦU _ _ q := by
      intro x hxU hxj
      have hx : x ∈ U ∧ ∃ k, x ∈ openHandle e k := ⟨hxU, j, hxj⟩
      obtain rfl : hx.2.choose = j := by
        obtain ⟨q, -, hq⟩ := hxj
        obtain ⟨q', -, hq'⟩ := hx.2.choose_spec
        exact h.disjoint _ _ _ _ (hq'.trans hq.symm)
      exact ⟨_, (h.exists_path_puncturedHandle _ hxU hx.2.choose_spec).choose_spec, dif_pos hx⟩
    obtain ⟨qa, hqa, hea⟩ := hval a (p.source ▸ hpU 0) (p.source ▸ hpj 0)
    obtain ⟨qc, hqc, hec⟩ := hval c (p.target ▸ hpU 1) (p.target ▸ hpj 1)
    have hmem := Path.trans_mem (fun t => (hqa t).1)
      (Path.trans_mem hpU (Path.symm_mem fun t => (hqc t).1))
    have h1 : ΦU _ _ (qa.trans (p.trans qc.symm)) = 1 := by
      rw [hΦU _ hmem]
      exact h.homFun_eq_one_of_openHandle ηU fU j (hβkill j) _ fun t =>
        Path.trans_mem (fun s => (hqa s).2)
        (Path.trans_mem hpj (Path.symm_mem fun s => (hqc s).2)) t
    rw [hcU.1 _ _ (fun t => (hqa t).1) (Path.trans_mem hpU (Path.symm_mem fun t => (hqc t).1)),
      hcU.1 _ _ hpU (Path.symm_mem fun t => (hqc t).1),
      hcU.symm _ fun t => (hqc t).1, ← hea, ← hec, ← mul_assoc, mul_inv_eq_one] at h1
    rw [← h1, inv_mul_cancel_left]
  have hV : ∀ {a c : X} (p : Path a c), (∀ t, p t ∈ V) → ∃ j, ∀ t, p t ∈ openHandle e j :=
    fun p hp => h.exists_forall_mem_openHandle p hp
  -- gluing
  let Φ : ∀ a c : X, Path a c → Gᵐᵒᵖ := fun a c p =>
    if ∀ t, p t ∈ U then ΦU a c p else (hh a)⁻¹ * hh c
  have hΦV : ∀ {a c : X} (p : Path a c), (∀ t, p t ∈ V) → Φ a c p = (hh a)⁻¹ * hh c :=
    fun p hp => by
      by_cases hpU : ∀ t, p t ∈ U
      · obtain ⟨j, hj⟩ := hV p hp
        exact (if_pos hpU).trans (hK j p hpU hj)
      · exact if_neg hpU
  obtain ⟨Ψ, hΨ1, hΨ2, hΨ3⟩ := exists_extension h.isOpen_offCores
    (isOpen_iUnion h.isOpen_openHandle) offCores_union
    (Φ := Φ) ⟨fun p q hp hq => by
        exact ((if_pos (Path.trans_mem hp hq)).trans (hcU.1 p q hp hq)).trans
          (congrArg₂ (· * ·) (if_pos hp).symm (if_pos hq).symm),
      fun p q hp hq hpq => by
        exact ((if_pos hp).trans (hcU.2 p q hp hq hpq)).trans (if_pos hq).symm⟩
    ⟨fun p q hp hq => by
        rw [hΦV _ hp, hΦV _ hq, hΦV _ (Path.trans_mem hp hq)]
        group,
      fun p q hp hq _ => by rw [hΦV _ hp, hΦV _ hq]⟩
  let φ : FundamentalGroup X (i b) →* G := MonoidHom.mk'
    (fun c => Quotient.liftOn c (fun l : Path (i b) (i b) => (Ψ _ _ l).unop)
      fun l l' hl => congrArg unop (hΨ3 l l' hl))
    (fun c c' => by
      induction c using Quotient.inductionOn with | _ l =>
      induction c' using Quotient.inductionOn with | _ l' =>
      change (Ψ _ _ (l'.trans l)).unop = (Ψ _ _ l).unop * (Ψ _ _ l').unop
      rw [hΨ2, unop_mul])
  refine ⟨φ, MonoidHom.ext fun c => ?_⟩
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  have hl : ∀ t, l.map i.continuous t ∈ U := fun t => h.range_subset_offCores (mem_range_self _)
  change (Ψ _ _ (l.map i.continuous)).unop = _
  rw [hΨ1 _ (Or.inl hl), show Φ _ _ (l.map i.continuous) = ΦU _ _ (l.map i.continuous) from
    if_pos hl, hΦU _ hl]
  have hη0 : ηU u₀ = Path.refl u₀ := dif_pos rfl
  rw [homFun_loop hη0, unop_op]
  have hri : ∀ y, r ⟨i y, h.range_subset_offCores (mem_range_self y)⟩ = y := fun y =>
    h.isClosedEmbedding.injective
      ((hir _).trans (congrArg Subtype.val (hHB ⟨i y, _⟩ (mem_range_self y) 1)))
  show f (mapOfEq r hr0 _) = f _
  rw [mapOfEq_apply]
  refine congrArg f ?_
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hri (l t)))

/-- **Uniqueness of the extension over handles.** -/
theorem monoidHom_ext {φ φ' : FundamentalGroup X (i b) →* G}
    (heq : φ.comp (map i b) = φ'.comp (map i b)) : φ = φ' := by
  classical
  set U := offCores e
  set V := ⋃ j, openHandle e j
  obtain ⟨H, hH0, hH1, hHB, -⟩ := h.exists_deformation
  have hUpc := (isPathConnected_range i.continuous).of_deformation h.range_subset_offCores H hH0 hH1
  let u₀ : U := ⟨i b, h.range_subset_offCores (mem_range_self b)⟩
  -- the two homomorphisms agree off the cores
  have hU : ∀ g, φ (map ⟨Subtype.val, continuous_subtype_val⟩ u₀ g) =
      φ' (map ⟨Subtype.val, continuous_subtype_val⟩ u₀ g) := by
    intro g
    obtain ⟨g', rfl⟩ := (bijective_map_inclusion_of_deformation h.range_subset_offCores H hH0 hH1
      hHB ⟨i b, mem_range_self b⟩).2 g
    obtain ⟨g'', rfl⟩ := (map_homeomorph_bijective
      h.isClosedEmbedding.isEmbedding.toHomeomorph b).2 g'
    have e1 : map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) u₀
        (map (ContinuousMap.inclusion h.range_subset_offCores) _
          (map (h.isClosedEmbedding.isEmbedding.toHomeomorph : C(B, range i)) b g'')) =
        map i b g'' := by
      obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g''
      rfl
    exact (congrArg φ e1).trans ((DFunLike.congr_fun heq g'').trans (congrArg φ' e1).symm)
  -- paths from the base point: off the cores, or through a fixed point of each handle
  have hbase : ∀ j, ∃ p : Path (i b) (h.smallCircle j 1 : X), ∀ t, p t ∈ U := fun j =>
    let ⟨p, hp⟩ := hUpc.joinedIn _ (h.range_subset_offCores (mem_range_self b)) _
      (h.smallCircle j 1).2
    ⟨p, hp⟩
  choose pb hpb using hbase
  have hin : ∀ x, ∃ p : Path (i b) x, (x ∈ U → ∀ t, p t ∈ U) ∧ (x ∉ U → ∃ j q,
      p = (pb j).trans q ∧ ∀ t, q t ∈ openHandle e j) := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨p, hp⟩ := hUpc.joinedIn _ (h.range_subset_offCores (mem_range_self b)) _ hx
      exact ⟨p, fun _ => hp, fun h' => absurd hx h'⟩
    · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 (not_not.1 hx)
      have hq0 : (q.1 : ℂ) = 0 := hq
      refine ⟨(pb j).trans ⟨⟨fun t => e j (discPoint (((1 - t : ℝ) / 2 : ℝ)) (by
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [t.2.2])]
          linarith [t.2.1]),
          ⟨((t : ℝ) : ℂ) * (q.2 : ℂ), mem_closedBall_zero_iff.2 (by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
            exact mul_le_one₀ t.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 q.2.2))⟩),
          (e j).continuous.comp ((Continuous.subtype_mk (by fun_prop) _).prodMk
            (Continuous.subtype_mk (by fun_prop) _))⟩,
          congrArg (e j) (Prod.ext (Subtype.ext (by simp [discPoint]))
            (Subtype.ext (by simp [discPoint]))),
          congrArg (e j) (Prod.ext (Subtype.ext (by simp [discPoint, hq0]))
            (Subtype.ext (by simp)))⟩, fun h' => absurd h' hx, fun _ => ⟨j, _, rfl, fun t =>
            ⟨_, ?_, rfl⟩⟩⟩
      show ‖((((1 - t : ℝ) / 2 : ℝ)) : ℂ)‖ < 1
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [t.2.2])]
      linarith [t.2.1]
  choose η hηU hηcore using hin
  have hη0 : ∀ l : Path (i b) (i b), (∀ t, l t ∈ U) →
      φ (fromPath (Path.Homotopic.Quotient.mk l)) = φ' (fromPath (Path.Homotopic.Quotient.mk l)) :=
    fun l hl => hU (fromPath (Path.Homotopic.Quotient.mk (l.subtypeMk hl)))
  have hpU : ∀ {a c : X} (p : Path a c), (∀ t, p t ∈ U) →
      homFun η φ _ _ p = homFun η φ' _ _ p := fun p hp => by
    refine congrArg op (hη0 _ (conjLoop_mem (fun x hx => hηU x hx) hp))
  -- both have the same values
  have hall : ∀ {a c : X} (p : Path a c), homFun η φ _ _ p = homFun η φ' _ _ p := by
    intro a c p
    refine extension_unique h.isOpen_offCores (isOpen_iUnion h.isOpen_openHandle) offCores_union
      (homFun_trans η φ) (homFun_eq_of_homotopic η φ) (homFun_trans η φ')
      (homFun_eq_of_homotopic η φ') (fun {a c} p hp => ?_) p
    rcases hp with hp | hp
    · exact hpU p hp
    obtain ⟨j, hj⟩ := h.exists_forall_mem_openHandle p hp
    -- the point of the handle off the core, and paths to the ends
    set c₀ := (h.smallCircle j 1 : X)
    have hto : ∀ x ∈ openHandle e j, ∃ q : Path c₀ x, (∀ t, q t ∈ openHandle e j) ∧
        homFun η φ _ _ q = homFun η φ' _ _ q := by
      intro x hx
      by_cases hxU : x ∈ U
      · obtain ⟨q, hqm⟩ : ∃ q : Path c₀ x, ∀ t, q t ∈ U ∧ q t ∈ openHandle e j :=
          h.exists_path_puncturedHandle j hxU hx
        exact ⟨q, fun t => (hqm t).2, hpU q fun t => (hqm t).1⟩
      · obtain ⟨k, q, he, hq⟩ := hηcore x hxU
        obtain rfl : k = j := by
          obtain ⟨q₁, -, e₁⟩ := hx
          obtain ⟨q₂, -, e₂⟩ := q.target ▸ hq 1
          exact h.disjoint _ _ _ _ (e₂.trans e₁.symm)
        refine ⟨q, hq, congrArg op ?_⟩
        have hc₀ : c₀ ∈ U := (h.smallCircle k 1).2
        have hl : (conjLoop η q).Homotopic ((η c₀).trans (pb k).symm) := by
          rw [conjLoop, he, Path.trans_symm]
          refine Path.Homotopic.Quotient.eq.1 ?_
          simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
          rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk q),
            Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
        rw [Path.Homotopic.Quotient.eq.2 hl]
        exact hη0 _ (Path.trans_mem (hηU _ hc₀) (Path.symm_mem (hpb k)))
    obtain ⟨qa, hqa, ea⟩ := hto a (p.source ▸ hj 0)
    obtain ⟨qc, hqc, ec⟩ := hto c (p.target ▸ hj 1)
    have hhom : (qa.trans p).Homotopic qc :=
      h.homotopic_of_openHandle j _ _ (Path.trans_mem hqa hj) hqc
    have e1 := homFun_trans η φ qa p
    have e2 := homFun_trans η φ' qa p
    rw [homFun_eq_of_homotopic η φ _ _ hhom, ec] at e1
    rw [homFun_eq_of_homotopic η φ' _ _ hhom, ea.symm] at e2
    exact mul_left_cancel (e1.symm.trans e2)
  refine MonoidHom.ext fun g => ?_
  obtain ⟨l, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  -- the loop conjugated by a loop off the cores
  have h1 := congrArg unop (hall l)
  have hib : i b ∈ U := h.range_subset_offCores (mem_range_self b)
  have hs := hη0 (η (i b)) (hηU _ hib)
  simp only [homFun, conjLoop, unop_op, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm] at h1
  change φ ((fromPath (Path.Homotopic.Quotient.mk (η (i b))))⁻¹ *
      fromPath (Path.Homotopic.Quotient.mk l) * fromPath (Path.Homotopic.Quotient.mk (η (i b)))) =
    φ' ((fromPath (Path.Homotopic.Quotient.mk (η (i b))))⁻¹ *
      fromPath (Path.Homotopic.Quotient.mk l) *
        fromPath (Path.Homotopic.Quotient.mk (η (i b)))) at h1
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hs] at h1
  exact mul_left_cancel (mul_right_cancel h1)

end IsHandleUnion

end FundamentalGroup

end
