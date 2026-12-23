/-
The cycle of group elements that a triangulated closed surface gives.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SquareSummable.Triangles
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-!
# The cycle of a triangulated surface

A group acts freely on the vertices of an oriented surface, with finitely many triangles up to the
group.  The subgroup that keeps a part of the surface then carries a two-cycle, a finite combination
of pairs of elements.  On functions with square summable differences the pairing of the cycle,
summed over a union of cosets, is the total area over the translates of the part.

## Main definitions

* `UniversalPairing.IsFreeSurface X P S L`: the surface with its part `S` and the subgroup `L`.

## Main results

* `UniversalPairing.IsFreeSurface.exists_cycle`
-/

noncomputable section

open scoped Pointwise

namespace UniversalPairing

variable {X F : Type*} [Group X] [MulAction X F]

/-- A surface on whose vertices a group acts freely, with finitely many triangles up to the group,
and a part `S` of it whose translates are disjoint from it or given by an element of `L`. -/
structure IsFreeSurface (P : F → F → F → Prop) (S : Set F) (L : Subgroup X) : Prop
    extends IsOrientedSurface P where
  /-- The group keeps the triangles and their orientation. -/
  smul : ∀ (g : X) {a b c}, P a b c → P (g • a) (g • b) (g • c)
  /-- Only the identity fixes a vertex. -/
  free : ∀ (g : X) (u : F), g • u = u → g = 1
  /-- There are finitely many triangles up to the group. -/
  finite : ∃ E : Set (F × F × F), E.Finite ∧ ∀ a b c, P a b c → ∃ g : X, (g • a, g • b, g • c) ∈ E
  /-- The part `S` is made of whole components. -/
  mem_of_mem : ∀ {a b c}, P a b c → a ∈ S → b ∈ S
  /-- A translate of the part that meets it belongs to the subgroup. -/
  smul_mem_iff : ∀ (g : X), ∀ s ∈ S, (g • s ∈ S ↔ g ∈ L)

namespace IsFreeSurface

variable {P : F → F → F → Prop} {S : Set F} {L : Subgroup X} (h : IsFreeSurface P S L)
include h

/-- There is an equivariant map from the vertices to the group that takes the part to the
subgroup. -/
theorem exists_label : ∃ M : F → X, (∀ g u, M (g • u) = g * M u) ∧ ∀ s ∈ S, M s ∈ L := by
  classical
  let r : MulAction.orbitRel.Quotient X F → F := fun q =>
    if hq : ∃ s ∈ S, Quotient.mk'' s = q then hq.choose else Quotient.out q
  have hr : ∀ q, Quotient.mk'' (r q) = q := fun q => by
    by_cases hq : ∃ s ∈ S, Quotient.mk'' s = q
    · simp only [r, dif_pos hq]
      exact hq.choose_spec.2
    · simp only [r, dif_neg hq]
      exact Quotient.out_eq' q
  have hex : ∀ u : F, ∃ g : X, g • r (Quotient.mk'' u) = u := fun u =>
    MulAction.orbitRel_apply.1 (Quotient.eq''.1 (hr (Quotient.mk'' u)).symm)
  choose M hM using hex
  have hq : ∀ (g : X) (u : F), (Quotient.mk'' (g • u) : MulAction.orbitRel.Quotient X F) =
      Quotient.mk'' u := fun g u => Quotient.eq''.2 (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)
  refine ⟨M, fun g u => ?_, fun s hs => ?_⟩
  · refine mul_inv_eq_one.1 (h.free _ (g • u) ?_)
    have h1 := hM (g • u)
    rw [hq] at h1
    have h2 : r (Quotient.mk'' u) = (g * M u)⁻¹ • g • u := by
      rw [eq_inv_smul_iff, mul_smul, hM]
    rw [h2] at h1
    rwa [mul_smul]
  · refine (h.smul_mem_iff _ (r (Quotient.mk'' s)) ?_).1 ((hM s).symm ▸ hs)
    have hs' : ∃ t ∈ S, (Quotient.mk'' t : MulAction.orbitRel.Quotient X F) = Quotient.mk'' s :=
      ⟨s, hs, rfl⟩
    simp only [r, dif_pos hs']
    exact hs'.choose_spec.1

/-- A translate of a triangle. -/
def move (g : X) (t : Triangle P) : Triangle P :=
  ⟨(g • t.1.1, g • t.1.2.1, g • t.1.2.2), h.smul g t.2⟩

/-- The vertices of a translate. -/
theorem coe_move (g : X) (t : Triangle P) :
    (h.move g t).1 = (g • t.1.1, g • t.1.2.1, g • t.1.2.2) := rfl

/-- Translations compose. -/
theorem move_move (g g' : X) (t : Triangle P) : h.move g (h.move g' t) = h.move (g * g') t :=
  Subtype.ext (by simp only [coe_move, mul_smul])

/-- The identity moves nothing. -/
theorem move_one (t : Triangle P) : h.move 1 t = t :=
  Subtype.ext (by simp only [coe_move, one_smul])

/-- Translations are injective. -/
theorem move_injective (g : X) : Function.Injective (h.move g) := fun t t' e => by
  simpa only [move_move, inv_mul_cancel, move_one] using congrArg (h.move g⁻¹) e

/-- The triangle across a side moves with the triangle. -/
theorem across_move (g : X) (t : Triangle P) : h.across (h.move g t) = h.move g (h.across t) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
  exact ((h.existsUnique (h.move g t).2).choose_spec.2 _
    (h.smul g (h.existsUnique t.2).choose_spec.1)).symm

omit h in
variable (P S) in
/-- The triangles of the part whose first vertex has the identity as its label. -/
abbrev Base (M : F → X) : Type _ := {t : Triangle P // t.1.1 ∈ S ∧ M t.1.1 = 1}

variable {M : F → X} (hM : ∀ g u, M (g • u) = g * M u) (hS : ∀ s ∈ S, M s ∈ L)
include hM

/-- There are finitely many of them. -/
theorem finite_base : Finite (Base P S M) := by
  obtain ⟨E, hE, hE'⟩ := h.finite
  choose! g hg using fun t : Triangle P => hE' _ _ _ t.2
  have : Finite E := hE
  refine Finite.of_injective (fun t : Base P S M => (⟨_, hg t.1⟩ : E)) fun t t' e => ?_
  have e' : h.move (g t.1) t.1 = h.move (g t'.1) t'.1 :=
    Subtype.ext (congrArg (fun x : E => x.1) e)
  have hgg : g t.1 = g t'.1 := by
    have := congrArg (fun s : Triangle P => M s.1.1) e'
    simpa only [coe_move, hM, t.2.2, t'.2.2, mul_one] using this
  exact Subtype.ext (h.move_injective (g t'.1) (hgg ▸ e'))

include hS

/-- An invariant function of triangles has the same sum after an equivariant permutation. -/
theorem sum_base_comp [Fintype (Base P S M)] (ρ : Triangle P ≃ Triangle P)
    (hρ : ∀ g t, ρ (h.move g t) = h.move g (ρ t)) (hρS : ∀ t, t.1.1 ∈ S → (ρ t).1.1 ∈ S)
    (e : Triangle P → ℝ) (he : ∀ g t, e (h.move g t) = e t) :
    ∑ t : Base P S M, e (ρ t.1) = ∑ t : Base P S M, e t.1 := by
  let i : Base P S M → Base P S M := fun t => ⟨h.move (M (ρ t.1).1.1)⁻¹ (ρ t.1),
    (h.smul_mem_iff _ _ (hρS _ t.2.1)).2 (L.inv_mem (hS _ (hρS _ t.2.1))), by
      rw [coe_move, hM, inv_mul_cancel]⟩
  have hi : Function.Injective i := fun t t' ht => by
    have h1 : h.move (M (ρ t.1).1.1)⁻¹ t.1 = h.move (M (ρ t'.1).1.1)⁻¹ t'.1 :=
      ρ.injective (by rw [hρ, hρ]; exact congrArg Subtype.val ht)
    have h2 : (M (ρ t.1).1.1)⁻¹ = (M (ρ t'.1).1.1)⁻¹ := by
      have := congrArg (fun s : Triangle P => M s.1.1) h1
      simpa only [coe_move, hM, t.2.2, t'.2.2, mul_one] using this
    exact Subtype.ext (h.move_injective _ (h2 ▸ h1))
  rw [← (Finite.injective_iff_bijective.1 hi).sum_comp fun t : Base P S M => e t.1]
  exact Finset.sum_congr rfl fun t _ => (he _ _).symm

/-- An invariant function of oriented sides has the same sum over all sides of the triangles. -/
theorem sum_sides [Fintype (Base P S M)] (e : F → F → ℝ)
    (he : ∀ (g : X) u v, e (g • u) (g • v) = e u v) :
    ∑ t : Base P S M, (e t.1.1.2.1 t.1.1.2.2 - e t.1.1.1 t.1.1.2.2 + e t.1.1.1 t.1.1.2.1 -
      (e t.1.1.2.2 t.1.1.2.1 - e t.1.1.1 t.1.1.2.1 + e t.1.1.1 t.1.1.2.2)) = 0 := by
  have key := fun ρ hρ hρS => h.sum_base_comp hM hS ρ hρ hρS (fun t => e t.1.1 t.1.2.1)
    fun g t => he g _ _
  have h1 := key h.rotation (fun _ _ => rfl) fun t => h.mem_of_mem t.2
  have h2 := key (h.rotation.trans h.involutive_across.toPerm)
    (fun g t => h.across_move g (h.rotation t))
    fun t ht => h.mem_of_mem (h.rotate t.2) (h.mem_of_mem t.2 ht)
  have h3 := key h.turn (fun g t => h.across_move g (h.rotation (h.rotation t))) fun _ => id
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have e1 : ∑ t : Base P S M, e t.1.1.2.1 t.1.1.2.2 = ∑ t : Base P S M, e t.1.1.1 t.1.1.2.1 := h1
  have e2 : ∑ t : Base P S M, e t.1.1.2.2 t.1.1.2.1 = ∑ t : Base P S M, e t.1.1.1 t.1.1.2.1 := h2
  have e3 : ∑ t : Base P S M, e t.1.1.1 t.1.1.2.2 = ∑ t : Base P S M, e t.1.1.1 t.1.1.2.1 := h3
  rw [e1, e2, e3]
  ring

omit hM hS in
/-- The translates of the part are made of whole components. -/
theorem mem_smul_of_mem {T : Set X} {u v w : F} (huvw : P u v w) (hu : u ∈ T • S) :
    v ∈ T • S := by
  obtain ⟨x, hx, s, hs, rfl⟩ := hu
  refine ⟨x, hx, x⁻¹ • v, h.mem_of_mem (h.smul x⁻¹ huvw) ?_, smul_inv_smul x v⟩
  rwa [inv_smul_smul]

variable {T : Set X} (hT : ∀ x ∈ T, ∀ l ∈ L, x * l ∈ T)
include hT

/-- The label of a vertex of the translates. -/
theorem label_mem {u : F} (hu : u ∈ T • S) : M u ∈ T ∧ (M u)⁻¹ • u ∈ S := by
  obtain ⟨x, hx, s, hs, rfl⟩ := hu
  refine ⟨hM x s ▸ hT x hx _ (hS s hs), ?_⟩
  show (M (x • s))⁻¹ • x • s ∈ S
  rw [hM, mul_inv_rev, mul_smul, inv_smul_smul]
  exact (h.smul_mem_iff _ s hs).2 (L.inv_mem (hS s hs))

/-- The triangles of the translates of the part are the translates of finitely many triangles. -/
def translates : T × Base P S M ≃ Triangle fun u v w => P u v w ∧ u ∈ T • S where
  toFun p := ⟨(h.move p.1 p.2.1).1, (h.move p.1 p.2.1).2, p.1.1, p.1.2, _, p.2.2.1, rfl⟩
  invFun t := (⟨M t.1.1, (h.label_mem hM hS hT t.2.2).1⟩, ⟨h.move (M t.1.1)⁻¹ ⟨t.1, t.2.1⟩,
    (h.label_mem hM hS hT t.2.2).2, by rw [coe_move, hM, inv_mul_cancel]⟩)
  left_inv p := by
    have hp : M ((p.1 : X) • p.2.1.1.1) = p.1 := by rw [hM, p.2.2.2, mul_one]
    refine Prod.ext (Subtype.ext hp) (Subtype.ext ?_)
    show h.move (M ((p.1 : X) • p.2.1.1.1))⁻¹ (h.move p.1 p.2.1) = p.2.1
    rw [hp, move_move, inv_mul_cancel, move_one]
  right_inv t := Subtype.ext (congrArg (fun s : Triangle P => s.1)
    (show h.move (M t.1.1) (h.move (M t.1.1)⁻¹ ⟨t.1, t.2.1⟩) = ⟨t.1, t.2.1⟩ by
      rw [move_move, mul_inv_cancel, move_one]))

/-- A sum over the triangles of the translates is one over `T`. -/
theorem hasSum_translates [Fintype (Base P S M)] {e : F × F × F → ℝ} {A : ℝ}
    (he : HasSum (fun t : Triangle fun u v w => P u v w ∧ u ∈ T • S => e t.1) A) :
    HasSum (fun x : T => ∑ t : Base P S M, e (h.move x t.1).1) A :=
  ((h.translates hM hS hT).hasSum_iff.2 he).prod_fiberwise fun _ => hasSum_fintype _

/-- A function is summable over the triangles of the translates if it is so over the translates of
each triangle. -/
theorem summable_translates {e : F × F × F → ℝ} (h0 : ∀ t, 0 ≤ e t)
    (he : ∀ t : Base P S M, Summable fun x : X => e (h.move x t.1).1) :
    Summable fun t : Triangle fun u v w => P u v w ∧ u ∈ T • S => e t.1 := by
  have := h.finite_base hM
  refine (h.translates hM hS hT).summable_iff.1 ((Equiv.prodComm _ _).summable_iff.1 ?_)
  refine (summable_prod_of_nonneg fun _ => h0 _).2 ⟨fun t => ?_, .of_finite⟩
  exact (he t).comp_injective Subtype.val_injective

/-- A function with square summable differences has square summable differences along the sides,
as has its value at the labels, and the two functions differ by a square summable one. -/
theorem summable_sides {k : F → ℝ} (hk : ∀ u v, Summable fun x : X => (k (x • u) - k (x • v)) ^ 2)
    (b : F) :
    (Summable fun t : Triangle fun u v w => P u v w ∧ u ∈ T • S => (k t.1.2.1 - k t.1.1) ^ 2) ∧
    (Summable fun t : Triangle fun u v w => P u v w ∧ u ∈ T • S =>
      (k (M t.1.2.1 • b) - k (M t.1.1 • b)) ^ 2) ∧
    Summable fun t : Triangle fun u v w => P u v w ∧ u ∈ T • S =>
      (k t.1.1 - k (M t.1.1 • b)) ^ 2 := by
  have h1 : ∀ (x : X) (t : Base P S M), M (x • t.1.1.1) = x := fun x t => by
    rw [hM, t.2.2, mul_one]
  refine ⟨h.summable_translates hM hS hT (e := fun t => (k t.2.1 - k t.1) ^ 2)
      (fun _ => sq_nonneg _) fun t => hk _ _,
    h.summable_translates hM hS hT (e := fun t => (k (M t.2.1 • b) - k (M t.1 • b)) ^ 2)
      (fun _ => sq_nonneg _) fun t => (hk (M t.1.1.2.1 • b) b).congr fun x => ?_,
    h.summable_translates hM hS hT (e := fun t => (k t.1 - k (M t.1 • b)) ^ 2)
      (fun _ => sq_nonneg _) fun t => (hk t.1.1.1 b).congr fun x => ?_⟩
  · simp only [coe_move, h1]
    rw [hM, mul_smul]
  · simp only [coe_move, h1]

omit hM hS in
/-- Functions with square summable differences have summable areas on the translates. -/
theorem summable_area_translates {f g : F → ℝ}
    (hf : ∀ u v, Summable fun x : X => (f (x • u) - f (x • v)) ^ 2)
    (hg : ∀ u v, Summable fun x : X => (g (x • u) - g (x • v)) ^ 2) :
    Summable fun t : Triangle fun u v w => P u v w ∧ u ∈ T • S => area f g t.1 := by
  rcases isEmpty_or_nonempty (Triangle fun u v w => P u v w ∧ u ∈ T • S) with _ | ⟨⟨t, _⟩⟩
  · exact summable_empty
  obtain ⟨M, hM, hS⟩ := h.exists_label
  exact summable_area (h.toIsOrientedSurface.restrict (V := T • S) h.mem_smul_of_mem)
    (h.summable_sides hM hS hT hf t.1).1 (h.summable_sides hM hS hT hg t.1).1

omit hM hS hT in
/-- **The cycle of a part of the surface.**  The subgroup of the part carries a two-cycle `c` such
that, for functions on the vertices with square summable differences and a union `T` of cosets,
the pairing of the cycle summed over `T` is the area of the translates of the part by `T`. -/
theorem exists_cycle : ∃ c : L × L →₀ ℝ,
    (∀ φ : L → ℝ, Finsupp.linearCombination ℝ (fun p => φ p.1 + φ p.2 - φ (p.1 * p.2)) c = 0) ∧
    ∀ (b : F) (f g : F → ℝ), (∀ u v, Summable fun x : X => (f (x • u) - f (x • v)) ^ 2) →
      (∀ u v, Summable fun x : X => (g (x • u) - g (x • v)) ^ 2) →
      ∀ T : Set X, (∀ x ∈ T, ∀ l ∈ L, x * l ∈ T) →
        Finsupp.linearCombination ℝ (fun p : L × L => ∑' x : T,
            (f ((x * p.1 : X) • b) - f ((x : X) • b)) *
              (g ((x * p.1 * p.2 : X) • b) - g ((x * p.1 : X) • b))) c =
          (∑' t : Triangle fun u v w => P u v w ∧ u ∈ T • S, area f g t.1) / 6 := by
  classical
  obtain ⟨M, hM, hS⟩ := h.exists_label
  have := h.finite_base hM
  have := Fintype.ofFinite (Base P S M)
  let m : F → L := fun u => if hu : M u ∈ L then ⟨M u, hu⟩ else 1
  have hm : ∀ s ∈ S, (m s : X) = M s := fun s hs => by simp only [m, dif_pos (hS s hs)]
  let c : L × L →₀ ℝ := ∑ t : Base P S M, ((6 : ℝ)⁻¹ •
    (Finsupp.single (m t.1.1.2.1, (m t.1.1.2.1)⁻¹ * m t.1.1.2.2) 1 -
      Finsupp.single (m t.1.1.2.2, (m t.1.1.2.2)⁻¹ * m t.1.1.2.1) 1))
  have hc : ∀ ψ : L × L → ℝ, Finsupp.linearCombination ℝ ψ c = ∑ t : Base P S M, (6 : ℝ)⁻¹ *
      (ψ (m t.1.1.2.1, (m t.1.1.2.1)⁻¹ * m t.1.1.2.2) -
        ψ (m t.1.1.2.2, (m t.1.1.2.2)⁻¹ * m t.1.1.2.1)) := fun ψ => by
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single,
      one_smul, one_smul, smul_eq_mul]
  have hb : ∀ t : Base P S M, t.1.1.2.1 ∈ S := fun t => h.mem_of_mem t.1.2 t.2.1
  have hb' : ∀ t : Base P S M, t.1.1.2.2 ∈ S := fun t => h.mem_of_mem (h.rotate t.1.2) (hb t)
  refine ⟨c, fun φ => ?_, fun b f g hf hg T hT => ?_⟩
  · let φ' : X → ℝ := fun x => if hx : x ∈ L then φ ⟨x, hx⟩ else 0
    have hφ : ∀ l : L, φ l = φ' l := fun l => by simp only [φ', dif_pos l.2]
    rw [hc, ← Finset.mul_sum]
    refine mul_eq_zero_of_right _ ((Finset.sum_congr rfl fun t _ => ?_).trans (h.sum_sides hM hS
      (fun u v => φ' ((M u)⁻¹ * M v)) fun x u v => by
        rw [hM, hM, mul_inv_rev, mul_assoc, inv_mul_cancel_left]))
    simp only [hφ, mul_inv_cancel_left, Subgroup.coe_mul, Subgroup.coe_inv, hm _ (hb t),
      hm _ (hb' t), t.2.2, inv_one, one_mul]
    ring
  · obtain ⟨hf1, hf2, hf3⟩ := h.summable_sides hM hS hT hf b
    obtain ⟨hg1, hg2, hg3⟩ := h.summable_sides hM hS hT hg b
    have hP' := h.toIsOrientedSurface.restrict (V := T • S) h.mem_smul_of_mem
    let f' : F → ℝ := fun u => f (M u • b)
    let g' : F → ℝ := fun u => g (M u • b)
    rw [tsum_area_congr (f' := f') (g' := g') hP' hf3 hg3 hf2 hg2 hg1]
    have hsum := (h.hasSum_translates hM hS hT (e := fun t => (f' t.2.1 - f' t.1) *
      (g' t.2.2 - g' t.2.1) - (f' t.2.2 - f' t.1) * (g' t.2.1 - g' t.2.2))
      (hasSum_pairing hP' hf2 hg2)).div_const 6
    -- the sum over `T` of the pairings
    have hpair : ∀ p : L × L, Summable fun x : T =>
        (f ((x * p.1 : X) • b) - f ((x : X) • b)) *
          (g ((x * p.1 * p.2 : X) • b) - g ((x * p.1 : X) • b)) := fun p => by
      have h1 := (hf ((p.1 : X) • b) b).comp_injective (Subtype.val_injective (p := (· ∈ T)))
      have h2 := (hg ((p.1 * p.2 : X) • b) ((p.1 : X) • b)).comp_injective
        (Subtype.val_injective (p := (· ∈ T)))
      simp only [Function.comp_def, ← mul_smul, ← mul_assoc] at h1 h2
      exact summable_mul_of_sq h1 h2
    refine HasSum.unique (f := fun x : T => Finsupp.linearCombination ℝ (fun p : L × L =>
      (f ((x * p.1 : X) • b) - f ((x : X) • b)) *
        (g ((x * p.1 * p.2 : X) • b) - g ((x * p.1 : X) • b))) c) ?_ (hsum.congr_fun fun x => ?_)
    · simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
      exact hasSum_sum fun p _ => (hpair p).hasSum.mul_left (c p)
    · rw [hc, div_eq_inv_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [coe_move, f', g', hM, t.2.2, mul_one, Subgroup.coe_mul, Subgroup.coe_inv,
        hm _ (hb t), hm _ (hb' t), mul_assoc, mul_inv_cancel_left]

end IsFreeSurface

end UniversalPairing
