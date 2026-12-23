/-
The corner rule of a generated nondegenerate tower along a walk rule.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Engine.Exchange
import Mathlib.Algebra.BigOperators.Field

/-!
# The corner rule of a tower

By induction on the level, a generated nondegenerate tower with the parameters of a walk rule has,
at each level, idempotents of the vertices with the branching of the walk rule: the idempotent of a
vertex that already occurs two levels below comes from it by a cup over a cap, that of a new vertex
is a spectral idempotent of the Jucys–Murphy element on a Hecke part.

## Main results

* `TubaWenzl.Tower.exists_cornerRule`: the corner rule.
-/

open Filter

namespace TubaWenzl

universe u v

variable {k : Type u} [Field k] {P : Param k} {A : ℕ → Type v} [∀ n, Ring (A n)]
  [∀ n, Algebra k (A n)]

namespace WalkRule

variable {Γ : WalkRule P}

/-- A vertex has a neighbour. -/
theorem nbr_nonempty (a : Γ.V) : (Γ.nbr a).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hs := Γ.sum_D a
  rw [h, Finset.sum_empty] at hs
  exact mul_ne_zero P.d_ne (Γ.D_ne a) hs.symm

/-- A vertex of a level above the bottom has a neighbour one level below. -/
theorem AtLevel.exists_pred {n : ℕ} {b : Γ.V} (h : Γ.AtLevel (n + 1) b) :
    ∃ a, Γ.AtLevel n a ∧ b ∈ Γ.nbr a := by
  obtain ⟨hle, hpar⟩ := h
  by_cases hd : Γ.deg b = 0
  · obtain ⟨a, ha⟩ := nbr_nonempty b
    refine ⟨a, ⟨?_, ?_⟩, Γ.mem_nbr_symm ha⟩ <;>
      rcases Γ.deg_nbr ha with h' | h' <;> omega
  · obtain ⟨a, ha, h'⟩ := Γ.exists_lower (a := b) fun e => hd (by rw [e, Γ.deg_root])
    exact ⟨a, ⟨by omega, by omega⟩, Γ.mem_nbr_symm ha⟩

/-- Only one vertex occurs on one strand. -/
theorem AtLevel.eq_of_one {a b : Γ.V} (ha : Γ.AtLevel 1 a) (hb : Γ.AtLevel 1 b) : a = b := by
  obtain ⟨a₀, h0, ha'⟩ := ha.exists_pred
  obtain ⟨b₀, h0', hb'⟩ := hb.exists_pred
  rw [h0.eq_root] at ha'
  rw [h0'.eq_root] at hb'
  have hdeg : ∀ {x}, x ∈ Γ.nbr Γ.root → Γ.deg x = Γ.deg Γ.root + 1 := fun hx => by
    have := Γ.deg_root
    rcases Γ.deg_nbr hx with h | h <;> omega
  exact Γ.val_injOn ha' hb' (hdeg ha') (hdeg hb') (by rw [Γ.val_root ha', Γ.val_root hb'])

/-- The generating function at the root. -/
theorem gen_root (u : k) : Γ.gen Γ.root u = P.d / u := by
  rw [gen, Finset.sum_congr rfl fun c hc => by rw [Γ.D_root, one_mul, Γ.val_root hc, sub_zero],
    ← Finset.sum_div, Γ.sum_D, Γ.D_root, mul_one]

end WalkRule

namespace Tower

variable {T : Tower P A} {Γ : WalkRule P}

/-- The expectation of the resolvent, seen one strand higher, on an element under a vertex. -/
theorem cond_gen_edge [CharZero k] {n : ℕ} [Module.Finite k (A (n + 1))] {x : A (n + 1)}
    {a b : Γ.V} (hb : b ∈ Γ.nbr a) (hx : T.jm n * x = Γ.val a b • x) {p : A n}
    (hpx : T.incl n p * x = x)
    (hgen : ∀ᶠ u : k in cofinite, ∀ R : A (n + 1), R * (u • 1 - T.jm n) = 1 →
      (u • 1 - T.jm n) * R = 1 → T.cond n R * p = Γ.gen a u • p) :
    ∀ᶠ u : k in cofinite, ∀ R : A (n + 2), R * (u • 1 - T.jm (n + 1)) = 1 →
      (u • 1 - T.jm (n + 1)) * R = 1 → T.cond (n + 1) R * x = Γ.gen b u • x := by
  have h := T.eventually_cond_gen n (f := Γ.gen a) (Γ.one_add_ne hb) hx
    (hgen.mono fun u hu R h1 h2 => by
      conv_lhs => rw [← hpx]
      rw [← mul_assoc, ← map_mul, hu R h1 h2, map_smul, smul_mul_assoc, hpx])
  filter_upwards [h, Γ.recursion hb] with u hu hrec R h1 h2
  rw [hu R h1 h2]
  congr 1
  rw [WalkRule.gen, WalkRule.gen, ← hrec, add_sub_cancel_right]

namespace Branching

variable {n : ℕ} {C : T.Corners Γ n} {C' : T.Corners Γ (n + 1)} (B : Branching C C')

omit B in
/-- The idempotent two levels up commutes. -/
theorem low_eq (ν : Γ.V) :
    low C ν = P.d⁻¹ • (T.incl (n + 1) (T.incl n (C.unit ν)) * T.e n) := by
  rw [low, (T.commute_e n _).eq]

omit B in
/-- The trace of an idempotent two levels up. -/
theorem trace_low {ν : Γ.V} (hν : Γ.AtLevel n ν) :
    T.trace (n + 2) (low C ν) = algebraMap k (A 0) (Γ.D ν) := by
  show T.trace (n + 1) (T.cond (n + 1) (low C ν)) = _
  rw [low, map_smul, T.cond_mul_right, T.cond_e, one_mul, map_smul]
  show P.d⁻¹ • T.trace n (T.cond n _) = _
  rw [T.cond_incl, map_smul, smul_smul, inv_mul_cancel₀ P.d_ne, one_smul, C.trace_unit hν]

open Classical in
/-- The vertex below a new vertex used for its idempotent. -/
noncomputable def pred (Γ : WalkRule P) (n : ℕ) (b : Γ.V) : Γ.V :=
  if h : Γ.AtLevel (n + 2) b then Classical.choose h.exists_pred else b

/-- The vertex used below a vertex occurs one level lower and has it as a neighbour. -/
theorem pred_spec {b : Γ.V} (h : Γ.AtLevel (n + 2) b) :
    Γ.AtLevel (n + 1) (pred Γ n b) ∧ b ∈ Γ.nbr (pred Γ n b) := by
  classical
  rw [pred, dif_pos h]
  exact Classical.choose_spec h.exists_pred

open Classical in
/-- The idempotent of a vertex at the level `n + 2`. -/
noncomputable def nextUnit (b : Γ.V) : A (n + 2) :=
  if Γ.AtLevel n b then low C b else B.upper (pred Γ n b) b

variable [CharZero k] (hgen : T.IsGenerated) (hnd : T.IsNondegenerate)
include hgen hnd

/-- An edge from the level `n + 1` to the level `n + 2`, with its piece of the vertex below. -/
theorem exists_edge {a b : Γ.V} (ha : Γ.AtLevel (n + 1) a) (hb : b ∈ Γ.nbr a) :
    ∃ u v : A (n + 2), v * u = B.nextUnit b ∧ T.incl (n + 1) (C'.unit a) * u = u ∧
      u * B.nextUnit b = u ∧ B.nextUnit b * v = v ∧ v * T.incl (n + 1) (C'.unit a) = v ∧
      T.jm (n + 1) * u = Γ.val a b • u ∧ v * T.jm (n + 1) = Γ.val a b • v ∧
      (Γ.AtLevel n b → u * v = B.range a b) ∧ (¬Γ.AtLevel n b → u * v = B.upper a b) := by
  classical
  by_cases hl : Γ.AtLevel n b
  · have hmem : b ∈ lowNbr Γ n a := mem_lowNbr.2 ⟨hb, hl⟩
    obtain ⟨e1, e2, e3, e4, e5⟩ := B.low_edge hnd hmem
    obtain ⟨e6, e7⟩ := B.jm_mul_lowU hgen hnd hmem
    refine ⟨B.lowU a b, B.lowV a b, ?_⟩
    rw [nextUnit, if_pos hl]
    exact ⟨e1, e4, e2, e3, e5, e6, e7, fun _ => rfl, fun h => absurd hl h⟩
  obtain ⟨p1, p2⟩ := pred_spec (n := n) (ha.succ hb)
  have hu : b ∈ upNbr Γ n a := mem_upNbr.2 ⟨hb, hl⟩
  have hu' : b ∈ upNbr Γ n (pred Γ n b) := mem_upNbr.2 ⟨p2, hl⟩
  obtain ⟨x, y, e1, e2, e3, e4, e5, e6⟩ := B.exists_upper_pair hgen hnd ha p1 hu hu'
  obtain ⟨f1, f2, -, -⟩ := B.unit_mul_upper hgen hnd ha b
  obtain ⟨f3, f4⟩ := B.jm_mul_upper hgen hnd ha hu
  refine ⟨x, y, ?_⟩
  rw [nextUnit, if_neg hl]
  refine ⟨e1, ?_, e4, e5, ?_, ?_, ?_, fun h => absurd h hl, fun _ => e2⟩
  · rw [← e3, ← mul_assoc, f1]
  · rw [← e6, mul_assoc, f2]
  · rw [← e3, ← mul_assoc, f3, smul_mul_assoc]
  · rw [← e6, mul_assoc, f4, mul_smul_comm]

/-- The corners between the idempotents of the level `n + 2`. -/
theorem nextUnit_corner {b b' : Γ.V} (hb : Γ.AtLevel (n + 2) b) (hb' : Γ.AtLevel (n + 2) b')
    (c : A (n + 2)) :
    (b ≠ b' → B.nextUnit b * c * B.nextUnit b' = 0) ∧
      (b = b' → ∃ l : k, B.nextUnit b * c * B.nextUnit b = l • B.nextUnit b) := by
  classical
  have hsand : ∀ (ν ν' : Γ.V), ∃ x : A n, low C ν * c * low C ν' = (P.d⁻¹ * P.d⁻¹) •
      (T.incl (n + 1) (T.incl n (C.unit ν * x * C.unit ν')) * T.e n) := by
    intro ν ν'
    obtain ⟨x, hx⟩ := (T.exists_absorb hgen n c).1
    refine ⟨T.cond n x, ?_⟩
    rw [low_eq (C := C) ν, show low C ν' =
      P.d⁻¹ • (T.e n * T.incl (n + 1) (T.incl n (C.unit ν'))) from rfl, smul_mul_assoc,
      smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc, mul_assoc _ c (T.e n), hx,
      mul_assoc _ (T.e n) (_ * _), ← mul_assoc (T.e n), T.e_mul_mul_e, mul_assoc _ _
      (T.incl (n + 1) (T.incl n (C.unit ν'))), mul_assoc _ (T.e n), (T.commute_e n _).eq]
    simp only [map_mul, mul_assoc]
  by_cases hl : Γ.AtLevel n b <;> by_cases hl' : Γ.AtLevel n b'
  · simp only [nextUnit, if_pos hl, if_pos hl']
    constructor
    · intro hne
      obtain ⟨x, hx⟩ := hsand b b'
      rw [hx, C.corner_ne hl hl' hne]
      simp
    · intro _
      obtain ⟨x, hx⟩ := hsand b b
      obtain ⟨l, hl''⟩ := C.corner hl x
      refine ⟨P.d⁻¹ * l, ?_⟩
      rw [hx, hl'', low_eq, map_smul, map_smul, smul_mul_assoc, smul_smul, smul_smul]
      congr 1
      ring
  · obtain ⟨p1, p2⟩ := pred_spec (n := n) hb'
    refine ⟨fun _ => ?_, fun e => absurd (e ▸ hl) hl'⟩
    rw [nextUnit, nextUnit, if_pos hl, if_neg hl', low_eq, smul_mul_assoc, smul_mul_assoc,
      mul_assoc _ (T.e n), mul_assoc, B.e_mul_mul_upper hgen hnd p1, mul_zero, smul_zero]
  · obtain ⟨p1, p2⟩ := pred_spec (n := n) hb
    refine ⟨fun _ => ?_, fun e => absurd (e ▸ hl') hl⟩
    rw [nextUnit, nextUnit, if_pos hl', if_neg hl, low, mul_smul_comm, ← mul_assoc,
      mul_assoc _ c, B.upper_mul_mul_e hgen hnd p1, zero_mul, smul_zero]
  · obtain ⟨p1, p2⟩ := pred_spec (n := n) hb
    obtain ⟨p1', p2'⟩ := pred_spec (n := n) hb'
    simp only [nextUnit, if_neg hl, if_neg hl']
    exact ⟨fun hne => B.upper_corner_ne hgen hnd p1 p1' (mem_upNbr.2 ⟨p2, hl⟩)
      (mem_upNbr.2 ⟨p2', hl'⟩) hne c,
      fun _ => B.exists_eq_smul_upper hgen hnd p1 (mem_upNbr.2 ⟨p2, hl⟩) c⟩

include B in
/-- **The step of the induction.** -/
theorem exists_next : ∃ (C'' : T.Corners Γ (n + 2)) (_ : Branching C' C''),
    ∀ ν, Γ.AtLevel n ν → C''.unit ν = low C ν := by
  classical
  have hedge : ∀ a b : Γ.V, ∃ uv : A (n + 2) × A (n + 2), Γ.AtLevel (n + 1) a → b ∈ Γ.nbr a →
      uv.2 * uv.1 = B.nextUnit b ∧ T.incl (n + 1) (C'.unit a) * uv.1 = uv.1 ∧
        uv.1 * B.nextUnit b = uv.1 ∧ B.nextUnit b * uv.2 = uv.2 ∧
        uv.2 * T.incl (n + 1) (C'.unit a) = uv.2 ∧
        T.jm (n + 1) * uv.1 = Γ.val a b • uv.1 ∧ uv.2 * T.jm (n + 1) = Γ.val a b • uv.2 ∧
        (Γ.AtLevel n b → uv.1 * uv.2 = B.range a b) ∧
        (¬Γ.AtLevel n b → uv.1 * uv.2 = B.upper a b) := by
    intro a b
    by_cases h : Γ.AtLevel (n + 1) a ∧ b ∈ Γ.nbr a
    · obtain ⟨x, y, e⟩ := B.exists_edge hgen hnd h.1 h.2
      exact ⟨(x, y), fun _ _ => e⟩
    · exact ⟨(0, 0), fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose uv huv using hedge
  have hsum : ∀ {a}, Γ.AtLevel (n + 1) a →
      ∑ b ∈ Γ.nbr a, (uv a b).1 * (uv a b).2 = T.incl (n + 1) (C'.unit a) := by
    intro a ha
    rw [← sum_lowNbr_add_sum_upNbr (n := n),
      Finset.sum_congr rfl fun b hb => (huv a b ha (mem_lowNbr.1 hb).1).2.2.2.2.2.2.2.1
        (mem_lowNbr.1 hb).2,
      Finset.sum_congr rfl fun b hb => (huv a b ha (mem_upNbr.1 hb).1).2.2.2.2.2.2.2.2
        (mem_upNbr.1 hb).2, B.sum_upper hgen hnd ha, hecke, add_sub_cancel]
  have hfin := T.moduleFinite_of_isGenerated hgen hnd.1.surjective
  refine ⟨{
    unit := B.nextUnit
    mul_self := ?_
    corner := fun hb c => (B.nextUnit_corner hgen hnd hb hb c).2 rfl
    corner_ne := fun hb hb' hne c => (B.nextUnit_corner hgen hnd hb hb' c).1 hne
    one_mem := ?_
    trace_unit := ?_
    cond_gen := ?_ }, ⟨fun a b => (uv a b).1, fun a b => (uv a b).2,
      fun ha hb => (huv _ _ ha hb).1, fun ha hb => (huv _ _ ha hb).2.1,
      fun ha hb => (huv _ _ ha hb).2.2.1, fun ha hb => (huv _ _ ha hb).2.2.2.1,
      fun ha hb => (huv _ _ ha hb).2.2.2.2.1, fun ha hb => (huv _ _ ha hb).2.2.2.2.2.1,
      fun ha hb => (huv _ _ ha hb).2.2.2.2.2.2.1, hsum⟩, fun ν hν => if_pos hν⟩
  · intro b hb
    obtain ⟨a, ha, hab⟩ := hb.exists_pred
    obtain ⟨e1, -, e3, -⟩ := huv a b ha hab
    nth_rw 1 [← e1]
    rw [mul_assoc, e3, e1]
  · have h := Submodule.mem_map_of_mem (f := (T.incl (n + 1)).toLinearMap) C'.one_mem
    rw [AlgHom.toLinearMap_apply, map_one, Submodule.map_span] at h
    refine (Submodule.span_le.2 ?_) h
    rintro _ ⟨_, ⟨a, ha, y, z, rfl⟩, rfl⟩
    simp only [AlgHom.toLinearMap_apply, map_mul, ← hsum ha, Finset.mul_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun b hb => Submodule.subset_span ?_
    refine ⟨b, ha.succ hb, T.incl (n + 1) y * (uv a b).1, (uv a b).2 * T.incl (n + 1) z, ?_⟩
    conv_lhs => rw [← (huv a b ha hb).2.2.2.1]
    simp only [mul_assoc]
  · intro b hb
    by_cases hl : Γ.AtLevel n b
    · rw [nextUnit, if_pos hl, trace_low hl]
    · obtain ⟨p1, p2⟩ := pred_spec (n := n) hb
      rw [nextUnit, if_neg hl, B.trace_upper hgen hnd p1 (mem_upNbr.2 ⟨p2, hl⟩)]
  · intro b hb
    obtain ⟨a, ha, hab⟩ := hb.exists_pred
    obtain ⟨e1, e2, -, -, -, e6, -⟩ := huv a b ha hab
    have := hfin (n + 2)
    filter_upwards [cond_gen_edge (n := n + 1) hab e6 e2 (C'.cond_gen ha)] with u hu R h1 h2
    have hR : Commute (T.incl (n + 2) (uv a b).2) R := commute_resolvent h1 h2
      (T.commute_jm_incl (T.genHom_surjective_of_isGenerated hgen hnd.1.surjective (n + 2)) _).symm
    rw [← e1, ← mul_assoc, ← T.cond_mul_right, ← hR.eq, T.cond_mul_left, mul_assoc, hu R h1 h2,
      mul_smul_comm]

end Branching

/-- The level zero. -/
theorem exists_corners_zero (hnd : T.IsNondegenerate) :
    ∃ C : T.Corners Γ 0, C.unit = fun _ => 1 := by
  refine ⟨{
    unit := fun _ => 1
    mul_self := fun _ => mul_one 1
    corner := ?_
    corner_ne := fun ha hb hne => absurd (ha.eq_root.trans hb.eq_root.symm) hne
    one_mem := Submodule.subset_span ⟨Γ.root, WalkRule.atLevel_root, 1, 1, by simp⟩
    trace_unit := ?_
    cond_gen := ?_ }, rfl⟩
  · intro a _ c
    obtain ⟨l, rfl⟩ := hnd.1.surjective c
    exact ⟨l, by rw [one_mul, mul_one, Algebra.algebraMap_eq_smul_one]⟩
  · intro a ha
    show (1 : A 0) = _
    rw [ha.eq_root, Γ.D_root, map_one]
  · intro a ha
    filter_upwards [(Set.finite_singleton (0 : k)).eventually_cofinite_notMem] with u hu R hR _
    have hR' : R = u⁻¹ • (1 : A 1) := by
      rw [jm, sub_zero, mul_smul_comm, mul_one] at hR
      rw [eq_inv_smul_iff₀ hu, hR]
    rw [hR', map_smul, ← map_one (T.incl 0), T.cond_incl, ha.eq_root, Γ.gen_root, mul_one,
      smul_smul, inv_mul_eq_div]

/-- The levels zero and one with their branching. -/
theorem exists_corners_base [CharZero k] (hgen : T.IsGenerated) (hnd : T.IsNondegenerate) :
    ∃ (C : T.Corners Γ 0) (C' : T.Corners Γ 1) (_ : Branching C C'), C.unit Γ.root = 1 := by
  obtain ⟨C, hC⟩ := exists_corners_zero (Γ := Γ) hnd
  obtain ⟨b₀, hb₀⟩ := WalkRule.nbr_nonempty Γ.root
  have hb1 : Γ.AtLevel 1 b₀ := WalkRule.atLevel_root.succ hb₀
  have hnbr : Γ.nbr Γ.root = {b₀} :=
    Finset.eq_singleton_iff_unique_mem.2
      ⟨hb₀, fun b hb => (WalkRule.atLevel_root.succ hb).eq_of_one hb1⟩
  have hfin := T.moduleFinite_of_isGenerated hgen hnd.1.surjective
  refine ⟨C, {
    unit := fun _ => 1
    mul_self := fun _ => mul_one 1
    corner := ?_
    corner_ne := fun ha hb hne => absurd (ha.eq_of_one hb) hne
    one_mem := Submodule.subset_span ⟨b₀, hb1, 1, 1, by simp⟩
    trace_unit := ?_
    cond_gen := ?_ }, ⟨fun _ _ => 1, fun _ _ => 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by rw [hC]⟩
  · intro a _ c
    obtain ⟨x, rfl⟩ := hgen.1 c
    obtain ⟨l, rfl⟩ := hnd.1.surjective x
    exact ⟨l, by rw [one_mul, mul_one, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]⟩
  · intro a ha
    show T.trace 0 (T.cond 0 1) = _
    rw [← map_one (T.incl 0), T.cond_incl, map_smul, ha.eq_of_one hb1]
    have hD : Γ.D b₀ = P.d := by
      have e := Γ.sum_D Γ.root
      rwa [hnbr, Finset.sum_singleton, Γ.D_root, mul_one] at e
    rw [hD, Algebra.algebraMap_eq_smul_one]
    rfl
  · intro a ha
    rw [ha.eq_of_one hb1]
    have h0 := C.cond_gen WalkRule.atLevel_root
    refine cond_gen_edge hb₀ (p := C.unit Γ.root) ?_ ?_ h0
    · rw [Γ.val_root hb₀, zero_smul, jm, zero_mul]
    · rw [hC]; simp
  all_goals intros
  all_goals simp only [hC, map_one, mul_one, jm]
  · rename_i ha hb
    rw [ha.eq_root] at hb ⊢
    rw [Γ.val_root hb, zero_smul]
  · rename_i ha hb
    rw [ha.eq_root] at hb ⊢
    rw [Γ.val_root hb, zero_smul]
    simp
  · rename_i a ha
    rw [ha.eq_root, hnbr, Finset.sum_singleton]

/-- **The corner rule of a generated nondegenerate tower along a walk rule.** -/
theorem exists_cornerRule [CharZero k] (hgen : T.IsGenerated) (hnd : T.IsNondegenerate)
    (Γ : WalkRule P) : Nonempty (T.CornerRule Γ) := by
  classical
  obtain ⟨C₀, C₁, B₀, hroot⟩ := exists_corners_base (Γ := Γ) hgen hnd
  choose next nextB hnext using fun (n : ℕ) (S : Σ (C : T.Corners Γ n)
    (C' : T.Corners Γ (n + 1)), Branching C C') => S.2.2.exists_next hgen hnd
  let S : ∀ n, Σ (C : T.Corners Γ n) (C' : T.Corners Γ (n + 1)), Branching C C' := fun n =>
    Nat.rec ⟨C₀, C₁, B₀⟩ (fun n s => ⟨s.2.1, next n s, nextB n s⟩) n
  exact ⟨{
    unit := fun n => (S n).1.unit
    mul_self := fun h => (S _).1.mul_self h
    ne_zero := fun h => (S _).1.unit_ne_zero hnd h
    corner := fun h => (S _).1.corner h
    corner_ne := fun ha hb h => (S _).1.corner_ne ha hb h
    unit_root := hroot
    step := fun {n a} ha => ⟨(S n).2.2.u a, (S n).2.2.v a, fun b hb =>
      ⟨(S n).2.2.v_mul_u ha hb, (S n).2.2.incl_mul_u ha hb, (S n).2.2.unit_mul_v ha hb,
        (S n).2.2.jm_mul_u ha hb⟩, (S n).2.2.sum_mul ha⟩
    back := fun {n a} ha => ⟨(S (n + 2)).1.unit a, (S (n + 2)).1.unit a,
      (S (n + 2)).1.mul_self ha.add_two, by
        rw [(S (n + 2)).1.mul_self ha.add_two]
        exact hnext n (S n) a ha⟩ }⟩

end Tower

end TubaWenzl
