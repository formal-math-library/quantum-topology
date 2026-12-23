/-
Blowing down a circle with framing one in a position of integer polygons.
-/
import Canon.Bridge.Proofs.Kirby.CylinderTwist
import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Kirby.FennRourke
import Canon.Lemmas.Kirby.DualHandles.AlphaSquare
import Canon.Lemmas.Kirby.DualHandles.RoundedStrands
import Canon.Lemmas.Kirby.DualHandles.SlideRounding
import Canon.Lemmas.Kirby.DualHandles.TwistArcs
import Canon.Lemmas.Knot.PolygonChain.Class

/-!
# Blow-downs of polygons

In a normal position whose other edges also avoid the solid cylinder over the circle, a left-handed
full twist of the cylinder carries a smooth link round the polygons to one round the polygons with
the strands turned.  So blowing down the circle with framing one gives, up to isotopy, the turned
polygons, with the framings lowered by the squares of the linking numbers with the circle.

## Main definitions

* `Kirby.ExoticTrace.IsBlowDownPosition`: the positions before and after, a decidable condition.

## Main results

* `Kirby.ExoticTrace.IsBlowDownPosition.fennRourkeEquivalent`: the Fenn–Rourke move.
-/

open Real PolyLink Knot Set
open Kirby.DualHandles
open scoped ContDiff Manifold Topology

noncomputable section

namespace Kirby.ExoticTrace

variable {n : ℕ}

/-- An edge lies beside, above or below the cylinder over the circle: both ends at `|z| ≥ 4/5` on
one side, or beyond one of eight planes tangent just outside. -/
def OffCylinder (e : IntPoint × IntPoint) : Prop :=
  (800000 ≤ e.1.2.2 ∧ 800000 ≤ e.2.2.2) ∨ (e.1.2.2 ≤ -800000 ∧ e.2.2.2 ≤ -800000) ∨
    (1000001 ≤ e.1.1 ∧ 1000001 ≤ e.2.1) ∨ (e.1.1 ≤ -1000001 ∧ e.2.1 ≤ -1000001) ∨
    (1000001 ≤ e.1.2.1 ∧ 1000001 ≤ e.2.2.1) ∨ (e.1.2.1 ≤ -1000001 ∧ e.2.2.1 ≤ -1000001) ∨
    (1414214 ≤ e.1.1 + e.1.2.1 ∧ 1414214 ≤ e.2.1 + e.2.2.1) ∨
    (e.1.1 + e.1.2.1 ≤ -1414214 ∧ e.2.1 + e.2.2.1 ≤ -1414214) ∨
    (1414214 ≤ e.1.1 - e.1.2.1 ∧ 1414214 ≤ e.2.1 - e.2.2.1) ∨
    (e.1.1 - e.1.2.1 ≤ -1414214 ∧ e.2.1 - e.2.2.1 ≤ -1414214)

instance : DecidablePred OffCylinder := fun _ =>
  inferInstanceAs (Decidable (_ ∨ _))

/-- `u'` is `u` after a left-handed full twist of the cylinder over its circle: the position is
normal, its other edges are off the cylinder, and the strands give way to turned ones. -/
structure IsBlowDownPosition (u u' : Fin (n + 1) → List IntPoint) (strands : List (Strand n)) :
    Prop where
  /-- The position before is normal. -/
  normal : IsNormal u strands
  /-- The turned strands have integer vertices. -/
  ten_dvd : ∀ s ∈ strands, 10 ∣ s.x
  /-- The other edges are off the cylinder. -/
  off : ∀ i : Fin n, ∀ e ∈ intEdges (u i.succ),
    (∃ s ∈ strands, s.comp = i ∧ s.edge = e) ∨ OffCylinder e
  /-- The strands are replaced by turned ones. -/
  replaced : IsReplaced (fun s => s.orient s.twistHelix) u u' strands

instance (u u' : Fin (n + 1) → List IntPoint) (strands : List (Strand n)) :
    Decidable (IsBlowDownPosition u u' strands) :=
  decidable_of_iff (IsNormal u strands ∧ (∀ s ∈ strands, 10 ∣ s.x) ∧
      (∀ i : Fin n, ∀ e ∈ intEdges (u i.succ),
        (∃ s ∈ strands, s.comp = i ∧ s.edge = e) ∨ OffCylinder e) ∧
      IsReplaced (fun s => s.orient s.twistHelix) u u' strands)
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

/-- A point beside the cylinder or beyond the heights `|z| ≤ 3/5` that the twist turns. -/
def IsSafe (X : R3) : Prop := 1 < X 0 ^ 2 + X 1 ^ 2 ∨ 3 / 5 < |X 2|

/-- A point on an edge off the cylinder is safe. -/
theorem isSafe_of_offCylinder {e : IntPoint × IntPoint} (he : OffCylinder e) {X : R3}
    (hX : X ∈ segment ℝ (intPoint e.1) (intPoint e.2)) : IsSafe X := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hX
  simp only [IsSafe, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, intPoint_zero, intPoint_one,
    intPoint_two]
  have lin : ∀ {x y c : ℝ}, c ≤ x → c ≤ y → c ≤ u * x + v * y := fun hx hy => by
    have := add_le_add (mul_le_mul_of_nonneg_left hx hu) (mul_le_mul_of_nonneg_left hy hv)
    rw [← add_mul, huv, one_mul] at this
    exact this
  have lin' : ∀ {x y c : ℝ}, x ≤ c → y ≤ c → u * x + v * y ≤ c := fun hx hy => by
    linarith [lin (neg_le_neg hx) (neg_le_neg hy)]
  have cast_le : ∀ {m k : ℤ}, m ≤ k → (m : ℝ) / 1000000 ≤ (k : ℝ) / 1000000 := fun h =>
    div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
  have far : ∀ {P Q : ℝ}, (1000001 / 1000000 ≤ |P| ∨ 1000001 / 1000000 ≤ |Q| ∨
      1414214 / 1000000 ≤ |P + Q| ∨ 1414214 / 1000000 ≤ |P - Q|) → 1 < P ^ 2 + Q ^ 2 := by
    intro P Q h
    rcases h with h | h | h | h
    · nlinarith [sq_abs P, sq_nonneg Q]
    · nlinarith [sq_abs Q, sq_nonneg P]
    · nlinarith [sq_abs (P + Q), sq_nonneg (P - Q)]
    · nlinarith [sq_abs (P - Q), sq_nonneg (P + Q)]
  rcases he with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ |
    ⟨a, b⟩
  · have := lin (cast_le a) (cast_le b)
    push_cast at this
    exact Or.inr (lt_abs.2 (Or.inl (by linarith)))
  · have := lin' (cast_le a) (cast_le b)
    push_cast at this
    exact Or.inr (lt_abs.2 (Or.inr (by linarith)))
  · have := lin (cast_le a) (cast_le b)
    push_cast at this
    exact Or.inl (far (.inl (le_abs.2 (.inl (by linarith)))))
  · have := lin' (cast_le a) (cast_le b)
    push_cast at this
    exact Or.inl (far (.inl (le_abs.2 (.inr (by linarith)))))
  · have := lin (cast_le a) (cast_le b)
    push_cast at this
    exact Or.inl (far (.inr (.inl (le_abs.2 (.inl (by linarith))))))
  · have := lin' (cast_le a) (cast_le b)
    push_cast at this
    exact Or.inl (far (.inr (.inl (le_abs.2 (.inr (by linarith))))))
  · have := lin (cast_le a) (cast_le b)
    push_cast at this
    exact Or.inl (far (.inr (.inr (.inl (le_abs.2 (.inl (by linarith)))))))
  · have := lin' (cast_le a) (cast_le b)
    push_cast at this
    exact Or.inl (far (.inr (.inr (.inl (le_abs.2 (.inr (by linarith)))))))
  · have := lin (cast_le a) (cast_le b)
    push_cast at this
    exact Or.inl (far (.inr (.inr (.inr (le_abs.2 (.inl (by linarith)))))))
  · have := lin' (cast_le a) (cast_le b)
    push_cast at this
    exact Or.inl (far (.inr (.inr (.inr (le_abs.2 (.inr (by linarith)))))))

/-- The vertical stretch by a factor. -/
def stretch (c : ℝ) (p : R3) : R3 := !₂[p 0, p 1, c * p 2]

/-- A link is isotopic to its vertical stretch by a positive factor. -/
theorem exists_isotopicB_stretch (M : Knot.Link 𝓘(ℝ, R3) R3 n) {c : ℝ} (hc : 0 < c) :
    ∃ N : Knot.Link 𝓘(ℝ, R3) R3 n, M.IsotopicB N ∧ ∀ i t, N i t = stretch c (M i t) := by
  have hfac : ∀ u : ℝ, 0 < Real.exp (u * Real.log c) := fun u => Real.exp_pos _
  have hjoint : ∀ i,
      ContDiff ℝ ∞ fun q : ℝ × ℝ => stretch (Real.exp (q.1 * Real.log c)) (M i q.2) :=
    fun i => by
      have h := contDiff_euclidean.1 (M.contDiff i)
      refine contDiff_euclidean.2 fun j => ?_
      fin_cases j
      · simpa [stretch, Function.comp_def] using (h 0).comp contDiff_snd
      · simpa [stretch, Function.comp_def] using (h 1).comp contDiff_snd
      · simpa [stretch] using
          ((contDiff_fst.mul contDiff_const).exp).mul ((h 2).comp contDiff_snd)
  have hcurve : ∀ u i, ContDiff ℝ ∞ fun t => stretch (Real.exp (u * Real.log c)) (M i t) :=
    fun u i => ContDiff.comp (f := fun t : ℝ => (u, t)) (hjoint i)
      (contDiff_const.prodMk contDiff_id)
  have hback : ∀ u p, stretch (Real.exp (u * Real.log c))⁻¹
      (stretch (Real.exp (u * Real.log c)) p) = p := fun u p => by
    refine PolyLink.ext3 ?_ ?_ ?_ <;> simp [stretch, (hfac u).ne']
  have hderiv : ∀ u i t, deriv (fun t => stretch (Real.exp (u * Real.log c)) (M i t)) t ≠ 0 :=
    fun u i t h0 => by
    refine M.deriv_ne_zero i t ?_
    set d := Real.exp (u * Real.log c)
    have hlin : ∀ e : ℝ, ∃ A : R3 →L[ℝ] R3, ∀ p, A p = stretch e p := fun e =>
      ⟨LinearMap.toContinuousLinearMap
        { toFun := stretch e
          map_add' := fun p q => by
            refine PolyLink.ext3 ?_ ?_ ?_ <;> simp [stretch, mul_add]
          map_smul' := fun a p => by
            refine PolyLink.ext3 ?_ ?_ ?_ <;> simp [stretch, mul_left_comm] }, fun _ => rfl⟩
    obtain ⟨A, hA⟩ := hlin d⁻¹
    have hd := A.hasFDerivAt.comp_hasDerivAt t ((hcurve u i).differentiable (by simp) t).hasDerivAt
    rw [h0, map_zero, show A ∘ (fun t => stretch d (M i t)) = M i from
      funext fun s => (hA _).trans (hback u _)] at hd
    exact hd.deriv
  let F : ℝ → Knot.Link 𝓘(ℝ, R3) R3 n := fun u =>
    Knot.Link.ofContDiff (fun i t => stretch (Real.exp (u * Real.log c)) (M i t)) (hcurve u)
      (fun i t => congrArg (stretch _) (M.periodic i t)) (hderiv u)
      (fun i j s t hst => M.injective (by
        rw [← hback u (M i s), ← hback u (M j t)]
        exact congrArg (stretch _) hst))
  have hF : Knot.Link.IsSmoothFamily F := fun i =>
    Knot.Link.contMDiff_prod_iff_contDiff.2 (hjoint i)
  have hF0 : F 0 = M := Knot.Link.ext fun i t => by
    show stretch (Real.exp (0 * Real.log c)) (M i t) = M i t
    refine PolyLink.ext3 ?_ ?_ ?_ <;> simp [stretch]
  refine ⟨F 1, hF0 ▸ Knot.Link.isotopic_of_isSmoothFamily hF 0 1, fun i t => ?_⟩
  show stretch (Real.exp (1 * Real.log c)) (M i t) = _
  rw [one_mul, Real.exp_log hc]

/-- Safe points are off the wall after the stretch, and the twist does not move them. -/
theorem IsSafe.twist {X : R3} (h : IsSafe X) : stretch (5 / 3) X ∉ Canon.twistWall ∧
    Canon.fullTwist (-1) (stretch (5 / 3) X) = stretch (5 / 3) X := by
  refine ⟨fun hw => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hw
    simp only [stretch, Matrix.cons_val] at h1 h2
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 3)] at h2
    rcases h with h | h <;> linarith
  · rw [Canon.fullTwist]
    split_ifs with hin
    · have hz : 3 / 5 < |X 2| := h.resolve_left fun hh => by
        simp [stretch] at hin
        linarith
      rcases lt_abs.1 hz with hz | hz
      · rw [smoothTransition.one_of_one_le (by simp [stretch]; linarith)]
        simpa using Canon.rotateVertical_int_mul_two_pi (-1) (stretch (5 / 3) X)
      · rw [smoothTransition.zero_of_nonpos (by simp [stretch]; linarith), mul_zero,
          Canon.rotateVertical_zero]
    · rfl

/-- The twist turns a stretched strand to the stretched smooth arc. -/
theorem fullTwist_stretch_vertPoint {s : Strand n} (hx : 535000 ≤ s.x ∧ s.x ≤ 545000) (σ : ℝ) :
    stretch (5 / 3) (vertPoint s.x σ) ∉ Canon.twistWall ∧
      Canon.fullTwist (-1) (stretch (5 / 3) (vertPoint s.x σ)) =
        stretch (5 / 3) (turnArc twistLoop s σ) := by
  have h1 : (535000 : ℝ) ≤ s.x := by exact_mod_cast hx.1
  have h2 : (s.x : ℝ) ≤ 545000 := by exact_mod_cast hx.2
  have hin : (stretch (5 / 3) (vertPoint s.x σ)) 0 ^ 2 +
      (stretch (5 / 3) (vertPoint s.x σ)) 1 ^ 2 < 1 := by
    simp [stretch, vertPoint]
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨fun hw => absurd hw.1 hin.ne, ?_⟩
  rw [Canon.fullTwist, if_pos hin]
  have e : 2 * π * ((-1 : ℤ) : ℝ) *
      smoothTransition ((stretch (5 / 3) (vertPoint s.x σ) 2 + 1) / 2) = -twistAngle σ := by
    rw [show stretch (5 / 3) (vertPoint s.x σ) 2 = 4 / 3 * σ by simp [stretch, vertPoint]; ring,
      twistAngle]
    push_cast
    ring
  rw [e]
  refine PolyLink.ext3 ?_ ?_ ?_ <;>
    simp [Canon.rotateVertical, stretch, vertPoint, turnArc, twistLoop, unitDir] <;> ring

variable {u u' : Fin (n + 1) → List IntPoint} {strands : List (Strand n)}
  {a b : Strand n → ℝ} {B : Fin (n + 1) → Set ℝ} {γ : ℝ} {q : Fin (n + 1) → ℝ → R3}

/-- Off the strands the path is safe. -/
theorem IsBlowDownPosition.isSafe_path (h : IsBlowDownPosition u u' strands)
    (hg : StrandGaps B q strands a b) (hq : Realises (realLink u) B γ q) (i : Fin n) (t : ℝ)
    (ht : ∀ s ∈ strands, s.comp = i → ∀ m : ℤ, t - m * (2 * π) ∉ Set.Ioo (a s) (b s)) :
    IsSafe (q i.succ t) := by
  obtain ⟨c, d, hcd, h1, h2⟩ := (hq.breaks i.succ).exists_gap t
  have hm := hq.mem_edge i.succ c d hcd
  rw [realLink, edgeList_map_intPoint, List.mem_map] at hm
  obtain ⟨e, he, hee⟩ := hm
  obtain ⟨hc1, hd1⟩ := Prod.mk.inj hee
  set v := (t - c) / (d - c)
  have hv0 : 0 ≤ v := div_nonneg (by linarith) (sub_pos.2 hcd.2.2.1).le
  have hv1 : v ≤ 1 := (div_le_one (sub_pos.2 hcd.2.2.1)).2 (by linarith)
  have hseg : q i.succ t ∈ segment ℝ (intPoint e.1) (intPoint e.2) := by
    refine ⟨1 - v, v, sub_nonneg.2 hv1, hv0, sub_add_cancel 1 v, ?_⟩
    rw [hq.apply_of_gap hcd h1 h2.le, ← hc1, ← hd1]
    module
  rcases h.off i e he with ⟨s, hs, rfl, hse⟩ | hoff
  · -- the point is then an end of the strand
    have hd := hq.periodic s.comp.succ
    have e2 : q s.comp.succ c = q s.comp.succ (a s) := by
      rw [← hc1, ← hse, hg.apply_eq s hs _ ⟨le_rfl, (hg.isGap s hs).2.2.1.le⟩, (intPoint_edge s).1]
      simp [strandLevel]
    obtain ⟨m, hm⟩ := hq.inj_breaks _ c (a s) hcd.1 (hg.isGap s hs).1 e2
    have hsh := (hg.isGap s hs).shift (hq.breaks _) m
    rw [show a s + m * (2 * π) = c by linarith] at hsh
    have hdb := hcd.eq_of_left hsh
    have htc : t = c ∨ t = d := by
      by_contra hne
      push Not at hne
      exact ht s hs rfl m ⟨by linarith [lt_of_le_of_ne h1 (Ne.symm hne.1)],
        by linarith [lt_of_le_of_ne h2.le hne.2]⟩
    refine Or.inr ?_
    have hz : ∀ x ∈ ({intPoint s.edge.1, intPoint s.edge.2} : Set R3), |x 2| = 4 / 5 := by
      rintro x (rfl | rfl) <;> simp [(intPoint_edge s).1, (intPoint_edge s).2, vertPoint] <;>
        cases s.up <;> simp <;> norm_num
    rcases htc with rfl | rfl
    · rw [hz _ (Or.inl (by rw [hse, hc1]))]
      norm_num
    · rw [hz _ (Or.inr (by rw [hse, hd1]; rfl))]
      norm_num
  · exact isSafe_of_offCylinder hoff hseg

/-- Links near a replaced path are safe off the middles of the strands. -/
theorem IsBlowDownPosition.exists_safe (h : IsBlowDownPosition u u' strands)
    (hg : StrandGaps B q strands a b) (hq : Realises (realLink u) B γ q) {A : ℝ → R3}
    (hAc : Continuous A) :
    ∃ ε, 0 < ε ∧ ∀ (i : Fin n) (t : ℝ) (Y : R3), t ∉ arcTimes strands a b i.succ →
      ‖Y - substitute q strands a b (fun s => vertPoint s.x) A i.succ t‖ ≤ ε → IsSafe Y := by
  set F : Strand n → ℝ → R3 := fun s => vertPoint s.x with hF
  have hFA : StrandArcs strands F := h.normal.strandArcs_vert
  set p := substitute q strands a b F A with hp
  have hU : IsOpen {Y : R3 | IsSafe Y} :=
    IsOpen.union (s₁ := {Y : R3 | 1 < Y 0 ^ 2 + Y 1 ^ 2}) (s₂ := {Y : R3 | 3 / 5 < |Y 2|})
      (isOpen_lt continuous_const (by fun_prop)) (isOpen_lt continuous_const (by fun_prop))
  have key : ∀ i : Fin n, ∃ e, 0 < e ∧ ∀ (t : ℝ) (Y : R3), t ∉ arcTimes strands a b i.succ →
      ‖Y - p i.succ t‖ ≤ e → IsSafe Y := by
    intro i
    have hc := hg.continuous_substitute hq hFA hAc i.succ
    have hK : IsCompact (p i.succ '' (Icc 0 (2 * π) \ arcTimes strands a b i.succ)) :=
      (isCompact_Icc.diff (StrandGaps.arcTimes_props strands a b i.succ).1).image hc
    obtain ⟨e, he, hsub⟩ := hK.exists_thickening_subset_open hU (by
      rintro _ ⟨t, ⟨-, ht⟩, rfl⟩
      rcases hg.mem_or_not_inBox h.normal hq i t with ⟨s, hs, rfl, m, hm⟩ | ⟨h1, -⟩
      · refine Or.inr ?_
        simp only [arcTimes, Fin.cases_succ, Set.mem_ofPred_eq] at ht
        push Not at ht
        have h78 := ht s hs rfl m
        rw [hp, hg.substitute_of_mem hq hFA hs m ⟨hm.1.le, hm.2.le⟩]
        simp only [hF, vertPoint, Matrix.cons_val]
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
        linarith
      · rw [hp, hg.substitute_of_notMem hq hFA h1]
        exact h.isSafe_path hg hq i t h1)
    refine ⟨e / 2, half_pos he, fun t Y ht hY => hsub ?_⟩
    set t₀ := toIcoMod Real.two_pi_pos 0 t with ht₀
    have ht₀' : t₀ + (toIcoDiv Real.two_pi_pos 0 t : ℝ) * (2 * π) = t := by
      rw [ht₀, ← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]
    have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 t
    rw [zero_add] at hmem
    refine Metric.mem_thickening_iff.2 ⟨p i.succ t₀,
      ⟨t₀, ⟨⟨hmem.1, hmem.2.le⟩, fun h => ht ?_⟩, rfl⟩, ?_⟩
    · rw [← ht₀']
      exact ((StrandGaps.arcTimes_props strands a b i.succ).2 t₀ _).2 h
    · have hpper : Function.Periodic (p i.succ) (2 * π) := fun x =>
        StrandGaps.periodic_substitute (A := fun _ => A 0) hq (fun _ => rfl) i.succ x
      have ep := hpper.int_mul (toIcoDiv Real.two_pi_pos 0 t) t₀
      rw [ht₀'] at ep
      rw [dist_eq_norm, ← ep]
      linarith [half_lt_self he]
  choose e he he' using key
  obtain ⟨c, hc0, hcle⟩ := Knot.exists_pos_forall_le_of_finite e he
  exact ⟨c, hc0, fun i t Y ht hY => he' i t Y ht (hY.trans (hcle i))⟩

/-- **Blow-down of polygons.**  If `L` runs round the position before and `L'` round the turned
one, the link `L` with framing one on the circle is Fenn–Rourke equivalent to the components after
the first of `L'`, their framings lowered by the squares of the linking numbers. -/
theorem IsBlowDownPosition.fennRourkeEquivalent (h : IsBlowDownPosition u u' strands)
    (hP : (realLink u).Embedded) (hP' : (realLink u').Embedded)
    {L L' : Knot.Link 𝓘(ℝ, R3) R3 (n + 1)} (hL : IsRoundedBy (realLink u) L)
    (hL' : IsRoundedBy (realLink u') L') {f : Fin (n + 1) → ℤ} {f' : Fin n → ℤ} (hf : f 0 = 1)
    (hf' : ∀ i, f' i = f i.succ - L.linkingNumber i.succ 0 ^ 2) :
    FennRourkeEquivalent (⟨L.toSphere, f⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      ⟨(L'.sublink (Fin.succEmb n)).toSphere, f'⟩ := by
  obtain ⟨B, γ, q, hq, hN⟩ := hL
  obtain ⟨B'', γ'', q'', hq'', hN'⟩ := hL'
  have hu := h.normal
  obtain ⟨a, b, hg⟩ := exists_strandGaps hu hq
  have hα : realLink u 0 = [circlePt 0, circlePt (π / 2), circlePt π, circlePt (3 * π / 2)] := by
    rw [realLink, hu.alpha, map_alphaSquare]
  obtain ⟨θ, hθs, hθd, hθ2π, δ, hδ, hθ⟩ := hq.exists_round_square hα
  set C : ℝ → R3 := fun t => circlePt (θ t) with hC
  have hCs : ContDiff ℝ ∞ C := contDiff_euclidean.2 fun j => by
    fin_cases j
    · simpa [hC] using hθs.cos
    · simpa [hC] using hθs.sin
    · simpa [hC] using contDiff_const
  have hCper : Function.Periodic C (2 * π) := fun t => by simp [hC, hθ2π, circlePt]
  have hAA : ∀ w ∈ Icc (0 : ℝ) 1, LocDir (fun t => (1 - w) • q 0 t + w • C t) δ ∧
      (∀ t, ((1 - w) • q 0 t + w • C t) 2 = 0 ∧
        9 / 20 ≤ ((1 - w) • q 0 t + w • C t) 0 ^ 2 + ((1 - w) • q 0 t + w • C t) 1 ^ 2 ∧
        ((1 - w) • q 0 t + w • C t) 0 ^ 2 + ((1 - w) • q 0 t + w • C t) 1 ^ 2 < 121 / 25) ∧
      ∀ s t, (1 - w) • q 0 s + w • C s = (1 - w) • q 0 t + w • C t →
        ∃ k : ℤ, s - t = k * (2 * π) := fun w hw => by
    obtain ⟨k1, k2, k3⟩ := hθ w hw
    refine ⟨k1, fun t => ⟨(k2 t).1, (k2 t).2, ?_⟩, k3⟩
    rw [← norm_sq_horiz, horiz_add, horiz_smul, horiz_smul]
    have hc1 : ‖horiz (C t)‖ ≤ 1 := by
      refine (sq_le_one_iff₀ (norm_nonneg _)).1 (le_of_eq ?_)
      rw [norm_sq_horiz]
      simp [hC]
    have : ‖(1 - w) • horiz (q 0 t) + w • horiz (C t)‖ ≤ 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hw.2), Real.norm_of_nonneg hw.1]
      nlinarith [mul_le_mul_of_nonneg_left (sq_le_one_of_alpha hu hq t) (sub_nonneg.2 hw.2),
        mul_le_mul_of_nonneg_left hc1 hw.1]
    nlinarith [norm_nonneg ((1 - w) • horiz (q 0 t) + w • horiz (C t))]
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hC1, hC2, hC3⟩ := hAA 1 hone
  simp only [sub_self, zero_smul, one_smul, zero_add] at hC1 hC2 hC3
  have hCC : ∀ w ∈ Icc (0 : ℝ) 1, LocDir (fun t => (1 - w) • C t + w • C t) δ ∧
      (∀ t, ((1 - w) • C t + w • C t) 2 = 0 ∧
        9 / 20 ≤ ((1 - w) • C t + w • C t) 0 ^ 2 + ((1 - w) • C t + w • C t) 1 ^ 2 ∧
        ((1 - w) • C t + w • C t) 0 ^ 2 + ((1 - w) • C t + w • C t) 1 ^ 2 < 121 / 25) ∧
      ∀ s t, (1 - w) • C s + w • C s = (1 - w) • C t + w • C t →
        ∃ k : ℤ, s - t = k * (2 * π) := fun w _ => by
    simp only [← add_smul, sub_add_cancel, one_smul]
    exact ⟨hC1, hC2, hC3⟩
  set F₀ : Strand n → ℝ → R3 := fun s => vertPoint s.x with hF₀
  set F₁ : Strand n → ℝ → R3 := fun s => turnArc twistLoop s with hF₁
  -- the class before
  have hp₀ : NearIso (substitute q strands a b F₀ C) L := by
    refine hg.nearIso_step hu hq hP (F := F₀) (A := q 0)
      (fun w _ => by simpa [← add_smul] using hu.strandArcs_vert) hδ (hq.continuous 0)
      hCs.continuous (hq.periodic 0) hCper hAA ?_
    rwa [hg.substitute_vert hu hq]
  -- the class after
  have hstep : ∀ j ≤ 17, IsTurnLoop (twistStep j) := fun j hj => by
    rcases hj.eq_or_lt with rfl | hlt
    · simpa using isTurnLoop_step (j := 16) le_rfl hone
    · simpa using isTurnLoop_step (Nat.lt_succ_iff.1 hlt) (left_mem_Icc.2 zero_le_one)
  have hp₁ : NearIso (substitute q strands a b F₁ C) L' := by
    have hA0 : ∀ t, q 0 t 2 = 0 ∧ 9 / 20 ≤ q 0 t 0 ^ 2 + q 0 t 1 ^ 2 ∧
        q 0 t 0 ^ 2 + q 0 t 1 ^ 2 < 121 / 25 := fun t => by
      simpa using (hAA 0 ⟨le_rfl, zero_le_one⟩).2.1 t
    have hpoly : StrandArcs strands fun s => turnArc octLoop s := by
      simpa [twistStep_last] using hu.strandArcs_turn (hstep 17 le_rfl)
    have hR := h.replaced.realises_substitute hu
      (fun s _ => by cases hup : s.up <;> simp [Strand.orient, Strand.twistHelix, hup]) hpoly
      (fun s hs j hj v hv => orient_segment s (G := turnArc octLoop s)
        (by simp [Strand.twistHelix]) (fun i hi w hw => twistHelix_segment s (h.ten_dvd s hs) hi hw)
        hj hv)
      hg hq (hg.injective_substitute hu hq hP hpoly hA0 fun s t e => (hq.injective hP 0 0 s t e).2)
    have h1 := hR.nearIso_of_realises hq'' hP' hN'
    have down : ∀ k ≤ 17,
        NearIso (substitute q strands a b (fun s => turnArc (twistStep (17 - k)) s) C) L' := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [Nat.sub_zero, twistStep_last]
        exact hg.nearIso_step hu hq hP (fun w _ => by simpa [← add_smul] using hpoly) hδ
          (hq.continuous 0) hCs.continuous (hq.periodic 0) hCper hAA h1
      | succ k ih =>
        intro hk
        refine hg.nearIso_step hu hq hP (fun w hw => ?_) hδ hCs.continuous hCs.continuous hCper
          hCper hCC (ih (Nat.le_of_succ_le hk))
        have hw' : 1 - w ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hw.2], by linarith [hw.1]⟩
        rw [show 17 - k = (17 - (k + 1)) + 1 by omega]
        simp only [turnArc_combine]
        simpa only [sub_sub_cancel, add_comm] using
          hu.strandArcs_turn (isTurnLoop_step (j := 17 - (k + 1)) (by omega) hw')
    simpa [hF₁, twistStep_zero] using down 17 le_rfl
  have hF₀a : StrandArcs strands F₀ := hu.strandArcs_vert
  have hF₁a : StrandArcs strands F₁ := by
    simpa [hF₁, twistStep_zero] using hu.strandArcs_turn (hstep 0 (by norm_num))
  have hx := fun s (hs : s ∈ strands) => (hu.strand_mem s hs).1
  have hF₀s : ∀ s ∈ strands, ContDiff ℝ ∞ (F₀ s) := fun s _ => contDiff_euclidean.2 fun j => by
    fin_cases j
    · simpa [hF₀, vertPoint] using contDiff_const
    · simpa [hF₀, vertPoint] using contDiff_const
    · simpa [hF₀, vertPoint] using (contDiff_const (c := (4 / 5 : ℝ))).mul (contDiff_id (𝕜 := ℝ))
  have hF₁s : ∀ s ∈ strands, ContDiff ℝ ∞ (F₁ s) := fun s _ => contDiff_turnArc_twistLoop s
  obtain ⟨ε, hε, hsafe⟩ := h.exists_safe hg hq hCs.continuous
  obtain ⟨η₀, hη₀, H₀⟩ := hg.exists_rounded hu hq hP hF₀a hF₀s hCs hCper hδ hC1 hC2 hC3 hp₀ hε
  obtain ⟨η₁, hη₁, H₁⟩ := hg.exists_rounded hu hq hP hF₁a hF₁s hCs hCper hδ hC1 hC2 hC3 hp₁ hε
  have hγ := hq.pos 0
  obtain ⟨η, hη, hηle₀, hηle₁, hηγ⟩ : ∃ η, 0 < η ∧ η ≤ η₀ ∧ η ≤ η₁ ∧ η ≤ γ / 16 :=
    ⟨min (min η₀ η₁) (γ / 16), lt_min (lt_min hη₀ hη₁) (by linarith),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  let φ : ContDiffBump (0 : ℝ) := ⟨η / 2, η, half_pos hη, half_lt_self hη⟩
  obtain ⟨L₀, hiso₀, hn₀, heq₀, hmol₀⟩ := H₀ φ hηle₀
  obtain ⟨L₁, hiso₁, -, heq₁, hmol₁⟩ := H₁ φ hηle₁
  have hagree : ∀ (i : Fin n), ∀ t ∉ arcTimes strands a b i.succ, ∀ y, |y - t| < φ.rOut →
      substitute q strands a b F₀ C i.succ y = substitute q strands a b F₁ C i.succ y := by
    intro i t ht y hy
    rcases hg.mem_or_not_inBox hu hq i y with ⟨s, hs, rfl, m, hm⟩ | ⟨h1, -⟩
    · rw [hg.substitute_of_mem hq hF₀a hs m ⟨hm.1.le, hm.2.le⟩,
        hg.substitute_of_mem hq hF₁a hs m ⟨hm.1.le, hm.2.le⟩]
      set σ := strandLevel s.up (a s) (b s) (y - m * (2 * π)) with hσ
      rcases le_or_gt (3 / 4 : ℝ) |σ| with h' | h'
      · exact (hF₁a.eq_vert s hs σ h' (abs_strandLevel_lt hm).le).symm
      · exfalso
        simp only [arcTimes, Fin.cases_succ, Set.mem_ofPred_eq] at ht
        push Not at ht
        have hgap := (hg.isGap s hs).gap_le (hq.breaks _)
        have hd : 0 < b s - a s := sub_pos.2 (hg.isGap s hs).2.2.1
        have e := strandLevel_sub s.up (a s) (b s) (y - m * (2 * π)) (t - m * (2 * π))
        rw [sub_sub_sub_cancel_right, ← hσ] at e
        have hty : |t - y| / (b s - a s) ≤ 1 / 16 := by
          rw [div_le_iff₀ hd, abs_sub_comm]
          linarith [show φ.rOut = η from rfl]
        have h3 := abs_sub_abs_le_abs_sub (strandLevel s.up (a s) (b s) (t - m * (2 * π))) σ
        rw [e, abs_mul, abs_div, abs_of_pos hd,
          show |if s.up then (2 : ℝ) else -2| = 2 by cases s.up <;> simp] at h3
        linarith [ht s hs rfl m]
    · rw [hg.substitute_of_notMem hq hF₀a h1, hg.substitute_of_notMem hq hF₁a h1]
  -- the two links, the circle at its standard parameter
  have hzero : ∀ {G : Strand n → ℝ → R3} {M : Knot.Link 𝓘(ℝ, R3) R3 (n + 1)},
      (∀ i, ∀ t ∈ arcTimes strands a b i, M i t = substitute q strands a b G C i t) →
      ∀ t, M 0 t = circlePt (θ t) := fun {G M} he t => by
    rw [he 0 t (by simp [arcTimes])]
    rfl
  obtain ⟨M₀, hM₀, hM₀c, hM₀s⟩ := exists_reparam_circle hθs hθd hθ2π (hzero heq₀)
  obtain ⟨M₁, hM₁, -, hM₁s⟩ := exists_reparam_circle hθs hθd hθ2π (hzero heq₁)
  obtain ⟨N₀, hN₀, hN₀s⟩ := exists_isotopicB_stretch M₀ (by norm_num : (0 : ℝ) < 5 / 3)
  obtain ⟨N₁, hN₁, hN₁s⟩ := exists_isotopicB_stretch M₁ (by norm_num : (0 : ℝ) < 5 / 3)
  have hLN : L.IsotopicB N₀ := (hiso₀.trans hM₀).trans hN₀
  have htwist : ∀ (i : Fin n) t, N₀ i.succ t ∉ Canon.twistWall ∧
      N₁ i.succ t = Canon.fullTwist (-1) (N₀ i.succ t) := by
    intro i t
    rw [hN₀s, hN₁s, hM₀s, hM₁s]
    by_cases ht : t ∈ arcTimes strands a b i.succ
    · rw [heq₀ _ _ ht, heq₁ _ _ ht]
      simp only [arcTimes, Fin.cases_succ, Set.mem_ofPred_eq] at ht
      obtain ⟨s, hs, rfl, m, hm⟩ := ht
      have hI := mem_Icc_of_abs_strandLevel_le (hg.isGap s hs).2.2.1 (hm.le.trans (by norm_num))
      rw [hg.substitute_of_mem hq hF₀a hs m hI, hg.substitute_of_mem hq hF₁a hs m hI]
      obtain ⟨h1, h2⟩ := fullTwist_stretch_vertPoint (hx s hs)
        (strandLevel s.up (a s) (b s) (t - m * (2 * π)))
      exact ⟨h1, h2.symm⟩
    · have e : L₁ i.succ t = L₀ i.succ t := by
        rw [hmol₀ _ _ ht, hmol₁ _ _ ht]
        exact (mollify_congr φ (hagree i t ht)).symm
      obtain ⟨h1, h2⟩ := (hsafe i t _ ht (hn₀ i.succ t)).twist
      rw [e]
      exact ⟨h1, h2.symm⟩
  obtain ⟨K, hK, hKiso⟩ := exists_isotopicB_fullTwist_of_cylinder (-1) (N₁.sublink (Fin.succEmb n))
    (fun i => N₀ i.succ) (fun i t => (htwist i t).1) fun i t => (htwist i t).2
  have hK' : (L'.sublink (Fin.succEmb n)).IsotopicB K :=
    (((hiso₁.trans hM₁).trans hN₁).sublink _).trans hKiso
  refine .head (b := ⟨n + 1, ⟨N₀.toSphere, f⟩⟩) (.inl (Knot.IntFramedLink.isotopicB_of_toLink
    (L := ⟨L.toSphere, f⟩) (L' := ⟨N₀.toSphere, f⟩) hLN.toSphere fun _ => rfl))
    (.head (b := ⟨n, ⟨K.toSphere, f'⟩⟩) (.inr (.inl ?_))
      (.single (.inl (Knot.IntFramedLink.isotopicB_of_toLink (L := ⟨K.toSphere, f'⟩)
        (L' := ⟨(L'.sublink (Fin.succEmb n)).toSphere, f'⟩) hK'.symm.toSphere fun _ => rfl))))
  refine ⟨0, ⟨Fin.succ, Fin.succ_injective _⟩, Diffeomorph.refl _ _ _, ?_, Or.inl hf,
    Manifold.Orientation.preserves_diffeomorph_refl _, fun t => ?_, fun i => ⟨fun t => ?_, ?_⟩⟩
  · ext j
    simp
  · show (N₀.toSphere 0 t : EuclideanSpace ℝ (Fin 4)) = _
    have e : N₀ 0 t = circlePt t := by
      rw [hN₀s, hM₀c]
      refine PolyLink.ext3 ?_ ?_ ?_ <;> simp [stretch, circlePt]
    show (Knot.stereoInv (N₀ 0 t) : EuclideanSpace ℝ (Fin 4)) = _
    rw [e, Knot.stereoInv_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [circlePt]
    norm_num
  · show (K.toSphere i t : EuclideanSpace ℝ (Fin 4)) = fullTwist (-f 0) (Knot.stereoInv _)
    rw [hf, hK]
    rfl
  · show f' i = f i.succ - f 0 * N₀.toSphere.sphereLinkingNumber i.succ 0 ^ 2
    rw [hf, one_mul, hf', Knot.Link.sphereLinkingNumber_toSphere, hLN.linkingNumber_eq]

end Kirby.ExoticTrace

end
