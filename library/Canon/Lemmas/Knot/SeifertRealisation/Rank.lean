/-
The first cohomology of two sheets joined by a row of strips.
-/
import Canon.Lemmas.Knot.CurveLoop
import Canon.Lemmas.Knot.SeifertRealisation.Loops
import Canon.Lemmas.Topology.Bruschlinsky

/-!
# The first cohomology of two sheets joined by strips

A map from the surface `x z = p y` to the circle has a logarithm on each of the two sheets
`x ≥ 0` and `x ≤ 0`, as these can be contracted.  On the strips the logarithms differ by constants,
which are equal if the map has degree zero along the loops through neighbouring strips.  So a map
with these degrees zero has a logarithm, and the rank of the first cohomology is at most the number
of the loops.

## Main results

* `Knot.SeifertRealisation.isNull_of_degree_eq_zero`
* `Knot.SeifertRealisation.finrank_H1_le`
-/

open Set Bruschlinsky
open scoped ContDiff unitInterval

noncomputable section

namespace Knot.SeifertRealisation

variable {n : ℕ}

/-- Two logarithms of a map differ by a constant on a connected set. -/
theorem sub_eq_sub_of_exp_eq {T : Type*} [TopologicalSpace T] {S : Set T} (hS : IsPreconnected S)
    {g h : T → ℝ} (hg : ContinuousOn g S) (hh : ContinuousOn h S)
    (he : ∀ x ∈ S, Circle.exp (g x) = Circle.exp (h x)) {x y : T} (hx : x ∈ S) (hy : y ∈ S) :
    g x - h x = g y - h y := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  obtain ⟨m, hm, hgm⟩ := exists_isLocallyConstant_of_exp_eq_one
    (⟨fun x : S => g x - h x, hg.domRestrict.sub hh.domRestrict⟩ : C(S, ℝ)) fun x =>
      (Circle.exp_sub _ _).trans (by rw [he x x.2, div_self'])
  have h1 := hgm ⟨x, hx⟩
  rw [hm.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩, ← hgm] at h1
  exact h1

/-- A map to the circle has a logarithm on the sheet `x ≥ 0`. -/
theorem exists_log_sheet (hn : n ≠ 0) (u : C(surface n, Circle)) :
    ∃ g : surface n → ℝ, ContinuousOn g {q | 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 0} ∧
      ∀ q : surface n, 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 0 → u q = Circle.exp (g q) := by
  have hle : (-1 : ℝ) ≤ n := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hJ : ContractibleSpace (Icc (-1 : ℝ) n) :=
    (convex_Icc (-1 : ℝ) n).contractibleSpace (nonempty_Icc.2 hle)
  let P : Set (surface n) := {q | 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 0}
  have hX : Continuous fun q : P => q.1.1 := by fun_prop
  let w : C(Icc (-1 : ℝ) n, Circle) := u.comp ⟨fun y => ⟨edgePoint n 1 1 y, edge_subset_surface
    (edgePoint_mem hn (Or.inl rfl) (Or.inl rfl) y.2)⟩,
      ((continuous_edgePoint n 1 1).comp continuous_subtype_val).subtype_mk _⟩
  let π : C(P, Icc (-1 : ℝ) n) := ⟨fun q => ⟨q.1.1 1, mem_Icc_of_mem_surface hn q.1.2⟩,
    Continuous.subtype_mk (by fun_prop) _⟩
  have h1 : IsNull (w.comp π) := (isNull_of_contractibleSpace w).comp π
  obtain ⟨g, hg⟩ : IsNull (u.comp ⟨fun q : P => q.1, continuous_subtype_val⟩) := by
    refine IsNull.of_homotopy (u.comp ⟨fun p : I × P => ⟨slide (1 - p.1) p.2.1.1,
        (slide_mem ⟨sub_nonneg.2 p.1.2.2, sub_le_self _ p.1.2.1⟩ p.2.1.2 p.2.2).1⟩,
        Continuous.subtype_mk (continuous_slide.comp
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
            (hX.comp continuous_snd))) _⟩) (fun q => ?_) (fun q => ?_) h1
    · refine congrArg u (Subtype.ext ?_)
      show slide (1 - 0) q.1.1 = edgePoint n 1 1 (q.1.1 1)
      rw [sub_zero, slide_end q.1.2 q.2]
    · refine congrArg u (Subtype.ext ?_)
      show slide (1 - 1) q.1.1 = q.1.1
      rw [sub_self, slide_zero q.1.2 q.2]
  have h2 : ∀ q (hq : q ∈ P), Function.extend Subtype.val g 0 q = g ⟨q, hq⟩ := fun q hq =>
    Subtype.val_injective.extend_apply g 0 ⟨q, hq⟩
  refine ⟨Function.extend Subtype.val g 0, ?_, fun q hq => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact g.continuous.congr fun q => (h2 q q.2).symm
  · rw [h2 q hq]
    exact hg ⟨q, hq⟩

/-- A map to the circle has a logarithm on the sheet `x ≤ 0`. -/
theorem exists_log_sheet' (hn : n ≠ 0) (u : C(surface n, Circle)) :
    ∃ g : surface n → ℝ, ContinuousOn g {q | (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ 0} ∧
      ∀ q : surface n, (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ 0 → u q = Circle.exp (g q) := by
  let τ : C(surface n, surface n) := ⟨fun q => ⟨turn q, turn_mem q.2⟩,
    (continuous_turn.comp continuous_subtype_val).subtype_mk _⟩
  have hτ : ∀ q, τ (τ q) = q := fun q => Subtype.ext (turn_turn _)
  have h0 : ∀ q : surface n, (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ 0 →
      0 ≤ (τ q : EuclideanSpace ℝ (Fin 3)) 0 := fun q hq => neg_nonneg.2 hq
  obtain ⟨g, hg, hu⟩ := exists_log_sheet hn (u.comp τ)
  exact ⟨g ∘ τ, hg.comp τ.continuous.continuousOn h0, fun q hq => by
    rw [Function.comp_apply, ← hu _ (h0 q hq), ContinuousMap.comp_apply, hτ]⟩

/-- A point of a strip. -/
theorem strip_mem {k : ℕ} (hk : k < n) {z : ℝ} (hz : z ^ 2 ≤ 2) : !₂[0, (k : ℝ), z] ∈ surface n :=
  ⟨by simp [profile_eq_zero_iff.2 ⟨k, hk, rfl⟩], by simpa using hz⟩

/-- **A map with degree zero along the loops** through neighbouring strips has a logarithm. -/
theorem isNull_of_degree_eq_zero {m : ℕ} {γ : Fin m → C(Circle, surface (m + 1))}
    {a b : Fin m → ℝ → ℝ} (ha : ∀ l t, 0 < a l t)
    (hγ : ∀ l t, (γ l (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = loopCurve l (a l) (b l) t)
    {u : C(surface (m + 1), Circle)} (hu : ∀ l, Circle.degree (u.comp (γ l)) = 0) : IsNull u := by
  obtain ⟨g, hg, hgu⟩ := exists_log_sheet m.succ_ne_zero u
  obtain ⟨h, hh, hhu⟩ := exists_log_sheet' m.succ_ne_zero u
  let c : Fin (m + 1) → surface (m + 1) := fun k => ⟨!₂[0, (k : ℝ), 0], strip_mem k.2 (by simp)⟩
  -- the difference is constant on a strip
  have h1 : ∀ (k : Fin (m + 1)) (q : surface (m + 1)), (q : EuclideanSpace ℝ (Fin 3)) 0 = 0 →
      (q : EuclideanSpace ℝ (Fin 3)) 1 = k → g q - h q = g (c k) - h (c k) := fun k q hq hk => by
    have hz : ∀ s : I, ((s : ℝ) * (q : EuclideanSpace ℝ (Fin 3)) 2) ^ 2 ≤ 2 := fun s => by
      have h2 := q.2.2
      have h3 : (s : ℝ) ^ 2 ≤ 1 := pow_le_one₀ s.2.1 s.2.2
      rw [mul_pow]
      nlinarith [sq_nonneg ((q : EuclideanSpace ℝ (Fin 3)) 0),
        sq_nonneg ((q : EuclideanSpace ℝ (Fin 3)) 2)]
    let f : C(I, surface (m + 1)) := ⟨fun s => ⟨!₂[0, (k : ℝ), s * q.1 2], strip_mem k.2 (hz s)⟩,
      Continuous.subtype_mk (by fun_prop) _⟩
    have h2 := sub_eq_sub_of_exp_eq (T := I) isPreconnected_univ (g := g ∘ f) (h := h ∘ f)
      (hg.comp f.continuous.continuousOn fun s _ => le_refl (0 : ℝ))
      (hh.comp f.continuous.continuousOn fun s _ => le_refl (0 : ℝ))
      (fun s _ => (hgu _ le_rfl).symm.trans (hhu _ le_rfl)) (mem_univ 1) (mem_univ 0)
    have h3 : f 1 = q := Subtype.ext (by ext i; fin_cases i <;> simp [f, hq, hk])
    have h4 : f 0 = c k := Subtype.ext (by ext i; fin_cases i <;> simp [f, c])
    simpa only [Function.comp_apply, h3, h4] using h2
  -- the constants of neighbouring strips are equal
  have h2 : ∀ l : Fin m, g (c l.succ) - h (c l.succ) = g (c l.castSucc) - h (c l.castSucc) :=
    fun l => by
    obtain ⟨ℓ, hℓ⟩ := isNull_iff_degree_eq_zero.2 (hu l)
    have hx : ∀ t, (γ l (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) 0 = a l t * Real.sin t :=
      fun t => by simp [hγ, loopCurve]
    have hc : Continuous fun t : ℝ => γ l (Circle.exp t) := by fun_prop
    have hℓc : Continuous fun t : ℝ => ℓ (Circle.exp t) := by fun_prop
    have h3 := sub_eq_sub_of_exp_eq (T := ℝ) (S := Icc 0 Real.pi) isPreconnected_Icc
      (g := fun t => g (γ l (Circle.exp t))) (hg.comp hc.continuousOn fun t ht => by
        rw [mem_ofPred_eq, hx]
        exact mul_nonneg (ha l t).le (Real.sin_nonneg_of_mem_Icc ht)) hℓc.continuousOn
      (fun t ht => (hgu _ (by
        rw [hx]
        exact mul_nonneg (ha l t).le (Real.sin_nonneg_of_mem_Icc ht))).symm.trans (hℓ _))
      (right_mem_Icc.2 Real.pi_pos.le) (left_mem_Icc.2 Real.pi_pos.le)
    have h4 := sub_eq_sub_of_exp_eq (T := ℝ) (S := Icc (-Real.pi) 0) isPreconnected_Icc
      (g := fun t => h (γ l (Circle.exp t))) (hh.comp hc.continuousOn fun t ht => by
        rw [mem_ofPred_eq, hx]
        exact mul_nonpos_of_nonneg_of_nonpos (ha l t).le
          (Real.sin_nonpos_of_nonpos_of_neg_pi_le ht.2 ht.1)) hℓc.continuousOn
      (fun t ht => (hhu _ (by
        rw [hx]
        exact mul_nonpos_of_nonneg_of_nonpos (ha l t).le
          (Real.sin_nonpos_of_nonpos_of_neg_pi_le ht.2 ht.1))).symm.trans (hℓ _))
      (left_mem_Icc.2 (neg_nonpos.2 Real.pi_pos.le)) (right_mem_Icc.2 (neg_nonpos.2 Real.pi_pos.le))
    have h5 : γ l (Circle.exp 0) = c l.castSucc := Subtype.ext (by
      rw [hγ]
      ext i
      fin_cases i <;> simp [loopCurve, c])
    have h6 : γ l (Circle.exp Real.pi) = c l.succ := Subtype.ext (by
      rw [hγ]
      ext i
      fin_cases i <;> simp [loopCurve, c])
    have h7 : Circle.exp (-Real.pi) = Circle.exp Real.pi :=
      Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
    simp only [h5, h6, h7] at h3 h4
    linarith
  have h3 : ∀ k, g (c k) - h (c k) = g (c 0) - h (c 0) := fun k => by
    induction k using Fin.induction with
    | zero => rfl
    | succ l ih => exact (h2 l).trans ih
  refine ⟨⟨fun q => if 0 ≤ (q : EuclideanSpace ℝ (Fin 3)) 0 then g q else h q + (g (c 0) - h (c 0)),
    continuous_if_le continuous_const (by fun_prop) hg (hh.add continuousOn_const)
      fun q hq => ?_⟩, fun q => ?_⟩
  · have h4 := q.2.1
    rw [← hq, zero_mul, eq_comm, profile_eq_zero_iff] at h4
    obtain ⟨k, hk, hqk⟩ := h4
    linarith [h1 ⟨k, hk⟩ q hq.symm hqk, h3 ⟨k, hk⟩]
  · show u q = Circle.exp (if _ then _ else _)
    split_ifs with hq
    · exact hgu q hq
    · have h4 : Circle.exp (g (c 0) - h (c 0)) = 1 := by
        rw [Circle.exp_sub, ← hgu _ le_rfl, ← hhu _ le_rfl, div_self']
      rw [Circle.exp_add, h4, mul_one]
      exact hhu q (not_le.1 hq).le

/-- **The rank of the first cohomology** is at most the number of the loops. -/
theorem finrank_H1_le (m : ℕ) : Module.finrank ℤ (H1 (surface (m + 1))) ≤ m := by
  choose a b ha hb hap hbp ha0 hF using fun l : Fin m =>
    exists_loopCurve_mem (n := m + 1) (Nat.succ_lt_succ l.2)
  let γ : Fin m → C(Circle, surface (m + 1)) := fun l =>
    curveLoop (fun t => (⟨loopCurve l (a l) (b l) t, hF l t⟩ : surface (m + 1)))
      ((contDiff_loopCurve l (ha l) (hb l)).continuous.subtype_mk _)
      fun t => Subtype.ext (periodic_loopCurve l (hap l) (hbp l) t)
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.pi fun l => Bruschlinsky.degree (γ l)) <|
      (injective_iff_map_eq_zero _).2 fun x hx => by
        obtain ⟨u, rfl⟩ := cls_surjective x
        exact cls_eq_zero_iff.2 <| isNull_of_degree_eq_zero ha0
          (fun l t => congrArg Subtype.val (curveLoop_exp _ _ _ t)) fun l => congrFun hx l
  simpa using h

end Knot.SeifertRealisation
