/-
Bordisms that are graphs of functions of one variable.
-/
import Canon.Lemmas.Bordism.Higher.Cup

/-!
# Graphs as bordisms

The part between the levels `0` and `1` of the graph of a function of one variable, which may depend
smoothly on a point of the extended simplex, is a family of curves.  It is a family of bordisms if
it is bounded and the function has no critical points at the levels in `[0, 1/4]` and in `[3/4, 1]`.

## Main definitions and results

* `Published2.FramedFunction.graphSet h`: the part of the graph of `h`.
* `Published2.FramedFunction.isSubmersiveOnAt_graphSet`: it is a family of curves.
* `Published2.FramedFunction.exists_graphBordism`: it is a family of bordisms.
-/

open HigherBord
open scoped ContDiff Topology

namespace Published2.FramedFunction

variable {l : ℕ} {h : ℝ → (Fin (l + 1) → ℝ) → ℝ}

/-- The equations of the graph of a family of functions in the ambient vector space: that of the
graph and that of the extended simplex. -/
noncomputable def graphEquation (h : ℝ → (Fin (l + 1) → ℝ) → ℝ) (e : Ambient 1 1 l) : Fin 2 → ℝ :=
  ![e.2.1 0 - h (e.1 0) e.2.2, ∑ i, e.2.2 i - 1]

/-- The part of the graph of a family of functions between the levels `0` and `1`. -/
def graphSet (h : ℝ → (Fin (l + 1) → ℝ) → ℝ) : Set (Total 1 1 l) :=
  {x | x.2.1 0 = h (x.1 0) x.2.2.1 ∧ 0 < x.2.1 0 ∧ x.2.1 0 < 1}

variable (hh : ContDiff ℝ ∞ fun p : ℝ × (Fin (l + 1) → ℝ) => h p.1 p.2)
include hh

/-- The equations of the graph are smooth. -/
theorem contDiff_graphEquation : ContDiff ℝ ∞ (graphEquation h) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · change ContDiff ℝ ∞ fun e : Ambient 1 1 l => e.2.1 0 - h (e.1 0) e.2.2
    have h1 : ContDiff ℝ ∞ fun e : Ambient 1 1 l => (e.1 0, e.2.2) := by fun_prop
    have h2 : ContDiff ℝ ∞ fun e : Ambient 1 1 l => e.2.1 0 := by fun_prop
    exact h2.sub (hh.comp h1)
  · change ContDiff ℝ ∞ fun e : Ambient 1 1 l => ∑ i, e.2.2 i - 1
    fun_prop

/-- The derivative of the equations of the graph. -/
theorem fderiv_graphEquation (x e : Ambient 1 1 l) :
    fderiv ℝ (graphEquation h) x e =
      ![e.2.1 0 - fderiv ℝ (fun p : ℝ × (Fin (l + 1) → ℝ) => h p.1 p.2) (x.1 0, x.2.2)
        (e.1 0, e.2.2), ∑ i, e.2.2 i] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    ((contDiff_graphEquation hh).differentiable (by simp) x) fun i => ?_
  have hv (j : Fin 1) : HasDerivAt (fun s : ℝ => x.1 j + s * e.1 j) (e.1 j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.1 j)).const_add (x.1 j)
  have ht (j : Fin 1) : HasDerivAt (fun s : ℝ => x.2.1 j + s * e.2.1 j) (e.2.1 j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.1 j)).const_add (x.2.1 j)
  have hs (j : Fin (l + 1)) : HasDerivAt (fun s : ℝ => x.2.2 j + s * e.2.2 j) (e.2.2 j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.2 j)).const_add (x.2.2 j)
  fin_cases i
  · have h1 : HasDerivAt (fun s : ℝ => (x.1 0 + s * e.1 0, fun j => x.2.2 j + s * e.2.2 j))
        (e.1 0, e.2.2) 0 := (hv 0).prodMk (hasDerivAt_pi.2 hs)
    have h2 : HasFDerivAt (fun p : ℝ × (Fin (l + 1) → ℝ) => h p.1 p.2)
        (fderiv ℝ (fun p : ℝ × (Fin (l + 1) → ℝ) => h p.1 p.2) (x.1 0, x.2.2))
        (x.1 0 + 0 * e.1 0, fun j => x.2.2 j + 0 * e.2.2 j) := by
      simpa using (hh.differentiable (by simp) (x.1 0, x.2.2)).hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    exact (ht 0).sub h3
  · simpa [graphEquation] using (HasDerivAt.fun_sum fun j _ => hs j).sub_const 1

/-- The derivative of the equations of the graph is onto at every point. -/
theorem surjective_fderiv_graphEquation (x : Ambient 1 1 l) :
    Function.Surjective (fderiv ℝ (graphEquation h) x) := by
  intro y
  refine ⟨(0, fun _ => y 0 + fderiv ℝ (fun p : ℝ × (Fin (l + 1) → ℝ) => h p.1 p.2) (x.1 0, x.2.2)
    (0, Pi.single 0 (y 1)), Pi.single 0 (y 1)), ?_⟩
  rw [fderiv_graphEquation hh]
  funext i
  fin_cases i <;> simp

/-- The equations are a local equation of the graph at each of its points between the levels `0` and
`1`. -/
theorem isLocalEquation_graphSet {x : Total 1 1 l} (hx : x ∈ graphSet h) :
    IsLocalEquation (Total.toAmbient '' graphSet h) x.toAmbient (graphEquation h) := by
  refine ⟨contDiff_graphEquation hh, surjective_fderiv_graphEquation hh _,
    {e : Ambient 1 1 l | 0 < e.2.1 0 ∧ e.2.1 0 < 1}, ?_, hx.2, ?_⟩
  · exact isOpen_Ioo.preimage (by fun_prop : Continuous fun e : Ambient 1 1 l => e.2.1 0)
  · ext e
    refine and_congr_left fun he => ⟨?_, fun h0 => ?_⟩
    · rintro ⟨y, hy, rfl⟩
      refine funext fun i => ?_
      fin_cases i
      · exact sub_eq_zero.2 hy.1
      · exact sub_eq_zero.2 y.2.2.2
    · exact ⟨(e.1, e.2.1, ⟨e.2.2, sub_eq_zero.1 (congrFun h0 1)⟩),
        ⟨sub_eq_zero.1 (congrFun h0 0), he⟩, rfl⟩

/-- The part of a graph between the levels `0` and `1` is a family of curves. -/
theorem isSubmersiveOnAt_graphSet {x : Total 1 1 l} (hx : x ∈ graphSet h) :
    IsSubmersiveOnAt (1 + l) (Total.toAmbient '' graphSet h) (simplexProj 1 1 l)
      (simplexDirection l) x.toAmbient := by
  refine ⟨⟨x, hx, rfl⟩, 2, graphEquation h, by rw [finrank_ambient]; omega,
    isLocalEquation_graphSet hh hx,
    fun e he => (isLocalEquation_graphSet hh hx).simplexProj_mem hx he, fun w hw =>
      ⟨(0, fun _ => fderiv ℝ (fun p : ℝ × (Fin (l + 1) → ℝ) => h p.1 p.2) (x.1 0, x.2.2.1) (0, w),
        w), ?_, rfl⟩⟩
  rw [fderiv_graphEquation hh]
  refine funext fun i => ?_
  fin_cases i
  · exact sub_self _
  · exact (mem_simplexDirection w).1 hw

/-- **The part of a graph between the levels `0` and `1` is a family of bordisms** if it is bounded
and has no critical points at the levels of the intervals `[0, 1/4]` and `[3/4, 1]`. -/
theorem exists_graphBordism (hb : ∃ R, ∀ x s, 0 < h x s → h x s < 1 → |x| ≤ R)
    (h0 : ∀ x s, 0 < h x s → h x s < 1 → h x s ≤ 1 / 4 ∨ 3 / 4 ≤ h x s →
      deriv (fun x => h x s) x ≠ 0) :
    ∃ B : PBordSimplex 1 1 1 (fun _ => 1) l,
      B.I = (fun _ => IntSimplex.constPair l 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) ∧
      B.M = {x | x.2.1 0 = h (x.1 0) x.2.2.1 ∧ 0 < x.2.1 0 ∧ x.2.1 0 < 1} := by
  have hbox (q : (Fin 1 → ℝ) × ExtSimplex l) : q ∈ boxFamily (fun _ : Fin 1 =>
      IntSimplex.constPair l 0 (1 / 4) (3 / 4) 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)) ↔ 0 < q.1 0 ∧ q.1 0 < 1 :=
    ⟨fun h => h 0, fun h i => Fin.fin_one_eq_zero i ▸ h⟩
  have hbdd : Bornology.IsBounded (Prod.fst '' graphSet h) := by
    obtain ⟨R, hR⟩ := hb
    refine (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := max R 0)).subset ?_
    rintro v ⟨x, ⟨h1, h2, h3⟩, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
    intro i
    rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs]
    exact (hR _ _ (h1 ▸ h2) (h1 ▸ h3)).trans (le_max_left _ _)
  have hcl : IsClosed {y : Total 1 1 l | y.2.1 0 = h (y.1 0) y.2.2.1} :=
    isClosed_eq (by fun_prop) (hh.continuous.comp (by fun_prop :
      Continuous fun y : Total 1 1 l => (y.1 0, y.2.2.1)))
  have hclosed (x) (hx : x ∈ closure (graphSet h)) (hxb : 0 < x.2.1 0 ∧ x.2.1 0 < 1) :
      x ∈ graphSet h :=
    ⟨hcl.closure_subset_iff.2 (fun y hy => hy.1) hx, hxb⟩
  refine ⟨{ I := _
            M := graphSet h
            subset_box := fun x hx => (hbox _).2 hx.2
            isBounded := hbdd
            isClosed := fun x hx hxb => hclosed x hx ((hbox _).1 hxb)
            proper := fun K hK hKc => isCompact_inter_preimage_of_isBounded hbdd
              (fun x hx hxb => hclosed x hx ((hbox _).1 hxb)) hK hKc
            submersion := fun x hx => isSubmersiveOnAt_graphSet hh hx
            cut_submersive := fun i j x hx h1 h2 => ?_ }, rfl, rfl⟩
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  set D := fderiv ℝ (fun p : ℝ × (Fin (l + 1) → ℝ) => h p.1 p.2) (x.1 0, x.2.2.1) with hD
  have hd : D (1, 0) ≠ 0 := by
    have h3 : HasDerivAt (fun t => h t x.2.2.1) (D (1, 0)) (x.1 0) := by
      have h4 := (hh.differentiable (by simp) (x.1 0, x.2.2.1)).hasFDerivAt.comp_hasDerivAt
        (x.1 0) ((hasDerivAt_id (x.1 0)).prodMk (hasDerivAt_const (x.1 0) x.2.2.1))
      exact h4
    rw [← h3.deriv]
    refine h0 _ _ (hx.1 ▸ hx.2.1) (hx.1 ▸ hx.2.2) (hx.1 ▸ ?_)
    fin_cases j
    · exact .inl h2
    · exact .inr h1
  refine ⟨⟨x, hx, rfl⟩, 2, graphEquation h, by rw [finrank_ambient]; omega,
    isLocalEquation_graphSet hh hx,
    fun e he => (isLocalEquation_graphSet hh hx).cutProj_mem hx 0 he, fun w hw =>
      ⟨(fun _ => (w.1 ⟨0, le_rfl⟩ - D (0, w.2)) / D (1, 0), fun _ => w.1 ⟨0, le_rfl⟩, w.2), ?_,
        ?_⟩⟩
  · rw [fderiv_graphEquation hh]
    refine funext fun i => ?_
    fin_cases i
    · change w.1 ⟨0, le_rfl⟩ - D ((w.1 ⟨0, le_rfl⟩ - D (0, w.2)) / D (1, 0), w.2) = 0
      have h3 (a : ℝ) : D (a, w.2) = a * D (1, 0) + D (0, w.2) := by
        rw [← smul_eq_mul, ← map_smul, ← map_add]
        simp
      rw [h3, div_mul_cancel₀ _ hd]
      ring
    · exact (mem_simplexDirection w.2).1 hw.2
  · exact Prod.ext (funext fun m =>
      congrArg w.1 (Subtype.ext (Subsingleton.elim (α := Fin 1) _ _))) rfl

end Published2.FramedFunction
