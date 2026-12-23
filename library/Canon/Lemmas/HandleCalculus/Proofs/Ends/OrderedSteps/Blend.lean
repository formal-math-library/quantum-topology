/-
A function made standard near the ends.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Family

/-!
# Blending a function with the height

Let a function and the height increase along the standard field where the height is at least `a`
in absolute value.  For a large `C` the function can be changed there, without new critical
points, to the height plus `C` above `a + 1` and minus `C` below `-(a + 1)`.

## Main definitions

* `HandleCalculus.Ends.HasRoom E a C k`: the hypothesis;
* `HandleCalculus.Ends.blend E a C k`: the changed function;
* `HandleCalculus.Ends.IsStd E b C k`: standard above and below the levels `±b`.

## Main results

* `HandleCalculus.Ends.differential_blend_pos`: no new critical points;
* `HandleCalculus.Ends.exists_hasRoom`: room for a compact family of functions.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace Ends

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] (E : Ends n M)

/-- From the level `a` on the height and the function increase along the field, and up to the
level `a + 1` they differ by at most `C`. -/
structure HasRoom (a C : ℝ) (k : M → ℝ) : Prop where
  /-- The level is not negative. -/
  nonneg : 0 ≤ a
  /-- The height increases. -/
  height_pos : ∀ x, a ≤ |E.height x| → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) E.height x (E.field x)
  /-- The function increases. -/
  pos : ∀ x, a ≤ |E.height x| → 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) k x (E.field x)
  /-- The difference is bounded. -/
  bound : ∀ x, |E.height x| ≤ a + 1 → |k x - E.height x| ≤ C

/-- The function, changed to the height shifted by `C` near the upper and by `-C` near the lower
end. -/
def blend (a C : ℝ) (k : M → ℝ) (x : M) : ℝ :=
  k x + SmoothReparam.step a (a + 1) (E.height x) * (E.height x + C - k x) +
    SmoothReparam.step a (a + 1) (-E.height x) * (E.height x - C - k x)

/-- The function is the height shifted by `C` from the level `b` on and by `-C` below `-b`. -/
structure IsStd (b C : ℝ) (k : M → ℝ) : Prop where
  /-- Above. -/
  top : ∀ x, b ≤ E.height x → k x = E.height x + C
  /-- Below. -/
  bot : ∀ x, E.height x ≤ -b → k x = E.height x - C

variable {E} {a C : ℝ} {k : M → ℝ}

/-- A standard function stays standard from a higher level on. -/
theorem IsStd.mono {b b' : ℝ} (h : E.IsStd b C k) (hb : b ≤ b') : E.IsStd b' C k :=
  ⟨fun x hx => h.top x (hb.trans hx), fun x hx => h.bot x (by linarith)⟩

/-- Standard functions may be combined affinely. -/
theorem IsStd.convexComb {b C' : ℝ} {k' : M → ℝ} (h : E.IsStd b C k) (h' : E.IsStd b C' k')
    (u : ℝ) : E.IsStd b ((1 - u) * C + u * C') fun x => (1 - u) * k x + u * k' x where
  top x hx := by rw [h.top x hx, h'.top x hx]; ring
  bot x hx := by rw [h.bot x hx, h'.bot x hx]; ring

/-- Inside the level nothing changes. -/
theorem blend_eq {x : M} (h : |E.height x| ≤ a) : E.blend a C k x = k x := by
  rw [abs_le] at h
  rw [blend, SmoothReparam.step_of_le (lt_add_one a) h.2,
    SmoothReparam.step_of_le (lt_add_one a) (by linarith)]
  ring

/-- Beyond the next level the blend is standard. -/
theorem isStd_blend (ha : 0 ≤ a) : E.IsStd (a + 1) C (E.blend a C k) where
  top x hx := by
    rw [blend, SmoothReparam.step_of_ge (lt_add_one a) hx,
      SmoothReparam.step_of_le (lt_add_one a) (by linarith)]
    ring
  bot x hx := by
    rw [blend, SmoothReparam.step_of_le (lt_add_one a) (by linarith),
      SmoothReparam.step_of_ge (lt_add_one a) (by linarith)]
    ring

/-- Strictly inside the level the germ is unchanged. -/
theorem blend_eventuallyEq {x : M} (h : |E.height x| < a) : E.blend a C k =ᶠ[𝓝 x] k :=
  ((E.contMDiff_height.continuous.abs.tendsto x).eventually (eventually_lt_nhds h)).mono
    fun _ hy => blend_eq hy.le

/-- Blends of a smooth family are smooth. -/
theorem contMDiff_blend_family {K : ℝ → M → ℝ} {C : ℝ → ℝ}
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (uncurry K)) (hC : ContDiff ℝ ∞ C) (a : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => E.blend a (C q.1) (K q.1) q.2 := by
  have hh : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => E.height q.2 :=
    E.contMDiff_height.comp contMDiff_snd
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => C q.1 :=
    hC.contMDiff.comp contMDiff_fst
  have hs := (SmoothReparam.contDiff_step a (a + 1)).contMDiff
  exact (hK.add ((hs.comp hh).mul ((hh.add hc).sub hK))).add
    ((hs.comp hh.neg).mul ((hh.sub hc).sub hK))

/-- The blend of a smooth function is smooth. -/
theorem contMDiff_blend (hk : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ k) (a C : ℝ) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (E.blend a C k) :=
  (contMDiff_blend_family (E := E) (K := fun _ => k) (C := fun _ => C)
    (hk.comp contMDiff_snd) contDiff_const a).comp
      ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)

/-- Where height and function increase along the field, so does the blend. -/
theorem differential_blend_pos (ha : 0 ≤ a) (hk : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ k)
    (hb : ∀ x, |E.height x| ≤ a + 1 → |k x - E.height x| ≤ C) {x : M}
    (hh : 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) E.height x (E.field x))
    (hkx : 0 < differential (𝓡 n) 𝓘(ℝ, ℝ) k x (E.field x)) :
    0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (E.blend a C k) x (E.field x) := by
  have hd : ∀ {f : M → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → HasDerivAt (fun s => f (E.flow s x))
      (differential (𝓡 n) 𝓘(ℝ, ℝ) f x (E.field x)) 0 := fun {f} hf => by
    have := E.isFlow.hasDerivAt_comp (hf.mdifferentiable (by simp)) x 0
    rwa [E.isFlow.map_zero] at this
  have dh := hd E.contMDiff_height
  have dk := hd hk
  have e0 : E.flow 0 x = x := E.isFlow.map_zero x
  set S : ℝ → ℝ := SmoothReparam.step a (a + 1)
  have dS := (SmoothReparam.hasDerivAt_step a (a + 1) (E.height (E.flow 0 x))).comp 0 dh
  have dS' := (SmoothReparam.hasDerivAt_step a (a + 1) (-E.height (E.flow 0 x))).comp 0 dh.fun_neg
  have d := (dk.fun_add (dS.fun_mul ((dh.add_const C).fun_sub dk))).fun_add
    (dS'.fun_mul ((dh.sub_const C).fun_sub dk))
  rw [(hd (contMDiff_blend hk a C)).unique d]
  simp only [comp_apply, e0]
  set h' := differential (𝓡 n) 𝓘(ℝ, ℝ) E.height x (E.field x)
  set k' := differential (𝓡 n) 𝓘(ℝ, ℝ) k x (E.field x)
  set p := S (E.height x)
  set q := S (-E.height x)
  have hp0 : 0 ≤ p := SmoothReparam.step_nonneg _ _ _
  have hq0 : 0 ≤ q := SmoothReparam.step_nonneg _ _ _
  have hp1 : p ≤ 1 := SmoothReparam.step_le_one _ _ _
  have hq1 : q ≤ 1 := SmoothReparam.step_le_one _ _ _
  have hab := lt_add_one a
  have t1 : 0 ≤ deriv S (E.height x) * h' * (E.height x + C - k x) := by
    rcases le_or_gt (E.height x) a with h | h
    · simp [S, SmoothReparam.deriv_step_of_le hab h]
    rcases le_or_gt (a + 1) (E.height x) with h2 | h2
    · simp [S, SmoothReparam.deriv_step_of_ge hab h2]
    rcases le_or_gt (-(a + 1)) (E.height x) with h3 | h3
    · have := abs_le.1 (hb x (abs_le.2 ⟨h3, h2.le⟩))
      exact mul_nonneg (mul_nonneg (SmoothReparam.deriv_step_nonneg hab _) hh.le) (by linarith)
    · simp [S, SmoothReparam.deriv_step_of_le hab (show E.height x ≤ a by linarith)]
  have t2 : 0 ≤ deriv S (-E.height x) * -h' * (E.height x - C - k x) := by
    rcases le_or_gt (-E.height x) a with h | h
    · simp [S, SmoothReparam.deriv_step_of_le hab h]
    rcases le_or_gt (a + 1) (-E.height x) with h2 | h2
    · simp [S, SmoothReparam.deriv_step_of_ge hab h2]
    rcases le_or_gt (E.height x) (a + 1) with h3 | h3
    · have := abs_le.1 (hb x (abs_le.2 ⟨by linarith, h3⟩))
      have : 0 ≤ deriv S (-E.height x) * h' * (C + k x - E.height x) :=
        mul_nonneg (mul_nonneg (SmoothReparam.deriv_step_nonneg hab _) hh.le) (by linarith)
      linarith
    · simp [S, SmoothReparam.deriv_step_of_le hab (show -E.height x ≤ a by linarith)]
  have hpq : p = 0 ∨ q = 0 := by
    rcases le_or_gt (E.height x) a with h | h
    · exact .inl (SmoothReparam.step_of_le hab h)
    · exact .inr (SmoothReparam.step_of_le hab (by linarith))
  have hs1 : p + q ≤ 1 := by rcases hpq with h0 | h0 <;> linarith
  have hm : 0 < min h' k' := lt_min hh hkx
  have e1 := mul_le_mul_of_nonneg_left (min_le_left h' k') (add_nonneg hp0 hq0)
  have e2 := mul_le_mul_of_nonneg_left (min_le_right h' k') (sub_nonneg.2 hs1)
  linarith

/-- A smooth family which increases uniformly near the ends has room at all large levels. -/
theorem exists_hasRoom [T2Space M] {K : ℝ → M → ℝ}
    (hK : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (uncurry K))
    (hpos : ∀ t, ∀ᶠ q in 𝓝 t ×ˢ cocompact M,
      0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (K q.1) q.2 (E.field q.2))
    {T : Set ℝ} (hT : IsCompact T) {S : Set M} (hS : IsCompact S) :
    ∃ a C : ℝ, (∀ t ∈ T, E.HasRoom a C (K t)) ∧ ∀ x ∈ S, |E.height x| < a := by
  have hev : ∀ᶠ x in cocompact M, ∀ t ∈ T,
      0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (K t) x (E.field x) := by
    refine hT.induction_on (p := fun T' => ∀ᶠ x in cocompact M, ∀ t ∈ T',
      0 < differential (𝓡 n) 𝓘(ℝ, ℝ) (K t) x (E.field x)) (.of_forall fun x t ht => ht.elim)
      (fun A B hAB h => h.mono fun x hx t ht => hx t (hAB ht))
      (fun A B h h' => (h.and h').mono fun x hx t ht => ht.elim (hx.1 t) (hx.2 t)) fun t _ => ?_
    obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 (hpos t)
    exact ⟨A, mem_nhdsWithin_of_mem_nhds hA,
      mem_of_superset hB fun x hx s hs => hAB (mk_mem_prod hs hx)⟩
  obtain ⟨L, hL, hLp⟩ := mem_cocompact.1 (hev.and E.pos)
  obtain ⟨b, hb⟩ := ((hL.union hS).image E.contMDiff_height.continuous.abs).bddAbove
  set a := max b 0 + 1
  have hlt : ∀ x ∈ L ∪ S, |E.height x| < a := fun x hx =>
    ((hb (mem_image_of_mem _ hx)).trans (le_max_left b 0)).trans_lt (lt_add_one _)
  obtain ⟨Q, hQ, hQa⟩ := mem_cocompact.1 (E.tendsto_abs.eventually_gt_atTop (a + 1))
  obtain ⟨C, hC⟩ := ((hT.prod hQ).image ((hK.continuous.sub
    (E.contMDiff_height.continuous.comp continuous_snd)).abs)).bddAbove
  refine ⟨a, C, fun t ht => ⟨add_nonneg (le_max_right _ _) zero_le_one,
    fun x hx => (hLp fun h => (hlt x (.inl h)).not_ge hx).2,
    fun x hx => (hLp fun h => (hlt x (.inl h)).not_ge hx).1 t ht, fun x hx => ?_⟩,
    fun x hx => hlt x (.inr hx)⟩
  exact hC (mem_image_of_mem (fun q : ℝ × M => |uncurry K q - (E.height ∘ Prod.snd) q|)
    (mk_mem_prod ht (by_contra fun h => (hQa h).not_ge hx)))

end Ends

end HandleCalculus

end
