/-
Framed graphs whose arcs run from inputs to outputs.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.FramedGraph.IsotopicThickening
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfFilling

/-!
# Framed graphs whose arcs run from inputs to outputs

In a ribbon graph `FieldTheoryResults.SurgeryHQFT.RibbonGraph` the thickened arcs are named by the inputs of
coupons at which they start.  Up to isotopy these are the framed graphs of arcs and coupons in which
each arc runs from an input to an output and each coupon has as many outputs as inputs, at least
one.

## Main definition and result

* `FurtherTheory.GraphHQFT.FramedGraph.IsUpright`: framed graphs of this kind.
* `FurtherTheory.GraphHQFT.FramedGraph.isUpright_iff_exists_thickens`: **they are the graphs with
  their arcs named by the inputs**.
-/

open Set RibbonGraphB
open scoped Manifold ContDiff

namespace FurtherTheory.GraphHQFT

variable {W : HQFT.Cobordism.{0} 2} {ι κ : Type}

namespace FramedGraph

/-- The arc `r` starts (`e = true`) or ends (`e = false`) on the bottom (`top = false`) or the top
base of the coupon `c`. -/
def Meets (Ω : FramedGraph W ι κ) (r : ι) (e : Bool) (c : κ) (top : Bool) : Prop :=
  ∃ x ∈ Icc (0 : ℝ) 1, Ω.arc r (1 - level e) = Ω.coupon c (x, level top)

/-- Each arc runs from an input of a coupon, on its bottom base, to an output, on its top base, and
each coupon has as many outputs as inputs, at least one. -/
def IsUpright (Ω : FramedGraph W ι κ) : Prop :=
  (∀ r e, ∃ c, Ω.Meets r e c !e) ∧
    ∀ c, {r | Ω.Meets r false c true}.ncard = {r | Ω.Meets r true c false}.ncard ∧
      ∃ r, Ω.Meets r true c false

private theorem level_mem (e : Bool) : 1 - level e ∈ Icc (0 : ℝ) 1 := by
  cases e <;> simp [level]

private theorem mem_couponSquare {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (top : Bool) :
    (x, level top) ∈ couponSquare :=
  ⟨hx, RibbonGraph.level_mem top⟩

/-- An end of an arc lies on one base only. -/
private theorem Meets.unique {Ω : FramedGraph W ι κ} {r : ι} {e : Bool} {c c' : κ} {top top' : Bool}
    (h : Ω.Meets r e c top) (h' : Ω.Meets r e c' top') : c = c' ∧ top = top' := by
  obtain ⟨x, hx, h⟩ := h
  obtain ⟨x', hx', h'⟩ := h'
  obtain ⟨rfl, h1⟩ := Ω.coupon_injective c c' _ (mem_couponSquare hx top) _
    (mem_couponSquare hx' top') (h.symm.trans h')
  have h2 : level top = level top' := congrArg Prod.snd h1
  exact ⟨rfl, by cases top <;> cases top' <;> simp [level] at h2 ⊢⟩

/-- An end of an arc lies on a coupon or in the boundary. -/
private theorem exists_meets {Ω : FramedGraph W ι κ} {r : ι} {e : Bool}
    (h : Ω.arc r (1 - level e) ∉ (𝓡∂ (2 + 1)).boundary W.W) : ∃ c top, Ω.Meets r e c top := by
  rw [Ω.arc_mem_boundary_iff r _ (level_mem e)] at h
  have h1 : 1 - level e = 0 ∨ 1 - level e = 1 := by cases e <;> simp [level]
  simp only [h1, true_and, not_forall, not_not] at h
  obtain ⟨c, ⟨x, y⟩, hq, h⟩ := h
  obtain h2 | h2 := (Ω.arc_coupon r c _ (level_mem e) _ hq h.symm).2
  · exact ⟨c, false, x, hq.1, by rw [← h]; simp only [level] at h2 ⊢; simp [h2]⟩
  · exact ⟨c, true, x, hq.1, by rw [← h]; simp only [level] at h2 ⊢; simp [h2]⟩

/-- In an isotopy the ends of arcs stay on their bases. -/
private theorem IsIsotopy.meets [Finite κ] {G : ℝ → FramedGraph W ι κ} (hG : IsIsotopy G) {r : ι}
    {e : Bool} {c : κ} {top : Bool} {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (h : (G u).Meets r e c top) : (G v).Meets r e c top := by
  have : T2Space W.W := W.t2Space
  have ha : ContinuousOn (fun u => (G u).arc r (1 - level e)) (Icc 0 1) :=
    (hG.1 r).continuousOn.comp (f := fun u : ℝ => (u, 1 - level e)) (by fun_prop)
      fun u hu => ⟨hu, level_mem e⟩
  have hc (i : κ × Bool) : IsClosed {u ∈ Icc (0 : ℝ) 1 | (G u).Meets r e i.1 i.2} := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => ((G p.1).arc r (1 - level e),
        (G p.1).coupon i.1 (p.2, level i.2))) (Icc 0 1 ×ˢ Icc 0 1) :=
      (ha.comp continuousOn_fst fun p hp => hp.1).prodMk ((hG.2.1 i.1).continuousOn.comp
        (f := fun p : ℝ × ℝ => (p.1, p.2, level i.2)) (by fun_prop)
        fun p hp => ⟨hp.1, mem_couponSquare hp.2 i.2⟩)
    have h2 : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    convert ((h2.of_isClosed_subset (h1.preimage_isClosed_of_isClosed h2.isClosed
      isClosed_diagonal) inter_subset_left).image continuous_fst).isClosed using 1
    ext u
    constructor
    · rintro ⟨hu, x, hx, h⟩
      exact ⟨(u, x), ⟨⟨hu, hx⟩, h⟩, rfl⟩
    · rintro ⟨⟨u, x⟩, ⟨⟨hu, hx⟩, h⟩, rfl⟩
      exact ⟨hu, x, hx, h⟩
  have hb : IsClosed (Icc (0 : ℝ) 1 ∩
      (fun u => (G u).arc r (1 - level e)) ⁻¹' (𝓡∂ (2 + 1)).boundary W.W) :=
    ha.preimage_isClosed_of_isClosed isClosed_Icc
      (ModelWithCorners.isClosed_boundary (n := ∞) (by simp))
  have hw (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) : (G w).Meets r e c top ∨
      w ∈ (Icc (0 : ℝ) 1 ∩ (fun u => (G u).arc r (1 - level e)) ⁻¹' (𝓡∂ (2 + 1)).boundary W.W) ∪
        ⋃ i ∈ {i : κ × Bool | i ≠ (c, top)}, {u ∈ Icc (0 : ℝ) 1 | (G u).Meets r e i.1 i.2} := by
    by_cases h1 : (G w).arc r (1 - level e) ∈ (𝓡∂ (2 + 1)).boundary W.W
    · exact .inr (.inl ⟨hw, h1⟩)
    obtain ⟨c', top', h2⟩ := exists_meets h1
    by_cases hi : (c', top') = (c, top)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hi
      exact .inl h2
    · exact .inr (.inr (mem_iUnion₂.2 ⟨(c', top'), hi, hw, h2⟩))
  by_contra h0
  obtain ⟨w, -, ⟨-, h1⟩, h2⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc _ _ (hc (c, top))
    (hb.union ((toFinite {i | i ≠ (c, top)}).isClosed_biUnion fun i _ => hc i))
    (fun w h => (hw w h).imp (⟨h, ·⟩) id) ⟨u, hu, hu, h⟩ ⟨v, hv, (hw v hv).resolve_left h0⟩
  obtain h2 | h2 := h2
  · obtain ⟨x, hx, h1⟩ := h1
    exact (G w).coupon_notMem_boundary c _ (mem_couponSquare hx top) (h1 ▸ h2.2)
  · obtain ⟨i, hi, -, h2⟩ := mem_iUnion₂.1 h2
    obtain ⟨h3, h4⟩ := h2.unique h1
    exact hi (Prod.ext h3 h4)

private theorem Agree.meets_iff {Ω Ω' : FramedGraph W ι κ} (h : Agree Ω Ω') {r : ι} {e : Bool}
    {c : κ} {top : Bool} : Ω.Meets r e c top ↔ Ω'.Meets r e c top := by
  refine exists_congr fun x => and_congr_right fun hx => ?_
  rw [h.1 r (level_mem e), h.2.1 c (mem_couponSquare hx top)]

/-- In isotopic graphs the same ends of arcs lie on the same bases. -/
private theorem Isotopic.meets_iff [Finite κ] {Ω Ω' : FramedGraph W ι κ} (h : Ω.Isotopic Ω') {r : ι}
    {e : Bool} {c : κ} {top : Bool} : Ω.Meets r e c top ↔ Ω'.Meets r e c top := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨G, hG, h2, h3⟩ := h
    exact ih.trans (h2.meets_iff.trans (Iff.trans ⟨hG.meets h0 h1, hG.meets h1 h0⟩ h3.meets_iff))

private theorem Isotopic.isUpright_iff [Finite κ] {Ω Ω' : FramedGraph W ι κ} (h : Ω.Isotopic Ω') :
    Ω.IsUpright ↔ Ω'.IsUpright := by
  simp only [IsUpright, h.meets_iff]

end FramedGraph

namespace RibbonGraph

variable {Γ : RibbonGraph W}

/-- The number of arcs which start on a bottom base or end on a top base. -/
private theorem ncard_legs (h : ∀ r e, ∃ c, (r, e) ∈ Γ.legs c !e) (c : Fin Γ.coupons) (top : Bool) :
    {r | (r, !top) ∈ Γ.legs c top}.ncard = (Γ.legs c top).length := by
  have h1 (i : Fin (Γ.legs c top).length) : ((Γ.legs c top).get i).2 = !top := by
    obtain ⟨c', h2⟩ := h ((Γ.legs c top).get i).1 ((Γ.legs c top).get i).2
    obtain ⟨j, h2⟩ := List.get_of_mem h2
    have h3 := congrArg not (Γ.leg_unique h2.symm).2.1
    rwa [Bool.not_not, eq_comm] at h3
  have h2 : {r | (r, !top) ∈ Γ.legs c top} = range fun i => ((Γ.legs c top).get i).1 := by
    ext r
    constructor
    · intro h
      obtain ⟨i, hi⟩ := List.get_of_mem h
      exact ⟨i, congrArg Prod.fst hi⟩
    · rintro ⟨i, rfl⟩
      have h := List.get_mem (Γ.legs c top) i
      rwa [← Prod.mk.eta (p := (Γ.legs c top).get i), h1] at h
  rw [h2, ← image_univ, ncard_image_of_injective, ncard_univ, Nat.card_fin]
  intro i j hij
  exact Fin.ext (Γ.leg_unique (Prod.ext hij ((h1 i).trans (h1 j).symm))).2.2

/-- The ends of arcs on the bases of a thickened graph. -/
private theorem meets_iff {Ω : FramedGraph W ι κ} {e : Fin Γ.arcs ≃ ι} {e' : Fin Γ.coupons ≃ κ}
    (h : ∀ r, ∀ τ ∈ Icc (0 : ℝ) 1, Ω.arc (e r) τ = Γ.arc r (1 / 2, 1 - τ, 0))
    (h' : ∀ c, ∀ q ∈ couponSquare, Ω.coupon (e' c) q = Γ.coupon c (q.1, q.2, 0)) {r : Fin Γ.arcs}
    {b : Bool} {c : Fin Γ.coupons} {top : Bool} :
    Ω.Meets (e r) b (e' c) top ↔ (r, b) ∈ Γ.legs c top := by
  have hs : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hb : 1 - level b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [level]
  have hl {n i : ℕ} {e top : Bool} {s z : ℝ} :
      joint n i e top s 0 z = ((joint n i e top s 0 z).1, level top, z) := by
    unfold joint
    split_ifs <;> simp
  rw [FramedGraph.Meets, h r _ hb, sub_sub_cancel]
  constructor
  · rintro ⟨x, hx, h1⟩
    have hq : (x, level top) ∈ couponSquare := ⟨hx, level_mem top⟩
    rw [h' c _ hq] at h1
    obtain ⟨b', top', hm, hb'⟩ :=
      Γ.arc_coupon r c _ ⟨hs, level_mem b, hz⟩ _ ⟨hx, level_mem top, hz⟩ h1
    obtain rfl : b = b' := by
      cases b <;> cases b' <;> simp [level] at hb' ⊢
    obtain ⟨i, hi⟩ := List.get_of_mem hm
    have h2 := Γ.arc_level c top' i hs hz
    rw [hi, h1] at h2
    have h3 := Γ.injOn_thick (.inr c) ⟨hx, level_mem top, hz⟩ (joint_mem i _ top' hs hz) h2
    rw [hl] at h3
    have h4 : level top = level top' := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h3
    obtain rfl : top = top' := by
      cases top <;> cases top' <;> simp [level] at h4 ⊢
    exact hm
  · intro hm
    obtain ⟨i, hi⟩ := List.get_of_mem hm
    have h2 := Γ.arc_level c top i hs hz
    rw [hi, hl] at h2
    have h3 := (joint_mem i b top hs hz).1
    exact ⟨_, h3, h2.trans (h' c (_, level top) ⟨h3, level_mem top⟩).symm⟩

/-- A thickened graph is upright if and only if the graph of arcs and coupons is. -/
private theorem isUpright_iff {Ω : FramedGraph W ι κ} {e : Fin Γ.arcs ≃ ι} {e' : Fin Γ.coupons ≃ κ}
    (h : ∀ r, ∀ τ ∈ Icc (0 : ℝ) 1, Ω.arc (e r) τ = Γ.arc r (1 / 2, 1 - τ, 0))
    (h' : ∀ c, ∀ q ∈ couponSquare, Ω.coupon (e' c) q = Γ.coupon c (q.1, q.2, 0)) :
    Γ.IsUpright ↔ Ω.IsUpright := by
  have h1 : (∀ r b, ∃ c, Ω.Meets r b c !b) ↔ ∀ r b, ∃ c, (r, b) ∈ Γ.legs c !b := by
    simp only [← e.forall_congr_right, ← e'.exists_congr_right, meets_iff h h']
  rw [IsUpright, FramedGraph.IsUpright, h1]
  refine and_congr_right fun h2 => ?_
  have h3 (c : Fin Γ.coupons) (top : Bool) :
      {r | Ω.Meets r (!top) (e' c) top}.ncard = (Γ.legs c top).length := by
    rw [← ncard_legs h2, ← ncard_image_of_injective _ e.injective, e.image_eq_preimage_symm]
    refine congrArg ncard (ext fun r => ?_)
    rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, ← meets_iff h h', e.apply_symm_apply]
  have : Finite ι := .of_equiv _ e
  rw [← e'.forall_congr_right]
  refine forall_congr' fun c => ?_
  have h4 := h3 c true
  have h5 := h3 c false
  rw [Bool.not_true] at h4
  rw [Bool.not_false] at h5
  rw [h4, h5, ← h5, ncard_pos]
  rfl

end RibbonGraph

namespace FramedGraph

/-- **Ribbon graphs with their arcs named by the inputs** are up to isotopy the framed graphs of
arcs and coupons whose arcs run from inputs to outputs, with as many outputs as inputs at each
coupon, at least one. -/
theorem isUpright_iff_exists_thickens [Finite ι] [Finite κ] (Ω : FramedGraph W ι κ) :
    Ω.IsUpright ↔ ∃ Ω' : FramedGraph W ι κ, Ω.Isotopic Ω' ∧
      ∃ Γ : FieldTheoryResults.SurgeryHQFT.RibbonGraph W, (RibbonGraph.ofInputs Γ).Thickens Ω' := by
  constructor
  · intro h
    obtain ⟨Ω', h1, Γ, e, e', h2, h3⟩ := Ω.exists_isotopic_thickens
    have h4 : Γ.IsUpright := (RibbonGraph.isUpright_iff (fun r τ hτ => (h2 r τ hτ).1)
      fun c q hq => (h3 c q hq).1).2 (h1.isUpright_iff.1 h)
    exact ⟨Ω', h1, h4.byInputs, finSigmaFinEquiv.symm.trans ((h4.legEquiv false).trans e), e',
      fun r => h2 _, h3⟩
  · rintro ⟨Ω', h1, Γ, e, e', h2, h3⟩
    exact h1.isUpright_iff.2 ((RibbonGraph.isUpright_iff (fun r τ hτ => (h2 r τ hτ).1)
      fun c q hq => (h3 c q hq).1).1 (RibbonGraph.isUpright_ofInputs Γ))

end FramedGraph

end FurtherTheory.GraphHQFT
