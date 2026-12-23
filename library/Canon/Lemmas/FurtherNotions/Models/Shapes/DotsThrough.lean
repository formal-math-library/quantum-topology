/-
Dots pass through bare annuli and braids.
-/
import Canon.Lemmas.FurtherNotions.Models.Shapes.LowerBraid
import Canon.Models.StatementNotions.Shapes.BareMap
import Canon.Models.StatementNotions.Shapes.StrandDot

/-!
# Dots pass through layers

Between two identity layers, the sheet that a strand sweeps in a layer joins the open annulus of
the strand to that of its end.  So a dot before a bare annulus is the dot on the old strand after
it, and a dot before a braid is the dot on the image strand after it.

## Main results

* `Lasagna.Theory.bareMap_comp_strandDot`: through a bare annulus.
* `Lasagna.Theory.exists_braid_strandDot`: through braids of every permutation.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {R : Type} [CommRing R] {N : ℕ} {k k' : (Fin m → ℕ) × (Fin m → ℕ)} {p : ℤ × ℤ}

namespace Shape

/-- A flat braid stands still before and after, and its strands never meet. -/
theorem flatBraid_rest {σ : CablePerm k} {γ : Strand k → ℝ → ℂ} (h : IsFlatBraid σ γ) :
    (∀ a ρ, ρ ≤ 1 / 2 → γ a ρ = a.point ∧ deriv (γ a) ρ = 0) ∧
    (∀ a ρ, 1 ≤ ρ → γ a ρ = (σ.onStrands a).point ∧ deriv (γ a) ρ = 0) ∧
    ∀ a b ρ, a.1 = b.1 → γ a ρ = γ b ρ → a = b := by
  have hd : ∀ a ρ, HasDerivAt (γ a) (deriv (γ a) ρ) ρ := fun a ρ =>
    ((h.1.1 a).differentiable (by simp) ρ).hasDerivAt
  refine ⟨fun a ρ hρ => ⟨(h.2 a).1 ρ hρ, ?_⟩, fun a ρ hρ => ⟨(h.2 a).2 ρ hρ, ?_⟩,
    fun a b ρ hab he => ?_⟩
  · exact (uniqueDiffOn_Iic (1 / 2) ρ hρ).eq_deriv _ (hd a ρ).hasDerivWithinAt
      ((hasDerivWithinAt_const ρ (Iic (1 / 2)) a.point).congr (fun x hx => (h.2 a).1 x hx)
        ((h.2 a).1 ρ hρ))
  · exact (uniqueDiffOn_Ici 1 ρ hρ).eq_deriv _ (hd a ρ).hasDerivWithinAt
      ((hasDerivWithinAt_const ρ (Ici 1) (σ.onStrands a).point).congr
        (fun x hx => (h.2 a).2 x hx) ((h.2 a).2 ρ hρ))
  · rcases le_or_gt ρ (1 / 2) with hr | hr
    · exact Strand.point_injective hab (by rw [← (h.2 a).1 ρ hr, ← (h.2 b).1 ρ hr, he])
    · rcases le_or_gt 1 ρ with hr' | hr'
      · refine σ.onStrands.injective (Strand.point_injective ?_
          (by rw [← (h.2 a).2 ρ hr', ← (h.2 b).2 ρ hr', he]))
        rw [(BraidShell.onStrands_fst σ a).1, (BraidShell.onStrands_fst σ b).1, hab]
      · exact h.1.2.2.2 a b ρ ⟨hr.le, hr'.le⟩ hab he

end Shape

open Shape in
/-- **A dot passes through a layer** along the path of its strand, given the diagrams of the
layer after, before and between identity layers. -/
theorem Theory.totalMap_comp_strandDot (A : Theory.{0} R N) {S : Shape m}
    {B B₁ B₂ Y : Diagram (fun _ : Unit => cable T k) (cable T k')}
    (hB : ∀ x, (B.ball ()).toFun x = (1 / 2 : ℝ) • x) (sB : B.surface.HasShape T S)
    (hB₁ : ∀ x, (B₁.ball ()).toFun x = (1 / 4 : ℝ) • x)
    (sB₁ : B₁.surface.HasShape T (S ∪ scale (1 / 2) (strands k (constPath k) (Icc (1 / 2) 1))))
    (hB₂ : ∀ x, (B₂.ball ()).toFun x = (1 / 4 : ℝ) • x)
    (sB₂ : B₂.surface.HasShape T (strands k' (constPath k') (Icc (1 / 2) 1) ∪ scale (1 / 2) S))
    (hY : ∀ x, (Y.ball ()).toFun x = (1 / 8 : ℝ) • x)
    (sY : Y.surface.HasShape T (strands k' (constPath k') (Icc (1 / 2) 1) ∪
      (scale (1 / 2) S ∪ scale (1 / 4) (strands k (constPath k) (Icc (1 / 2) 1)))))
    {a : Strand k} {a' : Strand k'} (hi : a'.1 = a.1) {w : ℝ → ℂ}
    (hw : ContinuousOn w (Icc (1 / 2) 1)) (hw0 : w (1 / 2) = a.point) (hw1 : w 1 = a'.point)
    (hmem : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, ∃ v, (a.1, (ρ, w ρ), v) ∈ S) (hp : Even p.1)
    (x : A.space roundUnknot p) :
    A.totalMap B ∘ₗ A.strandDot T a x = A.strandDot T a' x ∘ₗ A.totalMap B := by
  obtain ⟨I₁, hI₁, sI₁, hF, ⟨ρ₀, hρ₀, t₀, e₀⟩, -⟩ := (exists_strandDotting T a).choose_spec
  obtain ⟨I₂, hI₂, sI₂, hF', ⟨ρ₁, hρ₁, t₁, e₁⟩, -⟩ := (exists_strandDotting T a').choose_spec
  let P : Set (ℝ × ℂ) :=
    (fun ρ => (ρ, w (max (1 / 2) (min 1 (2 * ρ))))) '' Ioo (1 / 8 : ℝ) 1
  have hclamp : ∀ ρ : ℝ, max (1 / 2) (min 1 (2 * ρ)) ∈ Icc (1 / 2 : ℝ) 1 := fun ρ =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hP : IsPreconnected P := isPreconnected_Ioo.image _
    (continuousOn_id.prodMk (hw.comp (by fun_prop) fun ρ _ => hclamp ρ))
  have hlow : ∀ ρ : ℝ, ρ ≤ 1 / 4 → max (1 / 2) (min 1 (2 * ρ)) = 1 / 2 := fun ρ h =>
    max_eq_left ((min_le_right _ _).trans (by linarith))
  have hhigh : ∀ ρ : ℝ, 1 / 2 ≤ ρ → max (1 / 2) (min 1 (2 * ρ)) = 1 := fun ρ h => by
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  have hPS : ∀ q ∈ P, (∃ v, (a.1, q, v) ∈ strands k' (constPath k') (Icc (1 / 2) 1) ∪
      (scale (1 / 2) S ∪ scale (1 / 4) (strands k (constPath k) (Icc (1 / 2) 1)))) ∧
      q.1 ∈ Ioo (1 / 8 : ℝ) 1 := by
    rintro _ ⟨ρ, hρ, rfl⟩
    refine ⟨?_, hρ⟩
    have hsc : ∀ (c : ℝ) (S' : Shape m) (r : ℝ) (z : ℂ) (v : ℝ × ℂ), (a.1, (r, z), v) ∈ S' →
        (a.1, (c * r, z), (c * v.1, v.2)) ∈ scale c S' := fun c S' r z v hv => ⟨_, hv, rfl⟩
    rcases le_or_gt ρ (1 / 4) with h | h
    · have h4 := hsc (1 / 4) (strands k (constPath k) (Icc (1 / 2) 1)) (4 * ρ) a.point
        ((1 * a.direction) • ((1 : ℝ), deriv (constPath k a) (4 * ρ)))
        ⟨a, 4 * ρ, ⟨by linarith [hρ.1], by linarith⟩, 1, one_pos, rfl⟩
      rw [show (1 : ℝ) / 4 * (4 * ρ) = ρ by ring] at h4
      simp only [hlow ρ h, hw0]
      exact ⟨_, .inr (.inr h4)⟩
    · rcases le_or_gt ρ (1 / 2) with h' | h'
      · obtain ⟨v, hv⟩ := hmem (2 * ρ) ⟨by linarith, by linarith⟩
        have h2 := hsc (1 / 2) _ (2 * ρ) _ v hv
        rw [show (1 : ℝ) / 2 * (2 * ρ) = ρ by ring] at h2
        simp only [min_eq_right (show 2 * ρ ≤ 1 by linarith),
          max_eq_right (show 1 / 2 ≤ 2 * ρ by linarith)]
        exact ⟨_, .inr (.inl h2)⟩
      · simp only [hhigh ρ h'.le, hw1, ← hi]
        exact ⟨_, .inl ⟨a', ρ, ⟨h'.le, hρ.2.le⟩, 1, one_pos, rfl⟩⟩
  obtain ⟨hZ, hZS⟩ := exists_sheet (by norm_num) hY sY hP hPS
  refine A.totalMap_comp_dotMap hI₁ sI₁ hI₂ sI₂ hB sB hB₁ sB₁ hB₂ sB₂ hY sY hF hF' hZ hZS
    ⟨((ρ₀ / 4, a.point), t₀), ⟨⟨ρ₀ / 4, ⟨by linarith [hρ₀.1], by linarith [hρ₀.2]⟩, ?_⟩,
      mem_univ _⟩, ?_⟩
    ⟨((ρ₁, a'.point), t₁), ⟨⟨ρ₁, ⟨by linarith [hρ₁.1], hρ₁.2⟩, ?_⟩, mem_univ _⟩, ?_⟩ hp x
  · simp only [hlow (ρ₀ / 4) (by linarith [hρ₀.2]), hw0]
  · rw [e₀]
    show shellMap T a.1 (ρ₀ / 4, t₀, a.point) = (1 / 4 : ℝ) • _
    simp only [shellMap, smul_smul]
    congr 1
    ring
  · simp only [hhigh ρ₁ hρ₁.1.le, hw1]
  · rw [e₁, hi]

/-- **A dot before a bare annulus** is the dot on the old strand after it. -/
theorem Theory.bareMap_comp_strandDot (A : Theory.{0} R N) (i : Fin m) (a : Strand k)
    (hp : Even p.1) (x : A.space roundUnknot p) :
    A.bareMap T k i ∘ₗ A.strandDot T a x =
      A.strandDot T (Strand.old i a) x ∘ₗ A.bareMap T k i := by
  obtain ⟨hε0, hεw⟩ := Shape.half_endWidth_mem T k i
  set ε := Shape.endWidth T k i / 2
  have hε' : ε < 1 / 4 := hεw.trans_le (Shape.endWidth_spec T k i).2
  obtain ⟨B, hB, sB⟩ := Shape.exists_bareLayer T k i hε0 hε'
  have hlayer : ∀ {r c : ℝ}, 0 < r → c ≤ 1 → r < 3 / 4 * c →
      ∃ D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k i)),
        (∀ x, (D.ball ()).toFun x = r • x) ∧ D.surface.HasShape T
          (Shape.strands k (Shape.constPath k) (Icc r 1) ∪ Shape.bornShape k i ε c) :=
    fun hr hc hrc => Shape.exists_bornLayer T k i hr hε0 hε' hc hrc (Shape.constPath k)
      (fun _ => contDiff_const) id (fun _ => ⟨rfl, rfl⟩) surjective_id (fun _ => rfl)
      (fun _ => rfl) (fun _ _ _ _ h e => Strand.point_injective h e)
      fun b hb _ _ _ hs => Shape.bornArc_ne_point k i b hb hs
  obtain ⟨B₁, hB₁, sB₁⟩ := hlayer (r := 1 / 4) (c := 1) (by norm_num) le_rfl (by norm_num)
  obtain ⟨B₂, hB₂, sB₂⟩ := hlayer (r := 1 / 4) (c := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨Y, hY, sY⟩ := hlayer (r := 1 / 8) (c := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hborn : Shape.bornShape k i ε (1 / 2) = Shape.scale (1 / 2) (Shape.bornShape k i ε 1) ∪
      Shape.pairStrands k i (Icc (1 / 2) 1) := by
    rw [Shape.scale_bornShape_union k i hε0 hε' one_pos le_rfl (by norm_num) (by norm_num),
      mul_one]
  have hscale : ∀ c : ℝ, 0 < c →
      Shape.scale c (Shape.strands k (Shape.constPath k) (Icc (1 / 2) 1)) =
        Shape.strands k (Shape.constPath k) (Icc (c / 2) c) := fun c hc => by
    rw [Shape.scale_strands_const k hc, mul_one, mul_one_div]
  rw [← A.totalMap_eq_bareMap ⟨hε0, hεw⟩ B hB sB]
  refine A.totalMap_comp_strandDot hB sB hB₁ ?_ hB₂ ?_ hY ?_ (Strand.fst_old a)
    (w := fun _ => a.point) continuousOn_const rfl (Strand.point_old a).symm
    (fun ρ hρ => ⟨_, .inl ⟨a, ρ, hρ, 1, one_pos, rfl⟩⟩) hp x
  · convert sB₁ using 1
    rw [Shape.bareShape, hscale _ (by norm_num), show (1 : ℝ) / 2 / 2 = 1 / 4 by norm_num,
      ← Shape.strands_Icc_union k (w := Shape.constPath k) (show (1 : ℝ) / 4 ≤ 1 / 2 by norm_num)
        (show (1 : ℝ) / 2 ≤ 1 by norm_num)]
    ac_rfl
  · convert sB₂ using 1
    rw [Shape.bareShape, Shape.scale_union, hscale _ (by norm_num),
      show (1 : ℝ) / 2 / 2 = 1 / 4 by norm_num, Shape.strands_addPair, hborn,
      ← Shape.strands_Icc_union k (w := Shape.constPath k) (show (1 : ℝ) / 4 ≤ 1 / 2 by norm_num)
        (show (1 : ℝ) / 2 ≤ 1 by norm_num)]
    ac_rfl
  · convert sY using 1
    rw [Shape.bareShape, Shape.scale_union, hscale _ (by norm_num), hscale _ (by norm_num),
      show (1 : ℝ) / 2 / 2 = 1 / 4 by norm_num, show (1 : ℝ) / 4 / 2 = 1 / 8 by norm_num,
      Shape.strands_addPair, hborn,
      ← Shape.strands_Icc_union k (w := Shape.constPath k) (show (1 : ℝ) / 8 ≤ 1 / 2 by norm_num)
        (show (1 : ℝ) / 2 ≤ 1 by norm_num),
      ← Shape.strands_Icc_union k (w := Shape.constPath k) (show (1 : ℝ) / 8 ≤ 1 / 4 by norm_num)
        (show (1 : ℝ) / 4 ≤ 1 / 2 by norm_num)]
    ac_rfl

open Shape in
/-- **A dot before a braid** that rests at both ends is the dot on the image strand after it. -/
theorem Theory.totalMap_flatBraid_comp_strandDot (A : Theory.{0} R N) {b : CableBraid k}
    (hflat : IsFlatBraid b.perm b.path) {B : Diagram (fun _ : Unit => cable T k) (cable T k)}
    (hB : ∀ x, (B.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (sB : B.surface.HasShape T (strands k b.path (Icc (1 / 2) 1))) (a : Strand k)
    (hp : Even p.1) (x : A.space roundUnknot p) :
    A.totalMap B ∘ₗ A.strandDot T a x =
      A.strandDot T (b.perm.onStrands a) x ∘ₗ A.totalMap B := by
  set σ := b.perm
  obtain ⟨hlow, hhigh, hinj⟩ := flatBraid_rest hflat
  have hkeep : ∀ a, (σ.onStrands a).1 = a.1 ∧ (σ.onStrands a).direction = a.direction :=
    fun a => ⟨(BraidShell.onStrands_fst σ a).1, CablePerm.direction_onStrands σ a⟩
  let w₂ : Strand k → ℝ → ℂ := fun a ρ => b.path a (ρ / (1 / 2))
  have hγ := hflat.1.1
  have hw₂ : ∀ a, ContDiff ℝ ∞ (w₂ a) := fun a => (hγ a).comp (contDiff_id.div_const _)
  have hw₂v : ∀ a ρ, ρ ≤ 1 / 4 → w₂ a ρ = a.point := fun a ρ h =>
    (hlow a _ (by rw [div_le_iff₀ (by norm_num)]; linarith)).1
  have hw₂d : ∀ a ρ, deriv (w₂ a) ρ = (2 : ℝ) • deriv (b.path a) (ρ / (1 / 2)) := fun a ρ => by
    have h := ((hγ a).differentiable (by simp) (ρ / (1 / 2))).hasDerivAt.scomp ρ
      ((hasDerivAt_id ρ).div_const (1 / 2 : ℝ))
    show deriv (b.path a ∘ fun x => id x / (1 / 2)) ρ = _
    rw [h.deriv]
    norm_num
  have hw₂1 : ∀ a, w₂ a 1 = (σ.onStrands a).point := fun a => (hhigh a _ (by norm_num)).1
  obtain ⟨B₁, hB₁, sB₁⟩ := exists_strandDiagram T (r := 1 / 4) ⟨by norm_num, by norm_num⟩ b.path hγ
    σ.onStrands hkeep (fun a => (hlow a _ (by norm_num)).1)
    (fun a => (hhigh a _ le_rfl).1) fun a c ρ _ => hinj a c ρ
  obtain ⟨B₂, hB₂, sB₂⟩ := exists_strandDiagram T (r := 1 / 4) ⟨by norm_num, by norm_num⟩ w₂ hw₂
    σ.onStrands hkeep (fun a => hw₂v a _ le_rfl) hw₂1
    fun a c ρ _ => hinj a c _
  obtain ⟨Y, hY, sY⟩ := exists_strandDiagram T (r := 1 / 8) ⟨by norm_num, by norm_num⟩ w₂ hw₂
    σ.onStrands hkeep (fun a => hw₂v a _ (by norm_num)) hw₂1
    fun a c ρ _ => hinj a c _
  have h12 : scale (1 / 2) (strands k b.path (Icc (1 / 2) 1)) =
      strands k w₂ (Icc (1 / 4) (1 / 2)) := by
    rw [scale_strands (by norm_num) _ _ fun a => (hγ a).differentiable (by simp),
      image_mul_left_Icc' (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
    rfl
  have hout : strands k w₂ (Icc (1 / 2) 1) = strands k (constPath k) (Icc (1 / 2) 1) :=
    strands_eq_const_of_rest σ.onStrands hkeep fun a ρ hρ => by
      obtain ⟨h1, h2⟩ := hhigh a (ρ / (1 / 2))
        (by rw [le_div_iff₀ (by norm_num)]; linarith [hρ.1])
      exact ⟨h1, by rw [hw₂d, h2, smul_zero]⟩
  refine A.totalMap_comp_strandDot hB sB hB₁ ?_ hB₂ ?_ hY ?_ (hkeep a).1
    (hγ a).continuous.continuousOn (hlow a _ le_rfl).1 (hhigh a _ le_rfl).1
    (fun ρ hρ => ⟨_, a, ρ, hρ, 1, one_pos, rfl⟩) hp x
  · convert sB₁ using 1
    rw [scale_strands_const k (by norm_num), ← strands_eq_const_of_rest (Equiv.refl _)
      (fun _ => ⟨rfl, rfl⟩) (w := b.path) fun c ρ hρ =>
        hlow c ρ (by linarith [hρ.2]), union_comm]
    norm_num
    rw [strands_Icc_union k (by norm_num) (by norm_num)]
  · convert sB₂ using 1
    rw [h12, ← hout, union_comm, strands_Icc_union k (by norm_num) (by norm_num)]
  · convert sY using 1
    rw [h12, scale_strands_const k (by norm_num), ← hout, ← strands_eq_const_of_rest (Equiv.refl _)
      (fun _ => ⟨rfl, rfl⟩) (w := w₂) fun c ρ hρ => ⟨hw₂v c ρ (by linarith [hρ.2]), by
        rw [hw₂d, (hlow c _ (by rw [div_le_iff₀ (by norm_num)]; linarith [hρ.2])).2, smul_zero]⟩]
    norm_num
    rw [union_comm (strands k w₂ (Icc (1 / 4) (1 / 2))), strands_Icc_union k (by norm_num)
      (by norm_num), union_comm, strands_Icc_union k (by norm_num) (by norm_num)]

open Shape in
/-- **A dot before a braid** is the dot on the image strand after it, for a braid of each
permutation. -/
theorem Theory.exists_braid_strandDot (A : Theory.{0} R N) (σ : CablePerm k) :
    ∃ (b : CableBraid k) (E : Diagram (fun _ : Unit => cable T k) (cable T k)),
      b.perm = σ ∧ E.IsBraid T b ∧ ∀ (a : Strand k) {p : ℤ × ℤ}, Even p.1 →
        ∀ x : A.space roundUnknot p,
          A.totalMap E ∘ₗ A.strandDot T a x =
            A.strandDot T (σ.onStrands a) x ∘ₗ A.totalMap E := by
  obtain ⟨b, rfl, hflat, -⟩ := exists_lowerBraid σ
  obtain ⟨hlow, hhigh, hinj⟩ := flatBraid_rest hflat
  obtain ⟨B, hB, sB⟩ := exists_strandDiagram T (r := 1 / 2) ⟨by norm_num, by norm_num⟩ b.path
    hflat.1.1 b.perm.onStrands (fun a => ⟨(BraidShell.onStrands_fst _ a).1,
      CablePerm.direction_onStrands _ a⟩) (fun a => (hlow a _ le_rfl).1)
    (fun a => (hhigh a _ le_rfl).1) fun a c ρ _ => hinj a c ρ
  exact ⟨b, B, rfl, isBraid_of_hasShape T b hB sB,
    fun a _ => A.totalMap_flatBraid_comp_strandDot hflat hB sB a⟩

end Lasagna

end
