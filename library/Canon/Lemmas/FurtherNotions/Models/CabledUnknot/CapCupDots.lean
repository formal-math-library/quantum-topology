/-
Dots on the parallels before and after the cobordism that caps a pair off and bears it anew.
-/
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.CapCupLayers
import Canon.Lemmas.FurtherNotions.Models.Shapes.DotsThrough
import Canon.Lemmas.StatementNotions.CapCup.Map

/-!
# Dots and the cobordism `⌣ ∘ ⌢`

A dot on an old parallel passes through the cobordism, and before the cobordism the dots on the
two parallels of the pair agree: they slide along the annulus that caps the pair off.

## Main results

* `StatementNotions.IsCapCup.totalMap_comp_strandDot_old`
* `StatementNotions.IsCapCup.totalMap_comp_strandDot_new`
-/

open scoped Manifold ContDiff Topology DirectSum
open Lasagna Lasagna.Shape Metric Set Function

noncomputable section

namespace StatementNotions

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {R : Type} [CommRing R] {N : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)} {i : Fin m}
  {p : ℤ × ℤ} {E : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))}

variable (k i) in
/-- The constant strands at the two ends belong to the cobordism. -/
theorem strands_subset_capCup :
    strands (addPair k i) (constPath _) (Icc (1 / 2) (1 / 2)) ⊆
        ofCurves (capCupComp k i) (capCupCurve k i) ∧
      strands (addPair k i) (constPath _) (Icc 1 1) ⊆
        ofCurves (capCupComp k i) (capCupCurve k i) := by
  rw [ofCurves_capCup_straight]
  constructor <;> rintro _ ⟨a, ρ, hρ, s, hs, rfl⟩
  · exact .inl ⟨a, ρ, ⟨hρ.1, hρ.2.trans (by norm_num)⟩, s, hs, rfl⟩
  · exact .inr (.inr ⟨a, ρ, ⟨le_trans (by norm_num) hρ.1, hρ.2⟩, s, hs, rfl⟩)

variable (T k i) in
/-- The cobordism alone, after an identity layer, before one and between two of them. -/
theorem exists_capCupLayers :
    ∃ B B₁ B₂ Y : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i)),
      (IsCapCup T i B ∧ (∀ x, (B.ball ()).toFun x = (1 / 2 : ℝ) • x) ∧
        B.surface.HasShape T (ofCurves (capCupComp k i) (capCupCurve k i))) ∧
      ((∀ x, (B₁.ball ()).toFun x = (1 / 4 : ℝ) • x) ∧
        B₁.surface.HasShape T (ofCurves (capCupComp k i) (capCupCurve k i) ∪
          scale (1 / 2) (strands (addPair k i) (constPath _) (Icc (1 / 2) 1)))) ∧
      ((∀ x, (B₂.ball ()).toFun x = (1 / 4 : ℝ) • x) ∧
        B₂.surface.HasShape T (strands (addPair k i) (constPath _) (Icc (1 / 2) 1) ∪
          scale (1 / 2) (ofCurves (capCupComp k i) (capCupCurve k i)))) ∧
      (∀ x, (Y.ball ()).toFun x = (1 / 8 : ℝ) • x) ∧
        Y.surface.HasShape T (strands (addPair k i) (constPath _) (Icc (1 / 2) 1) ∪
          (scale (1 / 2) (ofCurves (capCupComp k i) (capCupCurve k i)) ∪
            scale (1 / 4) (strands (addPair k i) (constPath _) (Icc (1 / 2) 1)))) := by
  obtain ⟨B, hB, sB⟩ := (isProfile_capCup k i).exists_diagram T (by norm_num)
  obtain ⟨B₁, hB₁, sB₁⟩ := exists_capCupLayer k i (c := 1) (r := 1 / 4) (by norm_num)
    (by norm_num) le_rfl T
  obtain ⟨B₂, hB₂, sB₂⟩ := exists_capCupLayer k i (c := 1 / 2) (r := 1 / 4) (by norm_num)
    (by norm_num) (by norm_num) T
  obtain ⟨Y, hY, sY⟩ := exists_capCupLayer k i (c := 1 / 2) (r := 1 / 8) (by norm_num)
    (by norm_num) (by norm_num) T
  obtain ⟨h0, h1⟩ := strands_subset_capCup k i
  have hS : scale 1 (ofCurves (capCupComp k i) (capCupCurve k i)) =
      ofCurves (capCupComp k i) (capCupCurve k i) := by simp [scale]
  have h0' := image_mono (f := fun q : Fin m × (ℝ × ℂ) × (ℝ × ℂ) =>
    (q.1, ((1 / 2 : ℝ) * q.2.1.1, q.2.1.2), ((1 / 2 : ℝ) * q.2.2.1, q.2.2.2))) h0
  change scale (1 / 2) _ ⊆ scale (1 / 2) _ at h0'
  rw [scale_strands_const _ (by norm_num)] at h0'
  refine ⟨B, B₁, B₂, Y, ⟨⟨fun p _ => hB p, sB.carrier_eq.trans (carrier_capCup T k i),
    sB.normal_eq.trans (normal_capCup T k i)⟩, hB, sB⟩, ⟨hB₁, ?_⟩, ⟨hB₂, ?_⟩, hY, ?_⟩
  · rw [scale_strands_const _ (by norm_num)]
    rw [hS, ← union_assoc, union_eq_right.2 h1] at sB₁
    norm_num at sB₁ ⊢
    exact sB₁
  · norm_num at sB₂ h0' ⊢
    rwa [union_eq_left.2 h0'] at sB₂
  · rw [scale_strands_const _ (by norm_num)]
    norm_num at sY ⊢
    exact sY

/-- All cobordisms `⌣ ∘ ⌢` have the same map. -/
theorem IsCapCup.totalMap_eq (A : Theory.{0} R N) (h : IsCapCup T i E)
    {E' : Diagram (fun _ : Unit => cable T (addPair k i)) (cable T (addPair k i))}
    (h' : IsCapCup T i E') : A.totalMap E = A.totalMap E' := by
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.totalMap_of]
  exact h.of_evaluate_eq A h' d v

/-- **Dots on old parallels pass** through the cobordism. -/
theorem IsCapCup.totalMap_comp_strandDot_old (A : Theory.{0} R N) (h : IsCapCup T i E)
    (a : Strand k) (hp : Even p.1) (x : A.space roundUnknot p) :
    A.totalMap E ∘ₗ A.strandDot T (Strand.old i a) x =
      A.strandDot T (Strand.old i a) x ∘ₗ A.totalMap E := by
  obtain ⟨B, B₁, B₂, Y, ⟨hE, hB, sB⟩, ⟨hB₁, sB₁⟩, ⟨hB₂, sB₂⟩, hY, sY⟩ := exists_capCupLayers T k i
  obtain ⟨h1, h2, -⟩ := Strand.old_spec k i a
  rw [h.totalMap_eq A hE]
  refine A.totalMap_comp_strandDot hB sB hB₁ sB₁ hB₂ sB₂ hY sY rfl (w := fun _ => a.point)
    continuousOn_const h2.symm h2.symm (fun ρ hρ => ?_) hp x
  rw [ofCurves_capCup, h1]
  exact ⟨_, .inl ⟨a, ρ, hρ, 1, one_pos, rfl⟩⟩

/-- **Dots on the pair** agree before the cobordism. -/
theorem IsCapCup.totalMap_comp_strandDot_new (A : Theory.{0} R N) (h : IsCapCup T i E)
    (x : A.space roundUnknot p) :
    A.totalMap E ∘ₗ A.strandDot T (Strand.newNeg k i) x =
      A.totalMap E ∘ₗ A.strandDot T (Strand.newPos k i) x := by
  obtain ⟨B, B₁, -, -, ⟨hE, hB, sB⟩, ⟨hB₁, sB₁⟩, -⟩ := exists_capCupLayers T k i
  rw [h.totalMap_eq A hE]
  obtain ⟨I₁, hI₁, sI₁, hF, ⟨ρ₀, hρ₀, t₀, e₀⟩, -⟩ :=
    (exists_strandDotting T (Strand.newPos k i)).choose_spec
  obtain ⟨I₂, hI₂, sI₂, hF', ⟨ρ₁, hρ₁, t₁, e₁⟩, -⟩ :=
    (exists_strandDotting T (Strand.newNeg k i)).choose_spec
  have i₁ := Shape.isInsertion hI₁ hB hB₁ (by norm_num) sI₁ sB sB₁ rfl
  have i₂ := Shape.isInsertion hI₂ hB hB₁ (by norm_num) sI₂ sB sB₁ rfl
  obtain ⟨G, hG, hGb, hGe⟩ := A.exists_dotMap_inner i₁ hF
  obtain ⟨G', hG', hG'b, hG'e⟩ := A.exists_dotMap_inner i₂ hF'
  have c0 : capCupCurve k i (.inr false) 0 = (1 / 2, (Strand.newPos k i).point) :=
    Prod.ext (by simp [capCupCurve, cappedRadius]) (pairArc_ends k i).1
  have c1 : capCupCurve k i (.inr false) 1 = (1 / 2, (Strand.newNeg k i).point) :=
    Prod.ext (by simp [capCupCurve, cappedRadius]) (pairArc_ends k i).2
  have hline : ∀ z : ℂ, IsPreconnected ((fun ρ : ℝ => (ρ, z)) '' Ioc (1 / 4 : ℝ) (1 / 2)) :=
    fun z => isPreconnected_Ioc.image _ (by fun_prop)
  have harc : IsPreconnected (capCupCurve k i (.inr false) '' Icc 0 1) :=
    isPreconnected_Icc.image _ (contDiff_capCupCurve k i _).continuous.continuousOn
  have hend : ∀ z : ℂ, ((1 / 2, z) : ℝ × ℂ) ∈ (fun ρ : ℝ => (ρ, z)) '' Ioc (1 / 4 : ℝ) (1 / 2) :=
    fun z => ⟨1 / 2, by norm_num, rfl⟩
  have hP := IsPreconnected.union _ (.inr (c1 ▸ mem_image_of_mem _ (by simp)))
    (hend (Strand.newNeg k i).point) (IsPreconnected.union _ (hend (Strand.newPos k i).point)
      (c0 ▸ mem_image_of_mem _ (by simp)) (hline _) harc) (hline _)
  have hPS : ∀ q ∈ (fun ρ : ℝ => (ρ, (Strand.newPos k i).point)) '' Ioc (1 / 4 : ℝ) (1 / 2) ∪
      capCupCurve k i (.inr false) '' Icc 0 1 ∪
        (fun ρ : ℝ => (ρ, (Strand.newNeg k i).point)) '' Ioc (1 / 4 : ℝ) (1 / 2),
      (∃ v, (i, q, v) ∈ ofCurves (capCupComp k i) (capCupCurve k i) ∪
        scale (1 / 2) (strands (addPair k i) (constPath _) (Icc (1 / 2) 1))) ∧
          q.1 ∈ Ioo (1 / 4 : ℝ) 1 := by
    rw [scale_strands_const _ (by norm_num)]
    rintro _ ((⟨ρ, hρ, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨ρ, hρ, rfl⟩)
    · exact ⟨⟨_, .inr ⟨Strand.newPos k i, ρ, ⟨by linarith [hρ.1], by linarith [hρ.2]⟩, 1, one_pos,
        rfl⟩⟩, hρ.1, by linarith [hρ.2]⟩
    · have := (radius_bounds hu).1
      exact ⟨⟨_, .inl ⟨.inr false, u, hu, 1, one_pos, rfl⟩⟩, lt_of_lt_of_le (by norm_num) this.1,
        lt_of_le_of_lt this.2 (by norm_num)⟩
    · exact ⟨⟨_, .inr ⟨Strand.newNeg k i, ρ, ⟨by linarith [hρ.1], by linarith [hρ.2]⟩, 1, one_pos,
        rfl⟩⟩, hρ.1, by linarith [hρ.2]⟩
  obtain ⟨hZ, hZS⟩ := exists_sheet (by norm_num) hB₁ sB₁ hP hPS
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    mem_closedBall_self zero_le_one
  have hhalf : ∀ (a : Strand (addPair k i)) (ρ t : ℝ),
      (1 / 2 : ℝ) • shellMap T a.1 (ρ, t, a.point) = shellMap T a.1 (ρ / 2, t, a.point) :=
    fun a ρ t => by
      simp only [shellMap, smul_smul]
      congr 1
      ring
  have hZ₀ : (G.ball none).toFun 0 = shellMap T i (ρ₀ / 2, t₀, (Strand.newPos k i).point) := by
    rw [hGb h0, comp_apply, hB, e₀]
    exact hhalf _ _ _
  have hZ₁ : (G'.ball none).toFun 0 = shellMap T i (ρ₁ / 2, t₁, (Strand.newNeg k i).point) := by
    rw [hG'b h0, comp_apply, hB, e₁]
    exact hhalf _ _ _
  have key := A.dotMap_eq_of_slide hG hG' hZ hZS
    (hZ₀ ▸ ⟨((ρ₀ / 2, (Strand.newPos k i).point), t₀), ⟨.inl (.inl ⟨ρ₀ / 2,
      ⟨by linarith [hρ₀.1], by linarith [hρ₀.2]⟩, rfl⟩), mem_univ _⟩, rfl⟩)
    (hZ₁ ▸ ⟨((ρ₁ / 2, (Strand.newNeg k i).point), t₁), ⟨.inr ⟨ρ₁ / 2,
      ⟨by linarith [hρ₁.1], by linarith [hρ₁.2]⟩, rfl⟩, mem_univ _⟩, rfl⟩) x
  rw [← hG'e, ← hGe] at key
  exact key

end StatementNotions

end
