/-
The product of two steps at the seam.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SeamEnds
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepCounts
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepLensWindow
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepProduct

/-!
# The product at the seam

Two steps at the seam cross once left and once right of the core of the meridian, and between the
crossings they bound a lens that misses the radius of the longitude at both basepoints when it
does so at one of them, as where the strands are in a row above it.  On the side where the lens
rises, the half of it beside the core is a region of a translate whose vertices are the crossing
and the two corners on the core, so the twisted product of the crossing and the lower corner is
the upper corner, without a label.

## Main results

* `KnotFloer.SurgeryFormula.IsStepSystem.sweep_middle`: the longitude's radius between the strands.
* `KnotFloer.SurgeryFormula.IsStepSystem.exists_generic_seamProduct`: the product at the seam.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F : WindingFrame S (t + 1)}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ}
  {N₀ : ℤ} {ε b' b η : ℝ} {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S} {d r : ℤ}
  {l₁ h₁ l₂ h₂ : ℝ}
  (D : IsStepSystem T φT ι F a₀ δ₀ σ q N₀ ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂)
  (hfree' : ∀ j (x : ℝ), |x| ≤ 1 / 4 → F.s₀ ≠ L' j x)
  (hfree : ∀ j (x : ℝ), |x| ≤ 1 / 4 → F.s₀ ≠ L j x)

include D hfree' hfree

omit [RiemannSurface S] in
/-- **Between the basepoints the radius of the longitude stays out** of the gap of two strands
when it is out at one height there. -/
theorem IsStepSystem.sweep_middle {i : ℤ} {x₀ : ℝ} (hx₀ : |x₀| ≤ 1 / 4)
    (hsweep : ∀ k : ℤ, F.s₀ + k * (2 * π) ∉ uIcc (L' (i + d) x₀) (L i x₀)) {x : ℝ}
    (hx : |x| ≤ 1 / 4) (k : ℤ) : F.s₀ + k * (2 * π) ∉ uIcc (L' (i + d) x) (L i x) := by
  have hne : ∀ {M : ℤ → ℝ → ℝ} {c : ℝ}, IsBandStrands q N₀ ε c M →
      (∀ j (x : ℝ), |x| ≤ 1 / 4 → F.s₀ ≠ M j x) → ∀ j, ∀ y ∈ uIcc x x₀,
      M j y ≠ F.s₀ + k * (2 * π) := fun {M c} hM hf j y hy he => by
    have hy' : |y| ≤ 1 / 4 := abs_le.2 (uIcc_subset_Icc (abs_le.1 hx) (abs_le.1 hx₀) hy)
    refine hf (j + -k * q) y hy' ?_
    rw [hM.add_mul, he]
    push_cast
    ring
  intro hmem
  set c := F.s₀ + k * (2 * π)
  have hlo : ∀ {M : ℤ → ℝ → ℝ} {e : ℝ}, IsBandStrands q N₀ ε e M →
      (∀ j (x : ℝ), |x| ≤ 1 / 4 → F.s₀ ≠ M j x) → ∀ j,
      (M j x ≤ c → M j x₀ ≤ c) ∧ (c ≤ M j x → c ≤ M j x₀) := fun {M e} hM hf j =>
    ⟨fun h => (sub_pos.1 (pos_of_forall_ne (f := fun y => c - M j y)
        (continuous_const.sub (hM.contDiff j).continuous) (a := x)
        (sub_pos.2 (h.lt_of_ne (hne hM hf j x left_mem_uIcc)))
        fun y hy e => hne hM hf j y hy (sub_eq_zero.1 e).symm)).le,
      fun h => (sub_pos.1 (pos_of_forall_ne (f := fun y => M j y - c)
        ((hM.contDiff j).continuous.sub continuous_const) (a := x)
        (sub_pos.2 (h.lt_of_ne (hne hM hf j x left_mem_uIcc).symm))
        fun y hy e => hne hM hf j y hy (sub_eq_zero.1 e))).le⟩
  obtain ⟨u, w⟩ := hlo D.upper.strands hfree' (i + d)
  obtain ⟨u', w'⟩ := hlo D.lower.strands hfree i
  refine hsweep k (mem_uIcc.2 ((mem_uIcc.1 hmem).imp (fun h => ?_) fun h => ?_))
  exacts [⟨u h.1, w' h.2⟩, ⟨u' h.1, w h.2⟩]

/-- **The product at the seam.**  Where the strands cross on both sides of the core,
with the radius of the longitude out of their gap at `w`, and the hat differential of the two
steps vanishes, at generic paths near the complex structure a crossing and the two corners on
the core are cycles at `(w, w, z)` and every generic set of families holds one at which the
product of the crossing and the lower corner is the upper one. -/
theorem IsStepSystem.exists_generic_seamProduct [Nonempty S] [PreconnectedSpace S]
    [Fact (1 ≤ (3 : ℝ≥0∞))] (hh₁ : h₁ ≤ 0) (hl₂ : 0 ≤ l₂) {i : ℤ} (hi : (q : ℤ) ∣ i - r)
    (hsweep : ∀ k : ℤ, F.s₀ + k * (2 * π) ∉ uIcc (L' (i + d) (-(1 / 4))) (L i (-(1 / 4))))
    (hadm : (D.quadruple F.wPoint (D.wPoint_notMem hfree' hfree)).IsAdmissible)
    (Δ : MultiAnalyticData (D.quadruple F.wPoint (D.wPoint_notMem hfree' hfree)))
    (I : MinusParity.SystemInputs)
    (hhat : (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
      (D.isMovePair.diagram (fun e => e.elim (D.wPoint_notMem hfree' hfree 1)
        (D.wPoint_notMem hfree' hfree 2) : F.wPoint ∉ circleSet (waveFamily F v' γ') ∪
          circleSet (waveFamily F v γ))).hatDifferential J = 0) :
    let Q₀ := D.quadruple F.wPoint (D.wPoint_notMem hfree' hfree)
    ∃ (μ : Gen (Q₀.curve 1) (Q₀.curve 2)) (θ' : Gen (Q₀.curve 1) (Q₀.curve 3))
      (θ'' : Gen (Q₀.curve 2) (Q₀.curve 3)),
      θ'.1 = moveTuple F v' 0 (F.band F.μ (L' (i + d) 0, 0)) ∧
      θ''.1 = moveTuple F v 0 (F.band F.μ (L i 0, 0)) ∧ ∀ N m : ℕ,
      ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace Q₀.Surface Q₀.d) : Q₀.PathOn),
        ∃ P₁₂ P₂₃ P₁₃ : Q₀.PathOn → Prop,
        (Δ.pairData 1 2 (by decide)).HoldsForGenericPath P₁₂ ∧
        (Δ.pairData 2 3 (by decide)).HoldsForGenericPath P₂₃ ∧
        (Δ.pairData 1 3 (by decide)).HoldsForGenericPath P₁₃ ∧
        ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
          (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
          P₁₂ J₁ → P₂₃ J₂ → P₁₃ J₃ →
          (∀ y, discSum (twistedValue N m) (Q₀.curve 1) (Q₀.curve 2)
            ![F.wPoint, F.wPoint, F.zPoint] J₁ μ y = 0) ∧
          (∀ y, discSum (twistedValue N m) (Q₀.curve 1) (Q₀.curve 3)
            ![F.wPoint, F.wPoint, F.zPoint] J₃ θ' y = 0) ∧
          (∀ y, discSum (twistedValue N m) (Q₀.curve 2) (Q₀.curve 3)
            ![F.wPoint, F.wPoint, F.zPoint] J₂ θ'' y = 0) ∧
          ∀ Q, HoldsForGenericTriangleFamily (range ∘ Q₀.curve 1) (range ∘ Q₀.curve 2)
              (range ∘ Q₀.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ Q →
            ∃ L, Q L ∧ ∀ [DecidableEq (Gen (Q₀.curve 1) (Q₀.curve 3))] y,
              triangleSum (twistedValue N m) (Q₀.curve 1) (Q₀.curve 2) (Q₀.curve 3)
                  ![F.wPoint, F.wPoint, F.zPoint] L μ θ'' y
                = if y = θ' then 1 else 0 := by
  classical
  intro Q₀
  have hx₀ := D.wPoint_notMem hfree' hfree
  have hP := D.isMovePair
  have hp₀ : F.wPoint ∉ circleSet (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ) :=
    fun e => e.elim (hx₀ 1) (hx₀ 2)
  obtain ⟨θ₁, ⟨hθ₁, he₁⟩, hu₁⟩ := D.pair.existsUnique_first i hi
  obtain ⟨θ₂, ⟨hθ₂, he₂⟩, hu₂⟩ := D.pair.existsUnique_second i hi
  have hθ₁0 : θ₁ < 0 := hθ₁.2.trans_le hh₁
  have hθ₂0 : 0 < θ₂ := hl₂.trans_lt hθ₂.1
  have hne₀ : L' (i + d) 0 ≠ L i 0 := fun e => (D.zone 0 (D.pair.meet i _ 0 e).2.2).1 rfl
  -- the strands between the crossings
  set g : ℝ → ℝ := fun x => L i x - L' (i + d) x with hg
  have hbetween : ∀ θ ∈ Ioo θ₁ θ₂, 0 < g 0 * g θ := fun θ hθ => by
    refine pos_of_forall_ne (f := fun x => g 0 * g x)
      (continuous_const.mul ((D.lower.strands.contDiff i).continuous.sub
        (D.upper.strands.contDiff _).continuous))
      (a := 0) (mul_self_pos.2 (sub_ne_zero.2 hne₀.symm)) fun x hx => mul_ne_zero
        (sub_ne_zero.2 hne₀.symm) (sub_ne_zero.2 fun e => ?_)
    have hx' : x ∈ Ioo θ₁ θ₂ := ordConnected_Ioo.uIcc_subset ⟨hθ₁0, hθ₂0⟩ hθ hx
    rcases (D.pair.meet i _ x e.symm).2.2 with h | h
    · exact hx'.1.ne' (hu₁ x ⟨h, e.symm⟩)
    · exact hx'.2.ne (hu₂ x ⟨h, e.symm⟩)
  -- the rising corner
  obtain ⟨ta, tb, htab, hta, hea, htb, hsa, hsb⟩ : ∃ ta tb, ({ta, tb} : Set ℝ) = {θ₁, θ₂} ∧
      ta ∈ Ioo l₁ h₁ ∪ Ioo l₂ h₂ ∧ L' (i + d) ta = L i ta ∧ tb ∈ Ioo l₁ h₁ ∪ Ioo l₂ h₂ ∧
      0 < ta * g 0 ∧ tb * g 0 < 0 := by
    rcases lt_or_gt_of_ne (sub_ne_zero.2 hne₀.symm) with h | h
    · exact ⟨θ₁, θ₂, rfl, Or.inl hθ₁, he₁, Or.inr hθ₂, mul_pos_of_neg_of_neg hθ₁0 h,
        mul_neg_of_pos_of_neg hθ₂0 h⟩
    · exact ⟨θ₂, θ₁, pair_comm θ₂ θ₁, Or.inr hθ₂, he₂, Or.inl hθ₁, mul_pos hθ₂0 h,
        mul_neg_of_neg_of_pos hθ₁0 h⟩
  have hta1 : |ta| < 1 := (D.zone ta hta).2.trans (by norm_num)
  have htb1 : |tb| < 1 := (D.zone tb htb).2.trans (by norm_num)
  obtain ⟨G, lo, hiw, ρ, s₁, s₂, hh, W, hG₁, hG₂, hlens⟩ :=
    D.exists_lensWindow hp₀ hθ₁ hθ₂ he₁ he₂ htab fun θ hθ =>
      pos_of_mul_pos_right (a := (g 0) ^ 2) (by
        rw [show (g 0) ^ 2 * ((ta - tb) * (L i θ - L' (i + d) θ)) =
          (ta * g 0 - tb * g 0) * (g 0 * g θ) by rw [hg]; ring]
        exact mul_pos (by linarith) (hbetween θ hθ)) (sq_nonneg _)
  obtain ⟨Φ, Ψ, φ, hreg, hΨm, hΨp, hΨ₁, hoff⟩ := D.exists_seamRegion hh₁ hl₂ hi hta hea hsa
  set K₀ := meridianLens F (L' (i + d)) (L i) ta with hK₀
  have hK : ∀ k, k ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → F.band k p ∉ K₀ :=
    fun k hk p hp => hoff k hk p (hp.trans_lt (by norm_num))
  have hreach := hP.reachesFrontier_meridian (MOV.crosses_symm (D.crosses 1 3 (by decide)))
    (MOV.crosses_symm (D.crosses 2 3 (by decide))) hreg hK
    fun p hp hc => ⟨mem_iUnion.2 ⟨F.μ, hc⟩, hp⟩
  -- the basepoints
  have hgap := fun {x : ℝ} (hx : |x| ≤ 1 / 4) =>
    D.sweep_middle hfree' hfree (x₀ := -(1 / 4)) (by norm_num) hsweep hx
  have hout : ∀ {x : ℝ}, |x| ≤ 1 / 4 → F.band F.μ (F.s₀, x) ∉ K₀ := fun {x} hx h => by
    obtain ⟨-, k, hk⟩ := (band_mem_meridianLens_iff hta1 (hx.trans_lt (by norm_num))).1 h
    exact hgap hx k hk
  have hwK : F.wPoint ∉ K₀ := hout (by norm_num)
  have hzK : F.zPoint ∉ K₀ := hout (by norm_num)
  have hwL : F.wPoint ∉ G '' lensSet s₁ s₂ hh := fun h => by
    obtain ⟨⟨s, θ⟩, ⟨hθ, hs⟩, e⟩ := hlens h
    obtain ⟨e2, k, hk⟩ := (F.isBand F.μ).injective (s, θ) (F.s₀, -(1 / 4))
      (abs_lt.2 ⟨by linarith [hθ.1, (abs_lt.1 (D.zone θ₁ (Or.inl hθ₁)).2).1],
        by linarith [hθ.2, (abs_lt.1 (D.zone θ₂ (Or.inr hθ₂)).2).2]⟩) (by norm_num) e
    simp only at e2 hk hs
    subst e2
    refine hsweep k ?_
    rwa [show F.s₀ + k * (2 * π) = s by linarith]
  have hvK : G (s₂, 0) ∉ K₀ := fun h => by
    rw [hG₂] at h
    rcases mem_uIcc.1 ((band_mem_meridianLens_iff hta1 htb1).1 h).1 with h' | h' <;>
      rcases lt_or_gt_of_ne (sub_ne_zero.2 hne₀.symm) with h0 | h0 <;>
        nlinarith [hsa, hsb, h'.1, h'.2, h0]
  have hnot : ∀ {x : ℝ}, |x| ≤ 1 / 4 → x ≠ 0 →
      F.band F.μ (F.s₀, x) ∈
        tripleOutside F (waveFamily F v' γ') (waveFamily F v γ) F.core := fun {x} hx h0 =>
    ⟨fun e => e.elim (fun e => e.elim
        (D.upper.segment_notMem_waveFamily D.waves.small' hx fun j => hfree' j _ hx)
        (D.lower.segment_notMem_waveFamily D.waves.small hx fun j => hfree j _ hx))
      (F.notMem_core (hx.trans_lt (by norm_num)) h0),
      fun j hj p hp e => hj (F.band_disjoint j F.μ _ _
        (by rw [abs_div, abs_two]; linarith) (hx.trans_lt (by norm_num)) e)⟩
  have hw : ∀ l, ![F.wPoint, F.wPoint, F.zPoint] l ∈
      tripleOutside F (waveFamily F v' γ') (waveFamily F v γ) F.core := fun l => by
    fin_cases l
    exacts [hnot (by norm_num) (by norm_num), hnot (by norm_num) (by norm_num),
      hnot (by norm_num) (by norm_num)]
  -- the segment between the basepoints
  set Z : Set S := (fun x => F.band F.μ (F.s₀, x)) '' Icc (-(1 / 4)) (1 / 4)
  have hZ : IsPreconnected Z := isPreconnected_Icc.image _
    ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn
  have hZd : ∀ p ∈ Z, p ∉ circleSet (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ) := by
    rintro _ ⟨x, hx, rfl⟩ (e | e)
    exacts [D.upper.segment_notMem_waveFamily D.waves.small' (abs_le.2 hx)
        (fun j => hfree' j _ (abs_le.2 hx)) e,
      D.lower.segment_notMem_waveFamily D.waves.small (abs_le.2 hx)
        (fun j => hfree j _ (abs_le.2 hx)) e]
  -- the crossings
  have hmeet : ∀ p ∈ range γ', p ∈ range γ → p = G (s₁, 0) ∨ p = G (s₂, 0) := by
    rintro _ ⟨u, rfl⟩ ⟨w, hw'⟩
    obtain ⟨j, θ, hj, hθ, hje, hp⟩ := D.curves_cases hw'.symm
    obtain ⟨l, hl⟩ : (q : ℤ) ∣ j - i := by simpa using dvd_sub hj hi
    obtain rfl : j = i + l * q := by linarith
    rw [show i + l * q + d = i + d + l * q by ring, D.upper.strands.add_mul,
      D.lower.strands.add_mul, add_left_inj] at hje
    rw [D.lower.strands.add_mul, (F.isBand F.μ).periodic_int] at hp
    rw [← hw', hp, hG₁, hG₂]
    have hmem : θ ∈ ({ta, tb} : Set ℝ) := by
      rw [htab]
      exact hθ.imp (fun h => hu₁ θ ⟨h, hje⟩) fun h => hu₂ θ ⟨h, hje⟩
    exact hmem.imp (fun e => by rw [e]) fun e => by rw [mem_singleton_iff.1 e]
  -- the generators
  obtain ⟨hcb', hcb⟩ := D.band_mem_inter hta hea
  obtain ⟨y, hy⟩ := D.lower.exists_seamCorner D.waves.small D.waves.ne_zero.2 D.preconnected i
  obtain ⟨z₀, hz₀⟩ :=
    D.upper.exists_seamCorner D.waves.small' D.waves.ne_zero.1 D.preconnected' (i + d)
  refine ⟨⟨_, hP.moveTuple_mem hcb' hcb⟩, z₀, y, hz₀, hy, fun N m => ?_⟩
  obtain ⟨O, hO, P₁₂, P₂₃, P₁₃, h₁₂, h₂₃, h₁₃, hgen⟩ :=
    D.exists_generic_product_of_regions hx₀ hadm Δ I (w := ![F.wPoint, F.wPoint, F.zPoint]) rfl hw
      hZ ⟨-(1 / 4), by norm_num, rfl⟩ ⟨1 / 4, by norm_num, rfl⟩ hZd W hwL hmeet hhat
      (κ := Unit) (fun _ => hreg) (fun _ => hK) (fun _ => hreach) (fun _ => hΨ₁.trans hG₁.symm)
      (fun _ => hwK) (fun _ => hvK)
      (x := ⟨_, hP.moveTuple_mem hcb' hcb⟩) (congrArg (moveTuple F v' v) hG₁.symm)
      (y := fun _ => y) (fun _ => hy.trans (congrArg _ hΨp.symm))
      (z₀ := fun _ => z₀) (fun _ => hz₀.trans (congrArg _ hΨm.symm)) N m
  refine ⟨O, hO, P₁₂, P₂₃, P₁₃, h₁₂, h₂₃, h₁₃,
    fun J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ g₁ g₂ g₃ => ?_⟩
  obtain ⟨c₁, c₃, c₂, hQ⟩ := hgen J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ g₁ g₂ g₃
  refine ⟨c₁, c₃ (), c₂ (), fun Q hQ' => ?_⟩
  obtain ⟨L₀, hL₀, hsum⟩ := hQ Q hQ'
  refine ⟨L₀, hL₀, fun {_} u => ?_⟩
  refine (hsum () u).trans ?_
  split_ifs <;> first
    | contradiction
    | simp [indicator_of_notMem hwK, indicator_of_notMem hzK, AddMonoidAlgebra.one_def]

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
