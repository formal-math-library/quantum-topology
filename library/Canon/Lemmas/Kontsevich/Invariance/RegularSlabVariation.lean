/-
The variation of the holonomy of one slab of a regular family of pictures.
-/
import Canon.Lemmas.Kontsevich.Invariance.SlabVariation
import Canon.Lemmas.Kontsevich.Invariance.RegularLocal

/-!
# The variation of the holonomy of a slab of a regular family

Between two consecutive levels of a regular family of pictures the Knizhnik–Zamolodchikov
connection of the edges that live in the slab is smooth, closed and commuting on a product
neighbourhood of the slab, so the variation formula for the holonomy of a slab applies: the
derivative in the parameter of the holonomy of the slab is the connection along the upper
level times the holonomy minus the holonomy times the connection along the lower level.

## Main results

* `PictureFamily.endCoeff_eq_add`: the coefficient of a pair along a moving level.
* `PictureFamily.IsRegularOn.dHasDerivAt_slabHol`: the variation of the holonomy of a slab.
-/

open scoped ContDiff

open MeasureTheory Set KZAssociator

noncomputable section

namespace Kontsevich

namespace Invariance

namespace PictureFamily

variable {Q : PictureFamily} {U : Set ℝ} {n : ℕ} {lev : Fin n → ℝ → ℝ}
  {top bot : Fin Q.c → Fin n}

/-- The coefficient of a pair of edges along a moving level: where the positions of the two
edges are jointly smooth and the level is differentiable, the derivative of the logarithm of the
difference of the positions along the level is the quotient formed with the derivatives in the
parameter plus the velocity of the level times the quotient formed with the derivatives in the
height. -/
theorem endCoeff_eq_add (Q : PictureFamily) (q : Fin Q.c × Fin Q.c) {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (h₁ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Q.pos q.1 p.1 p.2) O)
    (h₂ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Q.pos q.2 p.1 p.2) O) {a : ℝ → ℝ} {ξ : ℝ}
    (ha : DifferentiableAt ℝ a ξ) (hmem : (ξ, a ξ) ∈ O) :
    Q.endCoeff q a ξ =
      (deriv (fun x => Q.pos q.1 x (a ξ)) ξ - deriv (fun x => Q.pos q.2 x (a ξ)) ξ) /
          (Q.pos q.1 ξ (a ξ) - Q.pos q.2 ξ (a ξ)) +
        ((deriv a ξ : ℝ) : ℂ) * ((deriv (Q.pos q.1 ξ) (a ξ) - deriv (Q.pos q.2 ξ) (a ξ)) /
          (Q.pos q.1 ξ (a ξ) - Q.pos q.2 ξ (a ξ))) := by
  have e₁ := Analysis.hasDerivAt_comp_graph hO h₁ ha.hasDerivAt hmem
  have e₂ := Analysis.hasDerivAt_comp_graph hO h₂ ha.hasDerivAt hmem
  have e₃ : HasDerivAt (fun x => Q.pos q.1 x (a x) - Q.pos q.2 x (a x))
      (deriv (fun x => Q.pos q.1 x (a ξ)) ξ + deriv a ξ • deriv (fun y => Q.pos q.1 ξ y) (a ξ) -
        (deriv (fun x => Q.pos q.2 x (a ξ)) ξ +
          deriv a ξ • deriv (fun y => Q.pos q.2 ξ y) (a ξ))) ξ :=
    e₁.sub e₂
  rw [endCoeff, e₃.deriv]
  simp only [Complex.real_smul]
  ring

/-- **The variation of the holonomy of one slab of a regular family.**  Between two consecutive
levels `i` and `j = i + 1` the holonomy of the slab is differentiable in the parameter: its
derivative is the connection along the upper level, seen from below, times the holonomy, minus
the holonomy times the connection along the lower level, seen from above. -/
theorem IsRegularOn.dHasDerivAt_slabHol (h : Q.IsRegularOn U) (hl : Q.HasLevelsOn U lev top bot)
    (hU : IsOpen U) {ξ : ℝ} (hξ : ξ ∈ U) {i j : Fin n} (hij : (i : ℕ) + 1 = j) :
    DHasDerivAt (StrandChord.ChordAlgebra.degreePart ℂ (Fin Q.c))
      (slabHol (chordLetter Q.c) (Q.slabForm top bot i) (lev i) (lev j))
      (GradedCompletion.ofHomogeneous _ 1 (Q.belowTerm lev top bot i ξ) *
          slabHol (chordLetter Q.c) (Q.slabForm top bot i) (lev i) (lev j) ξ -
        slabHol (chordLetter Q.c) (Q.slabForm top bot i) (lev i) (lev j) ξ *
          GradedCompletion.ofHomogeneous _ 1 (Q.aboveTerm lev top bot j ξ)) ξ := by
  obtain ⟨Λ, I, hΛ, hI, hΛc, hIc, hξΛ, hΛU, hlevI, hsm, hne⟩ :=
    h.exists_band_nhd hl hU hξ (i := i) (j := j) (by rw [Fin.le_def]; omega)
  have hO : IsOpen (Λ ×ˢ I) := hΛ.prod hI
  have hji : ∀ e, i < bot e ↔ j ≤ bot e := fun e => by rw [Fin.lt_def, Fin.le_def]; omega
  have hij' : ∀ e, top e < j ↔ top e ≤ i := fun e => by rw [Fin.lt_def, Fin.le_def]; omega
  -- the positions of the edges that live in the slab
  have hP : ∀ e, top e ≤ i ∧ i < bot e →
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Q.pos e p.1 p.2) (Λ ×ˢ I) :=
    fun e he => hsm e he.1 ((hji e).mp he.2)
  have hN : ∀ e f, e ≠ f → top e ≤ i ∧ i < bot e → top f ≤ i ∧ i < bot f →
      ∀ x ∈ Λ, ∀ t ∈ I, Q.pos e x t - Q.pos f x t ≠ 0 :=
    fun e f hef he hf x hx t ht =>
      sub_ne_zero.mpr (hne e f hef he.1 ((hji e).mp he.2) hf.1 ((hji f).mp hf.2) x hx t ht)
  set ψ : Fin Q.c × Fin Q.c → ℝ → ℝ → ℂ := fun q x t =>
    if (top q.1 ≤ i ∧ i < bot q.1) ∧ top q.2 ≤ i ∧ i < bot q.2 then
      (deriv (fun y => Q.pos q.1 y t) x - deriv (fun y => Q.pos q.2 y t) x) /
        (Q.pos q.1 x t - Q.pos q.2 x t)
    else 0 with hψdef
  have hφ0 : ∀ q, ¬((top q.1 ≤ i ∧ i < bot q.1) ∧ top q.2 ≤ i ∧ i < bot q.2) → ∀ x t,
      Q.slabForm top bot i q x t = 0 := fun q hq x t => by rw [slabForm, if_neg hq]
  have hψ0 : ∀ q, ¬((top q.1 ≤ i ∧ i < bot q.1) ∧ top q.2 ≤ i ∧ i < bot q.2) → ∀ x t,
      ψ q x t = 0 := fun q hq x t => by rw [hψdef]; exact if_neg hq
  have hφ1 : ∀ q, ((top q.1 ≤ i ∧ i < bot q.1) ∧ top q.2 ≤ i ∧ i < bot q.2) → ∀ x t,
      Q.slabForm top bot i q x t =
        (deriv (fun s => Q.pos q.1 x s) t - deriv (fun s => Q.pos q.2 x s) t) /
          (Q.pos q.1 x t - Q.pos q.2 x t) := fun q hq x t => by rw [slabForm, if_pos hq]; rfl
  have hψ1 : ∀ q, ((top q.1 ≤ i ∧ i < bot q.1) ∧ top q.2 ≤ i ∧ i < bot q.2) → ∀ x t,
      ψ q x t = (deriv (fun y => Q.pos q.1 y t) x - deriv (fun y => Q.pos q.2 y t) x) /
        (Q.pos q.1 x t - Q.pos q.2 x t) := fun q hq x t => by rw [hψdef]; exact if_pos hq
  have hφ2 : ∀ q, q.1 = q.2 → ∀ x t, Q.slabForm top bot i q x t = 0 := fun q hq x t => by
    by_cases hc : (top q.1 ≤ i ∧ i < bot q.1) ∧ top q.2 ≤ i ∧ i < bot q.2
    · rw [hφ1 q hc, hq, sub_self, zero_div]
    · exact hφ0 q hc x t
  have hψ2 : ∀ q, q.1 = q.2 → ∀ x t, ψ q x t = 0 := fun q hq x t => by
    by_cases hc : (top q.1 ≤ i ∧ i < bot q.1) ∧ top q.2 ≤ i ∧ i < bot q.2
    · rw [hψ1 q hc, hq, sub_self, zero_div]
    · exact hψ0 q hc x t
  -- smoothness of the two families of coefficients
  have hφ : ∀ q, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Q.slabForm top bot i q p.1 p.2) (Λ ×ˢ I) := by
    intro q
    by_cases hc : (top q.1 ≤ i ∧ i < bot q.1) ∧ top q.2 ≤ i ∧ i < bot q.2
    · by_cases hq : q.1 = q.2
      · simp only [hφ2 q hq]
        exact contDiffOn_const
      · simp only [hφ1 q hc, div_eq_mul_inv]
        exact ((Analysis.contDiffOn_deriv_snd hO (hP q.1 hc.1)).sub
          (Analysis.contDiffOn_deriv_snd hO (hP q.2 hc.2))).mul
            (((hP q.1 hc.1).sub (hP q.2 hc.2)).inv
              fun (p : ℝ × ℝ) (hp : p ∈ Λ ×ˢ I) => hN q.1 q.2 hq hc.1 hc.2 p.1 hp.1 p.2 hp.2)
    · simp only [hφ0 q hc]
      exact contDiffOn_const
  have hψ : ∀ q, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ψ q p.1 p.2) (Λ ×ˢ I) := by
    intro q
    by_cases hc : (top q.1 ≤ i ∧ i < bot q.1) ∧ top q.2 ≤ i ∧ i < bot q.2
    · by_cases hq : q.1 = q.2
      · simp only [hψ2 q hq]
        exact contDiffOn_const
      · simp only [hψ1 q hc, div_eq_mul_inv]
        exact ((Analysis.contDiffOn_deriv_fst hO (hP q.1 hc.1)).sub
          (Analysis.contDiffOn_deriv_fst hO (hP q.2 hc.2))).mul
            (((hP q.1 hc.1).sub (hP q.2 hc.2)).inv
              fun (p : ℝ × ℝ) (hp : p ∈ Λ ×ˢ I) => hN q.1 q.2 hq hc.1 hc.2 p.1 hp.1 p.2 hp.2)
    · simp only [hψ0 q hc]
      exact contDiffOn_const
  -- the connection is closed
  have hclosed : ∀ q, ∀ x ∈ Λ, ∀ t ∈ I,
      deriv (fun y => Q.slabForm top bot i q y t) x = deriv (fun s => ψ q x s) t := by
    intro q x hx t ht
    by_cases hc : (top q.1 ≤ i ∧ i < bot q.1) ∧ top q.2 ≤ i ∧ i < bot q.2
    · by_cases hq : q.1 = q.2
      · simp only [hφ2 q hq, hψ2 q hq, deriv_const]
      · have hmain := deriv_logDeriv_comm (ζ := fun y s => Q.pos q.1 y s - Q.pos q.2 y s) hO
          ((hP q.1 hc.1).sub (hP q.2 hc.2)) (ξ := x) (t := t) ⟨hx, ht⟩
          (hN q.1 q.2 hq hc.1 hc.2 x hx t ht)
        have e₁ : (fun y => Q.slabForm top bot i q y t) =ᶠ[nhds x] fun y =>
            deriv (fun s => Q.pos q.1 y s - Q.pos q.2 y s) t /
              (Q.pos q.1 y t - Q.pos q.2 y t) := by
          filter_upwards [hΛ.mem_nhds hx] with y hy
          have d : HasDerivAt (fun s => Q.pos q.1 y s - Q.pos q.2 y s)
              (deriv (fun s => Q.pos q.1 y s) t - deriv (fun s => Q.pos q.2 y s) t) t :=
            (Analysis.hasDerivAt_snd_of_contDiffOn hO (hP q.1 hc.1) ⟨hy, ht⟩).sub
              (Analysis.hasDerivAt_snd_of_contDiffOn hO (hP q.2 hc.2) ⟨hy, ht⟩)
          rw [hφ1 q hc, d.deriv]
        have e₂ : (fun s => ψ q x s) =ᶠ[nhds t] fun s =>
            deriv (fun y => Q.pos q.1 y s - Q.pos q.2 y s) x /
              (Q.pos q.1 x s - Q.pos q.2 x s) := by
          filter_upwards [hI.mem_nhds ht] with s hs
          have d : HasDerivAt (fun y => Q.pos q.1 y s - Q.pos q.2 y s)
              (deriv (fun y => Q.pos q.1 y s) x - deriv (fun y => Q.pos q.2 y s) x) x :=
            (Analysis.hasDerivAt_fst_of_contDiffOn hO (hP q.1 hc.1) ⟨hx, hs⟩).sub
              (Analysis.hasDerivAt_fst_of_contDiffOn hO (hP q.2 hc.2) ⟨hx, hs⟩)
          rw [hψ1 q hc, d.deriv]
        rw [e₁.deriv_eq, e₂.deriv_eq]
        exact hmain
    · simp only [hφ0 q hc, hψ0 q hc, deriv_const]
  -- the two coefficients of the connection commute
  have hcomm : ∀ x ∈ Λ, ∀ t ∈ I,
      (∑ q, Q.slabForm top bot i q x t •
          (chordLetter Q.c q : StrandChord.ChordAlgebra ℂ (Fin Q.c))) *
        (∑ q, ψ q x t • (chordLetter Q.c q : StrandChord.ChordAlgebra ℂ (Fin Q.c))) =
      (∑ q, ψ q x t • (chordLetter Q.c q : StrandChord.ChordAlgebra ℂ (Fin Q.c))) *
        ∑ q, Q.slabForm top bot i q x t •
          (chordLetter Q.c q : StrandChord.ChordAlgebra ℂ (Fin Q.c)) := by
    intro x hx t ht
    set S : Finset (Fin Q.c) := Finset.univ.filter fun e => top e ≤ i ∧ i < bot e with hS
    have hmem : ∀ e, e ∈ S ↔ top e ≤ i ∧ i < bot e := fun e => by
      rw [hS, Finset.mem_filter]
      exact ⟨fun he => he.2, fun he => ⟨Finset.mem_univ _, he⟩⟩
    have hinj : Set.InjOn (fun e => Q.pos e x t) (S : Set (Fin Q.c)) := by
      intro e he f hf hef
      by_contra hne'
      exact hN e f hne' ((hmem e).mp he) ((hmem f).mp hf) x hx t ht (sub_eq_zero.mpr hef)
    have hc := chord_forms_commute S (fun e => Q.pos e x t)
      (fun e => deriv (fun s => Q.pos e x s) t) (fun e => deriv (fun y => Q.pos e y t) x) hinj
    have e₁ : ∀ q, kzCoeff S (fun e => Q.pos e x t) (fun e => deriv (fun s => Q.pos e x s) t) q =
        Q.slabForm top bot i q x t := by
      intro q
      by_cases hq : (top q.1 ≤ i ∧ i < bot q.1) ∧ top q.2 ≤ i ∧ i < bot q.2
      · rw [hφ1 q hq, kzCoeff, if_pos ⟨(hmem _).mpr hq.1, (hmem _).mpr hq.2⟩]
      · rw [hφ0 q hq, kzCoeff, if_neg fun hh => hq ⟨(hmem _).mp hh.1, (hmem _).mp hh.2⟩]
    have e₂ : ∀ q, kzCoeff S (fun e => Q.pos e x t) (fun e => deriv (fun y => Q.pos e y t) x) q =
        ψ q x t := by
      intro q
      by_cases hq : (top q.1 ≤ i ∧ i < bot q.1) ∧ top q.2 ≤ i ∧ i < bot q.2
      · rw [hψ1 q hq, kzCoeff, if_pos ⟨(hmem _).mpr hq.1, (hmem _).mpr hq.2⟩]
      · rw [hψ0 q hq, kzCoeff, if_neg fun hh => hq ⟨(hmem _).mp hh.1, (hmem _).mp hh.2⟩]
    simpa only [e₁, e₂] using hc
  have key := Invariance.dHasDerivAt_slabHol (chordLetter Q.c) hΛ hI hΛc hIc hφ hψ hclosed hcomm
    ((hl.smooth_lev i).mono hΛU) ((hl.smooth_lev j).mono hΛU) (fun x hx => (hlevI x hx).1)
    (fun x hx => (hlevI x hx).2) hξΛ
  -- the connection along a level
  have hid : ∀ a : ℝ → ℝ, DifferentiableAt ℝ a ξ → a ξ ∈ I → ∀ q,
      ((top q.1 ≤ i ∧ i < bot q.1) ∧ top q.2 ≤ i ∧ i < bot q.2) →
      ψ q ξ (a ξ) + ((deriv a ξ : ℝ) : ℂ) * Q.slabForm top bot i q ξ (a ξ) = Q.endCoeff q a ξ := by
    intro a ha haI q hq
    rw [hψ1 q hq, hφ1 q hq]
    exact (Q.endCoeff_eq_add q hO (hP q.1 hq.1) (hP q.2 hq.2) ha ⟨hξΛ, haI⟩).symm
  have hdi : ∀ k : Fin n, DifferentiableAt ℝ (lev k) ξ := fun k =>
    ((hl.smooth_lev k).differentiableOn (by simp)).differentiableAt (hU.mem_nhds hξ)
  have hbelow : ∑ q, (ψ q ξ (lev i ξ) + ((deriv (lev i) ξ : ℝ) : ℂ) *
      Q.slabForm top bot i q ξ (lev i ξ)) • chordLetter Q.c q = Q.belowTerm lev top bot i ξ := by
    rw [belowTerm]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : (top q.1 ≤ i ∧ i < bot q.1) ∧ top q.2 ≤ i ∧ i < bot q.2
    · rw [if_pos hq, hid (lev i) (hdi i) (hlevI ξ hξΛ).1 q hq]
    · rw [if_neg hq, hφ0 q hq, hψ0 q hq, mul_zero, add_zero]
  have habove : ∑ q, (ψ q ξ (lev j ξ) + ((deriv (lev j) ξ : ℝ) : ℂ) *
      Q.slabForm top bot i q ξ (lev j ξ)) • chordLetter Q.c q = Q.aboveTerm lev top bot j ξ := by
    rw [aboveTerm]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : (top q.1 ≤ i ∧ i < bot q.1) ∧ top q.2 ≤ i ∧ i < bot q.2
    · rw [if_pos ⟨⟨(hij' _).mpr hq.1.1, (hji _).mp hq.1.2⟩, (hij' _).mpr hq.2.1,
        (hji _).mp hq.2.2⟩, hid (lev j) (hdi j) (hlevI ξ hξΛ).2 q hq]
    · rw [if_neg fun hh => hq ⟨⟨(hij' _).mp hh.1.1, (hji _).mpr hh.1.2⟩, (hij' _).mp hh.2.1,
        (hji _).mpr hh.2.2⟩, hφ0 q hq, hψ0 q hq, mul_zero, add_zero]
  rw [hbelow, habove] at key
  exact key

end PictureFamily

end Invariance

end Kontsevich

end
