/-
The generators of a large fractional surgery and their label classes.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingLevels
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalLarge

/-!
# The classes of a large fractional slope

The generators of the lower circles and the family of band strands of slope `N / q` have their
point on the meridian's curve on a strand at the level of a generator of the knot's diagram, or
between two windows.  `q` times the label is `q` times the turns of the knot's generator less the
strand in the first case, and bounded independently of the curve in the second.  So where the
strands have a window of classes about `q a` the class where it is `-(q a + t)` has exactly one
generator over each generator of the knot, that of the strand `q (a + turns) + t`, whose turns
are `a + turns + ⌊t / q⌋`: the class reads the hook of `⌊t / q⌋`.

## Main definitions

* `KnotFloer.SurgeryFormula.largeTuple`: the generator over a generator and a strand.
* `KnotFloer.SurgeryFormula.classStrand`: the strand of a class over a number of turns.

## Main results

* `KnotFloer.SurgeryFormula.IsFractionalSystem.isCrossingTuple_iff`.
* `KnotFloer.SurgeryFormula.IsGapLift.exists_gapTuple_bound`.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.bijOn_class`, `exists_classEquiv`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- The tuple over `τ` with the strand `j` of `L` at its level. -/
def largeTuple {d : ℕ} (μ : Fin d) (a₀ δ₀ : ℝ) (q : ℕ) (N : ℤ) (L : ℤ → ℝ → ℝ) (s₀ : ℝ)
    (τ : Fin d → Circle) (j : ℤ) : Fin d → Circle :=
  update τ μ (strandParam a₀ δ₀ q N j (crossHeight L (coreLevel s₀ (τ μ)) j))

/-- The strand of the class `t` over a generator with `m` turns. -/
def classStrand (q a : ℕ) (t m : ℤ) : ℤ :=
  q * (a + m) + t

/-- Its turns. -/
theorem classStrand_ediv {q : ℕ} (hq : 0 < q) (a : ℕ) (t m : ℤ) :
    classStrand q a t m / q = a + m + t / q := by
  rw [classStrand, Int.mul_add_ediv_left _ _ (by exact_mod_cast hq.ne' : (q : ℤ) ≠ 0)]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t₀ : ℕ} {T : Knot.Tube K} {φ : Fin t₀ → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] {ι : S → Y} {F : WindingFrame S (t₀ + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}
  {Hb H : Fin (t₀ + 1) → ℝ → ℝ} {M : Fin (t₀ + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ}

/-- **The turns of the tuples between the windows are bounded**, independently of the slope. -/
theorem IsGapLift.exists_gapTuple_bound {η : ℝ} (hR : IsGapLift T ι F a₀ δ₀ σ η (M F.μ) R)
    (hH : ∀ j, Continuous (H j)) :
    ∃ B : ℤ, ∀ {q N : ℕ} {ε b : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S} {Hw : ℝ → ℝ},
      0 < q → 0 < ε → |b - F.s₀| + ε * q ≤ η / 2 →
      IsFractionalLift F a₀ δ₀ q (N : ℤ) ε b L γ (M F.μ) R Hw →
      ∀ (τ : Fin (t₀ + 1) → Circle) (n : ℤ) x, x ∈ gapInterval a₀ δ₀ →
        τ F.μ = Circle.exp ((x + n * (2 * π)) / q) →
        IsCrossingTuple (range ∘ F.lower) (fractionalFamily F γ) τ →
        ∃ k : ℤ, |k| ≤ q * B ∧
          (q : ZMod N) * ∑ j, turnLabel N (update H F.μ Hw j) (τ j) = k := by
  obtain ⟨B₀, hB₀⟩ := hR.exists_bound
  have hb : ∀ j, ∃ B : ℤ, ∀ u : Circle, |turns (H j) (Complex.arg (u : ℂ))| ≤ B := fun j => by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := -π) (b := π)).exists_bound_of_continuousOn
      (hH j).continuousOn
    refine ⟨⌈C / (2 * π) + 1⌉, fun u => ?_⟩
    have h1 := hC (Complex.arg (u : ℂ))
      ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    rw [Real.norm_eq_abs] at h1
    have h2 := abs_le.1 (abs_sub_round (H j (Complex.arg (u : ℂ)) / (2 * π)))
    have h3 : |H j (Complex.arg (u : ℂ)) / (2 * π)| ≤ C / (2 * π) := by
      rw [abs_div, abs_of_pos Real.two_pi_pos]
      gcongr
    have h4 : |(turns (H j) (Complex.arg (u : ℂ)) : ℝ)| ≤ ⌈C / (2 * π) + 1⌉ := by
      refine le_trans ?_ (Int.le_ceil _)
      rw [turns, abs_le]
      obtain ⟨h5, h6⟩ := abs_le.1 h3
      constructor <;> linarith [h2.1, h2.2]
    exact_mod_cast h4
  choose B hB using hb
  refine ⟨B₀ + ∑ j ∈ Finset.univ.erase F.μ, B j,
    fun {q N ε b L γ Hw} hq hε hεη hHw τ n x hx hτ hc => ?_⟩
  obtain ⟨p, hp⟩ := hc
  obtain ⟨k, hk, hqk⟩ := hB₀ hq hε hεη hHw n x hx (p F.μ)
    (by simpa [fractionalFamily_self, hτ] using hp F.μ)
  refine ⟨k + q * ∑ j ∈ Finset.univ.erase F.μ, turns (H j) (Complex.arg (τ j : ℂ)), ?_, ?_⟩
  · rw [mul_add]
    refine (abs_add_le _ _).trans (add_le_add hk ?_)
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => hB j (τ j))) (Nat.cast_nonneg q)
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ F.μ), update_self, mul_add, hτ, hqk]
    push_cast
    congr 2
    exact Finset.sum_congr rfl fun j hj => by
      rw [update_of_ne (Finset.ne_of_mem_erase hj)]
      rfl

variable {q N : ℕ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S} {Hw : ℝ → ℝ}

namespace IsFractionalSystem

variable (D : IsFractionalSystem T φ ι F a₀ δ₀ σ q (N : ℤ) ε b η L γ)
  (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
    (fun _ => id) F.map Hb H)

omit D in
include hW in
/-- Off the meridian the family crosses the lower circles where the cores do. -/
theorem family_mem_iff {j : Fin (t₀ + 1)} (hj : j ≠ F.μ) (i : Fin (t₀ + 1)) (u : Circle) :
    fractionalFamily F γ j u ∈ range (F.lower i) ↔ F.core j u ∈ range (F.lower i) := by
  rw [fractionalFamily, update_of_ne hj]
  refine ⟨fun h => ?_, fun h => (hW.bijOn j hj i).mapsTo h⟩
  obtain ⟨v, hv, rfl⟩ := (hW.bijOn j hj i).surjOn h
  exact hv

include D hW

/-- **The generators**: those on a strand at the level of a generator of the knot, and those with
their point between the windows. -/
theorem isCrossingTuple_iff (τ : Fin (t₀ + 1) → Circle) :
    IsCrossingTuple (range ∘ F.lower) (fractionalFamily F γ) τ ↔
      (∃ ρ j θ, IsCrossingTuple (range ∘ F.lower) F.core ρ ∧ |θ| < 3 / 4 ∧
        L j θ = coreLevel F.s₀ (ρ F.μ) ∧
        τ = update ρ F.μ (strandParam a₀ δ₀ q N j θ)) ∨
      IsCrossingTuple (range ∘ F.lower) (fractionalFamily F γ) τ ∧
        ∃ (n : ℤ) (x : ℝ), x ∈ gapInterval a₀ δ₀ ∧
          τ F.μ = Circle.exp ((x + n * (2 * π)) / q) := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := h
    have hμ := hp F.μ
    rw [fractionalFamily_self, comp_apply] at hμ
    rcases D.crossing_cases hμ with ⟨x, j, θ, hxi, hx, hθ, he, hu⟩ | hgap
    · have hlev : coreLevel F.s₀ (Circle.exp x) = x := coreLevel_exp hx
      refine Or.inl ⟨update τ F.μ (Circle.exp x), j, θ, ⟨p, fun k => ?_⟩, hθ, ?_, ?_⟩
      · rcases eq_or_ne k F.μ with rfl | hk
        · rw [update_self, comp_apply, hW.meridian_mem_iff, hlev]
          exact hxi
        · rw [update_of_ne hk]
          exact (family_mem_iff hW hk _ _).1 (hp k)
      · rw [update_self, hlev, he]
      · rw [update_idem, ← hu, update_eq_self]
    · exact Or.inr ⟨⟨p, hp⟩, hgap⟩
  · rintro (⟨ρ, j, θ, ⟨p, hp⟩, hθ, he, rfl⟩ | h)
    · refine ⟨p, fun k => ?_⟩
      rcases eq_or_ne k F.μ with rfl | hk
      · rw [update_self, fractionalFamily_self, comp_apply, D.apply_strandParam _ hθ.le, he]
        exact ((F.isRadial F.μ).mem_iff _ (_, _) (hθ.trans (by norm_num))).2
          ((hW.meridian_mem_iff _ _).1 (hp F.μ))
      · rw [update_of_ne hk]
        exact (family_mem_iff hW hk _ _).2 (hp k)
    · exact h.1

variable (hM : F.IsBandLifts Hb M)
  (hHw : IsFractionalLift F a₀ δ₀ q (N : ℤ) ε b L γ (M F.μ) R Hw)

include hM hHw

/-- **The label of a generator on a strand over a generator of the knot.** -/
theorem label_update_strandParam {ρ : Fin (t₀ + 1) → Circle}
    (hρ : IsCrossingTuple (range ∘ F.lower) F.core ρ) {j : ℤ} {θ : ℝ} (hθ : |θ| < 3 / 4)
    (he : L j θ = coreLevel F.s₀ (ρ F.μ)) :
    (q : ZMod N) * ∑ k, turnLabel N (update H F.μ Hw k)
        (update ρ F.μ (strandParam a₀ δ₀ q N j θ) k) =
      ((q * baseTurns F.s₀ F.μ Hb ρ - j : ℤ) : ZMod N) := by
  obtain ⟨p, hp⟩ := hρ
  have hμ := D.turnLabel_strandParam (hM.continuous F.μ) (hM.exp_eq F.μ)
    (fun s u => by simp [hM.add_two_pi, WindingFrame.coreDegree]) hHw
    ((hW.meridian_mem_iff _ _).1 (hp F.μ)) hθ.le he
  have hx := hM.apply_crossing F.μ (p F.μ) (ρ F.μ) (hp F.μ) 0 (by simp)
  rw [WindingFrame.coreAngle, if_pos rfl] at hx
  rw [turns_eq (H := fun s => M F.μ (s, 0)) hx] at hμ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ F.μ), update_self, mul_add,
    update_self, hμ, baseTurns]
  have hsum : ∑ k ∈ Finset.univ.erase F.μ, turnLabel N (update H F.μ Hw k)
      (update ρ F.μ (strandParam a₀ δ₀ q N j θ) k) =
      ((∑ k ∈ Finset.univ.erase F.μ, turns (Hb k) (Complex.arg (ρ k : ℂ)) : ℤ) : ZMod N) := by
    rw [Int.cast_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.ne_of_mem_erase hk
    rw [update_of_ne hk', update_of_ne hk', ← hW.turns_eq k hk' _ _ (hp k)]
    rfl
  rw [hsum]
  push_cast
  ring

/-- **The classes far from the ends.** -/
theorem bijOn_class {j₁ j₂ : ℤ} (hwin : IsClassWindow F (N : ℤ) L j₁ j₂) {a : ℕ} {B t : ℤ}
    (hB : ∀ ρ, IsCrossingTuple (range ∘ F.lower) F.core ρ → |baseTurns F.s₀ F.μ Hb ρ| ≤ B)
    (hB' : ∀ τ (n : ℤ) x, x ∈ gapInterval a₀ δ₀ → τ F.μ = Circle.exp ((x + n * (2 * π)) / q) →
      IsCrossingTuple (range ∘ F.lower) (fractionalFamily F γ) τ →
      ∃ k : ℤ, |k| ≤ q * B ∧ (q : ZMod N) * ∑ j, turnLabel N (update H F.μ Hw j) (τ j) = k)
    (ha : q * B < q * a + t) (hb : (q : ℤ) * a + t + q * B < N)
    (hj₁ : j₁ + q * B ≤ q * a + t) (hj₂ : (q : ℤ) * a + t + q * B < j₂) :
    BijOn
      (fun ρ => largeTuple F.μ a₀ δ₀ q N L F.s₀ ρ (classStrand q a t (baseTurns F.s₀ F.μ Hb ρ)))
      {ρ | IsCrossingTuple (range ∘ F.lower) F.core ρ}
      {τ | IsCrossingTuple (range ∘ F.lower) (fractionalFamily F γ) τ ∧
        (q : ZMod N) * ∑ k, turnLabel N (update H F.μ Hw k) (τ k) =
          ((-(q * a + t) : ℤ) : ZMod N)} := by
  have hqz : (0 : ℤ) ≤ q := Nat.cast_nonneg q
  have hrange : ∀ ρ, IsCrossingTuple (range ∘ F.lower) F.core ρ →
      classStrand q a t (baseTurns F.s₀ F.μ Hb ρ) ∈ Ico j₁ j₂ := fun ρ hρ => by
    obtain ⟨h1, h2⟩ := abs_le.1 (hB ρ hρ)
    have h3 := mul_le_mul_of_nonneg_left h1 hqz
    have h4 := mul_le_mul_of_nonneg_left h2 hqz
    simp only [classStrand, mul_add]
    constructor <;> linarith
  have hspec : ∀ ρ, IsCrossingTuple (range ∘ F.lower) F.core ρ → ∀ j ∈ Ico j₁ j₂,
      (|crossHeight L (coreLevel F.s₀ (ρ F.μ)) j| < 3 / 4 ∧
        L j (crossHeight L (coreLevel F.s₀ (ρ F.μ)) j) = coreLevel F.s₀ (ρ F.μ)) ∧
      ∀ θ, |θ| < 3 / 4 → L j θ = coreLevel F.s₀ (ρ F.μ) →
        θ = crossHeight L (coreLevel F.s₀ (ρ F.μ)) j := fun ρ ⟨p, hp⟩ j hj =>
    hwin.crossHeight_spec ((hW.meridian_mem_iff _ _).1 (hp F.μ)) (coreLevel_mem _ _) hj
  refine ⟨fun ρ hρ => ?_, fun ρ hρ ρ' hρ' e => ?_, fun τ hτ => ?_⟩
  · obtain ⟨hθ, he⟩ := (hspec ρ hρ _ (hrange ρ hρ)).1
    refine ⟨(D.isCrossingTuple_iff hW _).2 (Or.inl ⟨ρ, _, _, hρ, hθ, he, rfl⟩), ?_⟩
    simp only [largeTuple]
    rw [D.label_update_strandParam hW hM hHw hρ hθ he, classStrand]
    congr 1
    ring
  · obtain ⟨hθ, he⟩ := (hspec ρ hρ _ (hrange ρ hρ)).1
    obtain ⟨hθ', he'⟩ := (hspec ρ' hρ' _ (hrange ρ' hρ')).1
    have hμ := congrFun e F.μ
    simp only [largeTuple, update_self] at hμ
    obtain ⟨hx, -⟩ := D.strandParam_inj (coreLevel_mem _ _) (coreLevel_mem _ _) hθ.le hθ'.le he
      he' hμ
    refine funext fun k => ?_
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [← exp_coreLevel F.s₀ (ρ F.μ), hx, exp_coreLevel]
    · simpa [largeTuple, hk] using congrFun e k
  rcases (D.isCrossingTuple_iff hW τ).1 hτ.1 with ⟨ρ, j, θ, hρ, hθ, he, rfl⟩ | ⟨hc, n, x, hx, hu⟩
  · refine ⟨ρ, hρ, ?_⟩
    have hlab :=
      (D.label_update_strandParam hW hM hHw hρ hθ he).symm.trans hτ.2
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hlab
    have e : -(q * a + t) - (q * baseTurns F.s₀ F.μ Hb ρ - j) =
        j - classStrand q a t (baseTurns F.s₀ F.μ Hb ρ) := by rw [classStrand]; ring
    rw [e] at hlab
    obtain ⟨p, hp⟩ := id hρ
    obtain rfl := hwin.separated _ _ ((hW.meridian_mem_iff _ _).1 (hp F.μ)) (coreLevel_mem _ _)
      j θ hθ he _ (hrange ρ hρ) hlab
    simp only [largeTuple, (hspec ρ hρ _ (hrange ρ hρ)).2 θ hθ he]
  · exfalso
    obtain ⟨k, hk, hqk⟩ := hB' τ n x hx hu hc
    have hlab := hqk.symm.trans hτ.2
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hlab
    obtain ⟨h1, h2⟩ := abs_le.1 hk
    have hz := Int.eq_zero_of_abs_lt_dvd hlab (abs_lt.2 ⟨by linarith, by linarith⟩)
    linarith

/-- **A class as a set of generators.** -/
theorem exists_classEquiv [RiemannSurface S] {j₁ j₂ : ℤ}
    (hwin : IsClassWindow F (N : ℤ) L j₁ j₂) {a : ℕ} {B t : ℤ}
    (hB : ∀ ρ, IsCrossingTuple (range ∘ F.lower) F.core ρ → |baseTurns F.s₀ F.μ Hb ρ| ≤ B)
    (hB' : ∀ τ (n : ℤ) x, x ∈ gapInterval a₀ δ₀ → τ F.μ = Circle.exp ((x + n * (2 * π)) / q) →
      IsCrossingTuple (range ∘ F.lower) (fractionalFamily F γ) τ →
      ∃ k : ℤ, |k| ≤ q * B ∧ (q : ZMod N) * ∑ j, turnLabel N (update H F.μ Hw j) (τ j) = k)
    (ha : q * B < q * a + t) (hb : (q : ℤ) * a + t + q * B < N)
    (hj₁ : j₁ + q * B ≤ q * a + t) (hj₂ : (q : ℤ) * a + t + q * B < j₂) :
    ∃ E : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) ≃
        {y : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ fractionalFamily F γ)) //
          (q : ZMod N) * surgeryLabel N (fractionalFamily F γ) (update H F.μ Hw) y =
            ((-(q * a + t) : ℤ) : ZMod N)},
      ∀ v, torusParam (fractionalFamily F γ) (E v).1.1 =
        largeTuple F.μ a₀ δ₀ q N L F.s₀ (torusParam F.core v.1)
          (classStrand q a t (baseTurns F.s₀ F.μ Hb (torusParam F.core v.1))) := by
  have hγ := D.curve.isCurveFamily D.strands D.frame D.injective D.gap D.slots
  refine ⟨((generatorEquiv F.isCurveFamily_core _).trans
    ((D.bijOn_class hW hM hHw hwin hB hB' ha hb hj₁ hj₂).equiv _)).trans
      (((generatorEquiv hγ _).subtypeEquiv fun y => ?_).trans
        (Equiv.subtypeSubtypeEquivSubtypeInter _ _)).symm, fun v => ?_⟩
  · rfl
  · simp [Equiv.trans, generatorEquiv, BijOn.equiv, torusParam_mk hγ]

end IsFractionalSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
