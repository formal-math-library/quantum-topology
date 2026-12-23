/-
Framings for which given independent solutions are positive.
-/
import Canon.Lemmas.ContactCurves.ConormalDGA.CapSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Bridge
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CobordismIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.DiscIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.IndependentSymmetries
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.SolutionSpace
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Unique

/-!
# Positive framings exist

Forms that frame a linearised equation and do not see the variations at the punctures are
coordinates on the space of its solutions.  So independent solutions, as many as the index, have a
determinant with respect to them, and a change of sign of one form makes it positive.

## Main results

* `KnotContact.FramedTarget.exists_isPositiveFraming`
* `KnotContact.LinkDisc.one_le_dimension`: regular discs have positive dimension, but for cylinders.
* `KnotContact.Cobordism.Disc.two_le_of_hasIndex`: the same for discs of a cobordism.
* `KnotContact.LinkDisc.exists_isPositiveFraming`,
  `KnotContact.Cobordism.Disc.exists_isPositiveFraming`
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

namespace FramedTarget

variable {T : FramedTarget} {k m n : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase} {r : Vec}

/-- **Framings are coordinates.**  Independent solutions have independent values on a framing that
does not see the variations at the punctures. -/
theorem mulVec_injective (hs : ∀ j, ContDiffOn ℝ ∞ (T.endVariation x u j) (puncturedHalf x))
    {Q : Fin n → (ℂ → Vec) → ℝ} (hQ : (T.problem x u r).IsFramedBy Q)
    (hQ0 : ∀ i j, Q i (T.endVariation x u j) = 0) {v : Fin m → ℂ → Vec}
    (hv : ∀ i, T.IsSolution x u r (v i)) (hli : LinearIndependent ℝ v) :
    Function.Injective (Matrix.of fun i j => Q i (v j)).mulVec := by
  refine (injective_iff_map_eq_zero (Matrix.of fun i j => Q i (v j)).mulVecLin).2 fun c hc => ?_
  have h1 := (IsSolution.sum hs (s := Finset.univ) hv c).eq_zero hs hQ hQ0 fun i => by
    have hi : IsLinearMap ℝ (Q i) := isLinearMap_discForm (hQ.2.1 i)
    refine ((map_sum (hi.mk' (Q i)) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)).trans
      (congrFun hc i)
    exact (hi.map_smul _ _).trans (mul_comm _ _)
  exact funext (Fintype.linearIndependent_iff.1 hli c h1)

/-- There are at most as many independent solutions as forms that frame the equation. -/
theorem le_of_isFramedBy (hs : ∀ j, ContDiffOn ℝ ∞ (T.endVariation x u j) (puncturedHalf x))
    {Q : Fin n → (ℂ → Vec) → ℝ} (hQ : (T.problem x u r).IsFramedBy Q)
    (hQ0 : ∀ i j, Q i (T.endVariation x u j) = 0) {v : Fin m → ℂ → Vec}
    (hv : ∀ i, T.IsSolution x u r (v i)) (hli : LinearIndependent ℝ v) : m ≤ n := by
  have h1 := LinearMap.finrank_le_finrank_of_injective
    (f := (Matrix.of fun i j => Q i (v j)).mulVecLin) (mulVec_injective hs hQ hQ0 hv hli)
  simpa only [Module.finrank_fin_fun] using h1

/-- Far from the punctures there are framings that do not see the variations there. -/
theorem exists_isFramedBy {e : ℤ} (h : (T.problem x u r).HasIndex e)
    (hreg : (T.problem x u r).IsRegular) {S : Set ℂ} (hS : S ⊆ puncturedHalf x)
    (hfar : ∀ z ∈ S, ∀ i, 2 * cutoffRadius x < ‖z - x i‖)
    (hsep : ∀ ξ ∈ (T.problem x u r).sections, ∀ c : Fin (k * 2) → ℝ,
      dbarOperator x (T.potential u) ξ + ∑ j, c j • (T.problem x u r).image j = 0 →
        (∀ z ∈ S, ξ z = 0) → ξ = 0 ∧ c = 0) :
    ∃ (m : ℕ) (Q : Fin m → (ℂ → Vec) → ℝ), (m : ℤ) = e ∧ (T.problem x u r).IsFramedBy Q ∧
      ∀ i j, Q i (T.endVariation x u j) = 0 := by
  have hx : Function.Injective x := by
    obtain ⟨-, -, Φ, E, m, hΦ, -⟩ := h
    exact hΦ.injective_puncture
  obtain ⟨m, f, hf, hQ⟩ := h.exists_isFramedBy hreg hS hsep
  exact ⟨m, _, h.eq_of_isFramedBy hQ, hQ, fun i j => Finset.sum_eq_zero fun z hz =>
    (congrArg (f i z) (endVariation_eq_zero hx (hfar z (hf i z hz) _).le)).trans (map_zero _)⟩

/-- Independent solutions, as many as the forms of a framing that does not see the cut-offs, are
positive for such a framing. -/
theorem exists_isPositiveFraming_of_isFramedBy
    (hs : ∀ j, ContDiffOn ℝ ∞ (T.endVariation x u j) (puncturedHalf x))
    {Q : Fin n → (ℂ → Vec) → ℝ} (hQ : (T.problem x u r).IsFramedBy Q)
    (hQ0 : ∀ i j, Q i (T.endVariation x u j) = 0) {v : Fin n → ℂ → Vec}
    (hv : ∀ i, T.IsSolution x u r (v i)) (hli : LinearIndependent ℝ v) :
    ∃ Q, T.IsPositiveFraming x u r v Q := by
  have hd : (Matrix.of fun i j => Q i (v j)).det ≠ 0 := isUnit_iff_ne_zero.1
    ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1
      (mulVec_injective hs hQ hQ0 hv hli)))
  rcases hd.lt_or_gt with hd | hd
  · obtain ⟨i₀⟩ : Nonempty (Fin n) := by
      by_contra h0
      rw [not_nonempty_iff] at h0
      rw [Matrix.det_isEmpty] at hd
      linarith
    set e : Fin n → ℤˣ := Function.update 1 i₀ (-1)
    refine ⟨fun i ξ => ((e i : ℤ) : ℝ) * Q i ξ, fun i j => mul_eq_zero_of_right _ (hQ0 i j),
      ContactCurves.ConormalDGA.isFraming_signRows (fun q hq => Submodule.neg_mem _ hq) hQ e, ?_⟩
    have h1 := Matrix.det_mul_column (fun i => ((e i : ℤ) : ℝ)) (Matrix.of fun i j => Q i (v j))
    have h2 : ∏ i, ((e i : ℤ) : ℝ) = -1 := by
      have h3 : ∏ i, e i = -1 := by simp [e, Finset.prod_update_of_mem]
      simpa using congrArg (fun a : ℤˣ => ((a : ℤ) : ℝ)) h3
    rw [h2, neg_one_mul] at h1
    exact h1 ▸ neg_pos.2 hd
  · exact ⟨Q, hQ0, hQ, hd⟩

/-- **Positive framings.**  Independent solutions, as many as the index, are positive for some
framing that does not see the cut-offs. -/
theorem exists_isPositiveFraming (h : (T.problem x u r).HasIndex n)
    (hreg : (T.problem x u r).IsRegular)
    (hs : ∀ j, ContDiffOn ℝ ∞ (T.endVariation x u j) (puncturedHalf x)) {S : Set ℂ}
    (hS : S ⊆ puncturedHalf x) (hfar : ∀ z ∈ S, ∀ i, 2 * cutoffRadius x < ‖z - x i‖)
    (hsep : ∀ ξ ∈ (T.problem x u r).sections, ∀ c : Fin (k * 2) → ℝ,
      dbarOperator x (T.potential u) ξ + ∑ j, c j • (T.problem x u r).image j = 0 →
        (∀ z ∈ S, ξ z = 0) → ξ = 0 ∧ c = 0)
    {v : Fin n → ℂ → Vec} (hv : ∀ i, T.IsSolution x u r (v i)) (hli : LinearIndependent ℝ v) :
    ∃ Q, T.IsPositiveFraming x u r v Q := by
  obtain ⟨m, Q, hm, hQ, hQ0⟩ := exists_isFramedBy h hreg hS hfar hsep
  obtain rfl : m = n := by exact_mod_cast hm
  exact exists_isPositiveFraming_of_isFramedBy hs hQ hQ0 hv hli

end FramedTarget

/-- The points far above the punctures. -/
theorem setOf_cutoffRadius_lt_im {k : ℕ} {x : Fin k → ℝ} (hx : Function.Injective x) :
    {z : ℂ | 2 * FramedTarget.cutoffRadius x < z.im} ⊆ puncturedHalf x := fun z hz => by
  have h1 : 0 < z.im := (mul_pos two_pos (FramedTarget.cutoffRadius_pos hx)).trans hz
  exact ⟨h1.le, fun i hi => by simp [hi] at h1⟩

theorem nonempty_cutoffRadius_lt_im {k : ℕ} {x : Fin k → ℝ} (hx : Function.Injective x) :
    ({z : ℂ | 2 * FramedTarget.cutoffRadius x < z.im} ∩ upperHalf).Nonempty := by
  have hr := FramedTarget.cutoffRadius_pos hx
  refine ⟨(3 * FramedTarget.cutoffRadius x : ℝ) * Complex.I, ?_, ?_⟩
  · change _ < (_ : ℂ).im
    rw [Complex.im_ofReal_mul, Complex.I_im]
    linarith
  · change 0 ≤ (_ : ℂ).im
    rw [Complex.im_ofReal_mul, Complex.I_im]
    linarith

/-- Points far above the punctures are far from the cut-offs there. -/
theorem cutoffRadius_lt_norm_sub {k : ℕ} (x : Fin k → ℝ) {z : ℂ}
    (hz : 2 * FramedTarget.cutoffRadius x < z.im) (i : Fin k) :
    2 * FramedTarget.cutoffRadius x < ‖z - x i‖ :=
  hz.trans_le (by simpa using Complex.im_le_norm (z - x i))

namespace LinkDisc

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} (D : LinkDisc K p J)

/-- Regular discs are framed by forms that do not see the variations at the punctures. -/
theorem exists_isFramedBy (h : HasMorseLinkChords K p) (hreg : D.IsRegular) :
    ∃ (m : ℕ) (Q : Fin m → (ℂ → Vec) → ℝ), (m : ℤ) = D.dimension + 2 ∧
      ((linkTarget K p J).problem D.puncture D.toFun (D.top.radial J)).IsFramedBy Q ∧
        ∀ i j, Q i ((linkTarget K p J).endVariation D.puncture D.toFun j) = 0 := by
  have hx := D.puncture_strictMono.injective
  refine FramedTarget.exists_isFramedBy (D.hasIndex h) hreg (setOf_cutoffRadius_lt_im hx)
    (fun z hz => cutoffRadius_lt_norm_sub _ hz) fun ξ hξ c hc h0 => ?_
  exact D.isDisc.eq_zero_of_eqOn (T := linkTarget K p J) rfl D.cylindrical
    (isOpen_lt continuous_const Complex.continuous_im)
    (nonempty_cutoffRadius_lt_im hx) (fun z hz => cutoffRadius_lt_norm_sub _ hz) hξ hc
    fun z hz => h0 z hz.1

/-- The variations at the punctures are smooth. -/
theorem contDiffOn_endVariation (j : Fin (D.arity * 2)) :
    ContDiffOn ℝ ∞ ((linkTarget K p J).endVariation D.puncture D.toFun j)
      (puncturedHalf D.puncture) :=
  IsDisc.contDiffOn_endVariation (T := linkTarget K p J) D.isDisc
    (isComplex_linkTarget D.cylindrical) j

/-- **Regular discs have positive dimension**, but for cylinders. -/
theorem one_le_dimension (h : HasMorseLinkChords K p) (hreg : D.IsRegular)
    (hD : ¬D.IsCylinder) : 1 ≤ D.dimension := by
  obtain ⟨m, Q, hm, hQ, hQ0⟩ := D.exists_isFramedBy h hreg
  have h1 := FramedTarget.le_of_isFramedBy D.contDiffOn_endVariation hQ hQ0
    (D.isSolution_symmetryFields h.notMem) (D.linearIndependent_symmetryFields hD)
  omega

theorem exists_isPositiveFraming (h : HasMorseLinkChords K p) (hreg : D.IsRegular) {n : ℕ}
    (hn : (n : ℤ) = D.dimension + 2) {v : Fin n → ℂ → Vec}
    (hv : ∀ i, (linkTarget K p J).IsSolution D.puncture D.toFun (D.top.radial J) (v i))
    (hli : LinearIndependent ℝ v) : ∃ Q, (linkTarget K p J).IsPositiveFraming D.puncture D.toFun
      (D.top.radial J) v Q := by
  obtain ⟨m, Q, hm, hQ, hQ0⟩ := D.exists_isFramedBy h hreg
  obtain rfl : m = n := by exact_mod_cast hm.trans hn.symm
  exact FramedTarget.exists_isPositiveFraming_of_isFramedBy D.contDiffOn_endVariation hQ hQ0 hv hli

end LinkDisc

namespace Cobordism.Disc

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} (D : C.Disc)

/-- Regular discs are framed by forms that do not see the variations at the punctures. -/
theorem exists_isFramedBy (hC : C.IsShort) (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁)
    (hreg : D.problem.IsRegular) {e : ℤ} (he : D.problem.HasIndex e) :
    ∃ (m : ℕ) (Q : Fin m → (ℂ → Vec) → ℝ), (m : ℤ) = e ∧ D.problem.IsFramedBy Q ∧
      ∀ i j, Q i (C.target.endVariation D.puncture D.toFun j) = 0 := by
  have hx := D.isDisc.strictMono.injective
  exact FramedTarget.exists_isFramedBy he hreg (setOf_cutoffRadius_lt_im hx)
    (fun z hz => cutoffRadius_lt_norm_sub _ hz) fun ξ hξ c hc h0 => D.eq_zero_of_eqOn hC hJ₀ hJ₁
      (isOpen_lt continuous_const Complex.continuous_im) (nonempty_cutoffRadius_lt_im hx)
      (fun z hz => cutoffRadius_lt_norm_sub _ hz) hξ hc fun z hz => h0 z hz.1

/-- **Regular discs have at least the index two.** -/
theorem two_le_of_hasIndex (hC : C.IsShort) (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁)
    (h₀ : HasMorseLinkChords K₀ p₀) (hreg : D.problem.IsRegular) {n : ℤ}
    (hn : D.problem.HasIndex n) : 2 ≤ n := by
  obtain ⟨m, Q, hm, hQ, hQ0⟩ := D.exists_isFramedBy hC hJ₀ hJ₁ hreg hn
  obtain ⟨h1, h2⟩ := D.isSolution_symmetryFields hC hJ₀ hJ₁ h₀.notMem
  have h3 := FramedTarget.le_of_isFramedBy
    (D.isDisc.contDiffOn_endVariation (C.isComplex_target hC)) hQ hQ0 h1 h2
  omega

theorem exists_isPositiveFraming (hC : C.IsShort) (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁)
    (hreg : D.problem.IsRegular) {n : ℕ} (hn : D.problem.HasIndex n) {v : Fin n → ℂ → Vec}
    (hv : ∀ i, C.target.IsSolution D.puncture D.toFun (D.top.radial J₁) (v i))
    (hli : LinearIndependent ℝ v) :
    ∃ Q, C.target.IsPositiveFraming D.puncture D.toFun (D.top.radial J₁) v Q := by
  obtain ⟨m, Q, hm, hQ, hQ0⟩ := D.exists_isFramedBy hC hJ₀ hJ₁ hreg hn
  obtain rfl : m = n := by exact_mod_cast hm
  exact FramedTarget.exists_isPositiveFraming_of_isFramedBy
    (D.isDisc.contDiffOn_endVariation (C.isComplex_target hC)) hQ hQ0 hv hli

end Cobordism.Disc

end KnotContact

end
