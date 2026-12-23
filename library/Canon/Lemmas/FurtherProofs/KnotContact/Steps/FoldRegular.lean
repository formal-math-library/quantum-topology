/-
The strip at a fold is regular.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Bridge
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.DiscIndex
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Unique
import Canon.Lemmas.FurtherProofs.KnotContact.Steps.FoldKernel

/-!
# The strip at a fold is regular

Before a fold of the chords of a knot there is a strip between the two chords.  Its linearised
equation is onto, and it has only the solutions that come from the symmetries.  So the degrees of
the chords differ by one.

## Main results

* `KnotContact.FramedTarget.eq_of_forall_mem_span`: the index of a regular problem.
* `KnotContact.LineFamily.IsFold.isRegular`: the linearised equation of the strip.
* `KnotContact.LineFamily.IsFold.degree_eq`: the degrees of the two chords.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- **The index of a regular problem** is the number of independent solutions. -/
theorem FramedTarget.eq_of_forall_mem_span {T : FramedTarget} {k n : ℕ} {m : ℤ} {x : Fin k → ℝ}
    {u : ℂ → Phase} {r : Vec} (h : (T.problem x u r).HasIndex m) (hx : Function.Injective x)
    (hs : ∀ j, ContDiffOn ℝ ∞ (T.endVariation x u j) (puncturedHalf x))
    (hreg : (T.problem x u r).IsRegular) {S : Set ℂ} (hS : S ⊆ puncturedHalf x)
    (hfar : ∀ z ∈ S, ∀ i, 2 * cutoffRadius x < ‖z - x i‖)
    (hsep : ∀ ξ ∈ (T.problem x u r).sections, ∀ c : Fin (k * 2) → ℝ,
      dbarOperator x (T.potential u) ξ + ∑ j, c j • (T.problem x u r).image j = 0 →
        (∀ z ∈ S, ξ z = 0) → ξ = 0 ∧ c = 0)
    {v : Fin n → ℂ → Vec} (hv : ∀ i, T.IsSolution x u r (v i)) (hli : LinearIndependent ℝ v)
    (hspan : ∀ w, T.IsSolution x u r w → w ∈ Submodule.span ℝ (range v)) : (n : ℤ) = m := by
  obtain ⟨m', f, hf, hQ⟩ := h.exists_isFramedBy hreg hS hsep
  rw [← h.eq_of_isFramedBy hQ]
  set Q : Fin m' → (ℂ → Vec) → ℝ := fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z)
  have hlin (i : Fin m') : IsLinearMap ℝ (Q i) := isLinearMap_discForm (hQ.2.1 i)
  have hQ0 (i : Fin m') (j : Fin (k * 2)) : Q i (T.endVariation x u j) = 0 :=
    Finset.sum_eq_zero fun z hz => (congrArg (f i z)
      (endVariation_eq_zero hx (hfar z (hf i z hz) _).le)).trans (map_zero _)
  let Φ : (Fin n → ℝ) →ₗ[ℝ] Fin m' → ℝ :=
    LinearMap.pi fun i => (hlin i).mk'.comp (Fintype.linearCombination ℝ v)
  have hΦc (c : Fin n → ℝ) (i : Fin m') : Φ c i = Q i (∑ j, c j • v j) := rfl
  have hΦ : Function.Bijective Φ := by
    refine ⟨(injective_iff_map_eq_zero Φ).2 fun c hc => funext <|
      Fintype.linearIndependent_iff.1 hli c <| (IsSolution.sum hs hv c).eq_zero hs hQ hQ0
        fun i => by rw [← hΦc, hc, Pi.zero_apply], fun y => ?_⟩
    obtain ⟨ξ, hξ, p, h1, h2⟩ : ∃ ξ ∈ (T.problem x u r).sections, ∃ p : Fin (k * 2) → ℝ,
        dbarOperator x (T.potential u) ξ + ∑ j, p j • dbarOperator x (T.potential u)
          (T.endVariation x u j) = 0 ∧ ∀ i, Q i ξ = y i :=
      ((DiscProblem.isFramedBy_iff_forall h.2.1 fun i z hz => hS (hf i z hz)).1 hQ).1 0
        (discTargetSpace x).zero_mem y
    have hξs : ContDiffOn ℝ ∞ ξ (puncturedHalf x) := hξ.2.1
    obtain ⟨h3, h4⟩ := dbarOperator_sum (B := T.potential u) (s := Finset.univ) hs p
    have h5 : T.IsSolution x u r (ξ + ∑ j, p j • T.endVariation x u j) :=
      ⟨by rw [dbarOperator_add hξs h3, h4, h1], p, by rwa [add_sub_cancel_right]⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hspan _ h5)
    refine ⟨c, funext fun i => ?_⟩
    have h6 : Q i (∑ j, p j • T.endVariation x u j) = 0 := by
      rw [← IsLinearMap.mk'_apply (hlin i), map_sum]
      exact Finset.sum_eq_zero fun j _ => by rw [map_smul, IsLinearMap.mk'_apply, hQ0, smul_zero]
    rw [hΦc, hc, (hlin i).map_add, h6, add_zero, h2]
  simpa using (LinearEquiv.ofBijective Φ hΦ).finrank_eq

namespace LineFamily

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {F : LineFamily}
  {r b ϱ a ε : ℝ} {h : ℝ → ℝ} {x y : LinkChord K p} {u : ℂ → Phase}

/-- **The strip at a fold is regular**, and the solutions of its linearised equation are the
velocities of the symmetries. -/
theorem IsFold.isRegular (hF : F.IsFold (conormalCone K ∪ fibreCone p) r b ϱ a ε h) (ha : 0 < a)
    (hp : ∀ s, K 0 s ≠ p) (hJ : IsCylindrical J) (hs : F.IsSplit J r b)
    (hu : IsDisc (conormalCone K ∪ fibreCone p) J (fun _ : Fin 1 => 0) u (x.cylinder false)
      fun _ => y.cylinder false)
    (hur : ∀ z ∈ upperHalf, z ≠ 0 → ∃ z' ∈ Ioo (-r) (b + r), ∃ t : ℝ, 0 < t ∧
      u z = F.point (lensMap ϱ a (Complex.log z), 0) z' t) :
    ((linkTarget K p J).problem (fun _ : Fin 1 => 0) u (x.radial J)).IsRegular ∧
      ∀ v, (linkTarget K p J).IsSolution (fun _ : Fin 1 => 0) u (x.radial J) v → v ∈
        Submodule.span ℝ (range ((linkTarget K p J).symmetryFields (fun _ : Fin 1 => 0) u)) := by
  obtain ⟨G, hG⟩ := hF.exists_isOverLens ha hJ hs hu hur
  exact ⟨hF.isRegular_problem ha hp hJ hs hG hu, fun _ =>
    hF.mem_span_of_isSolution ha hp hJ hG hu hs⟩

/-- **The degrees of the two chords at a fold** differ by one. -/
theorem IsFold.degree_eq (hF : F.IsFold (conormalCone K ∪ fibreCone p) r b ϱ a ε h) (ha : 0 < a)
    (hJ : IsCylindrical J) (hs : F.IsSplit J r b) (hnd : HasMorseLinkChords K p)
    (hu : IsDisc (conormalCone K ∪ fibreCone p) J (fun _ : Fin 1 => 0) u (x.cylinder false)
      fun _ => y.cylinder false)
    (hur : ∀ z ∈ upperHalf, z ≠ 0 → ∃ z' ∈ Ioo (-r) (b + r), ∃ t : ℝ, 0 < t ∧
      u z = F.point (lensMap ϱ a (Complex.log z), 0) z' t) : x.degree = y.degree + 1 := by
  have hT : (linkTarget K p J).IsComplex := isComplex_linkTarget hJ
  obtain ⟨G, hG⟩ := hF.exists_isOverLens ha hJ hs hu hur
  obtain ⟨hreg, hspan⟩ := hF.isRegular ha hnd.notMem hJ hs hu hur
  have hx : Function.Injective fun _ : Fin 1 => (0 : ℝ) := fun _ _ _ => Subsingleton.elim _ _
  let D : LinkDisc K p J :=
    { arity := 1
      puncture := fun _ => 0
      puncture_strictMono := hu.strictMono
      isPositive := fun _ => false
      toFun := u
      top := x
      chord := fun _ => y
      shape := .inl fun _ => rfl
      contDiffOn := hu.contDiffOn
      fibre_ne_zero := hu.fibre_ne_zero
      holomorphic := hu.holomorphic
      boundary := hu.boundary
      asymptotic_top := hu.asymptotic_top
      asymptotic := hu.asymptotic
      cylindrical := hJ }
  set c := FramedTarget.cutoffRadius fun _ : Fin 1 => (0 : ℝ)
  have hc : 0 < c := FramedTarget.cutoffRadius_pos hx
  have hO : IsOpen {z : ℂ | 2 * c < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hfar (z : ℂ) (hz : 2 * c < ‖z‖) (i : Fin 1) : 2 * c < ‖z - (0 : ℝ)‖ := by
    rwa [Complex.ofReal_zero, sub_zero]
  have key := FramedTarget.eq_of_forall_mem_span (D.hasIndex hnd) hx
    (IsDisc.contDiffOn_endVariation (T := linkTarget K p J) hu hT) hreg
    (S := {z : ℂ | 2 * c < ‖z‖} ∩ upperHalf) (fun z hz => ⟨hz.2, fun i hi => ?_⟩)
    (fun z hz => hfar z hz.1) (fun ξ hξ c' h0 hS => IsDisc.eq_zero_of_eqOn (T := linkTarget K p J)
      (b := fun _ => false) rfl hJ hu hO ⟨(3 * c : ℝ), ?_, by simp [upperHalf]⟩ hfar hξ h0 hS)
    (D.isSolution_symmetryFields hnd.notMem) (hF.linearIndependent_symmetryFields ha hJ hG hu) hspan
  · change (3 : ℤ) = x.degree + ∑ i : Fin 1, -(y.degree : ℤ) + 2 at key
    rw [Fin.sum_univ_one] at key
    omega
  · have h1 := hfar z hz.1 i
    rw [hi, sub_self, norm_zero] at h1
    linarith
  · change 2 * c < ‖((3 * c : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith

end LineFamily

end KnotContact

end
