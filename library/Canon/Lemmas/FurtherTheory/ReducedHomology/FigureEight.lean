/-
The reduced homology of the figure-eight knot.
-/
import Canon.Lemmas.FurtherTheory.ReducedHomology.ChordSlide
import Canon.Lemmas.FurtherTheory.ReducedHomology.LeftTrefoil
import Canon.Lemmas.Soergel.Stabilisation
import Canon.Lemmas.Soergel.TraceWord
import Canon.Lemmas.Soergel.TwoStrandTrefoil

/-!
# The reduced homology of the figure-eight knot

Changing the last crossing of the closure of `σ₁ σ₂⁻¹ σ₁ σ₂⁻¹` gives an unknot.  The mapping cone is
also, once the chord of the crossing change has slid past two crossings, the cone of a map from the
homology of a right-handed trefoil to that of an unknot.  So the triply graded homology of the
figure-eight knot is at most that of five shifted unknots.  Since differences of its ranks are ranks
of reduced homology, all the maps between the five vanish.

## Main results

* `FurtherTheory.isCone_figureEight`, `FurtherTheory.isCone_figureEight_chord`: the two cones.
* `FurtherTheory.finrank_reducedPiece_figureEight`: `a⁻² t⁻² + q⁻² t⁻¹ + 1 + q² t + a² t²`.
-/

noncomputable section

namespace FurtherTheory

open Soergel BimoduleComplex

/-- The braid word `σ₁ σ₂⁻¹ σ₁ σ₂⁻¹`, which closes to the figure-eight knot. -/
abbrev figureEightWord : List (Fin (3 - 1) × Bool) :=
  [(0, true), (1, false), (0, true), (1, false)]

section Rank

variable {k : Type} [Field k] {n : ℕ} {C M N : BimoduleComplex k n}

/-- **The ranks of a mapping cone.**  The triply graded homology of the cone of a map from `M` to
`N` is as large as the sum of the two, less the ranks `r` of the induced maps. -/
theorem exists_rank_of_isCone (h : IsCone C M N) (a j : ℤ)
    (hM : ∀ b, Module.Finite k (HHH M a j b)) (hN : ∀ b, Module.Finite k (HHH N a j b)) :
    ∃ r : ℤ → ℕ, ∀ b, r b ≤ Module.finrank k (HHH M a j b) ∧
      r b ≤ Module.finrank k (HHH N a j b) ∧
      Module.finrank k (HHH C a j b) + r b + r (b + 1) =
        Module.finrank k (HHH N a j b) + Module.finrank k (HHH M a j (b + 1)) := by
  obtain ⟨φ, e⟩ := h
  obtain ⟨hf, hd, hc⟩ := twist_eq_cone φ
  rw [hc] at e
  have eA : ∀ b : ℤ, Nonempty (HHH (M.shift 0 (-1)) a j b ≃ₗ[k] HHH M a j (b + 1)) := fun b =>
    HHH.nonempty_linearEquiv_shift M 0 (-1) a j b _ _ (by ring) (by ring)
  have hA : ∀ b : ℤ, Module.Finite k (HHH (M.shift 0 (-1)) a j b) := fun b =>
    (eA b).elim fun e => Module.Finite.equiv e.symm
  obtain ⟨α, β, δ, h1, h2, h3⟩ := HHH.exists_cone_exact (M.shift 0 (-1)) N φ.toFun hf hd a j
  have hr : ∀ b, Module.finrank k (LinearMap.ker (α (b + 1))) +
      Module.finrank k (LinearMap.ker (δ b)) = Module.finrank k (HHH M a j (b + 1)) := fun b => by
    obtain ⟨e₁⟩ := eA b
    have := hA b
    rw [← e₁.finrank_eq, ← LinearMap.finrank_range_add_finrank_ker (δ b),
      (LinearMap.exact_iff.1 (h3 b))]
  refine ⟨fun b => Module.finrank k (LinearMap.ker (α b)), fun b => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by ring⟩
    exact Nat.le.intro (hr b')
  · have := hN b
    exact Submodule.finrank_le _
  · have := hA b
    have := hN b
    have hC : Module.Finite k (HHH (cone (M.shift 0 (-1)) N φ.toFun hf hd) a j b) := by
      refine Module.Finite.of_exact (f := α b) (g := (β b).rangeRestrict) ?_
        (β b).surjective_rangeRestrict
      rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict]
      exact LinearMap.exact_iff.1 (h1 b)
    obtain ⟨e₂⟩ := e.homotopyEquivalent.nonempty_linearEquiv_HHH a j b
    have i1 := LinearMap.finrank_range_add_finrank_ker (α b)
    have i2 := LinearMap.finrank_range_add_finrank_ker (β b)
    have i3 := hr b
    rw [LinearMap.exact_iff.1 (h1 b)] at i2
    rw [LinearMap.exact_iff.1 (h2 b)] at i3
    rw [e₂.finrank_eq]
    dsimp only
    omega

end Rank

section Words

variable (k : Type) [CommRing k]

/-- The cone of a crossing change in the form of the multiplication by a difference of variables. -/
theorem isCone_crossingDiff (n : ℕ) (i : Fin (n - 1)) :
    IsCone (crossingDiff k n i) (positiveEH k n i) (negativeEH k n i) :=
  isCone_iff_exists_mcone.2
    ⟨_, crossingChange_isChainMap k n i, (htpyEquiv_crossingCone k n i).symm⟩

/-- The figure-eight knot and the unknot that a crossing change makes of it. -/
theorem isCone_figureEight :
    IsCone ((rouquierEH k 3 [(0, true), (1, false), (0, true)]).tensor (crossingDiff k 3 1))
      (rouquierEH k 3 [(0, true), (1, false), (0, true), (1, true)])
      (rouquierEH k 3 figureEightWord) := by
  have h : ∀ e : Bool, HtpyEquiv ((rouquierEH k 3 [(0, true), (1, false), (0, true)]).tensor
      (rouquierEH k 3 [(1, e)])) (rouquierEH k 3 [(0, true), (1, false), (0, true), (1, e)]) :=
    fun e => (htpyEquiv_rouquierEH_append [(0, true), (1, false), (0, true)] [(1, e)]).symm
  exact ((isCone_crossingDiff k 3 1).tensorLeft _).congr
    (((HtpyEquiv.refl _).tensor (HtpyEquiv.rightUnit _).symm).trans (h true))
    (((HtpyEquiv.refl _).tensor (HtpyEquiv.rightUnit _).symm).trans (h false))

/-- The same cone between a trefoil and an unknot: the chord of the crossing change slides past two
crossings. -/
theorem isCone_figureEight_chord :
    IsCone ((rouquierEH k 3 [(0, true), (1, false), (0, true)]).tensor (crossingDiff k 3 1))
      (rouquierEH k 3 [(0, true), (0, true), (1, false), (0, true)])
      (rouquierEH k 3 [(1, false), (0, true)]) := by
  obtain ⟨f, hf, e⟩ := isCone_iff_exists_mcone.1 (isCone_crossingDiff k 3 0)
  have h : IsCone ((crossingDiff k 3 0).tensor (rouquierEH k 3 [(1, false), (0, true)]))
      ((positiveEH k 3 0).tensor (rouquierEH k 3 [(1, false), (0, true)]))
      ((negativeEH k 3 0).tensor (rouquierEH k 3 [(1, false), (0, true)])) :=
    isCone_iff_exists_mcone.2 ⟨_, _, (e.tensor (HtpyEquiv.refl _)).trans
      (mcone_tensor_htpyEquiv hf _)⟩
  refine ((h.tensorLeft (positiveEH k 3 0)).congr (HtpyEquiv.refl _) ?_).of_htpyEquiv ?_
  · exact rouquierEH_htpyEquiv_of_mk_eq k 3 [(0, true), (0, false), (1, false), (0, true)]
      [(1, false), (0, true)] (congrArg _ (Quot.sound (FreeGroup.Red.Step.not (L₁ := []))))
  · exact (HtpyEquiv.assoc _ _ _).trans ((HtpyEquiv.refl _).tensor (htpyEquiv_tensor_crossingDiff
      (TwistedAction.word k 3 [(1, false), (0, true)]) (by decide) (by decide)))

/-- A word and its rotation have isomorphic triply graded homologies. -/
theorem nonempty_HHH_append_comm {n : ℕ} (v w : List (Fin (n - 1) × Bool)) (a j b : ℤ) :
    Nonempty (HHH (rouquierEH k n (v ++ w)) a j b ≃ₗ[k] HHH (rouquierEH k n (w ++ v)) a j b) := by
  obtain ⟨e⟩ := tripleHomology_rouquierEH_append_comm (k := k) v w ((n : ℤ) - j) (a + 2 * j) b
  exact ⟨(HHH.equivTripleHomology _ a j b).trans
    (e.trans (HHH.equivTripleHomology _ a j b).symm)⟩

/-- Removing the last strand from the closure of `σ⁻¹ w`, with `σ` the last crossing. -/
theorem nonempty_HHH_stabilisation_neg {n : ℕ} (hn : 0 < n) (w : List (Fin (n - 1) × Bool))
    (a j b : ℤ) :
    Nonempty (HHH (rouquierEH k (n + 1) (((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), false) ::
        w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2))) a j b ≃ₗ[k]
      HHH (rouquierEH k n w) (a + 3) (j - 1) b) := by
  obtain ⟨e⟩ := nonempty_tripleHomology_rouquierEH_stabilisation_neg (k := k) n hn w
    (((n + 1 : ℕ) : ℤ) - j) (a + 2 * j) b
  have e' := HHH.equivTripleHomology (rouquierEH k n w) (a + 3) (j - 1) b
  rw [show (n : ℤ) - (j - 1) = ((n + 1 : ℕ) : ℤ) - j by push_cast; ring,
    show a + 3 + 2 * (j - 1) = a + 2 * j + 1 by ring] at e'
  exact ⟨(HHH.equivTripleHomology _ a j b).trans (e.trans e'.symm)⟩

/-- Removing the last strand from the closure of `σ w`, with `σ` the last crossing. -/
theorem nonempty_HHH_stabilisation_pos {n : ℕ} (hn : 0 < n) (w : List (Fin (n - 1) × Bool))
    (a j b : ℤ) :
    Nonempty (HHH (rouquierEH k (n + 1) (((⟨n - 1, by omega⟩ : Fin (n + 1 - 1)), true) ::
        w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (n + 1 - 1)), x.2))) a j b ≃ₗ[k]
      HHH (rouquierEH k n w) (a + 1) j (b - 1)) := by
  obtain ⟨e⟩ := nonempty_tripleHomology_rouquierEH_stabilisation_pos (k := k) n hn w
    (((n + 1 : ℕ) : ℤ) - j) (a + 2 * j) b
  have e' := HHH.equivTripleHomology (rouquierEH k n w) (a + 1) j (b - 1)
  rw [show (n : ℤ) - j = ((n + 1 : ℕ) : ℤ) - j - 1 by push_cast; ring,
    show a + 1 + 2 * j = a + 2 * j + 1 by ring] at e'
  exact ⟨(HHH.equivTripleHomology _ a j b).trans (e.trans e'.symm)⟩

variable [Nontrivial k]

/-- The triply graded homology of `σ₂⁻¹ σ₁`, which closes to the unknot. -/
theorem finrank_HHH_unknot (a j b : ℤ) :
    Module.finrank k (HHH (rouquierEH k 3 [(1, false), (0, true)]) a j b) =
      if b = 1 ∧ (j = 1 ∨ j = 2) ∧ 0 ≤ a + 2 * j + 2 ∧ Even a then 1 else 0 := by
  obtain ⟨e₁⟩ : Nonempty (HHH (rouquierEH k 3 [(1, false), (0, true)]) a j b ≃ₗ[k]
      HHH (rouquierEH k 2 [(0, true)]) (a + 3) (j - 1) b) :=
    nonempty_HHH_stabilisation_neg k (n := 2) two_pos [(0, true)] a j b
  have hu := HtpyEquiv.rightUnit (positiveEH k 2 0)
  obtain ⟨e₂⟩ := hu.homotopyEquivalent.nonempty_linearEquiv_HHH (a + 3) (j - 1) b
  rw [(e₁.trans e₂).finrank_eq, finrank_HHH_positiveEH]
  simp only [Int.even_iff, Int.odd_iff]
  congr 1
  exact propext (by omega)

/-- The triply graded homology of `σ₁ σ₂⁻¹ σ₁ σ₂`, which closes to the unknot. -/
theorem finrank_HHH_unknot_stabilised (a j b : ℤ) :
    Module.finrank k (HHH (rouquierEH k 3 [(0, true), (1, false), (0, true), (1, true)]) a j b) =
      if b = 2 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ a + 2 * j + 2 ∧ Even a then 1 else 0 := by
  have h1 : Braid.BraidGroup.mk 3 (FreeGroup.mk [(0, true), (1, false), (0, true), (1, true)]) =
      Braid.BraidGroup.mk 3 (FreeGroup.mk [(0, true), (0, true), (1, true), (0, false)]) := by
    have h : (Braid.BraidGroup.σ 0 : Braid.BraidGroup 3) * Braid.BraidGroup.σ 1 *
        Braid.BraidGroup.σ 0 = Braid.BraidGroup.σ 1 * Braid.BraidGroup.σ 0 * Braid.BraidGroup.σ 1 :=
      Braid.BraidGroup.σ_braid rfl
    rw [Braid.BraidGroup.mk_eq_lift, FreeGroup.lift_mk, FreeGroup.lift_mk]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, cond_true, cond_false,
      mul_one]
    refine congrArg _ (inv_mul_eq_iff_eq_mul.2 ?_)
    rw [← mul_assoc, ← mul_assoc, ← h, mul_inv_cancel_right]
  have h2 := rouquierEH_htpyEquiv_of_mk_eq k 3 _ _ h1
  obtain ⟨e₀⟩ := h2.homotopyEquivalent.nonempty_linearEquiv_HHH a j b
  obtain ⟨e₁⟩ := nonempty_HHH_append_comm k (n := 3) [(0, true), (0, true)]
    [(1, true), (0, false)] a j b
  obtain ⟨e₂⟩ : Nonempty (HHH (rouquierEH k 3 [(1, true), (0, false), (0, true), (0, true)]) a j b
      ≃ₗ[k] HHH (rouquierEH k 2 [(0, false), (0, true), (0, true)]) (a + 1) j (b - 1)) :=
    nonempty_HHH_stabilisation_pos k (n := 2) two_pos [(0, false), (0, true), (0, true)] a j b
  obtain ⟨e₃⟩ := ((rouquierEH_htpyEquiv_of_mk_eq k 2 [(0, false), (0, true), (0, true)] [(0, true)]
    (congrArg _ (Quot.sound (FreeGroup.Red.Step.not (L₁ := []))))).trans
      (HtpyEquiv.rightUnit (positiveEH k 2 0))).homotopyEquivalent.nonempty_linearEquiv_HHH
    (a + 1) j (b - 1)
  rw [(((e₀.trans e₁).trans e₂).trans e₃).finrank_eq, finrank_HHH_positiveEH]
  simp only [Int.even_iff, Int.odd_iff]
  congr 1
  exact propext (by omega)

/-- The triply graded homology of `σ₁² σ₂⁻¹ σ₁`, which closes to the right-handed trefoil. -/
theorem finrank_HHH_trefoil_stabilised (a j b : ℤ) :
    Module.finrank k (HHH (rouquierEH k 3 [(0, true), (0, true), (1, false), (0, true)]) a j b) =
      (if b = 3 ∧ (j = 1 ∨ j = 2) ∧ 0 ≤ a + 2 * j + 4 ∧ Even a then 1 else 0) +
        (if b = 1 ∧ (j = 1 ∨ j = 2) ∧ 0 ≤ a + 2 * j ∧ Even a then 1 else 0) +
        (if b = 1 ∧ (j = 2 ∨ j = 3) ∧ 0 ≤ a + 2 * j + 2 ∧ Even a then 1 else 0) := by
  obtain ⟨e₁⟩ : Nonempty (HHH (rouquierEH k 3 [(0, true), (0, true), (1, false), (0, true)]) a j b
      ≃ₗ[k] HHH (rouquierEH k 3 [(1, false), (0, true), (0, true), (0, true)]) a j b) :=
    nonempty_HHH_append_comm k [(0, true), (0, true)] [(1, false), (0, true)] a j b
  obtain ⟨e₂⟩ : Nonempty (HHH (rouquierEH k 3 [(1, false), (0, true), (0, true), (0, true)]) a j b
      ≃ₗ[k] HHH (rouquierEH k 2 [(0, true), (0, true), (0, true)]) (a + 3) (j - 1) b) :=
    nonempty_HHH_stabilisation_neg k (n := 2) two_pos [(0, true), (0, true), (0, true)] a j b
  rw [(e₁.trans e₂).finrank_eq, TwoStrand.finrank_HHH_rouquierEH_trefoil]
  simp only [Int.even_iff]
  congr 1
  · congr 1
    · congr 1
      exact propext (by omega)
    · congr 1
      exact propext (by omega)
  · congr 1
    exact propext (by omega)

end Words

/-- The triply graded homology of the figure-eight knot is that of five shifted unknots, up to the
ranks `s` and `t` of two maps between them. -/
theorem exists_finrank_HHH_figureEight (k : Type) [Field k] [CharZero k] (a j : ℤ) :
    ∃ s t : ℕ,
      Module.finrank k (HHH (rouquierEH k 3 figureEightWord) a j 2) + s =
        (if (j = 0 ∨ j = 1) ∧ 0 ≤ a + 2 * j + 2 ∧ a % 2 = 0 then 1 else 0) +
          (if (j = 1 ∨ j = 2) ∧ 0 ≤ a + 2 * j + 4 ∧ a % 2 = 0 then 1 else 0) ∧
      Module.finrank k (HHH (rouquierEH k 3 figureEightWord) a j 1) + s + t =
        (if (j = 1 ∨ j = 2) ∧ 0 ≤ a + 2 * j + 2 ∧ a % 2 = 0 then 1 else 0) ∧
      Module.finrank k (HHH (rouquierEH k 3 figureEightWord) a j 0) + t =
        (if (j = 1 ∨ j = 2) ∧ 0 ≤ a + 2 * j ∧ a % 2 = 0 then 1 else 0) +
          (if (j = 2 ∨ j = 3) ∧ 0 ≤ a + 2 * j + 2 ∧ a % 2 = 0 then 1 else 0) ∧
      ∀ b, b ≠ 0 → b ≠ 1 → b ≠ 2 →
        Module.finrank k (HHH (rouquierEH k 3 figureEightWord) a j b) = 0 := by
  have hfin := fun w b => moduleFinite_HHH_rouquierEH (k := k) (n := 3) w a j b
  obtain ⟨r, hr⟩ := exists_rank_of_isCone (isCone_figureEight k) a j (hfin _) (hfin _)
  obtain ⟨r', hr'⟩ := exists_rank_of_isCone (isCone_figureEight_chord k) a j (hfin _) (hfin _)
  let U : ℤ → ℕ := fun b => if b = 2 ∧ (j = 0 ∨ j = 1) ∧ 0 ≤ a + 2 * j + 2 ∧ Even a then 1 else 0
  let U' : ℤ → ℕ := fun b => if b = 1 ∧ (j = 1 ∨ j = 2) ∧ 0 ≤ a + 2 * j + 2 ∧ Even a then 1 else 0
  let T : ℤ → ℕ := fun b =>
    (if b = 3 ∧ (j = 1 ∨ j = 2) ∧ 0 ≤ a + 2 * j + 4 ∧ Even a then 1 else 0) +
      (if b = 1 ∧ (j = 1 ∨ j = 2) ∧ 0 ≤ a + 2 * j ∧ Even a then 1 else 0) +
      (if b = 1 ∧ (j = 2 ∨ j = 3) ∧ 0 ≤ a + 2 * j + 2 ∧ Even a then 1 else 0)
  have hU : ∀ b, b ≠ 2 → U b = 0 := fun b hb => if_neg fun h => hb h.1
  have hU' : ∀ b, b ≠ 1 → U' b = 0 := fun b hb => if_neg fun h => hb h.1
  have hT : ∀ b, b ≠ 1 → b ≠ 3 → T b = 0 := fun b h1 h3 => by simp [T, h1, h3]
  simp only [finrank_HHH_unknot_stabilised, finrank_HHH_unknot, finrank_HHH_trefoil_stabilised]
    at hr hr'
  change ∀ b, r b ≤ U b ∧ _ ∧ _ = _ + U (b + 1) at hr
  change ∀ b, r' b ≤ T b ∧ r' b ≤ U' b ∧ _ = U' b + T (b + 1) at hr'
  have r0 : ∀ b, b ≠ 2 → r b = 0 := fun b hb => by
    have := (hr b).1
    rw [hU b hb] at this
    omega
  have r0' : ∀ b, b ≠ 1 → r' b = 0 := fun b hb => by
    have := (hr' b).2.1
    rw [hU' b hb] at this
    omega
  refine ⟨U 2 - r 2, r' 1, Eq.trans (b := U 2 + T 3) ?_ ?_, Eq.trans (b := U' 1) ?_ ?_,
    Eq.trans (b := T 1) ?_ ?_, fun b h0 h1 h2 => ?_⟩
  · have h := (hr 2).2.2
    have h' := (hr' 2).2.2
    rw [show (2 : ℤ) + 1 = 3 from rfl, r0 3 (by decide), hU 3 (by decide)] at h
    rw [show (2 : ℤ) + 1 = 3 from rfl, r0' 2 (by decide), r0' 3 (by decide),
      hU' 2 (by decide)] at h'
    have := (hr 2).1
    omega
  · simp [U, T, Int.even_iff]
  · have h := (hr 1).2.2
    have h' := (hr' 1).2.2
    rw [show (1 : ℤ) + 1 = 2 from rfl, r0 1 (by decide)] at h
    rw [show (1 : ℤ) + 1 = 2 from rfl, r0' 2 (by decide), hT 2 (by decide) (by decide)] at h'
    have := (hr 2).1
    omega
  · simp [U', Int.even_iff]
  · have h := (hr 0).2.2
    have h' := (hr' 0).2.2
    rw [show (0 : ℤ) + 1 = 1 from rfl, r0 0 (by decide), r0 1 (by decide), hU 1 (by decide)] at h
    rw [show (0 : ℤ) + 1 = 1 from rfl, r0' 0 (by decide), hU' 0 (by decide)] at h'
    omega
  · simp [T, Int.even_iff]
  · have h := (hr b).2.2
    have h' := (hr' b).2.2
    rw [r0 b h2, r0 (b + 1) (by omega), hU (b + 1) (by omega)] at h
    rw [hU' b h1, hT (b + 1) (by omega) (by omega)] at h'
    omega

/-- The ranks `R` of the reduced homology of the figure-eight knot follow from bounds of the ranks
`H` of its triply graded homology, whose errors `s` and `t` vanish. -/
theorem figureEight_ranks {H R : ℤ → ℤ → ℤ → ℕ} {I : ℤ → ℕ}
    (hI : ∀ x, I x = if 0 ≤ x ∧ x % 2 = 0 then 1 else 0)
    (hR : ∀ a j b, R a j b + R (a + 2) (j - 1) b + H (a - 2) j b = H a j b)
    (hneg : ∀ a b, R a (-1) b = 0)
    (hH₀ : ∀ a, ∃ s t : ℕ, H a 0 2 + s = I (a + 2) ∧ H a 0 1 + s + t = 0 ∧ H a 0 0 + t = 0)
    (hH₁ : ∀ a, ∃ s t : ℕ, H a 1 2 + s = I (a + 4) + I (a + 6) ∧ H a 1 1 + s + t = I (a + 4) ∧
      H a 1 0 + t = I (a + 2))
    (hH₂ : ∀ a, ∃ s t : ℕ, H a 2 2 + s = I (a + 8) ∧ H a 2 1 + s + t = I (a + 6) ∧
      H a 2 0 + t = I (a + 4) + I (a + 6)) (a : ℤ) :
    (R a 0 2 = (if a + 2 = 0 then 1 else 0) ∧ R a 0 1 = 0 ∧ R a 0 0 = 0) ∧
      (R a 1 2 = (if a + 6 = 0 then 1 else 0) ∧ R a 1 1 = (if a + 4 = 0 then 1 else 0) ∧
        R a 1 0 = if a + 2 = 0 then 1 else 0) ∧
      (R a 2 2 = 0 ∧ R a 2 1 = 0 ∧ R a 2 0 = if a + 6 = 0 then 1 else 0) := by
  have hI' : ∀ x, I x = 0 ∨ I x = 1 ∧ ∃ i : ℕ, x = 2 * i := fun x => by
    rw [hI]
    split_ifs with hx
    · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x / 2 by omega)
      exact Or.inr ⟨rfl, i, by omega⟩
    · exact Or.inl rfl
  have i2 : I (-2) = 0 := by simp [hI]
  have i0 : I 0 = 1 := by simp [hI]
  have i3 : I 2 = 1 := by simp [hI]
  -- Hochschild degree zero
  have r0 : ∀ a, R a 0 2 + I a = I (a + 2) ∧ R a 0 1 = 0 ∧ R a 0 0 = 0 := fun a => by
    obtain ⟨s, t, h2, h1, h0⟩ := hH₀ a
    obtain ⟨s', t', h2', h1', h0'⟩ := hH₀ (a - 2)
    have e0 := hR a 0 0
    have e1 := hR a 0 1
    have e2 := hR a 0 2
    rw [zero_sub, hneg] at e0 e1 e2
    rw [sub_add_cancel] at h2'
    omega
  -- Hochschild degree one
  have g12 : ∀ i : ℕ, 2 ≤ H (2 * i - 4) 1 2 := fun i => by
    have h := hR (2 * i - 4) 1 2
    induction i with
    | zero =>
      obtain ⟨s, t, h2, h1, -⟩ := hH₁ (-6)
      have := (r0 (-2)).1
      norm_num at *
      omega
    | succ i ih =>
      have ih := ih (hR _ _ _)
      rw [show 2 * ((i + 1 : ℕ) : ℤ) - 4 - 2 = 2 * i - 4 by push_cast; ring] at h
      omega
  have g11 : ∀ i : ℕ, 1 ≤ H (2 * i - 4) 1 1 := fun i => by
    have h := hR (2 * i - 4) 1 1
    induction i with
    | zero =>
      obtain ⟨s, t, h2, h1, h0⟩ := hH₁ (-4)
      have := g12 0
      norm_num at *
      omega
    | succ i ih =>
      have ih := ih (hR _ _ _)
      rw [show 2 * ((i + 1 : ℕ) : ℤ) - 4 - 2 = 2 * i - 4 by push_cast; ring] at h
      omega
  have e1 : ∀ a, H a 1 2 = I (a + 4) + I (a + 6) ∧ H a 1 1 = I (a + 4) ∧ H a 1 0 = I (a + 2) :=
    fun a => by
    obtain ⟨s, t, h2, h1, h0⟩ := hH₁ a
    rcases hI' (a + 4) with h | ⟨h, i, hi⟩
    · omega
    · obtain rfl : a = 2 * i - 4 := by omega
      have := g12 i
      have := g11 i
      have := hI' (2 * i - 4 + 6)
      omega
  have r1 : ∀ a, R a 1 2 + I (a + 4) = I (a + 6) ∧ R a 1 1 + I (a + 2) = I (a + 4) ∧
      R a 1 0 + I a = I (a + 2) := fun a => by
    have h0 := hR a 1 0
    have h1 := hR a 1 1
    have h2 := hR a 1 2
    have := r0 (a + 2)
    obtain ⟨h2', h1', h0'⟩ := e1 (a - 2)
    have := e1 a
    rw [show a - 2 + 4 = a + 2 by ring] at h2' h1'
    rw [show a - 2 + 6 = a + 4 by ring] at h2'
    rw [sub_add_cancel] at h0'
    norm_num [add_assoc] at *
    omega
  -- Hochschild degree two
  have g21 : ∀ i : ℕ, 1 ≤ H (2 * i - 6) 2 1 := fun i => by
    have h := hR (2 * i - 6) 2 1
    induction i with
    | zero =>
      have := (r1 (-4)).2.1
      norm_num at *
      omega
    | succ i ih =>
      have ih := ih (hR _ _ _)
      rw [show 2 * ((i + 1 : ℕ) : ℤ) - 6 - 2 = 2 * i - 6 by push_cast; ring] at h
      omega
  have e2 : ∀ a, H a 2 2 = I (a + 8) ∧ H a 2 1 = I (a + 6) ∧ H a 2 0 = I (a + 4) + I (a + 6) :=
    fun a => by
    obtain ⟨s, t, h2, h1, h0⟩ := hH₂ a
    rcases hI' (a + 6) with h | ⟨h, i, hi⟩
    · omega
    · obtain rfl : a = 2 * i - 6 := by omega
      have := g21 i
      omega
  have step : ∀ x y : ℤ, y = x + 2 → I y = I x + if y = 0 then 1 else 0 := fun x y h => by
    rw [hI, hI]
    split_ifs <;> omega
  have s2 := step a (a + 2) rfl
  have s4 := step (a + 2) (a + 4) (by ring)
  have s6 := step (a + 4) (a + 6) (by ring)
  have := r0 a
  have := r1 a
  have h0 := hR a 2 0
  have h1 := hR a 2 1
  have h2 := hR a 2 2
  have := r1 (a + 2)
  obtain ⟨h2', h1', h0'⟩ := e2 (a - 2)
  have := e2 a
  rw [show a - 2 + 8 = a + 6 by ring] at h2'
  rw [show a - 2 + 6 = a + 4 by ring] at h1' h0'
  rw [show a - 2 + 4 = a + 2 by ring] at h0'
  norm_num [add_assoc] at *
  omega

/-- **The reduced homology of the figure-eight knot**:
`a⁻² t⁻² + q⁻² t⁻¹ + 1 + q² t + a² t²`. -/
theorem finrank_reducedPiece_figureEight (k : Type) [Field k] [CharZero k] (r : Fin 3)
    (a q t : ℤ) :
    Module.finrank k ↥(reducedPiece k 3 [(0, true), (1, false), (0, true), (1, false)] r a q t) =
      if (a, q, t) = (-2, 0, -2) ∨ (a, q, t) = (0, -2, -1) ∨ (a, q, t) = (0, 0, 0) ∨
          (a, q, t) = (0, 2, 1) ∨ (a, q, t) = (2, 0, 2) then 1 else 0 := by
  let w := figureEightWord
  change Module.finrank k ↥(reducedPiece k 3 w r a q t) = _
  have he : Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum 3 (Braid.BraidGroup.mk 3 (FreeGroup.mk w))) = 0 := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]; rfl
  have hσ : ∀ i, (Braid.BraidGroup.toPerm 3
      (Braid.BraidGroup.mk 3 (FreeGroup.mk w)))⁻¹.SameCycle r i := fun i => by
    rw [← Braid.strandPerm_eq_toPerm_inv]
    revert r i
    decide
  have hfin := moduleFinite_HHH_rouquierEH (k := k) w
  obtain ⟨tr⟩ := nonempty_diagonalTranslation_rouquierEH k 3 w
  let H : ℤ → ℤ → ℤ → ℕ := fun a j b => Module.finrank k (HHH (rouquierEH k 3 w) a j b)
  let R : ℤ → ℤ → ℤ → ℕ := fun a j b => Module.finrank k
    ↥((rouquierEH k 3 w).basepointPiece (Finset.univ.erase r) r a j b)
  let I : ℤ → ℕ := fun x => if 0 ≤ x ∧ x % 2 = 0 then 1 else 0
  have hI : ∀ (p : Prop) [Decidable p] (x : ℤ), (p ↔ 0 ≤ x ∧ x % 2 = 0) →
      (if p then 1 else 0) = I x := fun p _ x h => if_congr h rfl rfl
  have hR : ∀ a j b, R a j b + R (a + 2) (j - 1) b + H (a - 2) j b = H a j b := fun a j b =>
    finrank_basepointPiece_add (rouquierAction k 3 w) tr (isRightFinite_rouquierEH w) hσ a j b
  have hR' : ∀ a b, R a (-1) b = 0 := fun a b => by
    dsimp only [R]
    rw [basepointPiece_erase_eq_bot _ _ _ _ (Or.inl (by decide)), finrank_bot]
  have h0 : ∀ a, ∃ s t : ℕ, H a 0 2 + s = I (a + 2) ∧ H a 0 1 + s + t = 0 ∧ H a 0 0 + t = 0 :=
    fun a => by
    obtain ⟨s, t, h2, h1, h0, -⟩ := exists_finrank_HHH_figureEight k a 0
    exact ⟨s, t, h2.trans (congrArg₂ _ (hI _ (a + 2) (by omega)) (if_neg (by omega))),
      h1.trans (if_neg (by omega)), h0.trans (congrArg₂ _ (if_neg (by omega)) (if_neg (by omega)))⟩
  have h1 : ∀ a, ∃ s t : ℕ, H a 1 2 + s = I (a + 4) + I (a + 6) ∧ H a 1 1 + s + t = I (a + 4) ∧
      H a 1 0 + t = I (a + 2) := fun a => by
    obtain ⟨s, t, h2, h1, h0, -⟩ := exists_finrank_HHH_figureEight k a 1
    exact ⟨s, t, h2.trans (congrArg₂ _ (hI _ _ (by omega)) (hI _ _ (by omega))),
      h1.trans (hI _ _ (by omega)), h0.trans (congrArg₂ _ (hI _ (a + 2) (by omega))
        (if_neg (by omega)))⟩
  have h2 : ∀ a, ∃ s t : ℕ, H a 2 2 + s = I (a + 8) ∧ H a 2 1 + s + t = I (a + 6) ∧
      H a 2 0 + t = I (a + 4) + I (a + 6) := fun a => by
    obtain ⟨s, t, h2, h1, h0, -⟩ := exists_finrank_HHH_figureEight k a 2
    exact ⟨s, t, (h2.trans (congrArg₂ _ (if_neg (by omega)) (hI _ (a + 8) (by omega)))).trans
      (zero_add _), h1.trans (hI _ _ (by omega)),
      h0.trans (congrArg₂ _ (hI _ _ (by omega)) (hI _ _ (by omega)))⟩
  have key := figureEight_ranks (fun _ => rfl) hR hR' h0 h1 h2
  by_cases ha : ∃ j : ℤ, 2 * j - 2 = a
  swap
  · rw [reducedPiece_eq_bot_of_parity r he (fun j h => ha ⟨j, by omega⟩), finrank_bot, if_neg]
    simp only [Prod.mk.injEq]
    exact fun h => ha ⟨(a + 2) / 2, by omega⟩
  obtain ⟨j, rfl⟩ := ha
  rw [reducedPiece_eq_basepointPiece r he (a' := q - 2 * j - 2) (j := j) (b := j - t)
    (by omega) (by omega) (by omega)]
  by_cases hj : j < 0 ∨ (3 : ℤ) ≤ j
  · rw [basepointPiece_erase_eq_bot r _ _ _ hj, finrank_bot, if_neg]
    simp only [Prod.mk.injEq]
    omega
  obtain ⟨b, rfl⟩ : ∃ b, t = j - b := ⟨j - t, by ring⟩
  rw [sub_sub_cancel]
  change R (q - 2 * j - 2) j b = _
  simp only [Prod.mk.injEq]
  by_cases hb : b = 0 ∨ b = 1 ∨ b = 2
  swap
  · obtain ⟨s, t, -, -, -, hz⟩ := exists_finrank_HHH_figureEight k (q - 2 * j - 2) j
    have h := hR (q - 2 * j - 2) j b
    rw [show H (q - 2 * j - 2) j b = 0 from hz b (by omega) (by omega) (by omega)] at h
    rw [if_neg (by omega)]
    omega
  obtain ⟨⟨k02, k01, k00⟩, ⟨k12, k11, k10⟩, k22, k21, k20⟩ := key (q - 2 * j - 2)
  rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl
  · rw [k00, if_neg (by omega)]
  · rw [k01, if_neg (by omega)]
  · rw [k02]
    exact if_congr (by omega) rfl rfl
  · rw [k10]
    exact if_congr (by omega) rfl rfl
  · rw [k11]
    exact if_congr (by omega) rfl rfl
  · rw [k12]
    exact if_congr (by omega) rfl rfl
  · rw [k20]
    exact if_congr (by omega) rfl rfl
  · rw [k21, if_neg (by omega)]
  · rw [k22, if_neg (by omega)]

end FurtherTheory
