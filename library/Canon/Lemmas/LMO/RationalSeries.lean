import Canon.LMO.Universal
import Canon.Lemmas.ChordDiagram.Rational
import Canon.Lemmas.Jacobi.BaseChange
import Canon.Lemmas.Jacobi.Truncation
import Canon.Lemmas.Kontsevich.FramedReduced
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts
import Canon.Lemmas.Kontsevich.RationalReduction
import Canon.Lemmas.LMO.IotaBaseChange
import Canon.Lemmas.LMO.OmegaSeries
import Canon.Lemmas.LMO.TruncatedUnit
import Canon.Lemmas.LMO.UnknotUnit
import Canon.Lemmas.FurtherNotions.ModifiedIntegral
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# The series `Ω` has rational coefficients

The Kontsevich integral of a Morse link is rational, the formula for `ι_n` has rational
coefficients, and the classes of the two unknots are invertible already over the rational numbers.
So every series `Ω` computed from a Morse presentation is the extension of a series of trivalent
graphs with rational coefficients, as the algebra `A(∅)` of the source asks.

## Main results

* `LMO.exists_baseChange_eq_omega`: `Ω_n` of a Morse framed link is the class of a rational
  combination of graphs.
* `LMO.exists_baseChange_eq_omegaSeries`: the series is rational.
-/

open scoped Manifold

noncomputable section

namespace Jacobi.Space

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)

/-- The extension of the coefficients, as a map of the algebras of trivalent graphs. -/
def baseChangeHom : Space R Empty →+* Space S Empty where
  toFun := baseChange φ Empty
  map_one' := baseChange_one φ
  map_mul' := baseChange_mul φ
  map_zero' := map_zero _
  map_add' := map_add _

/-- A combination of trivalent graphs is a multiple of the empty graph plus graphs with at least
one vertex. -/
theorem exists_eq_smul_one_add (x : Space R Empty) :
    ∃ (c : R) (m : Space R Empty), m ∈ (⨆ j : ℕ, trivalentPart R Empty (j + 1)) ∧
      x = c • 1 + m := by
  induction x using Space.induction_on with
  | h0 => exact ⟨0, 0, zero_mem _, by simp⟩
  | hof n D =>
    cases n with
    | zero =>
      refine ⟨1, 0, zero_mem _, ?_⟩
      have hD : D = Diagram.nil (Fin 0) Empty := Diagram.ext fun x => by
        rcases x with ⟨v, _⟩ | l <;> [exact v.elim0; exact l.elim]
      rw [one_smul, add_zero, hD, one_def, Diagram.cls_fin]
    | succ n =>
      exact ⟨0, _, Submodule.mem_iSup_of_mem n (of_mem_trivalentPart R (n + 1) D), by simp⟩
  | hadd x y hx hy =>
    obtain ⟨c, m, hm, rfl⟩ := hx
    obtain ⟨c', m', hm', rfl⟩ := hy
    exact ⟨c + c', m + m', add_mem hm hm', by rw [add_smul]; abel⟩
  | hsmul r x hx =>
    obtain ⟨c, m, hm, rfl⟩ := hx
    exact ⟨r * c, r • m, Submodule.smul_mem _ _ hm, by rw [smul_add, smul_smul]⟩

/-- The extension of the coefficients keeps the graphs with at least one vertex. -/
theorem baseChange_mem_iSup {x : Space R Empty}
    (hx : x ∈ (⨆ j : ℕ, trivalentPart R Empty (j + 1))) :
    baseChange φ Empty x ∈ (⨆ j : ℕ, trivalentPart S Empty (j + 1)) := by
  induction hx using Submodule.iSup_induction' with
  | mem j x hx => exact Submodule.mem_iSup_of_mem j (baseChange_mem_trivalentPart φ hx)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

end Jacobi.Space

namespace LMO

open Jacobi

/-- The classes in `A(∅; ℂ)/D_{>n}` of the combinations of graphs with rational coefficients. -/
def rationalClass (n : ℕ) : Space ℚ Empty →+* Space.Truncated ℂ n :=
  (Space.Truncated.mk ℂ n).toRingHom.comp (Space.baseChangeHom (algebraMap ℚ ℂ))

/-- The class of a rational combination of graphs is that of its image over the complex
numbers. -/
theorem rationalClass_apply (n : ℕ) (x : Space ℚ Empty) :
    rationalClass n x = Space.Truncated.mk ℂ n (Space.baseChange (algebraMap ℚ ℂ) Empty x) :=
  rfl

/-- The classes of rational combinations are closed under inverses. -/
theorem inverse_mem_range_rationalClass {n : ℕ} {u : Space.Truncated ℂ n} (hu : IsUnit u)
    (h : u ∈ (rationalClass n).range) : Ring.inverse u ∈ (rationalClass n).range := by
  obtain ⟨y, rfl⟩ := h
  obtain ⟨c, m, hm, rfl⟩ := Space.exists_eq_smul_one_add y
  have hc : c ≠ 0 := by
    rw [rationalClass_apply, map_add, map_smulₛₗ, Space.baseChange_one,
      Space.Truncated.isUnit_mk_smul_one_add_iff ℂ n _ (Space.baseChange_mem_iSup _ hm)] at hu
    exact fun h0 => hu (by rw [h0, map_zero])
  obtain ⟨v, hv⟩ :=
    ((Space.Truncated.isUnit_mk_smul_one_add_iff ℚ n c hm).2 hc).exists_right_inv
  obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective v
  have hw : Space.Truncated.mk ℚ n ((c • 1 + m) * w - 1) = 0 := by
    rw [map_sub, map_mul, map_one, sub_eq_zero]
    exact hv
  have h0 : rationalClass n ((c • 1 + m) * w - 1) = 0 := by
    rw [rationalClass_apply, Space.Truncated.mk_eq_zero_iff]
    intro j hj
    rw [← Space.baseChange_vertexProj, (Space.Truncated.mk_eq_zero_iff ℚ n _).1 hw j hj,
      map_zero]
  rw [map_sub, map_mul, map_one, sub_eq_zero] at h0
  refine ⟨w, ?_⟩
  calc rationalClass n w
      = Ring.inverse (rationalClass n (c • 1 + m)) *
          (rationalClass n (c • 1 + m) * rationalClass n w) := by
        rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
    _ = Ring.inverse (rationalClass n (c • 1 + m)) := by rw [h0, mul_one]

/-- The modified integral of a Morse framed link is rational. -/
theorem isRational_modifiedIntegral {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (hL : L.toLink.IsMorse) :
    (modifiedIntegral L).IsRational := by
  have hKZ := StrandChord.IsAssociator.kzAssociator
  have hhump := (Kontsevich.isRational_of_isAssociator hKZ
    (StrandChord.exists_rational_associator_of_isAssociator hKZ) Kontsevich.hump
    Kontsevich.Invariance.isMorse_hump).1
  have hν : modifiedIntegral.nu.IsRational :=
    (Kontsevich.isRational_framedIntegral hhump 0).ringInverse
      (Kontsevich.framedIntegral_apply_zero Kontsevich.hump 0)
  rw [FurtherNotions.ModifiedIntegral.eq_foldr_of_isMorse hL]
  exact ChordDiagram.Space.Completed.IsRational.foldr_connectedSum (fun _ => hν)
    (Kontsevich.isRational_finalFramedIntegral_of_isMorse L.toLink hL L.framing) _

/-- The class of `ι_n` of a rational series is the class of a rational combination of graphs. -/
theorem iotaClass_mem_range_rationalClass (n : ℕ) {k : ℕ}
    {z : ChordDiagram.Space.Completed ℂ k} (hz : z.IsRational) :
    omega.iotaClass ℂ n z ∈ (rationalClass n).range := by
  unfold omega.iotaClass
  rw [map_sum]
  refine sum_mem fun d _ => ?_
  obtain ⟨c, -, hc⟩ := hz d
  rw [hc, map_finsuppSum, map_finsuppSum]
  refine sum_mem fun D _ => ?_
  refine ⟨c D • iota ℚ n k (ChordDiagram.Space.of ℚ D), ?_⟩
  rw [rationalClass_apply, map_smulₛₗ, map_smul]
  unfold iota
  rw [baseChange_withLoop_of, map_mul, map_neg, map_ofNat, map_natCast]
  simp only [map_smul]

/-- `Ω_n` of a Morse framed link is the class of a rational combination of graphs. -/
theorem exists_baseChange_eq_omega (n : ℕ) {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (hL : L.toLink.IsMorse) :
    ∃ y : Space ℚ Empty,
      Space.Truncated.mk ℂ n (Space.baseChange (algebraMap ℚ ℂ) Empty y) = omega n L := by
  have hU : ∀ ε : ℤ, ε ≠ 0 →
      Ring.inverse (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot ε))) ∈
        (rationalClass n).range := fun ε hε =>
    inverse_mem_range_rationalClass (isUnit_iotaClass_unknot n hε)
      (iotaClass_mem_range_rationalClass n
        (isRational_modifiedIntegral _ Kontsevich.Invariance.isMorse_hump))
  have h : omega n L ∈ (rationalClass n).range :=
    mul_mem (mul_mem (pow_mem (hU 1 one_ne_zero) _) (pow_mem (hU (-1) (by norm_num)) _))
      (iotaClass_mem_range_rationalClass n (isRational_modifiedIntegral L hL))
  exact h

/-- The series `Ω` computed from a Morse presentation has rational coefficients: it is the
extension to the complex numbers of a series of trivalent graphs over the rational numbers. -/
theorem exists_baseChange_eq_omegaSeries (M : BordismB.ClosedOrientedManifold 3) {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (hL : L.toLink.IsMorse)
    (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation) :
    ∃ q : Space.Completed ℚ,
      Space.Completed.baseChange (algebraMap ℚ ℂ) q = omegaSeries M L hL hM := by
  choose y hy using fun n => exists_baseChange_eq_omega n L hL
  let q : Space.Completed ℚ := GradedCompletion.mk (Space.degreePart ℚ) fun n =>
    if n = 0 then ⟨if n = 0 then 1 else 0, by
        split_ifs with h
        · subst h; exact Space.one_mem_degreePart ℚ
        · exact zero_mem _⟩
    else ⟨omegaSeries.topPart ℚ n (Space.Truncated.mk ℚ n (y n)),
      omegaSeries.topPart_mem ℚ n _⟩
  refine ⟨q, GradedCompletion.ext fun n => ?_⟩
  rw [component_omegaSeries]
  have hb : GradedCompletion.component (Space.degreePart ℂ) n
      (Space.Completed.baseChange (algebraMap ℚ ℂ) q) =
      Space.baseChange (algebraMap ℚ ℂ) Empty
        (GradedCompletion.component (Space.degreePart ℚ) n q) :=
    PowerSeries.coeff_mk n fun d => Space.baseChange (algebraMap ℚ ℂ) Empty
      (PowerSeries.coeff d (q : PowerSeries (Space ℚ Empty)))
  rw [hb, GradedCompletion.component_mk]
  split_ifs with hn
  · exact Space.baseChange_one _
  · change Space.baseChange (algebraMap ℚ ℂ) Empty
      (omegaSeries.topPart ℚ n (Space.Truncated.mk ℚ n (y n))) = _
    rw [omegaSeries.topPart_mk, Space.baseChange_vertexProj, ← hy n, omegaSeries.topPart_mk]

end LMO

end
