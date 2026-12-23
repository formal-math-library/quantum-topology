/-
Cables of a framed knot in the proofs and the official parallels.
-/
import Canon.Lemmas.Knot.PushoffCable
import Canon.Lemmas.Knot.UnitPushoff
import Canon.Lemmas.Skein.FramedCurve
import Canon.Published2.FramedCable.Parallel

/-!
# Cables of a framed knot

The proofs use the link formed by the push-offs of a framed knot at the levels `ε, 2ε, …, kε`. For
small `ε` the links of this kind are the links without framing that underlie the official
`k`-parallels. For a large step the push-offs may be disjoint although the band between them meets
itself; they are no official parallels then.

## Main statements

* `Published2.Links.FramedLink.exists_isParallel_iff`: the comparison for every step.
* `Published2.Links.FramedLink.exists_pos_isPushoffCable_iff`: for small steps both are the same.
* `Published2.Links.FramedLink.exists_isPushoffCable_not_isParallel`: a step that is too large.
-/

open scoped Manifold

namespace Published2.Links.FramedLink

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The official parallels are cables of the proofs.** For every `ε` the link `C` is the
`k`-parallel of `K` with the step `ε`, without its framing, exactly when it consists of the
push-offs of `K` at the levels `ε, 2ε, …, kε`, the step is positive, the vectors of the framing of
`K` are nowhere tangent to `C`, and the band between `K` and the last copy does not meet itself. -/
theorem exists_isParallel_iff (K : Knot.FramedLink F 1) (ε : ℝ) {k : ℕ}
    (C : Knot.Link 𝓘(ℝ, F) F k) :
    (∃ C' : Knot.FramedLink F k, C'.toLink = C ∧ FramedCable.IsParallel K ε C') ↔
      K.IsPushoffCable ε C ∧ 0 < ε ∧ (∀ j t (c : ℝ), K.framing 0 t ≠ c • deriv (C j) t) ∧
        ∀ a ∈ Set.Icc 0 (k * ε), ∀ b ∈ Set.Icc 0 (k * ε), ∀ s t,
          K.toFun 0 s + a • K.framing 0 s = K.toFun 0 t + b • K.framing 0 t →
            a = b ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  constructor
  · rintro ⟨C', rfl, h⟩
    refine ⟨fun j t => by rw [h.apply_eq, mul_comm], h.pos, fun j t c hc => ?_,
      fun a ha b hb s t => h.band_injective ha hb⟩
    exact C'.not_tangent j t c ((h.framing_eq j t).trans hc)
  · rintro ⟨h, hε, hnt, hinj⟩
    exact ⟨{ C with
      framing := fun _ => K.framing 0
      contDiff_framing' := fun _ => K.contDiff_framing' 0
      periodic_framing' := fun _ => K.periodic_framing' 0
      not_tangent' := hnt }, rfl, hε, fun j t => (h j t).trans (by rw [mul_comm]), fun _ _ => rfl,
      fun ha hb s t => hinj _ ha _ hb s t⟩

/-- **The cables of the proofs are the official parallels**: for every small step `ε` the link `C`
consists of the push-offs of the framed knot `K` at the levels `ε, 2ε, …, kε` exactly when it is the
`k`-parallel of `K` with the step `ε`, without its framing. -/
theorem exists_pos_isPushoffCable_iff (K : Knot.FramedLink F 1) (k : ℕ) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ C : Knot.Link 𝓘(ℝ, F) F k,
      K.IsPushoffCable ε C ↔
        ∃ C' : Knot.FramedLink F k, C'.toLink = C ∧ FramedCable.IsParallel K ε C' := by
  obtain ⟨ε₁, hε₁, hinj, hind⟩ := K.exists_pos_band
  refine ⟨ε₁ / (k + 1), by positivity, fun ε hε hle C => ?_⟩
  have hk : k * ε ≤ ε₁ := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < k + 1)).1 hle
    linarith
  have habs : ∀ a ∈ Set.Icc 0 (k * ε), |a| ≤ ε₁ := fun a ha =>
    (abs_of_nonneg ha.1).trans_le (ha.2.trans hk)
  refine ⟨fun h => (exists_isParallel_iff K ε C).2 ⟨h, hε, fun j t c hc => ?_,
    fun a ha b hb s t hst => (hinj 0 0 s t _ _ (habs _ ha) (habs _ hb) hst).2⟩,
    fun h => ((exists_isParallel_iff K ε C).1 h).1⟩
  have hC : C j = fun t => K.toFun 0 t + (ε * ((j : ℝ) + 1)) • K.framing 0 t := funext (h j)
  have := hind 0 t _ (Knot.FramedLink.abs_step_mul_le hε hle j)
  rw [← Knot.FramedLink.deriv_add_const_smul_field (K.toLink.contDiff 0)
    (K.contDiff_framing' 0), ← hC] at this
  exact (LinearIndependent.pair_iff' (this.ne_zero 0)).1 this c hc.symm

/-- **The step has to be small.** Pushed off through its centre by twice its radius, a round circle
is a round circle again, so this is a cable of the proofs with one component. It is no official
parallel, because the band in between shrinks to the centre. -/
theorem exists_isPushoffCable_not_isParallel :
    ∃ (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
      (C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1),
      K.IsPushoffCable 2 C ∧ ∀ C', C'.toLink = C → ¬ FramedCable.IsParallel K 2 C' := by
  refine ⟨Knot.inwardCircle, Knot.roundCircle (-1) 0 (by norm_num), fun j t => ?_,
    fun C' _ h => ?_⟩
  · rw [Subsingleton.elim j 0, Knot.roundCircle_apply]
    change _ = Knot.unknotCurve t + _ • -Knot.unknotCurve t
    simp only [Fin.val_zero, Nat.cast_zero]
    module
  · have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) ((1 : ℕ) * 2) := by norm_num
    obtain ⟨-, m, hm⟩ := h.band_injective (s := Real.pi) (t := 0) h1 h1 (by
      change Knot.unknotCurve _ + (1 : ℝ) • -Knot.unknotCurve _ =
        Knot.unknotCurve _ + (1 : ℝ) • -Knot.unknotCurve _
      simp)
    have h2 : (m : ℝ) * 2 = 1 := by
      refine mul_right_cancel₀ Real.pi_ne_zero ?_
      linarith
    have h3 : m * 2 = 1 := by exact_mod_cast h2
    omega

end Published2.Links.FramedLink
