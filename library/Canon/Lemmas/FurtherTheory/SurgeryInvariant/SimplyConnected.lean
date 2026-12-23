/-
Labels of a closed braid that presents a simply connected manifold.
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.Lemmas.Braid.ClosedBraid.Strand
import Canon.Lemmas.DefectTQFT.HQFT.UnknotMeridian

/-!
# Presentations of simply connected manifolds

* `FurtherTheory.XBraidSurgery.pagePoint_mem_complement`: left of the axis the picture plane meets a
  closed braid in its slots alone.
* `FurtherTheory.XBraidSurgery.eq_one`: a labelled closed braid that presents a simply connected
  manifold with a map has trivial labels.
-/

universe w' v'

noncomputable section

namespace FurtherTheory.XBraidSurgery

open DefectTQFT
open scoped Manifold ContDiff

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- Left of the axis the picture plane meets a closed braid in its slots alone. -/
theorem pagePoint_mem_complement {m : ℕ} {f : Fin m → Fin n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hL : Braid.IsClosedBraidFrom w f L) {z : ℂ}
    (hre : z.re < n) (hz : ∀ k : Fin n, z ≠ (k : ℕ)) :
    Knot.stereoInv (Braid.ClosedBraid.cyl (Braid.ClosedBraid.pagePos n z) 0) ∈
      L.toSphere.complement := by
  rw [Knot.Link.mem_complement]
  intro i t h
  rw [Knot.Link.toSphere_apply, hL.2] at h
  have h' := Knot.stereoInv_injective h
  generalize (Function.minimalPeriod (Braid.strandPerm w) (f i) : ℝ) * t = θ at h'
  have h0 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h'
  have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h'
  have h2 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h'
  have hr := Braid.ClosedBraid.one_le_strandPos_fst w (f i) θ
  simp only [Braid.ClosedBraid.cyl, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Real.cos_zero, Real.sin_zero, mul_one, mul_zero] at h0 h1 h2
  have hs : Real.sin θ = 0 := (mul_eq_zero.1 h1).resolve_left (by linarith)
  have hpos : 0 < (Braid.ClosedBraid.pagePos n z).1 := by
    simp only [Braid.ClosedBraid.pagePos]
    linarith
  have hc : Real.cos θ = 1 := by
    have h3 := Real.cos_sq_add_sin_sq θ
    rw [hs, zero_pow two_ne_zero, add_zero, sq] at h3
    refine (mul_self_eq_one_iff.1 h3).resolve_right fun h4 => ?_
    rw [h4] at h0
    linarith
  obtain ⟨q, rfl⟩ := (Real.cos_eq_one_iff θ).1 hc
  refine hz ((Braid.strandPerm w ^ q) (f i)) (Braid.ClosedBraid.pagePos_injective n ?_)
  have h4 : Braid.ClosedBraid.strandPos w (f i) (q * (2 * Real.pi)) =
      Braid.ClosedBraid.pagePos n (((Braid.strandPerm w ^ q) (f i) : ℕ) : ℂ) := by
    rw [Braid.ClosedBraid.strandPos, mul_div_cancel_right₀ _ (by positivity), Int.floor_intCast,
      Int.fract_intCast, mul_zero, Braid.strand_zero]
  rw [← h4]
  rw [hc, mul_one] at h0
  exact Prod.ext h0.symm h2.symm

/-- The loop of a slot is continuous. -/
theorem continuous_slotLoop (a : ℕ) : Continuous (slotLoop a) := by
  refine Continuous.if_le ?_ (Continuous.if_le ?_ ?_ continuous_id continuous_const ?_)
    continuous_id continuous_const ?_
  · fun_prop
  · fun_prop
  · fun_prop
  · rintro s rfl
    norm_num
    rw [show Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I)) = 1 from
      Complex.exp_eq_one_iff.2 ⟨-1, by push_cast; ring⟩]
    ring
  · rintro s rfl
    norm_num
    ring

/-- The loop of a slot stays left of the axis and off the slots. -/
theorem slotLoop_mem (a : Fin n) (s : ℝ) :
    (slotLoop a s).re < n ∧ ∀ k : Fin n, slotLoop a s ≠ (k : ℕ) := by
  have ha : ((a : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast a.isLt
  have ha0 : (0 : ℝ) ≤ (a : ℕ) := Nat.cast_nonneg _
  have straight : ∀ r : ℝ, r ≤ 1 →
      (-Complex.I + r * (((a : ℕ) : ℂ) + 3 / 4 * Complex.I)).re < n ∧
        ∀ k : Fin n, -Complex.I + r * (((a : ℕ) : ℂ) + 3 / 4 * Complex.I) ≠ (k : ℕ) := by
    intro r hr
    constructor
    · simp
      nlinarith
    · intro k h
      have := congrArg Complex.im h
      simp at this
      linarith
  unfold slotLoop
  split_ifs with h1 h2
  · exact straight _ (by linarith)
  · have hn : ‖1 / 4 * Complex.I *
        Complex.exp (-((2 * Real.pi * (3 * s - 1) : ℝ) * Complex.I))‖ = 1 / 4 := by
      rw [norm_mul, norm_mul, Complex.norm_I, ← neg_mul, ← Complex.ofReal_neg,
        Complex.norm_exp_ofReal_mul_I]
      norm_num
    set v := 1 / 4 * Complex.I * Complex.exp (-((2 * Real.pi * (3 * s - 1) : ℝ) * Complex.I))
    constructor
    · have := (abs_le.1 ((Complex.abs_re_le_norm v).trans_eq hn)).1
      simp only [Complex.sub_re, Complex.natCast_re]
      linarith
    · intro k h
      have h3 : v = (((a : ℕ) - (k : ℕ) : ℤ) : ℂ) := by
        push_cast
        linear_combination -h
      rw [h3, Complex.norm_intCast] at hn
      have h4 : (4 * |((a : ℕ) - (k : ℕ) : ℤ)| : ℤ) = 1 := by
        have : (4 * |(((a : ℕ) - (k : ℕ) : ℤ) : ℝ)|) = 1 := by rw [hn]; norm_num
        exact_mod_cast this
      omega
  · exact straight _ (by linarith)

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

/-- A labelled closed braid that presents a simply connected manifold with a map has trivial
labels. -/
theorem eq_one [SimplyConnectedSpace M] {t : Fin n → G} {d : ReshetikhinTuraev.Component w → G}
    {o : Manifold.Orientation I M} {g : C(M, X)} (h : IsXBraidSurgery φ w t d o g)
    (c : ReshetikhinTuraev.Component w) : d c = 1 := by
  obtain ⟨-, m, f, L, T, σ, hL, -, hσ, g', -, hmer⟩ := h
  obtain ⟨a, rfl⟩ : ∃ a, ReshetikhinTuraev.Component.mk w a = c := Quotient.exists_rep c
  obtain ⟨p, hp, hφ⟩ := hmer a
  let γ : unitInterval → M := fun s => σ (Knot.stereoInv
    (Braid.ClosedBraid.cyl (Braid.ClosedBraid.pagePos n (slotLoop a (s : ℝ))) 0))
  have hγ : Continuous γ := by
    refine hσ.continuousOn.comp_continuous (Knot.continuous_stereoInv.comp ?_) fun s =>
      pagePoint_mem_complement hL (slotLoop_mem a s).1 (slotLoop_mem a s).2
    have := (continuous_slotLoop a).comp (continuous_subtype_val (p := (· ∈ unitInterval)))
    unfold Braid.ClosedBraid.cyl Braid.ClosedBraid.pagePos
    fun_prop
  have h01 : slotLoop a 1 = slotLoop a 0 := by
    norm_num [slotLoop]
  let q : Path (γ 0) (γ 0) :=
    { toFun := γ
      continuous_toFun := hγ
      source' := rfl
      target' := by simp [γ, h01] }
  have hq := (SimplyConnectedSpace.paths_homotopic q (Path.refl _)).map g'
  have e : x = g' (γ 0) := p.source.symm.trans (hp 0)
  have key : ∀ {y : X} (e : x = y) (r : Path y y), r.Homotopic (Path.refl y) → (∀ s, p s = r s) →
      FundamentalGroup.Concat.mk p = 1 := by
    rintro _ rfl r hr hpr
    obtain rfl : p = r := Path.ext (funext hpr)
    rw [FundamentalGroup.Concat.one_eq_mk_refl]
    exact congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q)) (Quotient.sound hr)
  rw [key e (q.map g'.continuous) hq hp, map_one] at hφ
  simpa [strandDegree] using hφ.symm

end FurtherTheory.XBraidSurgery

end
