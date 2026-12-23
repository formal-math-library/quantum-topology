/-
The degrees of the triangles of a frame for the surgery triangle and their labels.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.TorusValues.MeridianJump
import Canon.Lemmas.FloerAnalysis.MINUS.RigidGrading
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.FrameLabels
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.TriangleLabels

/-!
# The degrees of labelled triangles

In a frame for the surgery triangle let the middle and the longitude family make with the lower
circles diagrams of homology spheres, and let the loops at some generators of the meridian family
have index `2 n + w j`, for their multiplicity `n` at the basepoint and their jump `j` across the
meridian.  The label of a class is its jump across the meridian, read at two points beside it.  Then
the labels of rigid discs are differences of functions of the generators, and the degree of the
third corner of a rigid triangle at a torsion generator is `w` times its label up to sign, less the
value of such a function at the first corner, up to a constant.

## Main results

* `FurtherProofs.OpenBook.areBeside_meridianPoint`: the two points lie beside the meridian.
* `FurtherProofs.OpenBook.exists_labels`: the labels of discs.
* `FurtherProofs.OpenBook.exists_grading_families`: the degrees of the third corners.
* `FurtherProofs.OpenBook.exists_labelledDegrees`: the degrees and the labels of triangles.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Function Filter Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.Surgery FloerTheory.AbsoluteGrading FloerTheory.RectangleSigns

noncomputable section

namespace FurtherProofs.OpenBook

section Meridian

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} (F : TriangleFrame S t)

/-- The points of the meridian. -/
theorem meridianSystem_last_exp (v : ℝ) :
    F.meridianSystem (Fin.last t) (Circle.exp (v * (2 * π))) = F.torus (0, v) := by
  simp only [TriangleFrame.meridianSystem, Fin.snoc_last, graphCircle]
  rw [Manifold.circleDescent_exp F.periodic_meridianChart]
  simp [TriangleFrame.meridianChart, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']

variable {F} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}

/-- A short segment across the meridian meets no circle but the meridian. -/
theorem squeezedTorus_notMem_families (h2 : ε < 1 / 2) (hr : ε ≤ F.radius) {u : ℝ}
    (hu : |u| ≤ 1 / 20) {l : Fin 4} (hl : l = 1 → u ≠ 0) :
    F.squeezedTorus ε (u, 3 / 20) ∉ circleSet (F.families hε hε' l) := by
  have hc : squeezePair ε (u, 3 / 20) ∈ Surgery.cross F.radius :=
    squeezePair_mem_cross hε (by linarith) (mem_bands_of_coord (Or.inr rfl))
  obtain ⟨h₁, h₂⟩ := abs_le.1 hu
  have hm {x : ℝ} (h0 : 0 < |x|) (h1 : |x| < 1) : ¬ ∃ m : ℤ, x = m := by
    rintro ⟨m, rfl⟩
    rw [← Int.cast_abs] at h0 h1
    have : 0 < |m| := by exact_mod_cast h0
    have : |m| < 1 := by exact_mod_cast h1
    omega
  fin_cases l
  · exact squeezedTorus_notMem_lower F hε hr hu
  · exact fun h => hm (abs_pos.2 (hl rfl)) (by linarith)
      ((F.squeezedTorus_mem_meridianSystem_iff hε hε' hc).1 h)
  · refine fun h => ?_
    obtain ⟨m, h⟩ := (F.squeezedTorus_mem_middleSystem_iff hε hε' hr hc).1 h
    simp only at h
    refine hm (x := u + 3 / 20 - 3 / 10) (abs_pos.2 (by linarith)) ?_ ⟨m, by linarith⟩
    rw [abs_lt]
    constructor <;> linarith
  · exact fun h => hm (x := 3 / 20) (by norm_num) (by norm_num [abs_lt])
      ((F.squeezedTorus_mem_longitudeSystem_iff hε h2 hc).1 h)

/-- The points of a short segment across the meridian. -/
theorem torus_eq_squeezedTorus (hε : 0 < ε) {r : ℝ} (hr : |r| ≤ ε / 20) :
    F.torus (r, 3 / 20 * ε) = F.squeezedTorus ε (r / ε, 3 / 20) := by
  have h1 : |r / ε| ≤ 1 / 20 := by
    rw [abs_div, abs_of_pos hε, div_le_iff₀ hε]
    linarith
  rw [TriangleFrame.squeezedTorus, squeezePair, squeeze_eighth_of_abs_lt (m := 0)
    (by push_cast; rw [sub_zero]; linarith), squeeze_eighth_of_abs_lt (m := 0)
    (by norm_num [abs_lt])]
  congr 2
  · push_cast
    field_simp
    ring
  · push_cast
    ring

/-- **The points beside the meridian** lie on its left and on its right. -/
theorem areBeside_meridianPoint [RiemannSurface S] (h2 : ε < 1 / 2) (hr : ε ≤ F.radius) :
    AreBeside (⋃ l, circleSet (F.families hε hε' l)) (F.meridianSystem (Fin.last t))
      (3 / 20 * ε * (2 * π)) (meridianPoint F ε false) (meridianPoint F ε true) := by
  have hsm : ∀ l k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F.families hε hε' l k) := by
    intro l
    fin_cases l
    exacts [F.lower_isSmoothEmbedding, F.isSmoothEmbedding_meridianSystem,
      F.isSmoothEmbedding_middleSystem hε (by linarith) hr,
      F.isSmoothEmbedding_longitudeSystem hε h2]
  have hcl : ∀ l k, IsClosed (range (F.families hε hε' l k)) := fun l k =>
    (isCompact_range (hsm l k).contMDiff.continuous).isClosed
  have hoff {u : ℝ} (hu : |u| ≤ 1 / 20) (h0 : u ≠ 0) :
      F.squeezedTorus ε (u, 3 / 20) ∉ ⋃ l, circleSet (F.families hε hε' l) := fun h => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    exact squeezedTorus_notMem_families h2 hr hu (fun _ => h0) hl
  refine ⟨hoff (by norm_num [abs_le]) (by norm_num), hoff (by norm_num [abs_le]) (by norm_num),
    fun f hf n hn => ?_⟩
  have hx := meridianSystem_last_exp F (3 / 20 * ε)
  have hfam := F.isCurveFamily_meridianSystem
  have hloc := F.torus_isLocalDiffeomorphAt _ (F.meridian_mem_cross (3 / 20 * ε))
  have e : ((0 : ℝ), 3 / 20 * ε * (2 * π) / (2 * π)) = (0, 3 / 20 * ε) := by
    rw [mul_div_cancel_right₀ _ Real.two_pi_pos.ne']
  have key := Plus.sub_eq_of_hasJump_coords (P := F.torus)
    (C := ⋃ l, circleSet (F.families hε hε' l))
    (isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite (hcl l)) hf
    (hfam.injective (Fin.last t)) (hfam.contMDiff (Fin.last t)) (hfam.velocity_ne_zero (Fin.last t))
    hn ?_ (γ := fun φ => (0, φ / (2 * π)))
    ((hasDerivAt_const _ 0).prodMk ((hasDerivAt_id _).div_const (2 * π))) (fun φ => ?_)
    (e ▸ hloc.mdifferentiableAt (by simp)) (e ▸ F.torus_pos _ (F.meridian_mem_cross _))
    (e := (-1, 0)) (by simp [Real.pi_pos]) (τ := ε / 20) (by linarith) ?_ fun r hr h0 => ?_
  · simp only [e, Prod.smul_mk, smul_eq_mul, mul_neg, mul_one, mul_zero, Prod.mk_add_mk, zero_add,
      add_zero, neg_neg] at key
    rw [torus_eq_squeezedTorus hε (by rw [abs_neg, abs_of_pos (by linarith)]),
      torus_eq_squeezedTorus hε (by rw [abs_of_pos (by linarith)]), neg_div,
      div_right_comm, div_self hε.ne'] at key
    exact key
  · have hne {l : Fin 4} {k : Fin (t + 1)} (h : ¬ (l = 1 ∧ k = Fin.last t)) :
        F.torus (0, 3 / 20 * ε) ∉ range (F.families hε hε' l k) := fun hm => by
      by_cases hl : l = 1
      · subst hl
        exact disjoint_left.1 (F.disjoint_meridianSystem fun hk => h ⟨rfl, hk⟩) hm
          (hx ▸ mem_range_self _)
      · rw [torus_eq_squeezedTorus hε (by rw [abs_zero]; linarith), zero_div] at hm
        exact squeezedTorus_notMem_families h2 hr (by simp) (fun h => (hl h).elim)
          (mem_iUnion.2 ⟨k, hm⟩)
    have hev : ∀ᶠ y in 𝓝 (F.torus (0, 3 / 20 * ε)), ∀ l k, ¬ (l = 1 ∧ k = Fin.last t) →
        y ∉ range (F.families hε hε' l k) :=
      eventually_all.2 fun l => eventually_all.2 fun k => by
        by_cases h : l = 1 ∧ k = Fin.last t
        · exact Eventually.of_forall fun _ h' => (h' h).elim
        · filter_upwards [(hcl l k).isOpen_compl.mem_nhds (hne h)] with y hy _ using hy
    rw [hx]
    filter_upwards [hev] with y hy hyC
    obtain ⟨l, hl⟩ := mem_iUnion.1 hyC
    obtain ⟨k, hk⟩ := mem_iUnion.1 hl
    by_cases h : l = 1 ∧ k = Fin.last t
    · obtain ⟨rfl, rfl⟩ := h
      exact hk
    · exact (hy l k h hk).elim
  · rw [← meridianSystem_last_exp, div_mul_cancel₀ _ Real.two_pi_pos.ne']
  · refine fun r hr => (ContinuousAt.comp (g := F.torus) (F.torus_isLocalDiffeomorphAt _
      (mem_cross.2 (Or.inl ⟨0, ?_⟩))).contMDiffAt.continuousAt (by fun_prop)).continuousWithinAt
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_neg, mul_one, zero_add, Int.cast_zero,
      sub_zero, abs_neg]
    linarith [abs_le.2 hr]
  · simp only [e, Prod.smul_mk, smul_eq_mul, mul_neg, mul_one, mul_zero, Prod.mk_add_mk, zero_add,
      add_zero]
    rw [torus_eq_squeezedTorus hε (by rw [abs_neg]; exact abs_le.2 hr)]
    refine hoff ?_ (div_ne_zero (neg_ne_zero.2 h0) hε.ne')
    rw [abs_div, abs_neg, abs_of_pos hε, div_le_iff₀ hε]
    exact (abs_le.2 hr).trans_eq (by ring)

end Meridian

section Labels

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Circle → S} {z p p' : S}

/-- **Labels of generators.**  On a set `X` of generators joined by classes with `μ = 2 n` let loops
have index `2 n + w (i - j)`, for the multiplicities `i`, `j` at `p` and `p'`.  Then the difference
`i - j` of the classes with `μ = 2 n` in `X`, and of the classes of index one without the basepoint
that begin in `X`, is one of two functions of the generators. -/
theorem exists_labels (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hz : z ∈ offCurves (range ∘ a) (range ∘ b)) (hp : p ∈ offCurves (range ∘ a) (range ∘ b))
    (hp' : p' ∈ offCurves (range ∘ a) (range ∘ b)) {w : ℤ} (hw : w ≠ 0)
    {X : Set (SymmetricProductSpace S d)}
    (hX : ∀ x ∈ X, ∀ (γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x) (μ n i j : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ b) γ μ →
      IsClassMultiplicity (range ∘ a) (range ∘ b) z γ n →
      IsClassMultiplicity (range ∘ a) (range ∘ b) p γ i →
      IsClassMultiplicity (range ∘ a) (range ∘ b) p' γ j → μ = 2 * n + w * (i - j))
    (hX0 : ∀ x ∈ X, ∀ x' ∈ X, ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x')
      (n : ℤ), IsMaslovIndex (range ∘ a) (range ∘ b) φ (2 * n) ∧
        IsClassMultiplicity (range ∘ a) (range ∘ b) z φ n) :
    ∃ m k : SymmetricProductSpace S d → ℤ,
      (∀ x ∈ X, ∀ x' ∈ X, ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x',
        HasLabelledIndex a b z p p' w φ (-(w * m x) - -(w * m x'))) ∧
      ∀ x ∈ X, ∀ (y : SymmetricProductSpace S d)
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) (i j : ℤ),
        IsMaslovIndex (range ∘ a) (range ∘ b) φ 1 →
        IsClassMultiplicity (range ∘ a) (range ∘ b) z φ 0 →
        IsClassMultiplicity (range ∘ a) (range ∘ b) p φ i →
        IsClassMultiplicity (range ∘ a) (range ∘ b) p' φ j → i - j = m x - k y := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, 0, by simp, by simp⟩
  -- the index and the multiplicities of a class
  let T {x y : SymmetricProductSpace S d}
      (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) (μ n i j : ℤ) : Prop :=
    IsMaslovIndex (range ∘ a) (range ∘ b) φ μ ∧ IsClassMultiplicity (range ∘ a) (range ∘ b) z φ n ∧
      IsClassMultiplicity (range ∘ a) (range ∘ b) p φ i ∧
      IsClassMultiplicity (range ∘ a) (range ∘ b) p' φ j
  have hadd {x y v : SymmetricProductSpace S d}
      {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y}
      {ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) y v} {μ n i j μ' n' i' j' : ℤ}
      (h : T φ μ n i j) (h' : T ψ μ' n' i' j') :
      T (juxtapose φ ψ) (μ + μ') (n + n') (i + i') (j + j') := by
    obtain ⟨hx, hy⟩ := mem_of_whitneyClass φ
    have hv := (mem_of_whitneyClass ψ).2
    exact ⟨(isMaslovIndex_juxtapose ha hb hab hx hy hv h.1 h'.1 _).2 rfl,
      isClassMultiplicity_juxtapose hz hx hy hv h.2.1 h'.2.1,
      isClassMultiplicity_juxtapose hp hx hy hv h.2.2.1 h'.2.2.1,
      isClassMultiplicity_juxtapose hp' hx hy hv h.2.2.2 h'.2.2.2⟩
  have hrev {x y : SymmetricProductSpace S d}
      {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} {μ n i j : ℤ}
      (h : T φ μ n i j) : ∃ ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) y x,
        T ψ (-μ) (-n) (-i) (-j) := by
    obtain ⟨hx, hy⟩ := mem_of_whitneyClass φ
    obtain ⟨ψ, hμ, hn⟩ := exists_reversed_class ha hb hab hx hy φ
    exact ⟨ψ, hμ _ h.1, hn z hz _ h.2.1, hn p hp _ h.2.2.1, hn p' hp' _ h.2.2.2⟩
  have huniq {x y : SymmetricProductSpace S d} (hx : x ∈ X)
      {φ ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} {μ n i j μ' n' i' j' : ℤ}
      (h : T φ μ n i j) (h' : T ψ μ' n' i' j') (e : μ - 2 * n = μ' - 2 * n') :
      i - j = i' - j' := by
    obtain ⟨χ, hχ⟩ := hrev h'
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hadd h hχ
    have := hX x hx _ _ _ _ _ h₁ h₂ h₃ h₄
    exact mul_left_cancel₀ hw (by linear_combination e - this)
  have hone {x x' : SymmetricProductSpace S d} (hx : x ∈ X) (hx' : x' ∈ X) :
      ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x') (n i j : ℤ),
        T φ (2 * n) n i j := by
    obtain ⟨φ, n, hμ, hn⟩ := hX0 x hx x' hx'
    obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves hp
    obtain ⟨hpa', hpb'⟩ := notMem_of_mem_offCurves hp'
    obtain ⟨i, hi⟩ := CLS.exists_hasClassMultiplicity hpa hpb φ
    obtain ⟨j, hj⟩ := CLS.exists_hasClassMultiplicity hpa' hpb' φ
    exact ⟨φ, n, i, j, hμ, hn, hi, hj⟩
  have hm (x : SymmetricProductSpace S d) : ∃ m : ℤ, x ∈ X →
      ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x₀) (n i j : ℤ),
        T φ (2 * n) n i j ∧ m = i - j := by
    by_cases hx : x ∈ X
    · obtain ⟨φ, n, i, j, h⟩ := hone hx hx₀
      exact ⟨i - j, fun _ => ⟨φ, n, i, j, h, rfl⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  have hk (y : SymmetricProductSpace S d) : ∃ k : ℤ,
      ∀ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) y x₀) (n i j : ℤ),
        T φ (2 * n - 1) n i j →
      ∃ (ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) y x₀) (n i j : ℤ),
        T ψ (2 * n - 1) n i j ∧ k = i - j := by
    by_cases hy : ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) y x₀) (n i j : ℤ),
        T φ (2 * n - 1) n i j
    · obtain ⟨φ, n, i, j, h⟩ := hy
      exact ⟨i - j, fun _ _ _ _ _ => ⟨φ, n, i, j, h, rfl⟩⟩
    · exact ⟨0, fun φ n i j h => (hy ⟨φ, n, i, j, h⟩).elim⟩
  choose m hm using hm
  choose k hk using hk
  refine ⟨m, k, fun x hx x' hx' => ?_, fun x hx y φ i j h₁ h₂ h₃ h₄ => ?_⟩
  · obtain ⟨φ, n, i, j, h⟩ := hone hx hx'
    obtain ⟨φ₁, n₁, i₁, j₁, h₁, e₁⟩ := hm x hx
    obtain ⟨φ₂, n₂, i₂, j₂, h₂, e₂⟩ := hm x' hx'
    refine ⟨φ, 2 * n, n, i, j, h.1, h.2.1, h.2.2.1, h.2.2.2, ?_⟩
    have := huniq hx (hadd h h₂) h₁ (by ring)
    rw [e₁, e₂]
    linear_combination w * this
  · obtain ⟨φ₁, n₁, i₁, j₁, hφ₁, e₁⟩ := hm x hx
    obtain ⟨ψ, hψ⟩ := hrev (φ := φ) ⟨h₁, h₂, h₃, h₄⟩
    have hψ' := hadd hψ hφ₁
    rw [neg_zero, zero_add, neg_add_eq_sub] at hψ'
    obtain ⟨χ, n, i', j', hχ, e₂⟩ := hk y _ _ _ _ hψ'
    have := huniq hx (hadd ⟨h₁, h₂, h₃, h₄⟩ hχ) hφ₁ (by ring)
    rw [e₁, e₂]
    linear_combination this

end Labels

section Frame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {t : ℕ}
  {F : TriangleFrame S t} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}
  {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  (hs : F.IsSmall Q K circ lo hi ch q hε hε') (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)

include hs hS hc in
/-- **The grading of a homology sphere of a frame.** -/
theorem exists_grading_families {l : Fin 4} (h0 : l ≠ 0) (h1 : l ≠ 1)
    (hdet : IsUnit (Matrix.of fun i j =>
      algebraicIntersection (F.lower i) (F.families hε hε' l j)).det) :
    ∃ M : SymmetricProductSpace S (t + 1) → ℤ, ∀ (v v' : SymmetricProductSpace S (t + 1))
      (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.families hε hε' l)) v v')
      (μ n : ℤ), IsMaslovIndex (range ∘ F.lower) (range ∘ F.families hε hε' l) φ μ →
        IsClassMultiplicity (range ∘ F.lower) (range ∘ F.families hε hε' l) F.base φ n →
          M v - M v' = μ - 2 * n := by
  classical
  have hH := isHandleTriple_families hs hS hc h0 h1 hdet
  have : Subsingleton (Fin ((F.quadruple hs hS hc).pair 0 l h0.symm).k) :=
    inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨M, hM⟩ := ((F.quadruple hs hS hc).pair 0 l h0.symm).exists_grading_of_periodic_null
    (0 : Fin 1) fun f hf p hp => hH.eq_zero_of_isPeriodicDomain (by
      rwa [show range ((F.quadruple hs hS hc).pair 0 l h0.symm).w = {F.base} from
        range_const (ι := Fin 1)] at hf) hp
  refine ⟨fun v => if h : v ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.families hε hε' l) then
    M ⟨v, h⟩ else 0, fun v v' φ μ n hμ hn => ?_⟩
  obtain ⟨hv, hv'⟩ := mem_of_whitneyClass φ
  simp only [dif_pos hv, dif_pos hv']
  exact (hM ⟨v, hv⟩ ⟨v', hv'⟩ φ μ n hμ hn).symm

variable {b : Fin (t + 1) → Circle → S} {i₀ : Fin (t + 1)} (e : Fin t ≃ {i // i ≠ i₀})
  (he : ∀ i, range (graphCircle (F.band i) 0) = range (b (e i)))
  (hm : range (graphCircle F.meridianChart 0) = range (b i₀))

include hs hS hc he hm in
/-- **The degrees of labelled triangles.**  The label of a class is the difference `i - j` of its
multiplicities at the two points beside the meridian.  There are an integer `u = ±w` and functions
`m`, `k` of the generators such that rigid discs without the basepoint that begin in `X` have label
`m x - k y`, and, for the gradings `M` of the two homology spheres, rigid triangles without the
basepoint from `x` in `X` and a torsion generator to `v` have label `i - j` with
`M v = a + (i - j - m x) u`, for one constant `a`. -/
theorem exists_labelledDegrees (hb : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b k))
    {P : S → ℤ} (hP : IsPeriodicDomain univ (circleSet F.lower) (circleSet b) {F.base} P)
    (hne : ∃ p ∉ circleSet F.lower ∪ circleSet b, P p ≠ 0)
    (hdet : ∀ l : Fin 4, l ≠ 0 → l ≠ 1 → IsUnit (Matrix.of fun i j =>
      algebraicIntersection (F.lower i) (F.families hε hε' l j)).det)
    {w : ℤ} (hw : w ≠ 0) {X : Set (SymmetricProductSpace S (t + 1))}
    (hX : ∀ x ∈ X, x ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.meridianSystem) ∧
      HasLoopIndex F.lower b F.base i₀ w x)
    (hX0 : ∀ x ∈ X, ∀ x' ∈ X,
      ∃ (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.meridianSystem)) x x')
        (n : ℤ), IsMaslovIndex (range ∘ F.lower) (range ∘ F.meridianSystem) φ (2 * n) ∧
          IsClassMultiplicity (range ∘ F.lower) (range ∘ F.meridianSystem) F.base φ n) :
    ∃ (u : ℤ) (m k : SymmetricProductSpace S (t + 1) → ℤ), (u = w ∨ u = -w) ∧
      (∀ x ∈ X, ∀ (y : SymmetricProductSpace S (t + 1))
        (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.meridianSystem)) x y)
        (i j : ℤ), IsMaslovIndex (range ∘ F.lower) (range ∘ F.meridianSystem) φ 1 →
          IsClassMultiplicity (range ∘ F.lower) (range ∘ F.meridianSystem) F.base φ 0 →
          IsClassMultiplicity (range ∘ F.lower) (range ∘ F.meridianSystem)
            (FloerTheory.RectangleSigns.meridianPoint F ε true) φ i →
          IsClassMultiplicity (range ∘ F.lower) (range ∘ F.meridianSystem)
            (FloerTheory.RectangleSigns.meridianPoint F ε false) φ j → i - j = m x - k y) ∧
      ∀ l : Fin 4, l ≠ 0 → l ≠ 1 → ∃ M : SymmetricProductSpace S (t + 1) → ℤ,
        (∀ (v v' : SymmetricProductSpace S (t + 1))
          (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.families hε hε' l)) v v')
          (μ n : ℤ), IsMaslovIndex (range ∘ F.lower) (range ∘ F.families hε hε' l) φ μ →
            IsClassMultiplicity (range ∘ F.lower) (range ∘ F.families hε hε' l) F.base φ n →
              M v - M v' = μ - 2 * n) ∧
        ∀ θ : ↥(torus (range ∘ F.meridianSystem) ∩ torus (range ∘ F.families hε hε' l)),
          IsTorsionGenerator (range ∘ F.meridianSystem) (range ∘ F.families hε hε' l) F.base θ →
          ∃ a : ℤ, ∀ x ∈ X, ∀ v ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.families hε hε' l),
            ∀ (ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.meridianSystem))
              (torus (range ∘ F.families hε hε' l)) x θ v) (i j : ℤ),
              IsTriangleIndex (range ∘ F.lower) (range ∘ F.meridianSystem)
                (range ∘ F.families hε hε' l) ψ 0 →
              IsTriangleMultiplicity F.base ψ 0 →
              IsTriangleMultiplicity (FloerTheory.RectangleSigns.meridianPoint F ε true) ψ i →
              IsTriangleMultiplicity (FloerTheory.RectangleSigns.meridianPoint F ε false) ψ j →
                M v = a + (i - j - m x) * u := by
  obtain ⟨ρ, rfl, hρ⟩ := exists_perm_meridianSystem e he hm
  have hset : circleSet F.meridianSystem = circleSet b :=
    (iUnion_congr hρ).trans (ρ.surjective.iUnion_comp fun k => range (b k))
  obtain ⟨σ, hσ, hL⟩ := exists_hasLoopIndex (a := F.lower) (z := F.base) hb
    F.isSmoothEmbedding_meridianSystem hρ (Fin.last t)
  rw [← hset] at hP hne
  have hlow : IsCurveFamily F.lower :=
    (isHandleTriple_families hs hS hc (l := 2) (by decide) (by decide)
      (hdet 2 (by decide) (by decide))).isPointed.2.1.isCurveFamily
  have hmer := F.isCurveFamily_meridianSystem
  have := hS.compactSpace
  have hcr : Crosses F.lower F.meridianSystem := hs.crosses 0 1 (by decide)
  have hbes := areBeside_meridianPoint (hε := hε) (hε' := hε') hs.lt_half hs.le_radius
  have hsub (l : Fin 4) : circleSet (F.families hε hε' l) ⊆ ⋃ l, circleSet (F.families hε hε' l) :=
    subset_iUnion_of_subset l Subset.rfl
  have hθ {l : Fin 4} (h1 : l ≠ 1) : F.meridianSystem (Fin.last t)
      (Circle.exp (3 / 20 * ε * (2 * π))) ∉ circleSet (F.families hε hε' l) := by
    rw [meridianSystem_last_exp, torus_eq_squeezedTorus hε (by rw [abs_zero]; linarith), zero_div]
    exact squeezedTorus_notMem_families hs.lt_half hs.le_radius (by simp) fun h => (h1 h).elim
  have hbase (l : Fin 4) : F.base ∉ circleSet (F.families hε hε' l) :=
    (F.quadruple hs hS hc).w_notMem (0 : Fin 1) l
  have hw' : σ * w ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> decide) hw
  have hX' (x : SymmetricProductSpace S (t + 1)) (hx : x ∈ X) :
      HasLoopIndex F.lower F.meridianSystem F.base (Fin.last t) (σ * w) x := hL w x (hX x hx).2
  have hb01 := hbes.mono (union_subset (hsub 0) (hsub 1))
  have hz01 : F.base ∈ offCurves (range ∘ F.lower) (range ∘ F.meridianSystem) :=
    fun h => h.elim (hbase 0) (hbase 1)
  obtain ⟨m, k, hA, hk⟩ := exists_labels hlow hmer hcr hz01 hb01.2.1 hb01.1 (neg_ne_zero.2 hw')
    (fun x hx γ μ n i j hμ hn hi hj => by
      have := (hX' x hx).eq_add hlow hmer hz01 (hθ (l := 0) (by decide)) hb01 hμ hn hj hi
      linear_combination this) hX0
  refine ⟨-(σ * w), m, k, ?_, hk, fun l h0 h1 => ?_⟩
  · rcases hσ with rfl | rfl <;> simp
  obtain ⟨M, hM⟩ := exists_grading_families hs hS hc h0 h1 (hdet l h0 h1)
  refine ⟨M, hM, fun θ hθt => ?_⟩
  have hH := isHandleTriple_families hs hS hc h0 h1 (hdet l h0 h1)
  have hfam := hH.isPointed.2.2.2.1.isCurveFamily
  have hcr' := hH.isPointed.2.2.2.2.2.1.crosses
  have hbl := hbes.mono (union_subset (hsub 0) (hsub l))
  obtain ⟨κ, hκ⟩ := hH.exists_forall_shiftedIndex_eq hP hne (w := σ * w) (G := X)
    (A := fun x => σ * w * m x) (C := M) (fun h => h.elim (hθ (l := 0) (by decide)) (hθ h1))
    (hbes.mono (by
      rw [offTriple, compl_compl]
      exact union_subset (union_subset (hsub 0) (hsub 1)) (hsub l)))
    (fun x hx => ⟨(hX x hx).1, hX' x hx⟩) θ.2 (fun γ => hθt γ) (fun x hx x' hx' => by
      obtain ⟨φ, μ, n, i, j, hμ, hn, hi, hj, h⟩ := hA x hx x' hx'
      exact ⟨φ, μ, n, j, i, hμ, hn, hj, hi, by linear_combination h⟩) (fun v v' φ => by
      obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hlow hfam hcr' φ
      obtain ⟨f, hf, -, -, hmult⟩ := Plus.exists_discDomain hlow hfam φ
      have hmult {q : S} (hq : q ∉ circleSet F.lower ∪ circleSet (F.families hε hε' l)) :=
        (hmult q (fun h => hq (Or.inl h)) (fun h => hq (Or.inr h)) _).2 rfl
      have hn := hmult fun h => h.elim (hbase 0) (hbase l)
      refine ⟨μ, _, _, _, hμ, hn, hmult hbl.1, hmult hbl.2.1, ?_⟩
      rw [hM v v' φ μ _ hμ hn, hbl.2.2 f hf 0 (hasJump_zero ?_ hf fun h =>
        h.elim (hθ (l := 0) (by decide)) (hθ h1)), mul_zero, sub_zero]
      exact IsClosed.union
        (isClosed_iUnion_of_finite fun k => (isCompact_range (hlow.continuous k)).isClosed)
        (isClosed_iUnion_of_finite fun k => (isCompact_range (hfam.continuous k)).isClosed))
  refine ⟨κ, fun x hx v _ ψ i j hμ hn hi hj => ?_⟩
  have := hκ x hx v ψ 0 j i ⟨0, 0, hμ, hn, by simp⟩ hj hi
  linear_combination this

end Frame

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
