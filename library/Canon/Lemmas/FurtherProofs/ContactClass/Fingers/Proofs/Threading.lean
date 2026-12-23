/-
Fingered curves are threaded through the open book.
-/
import Canon.Lemmas.EulerStructure.Locus.TubeReplace
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Fingered
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Proofs.TubeAngle
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.ChordCurve
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Knot

/-!
# Fingered curves are threaded

A closed curve that reaches over the binding in fingers is threaded through the open book: the
fingers are its positive part, and the arcs between them are the root, if their phase is zero, and
the chords.  In thin tubes about the binding the phase is that of the place on the binding, and near
the arcs between the fingers it is constant.  The curve need not be embedded in the root.

## Main results

* `FurtherProofs.ContactClass.IsFingered.exists_phase`: the phase.
* `FurtherProofs.ContactClass.IsFingered.exists_isThreaded`: fingered curves are threaded.
* `FurtherProofs.ContactClass.IsFingered.exists_isThreadedKnot`: fingered knots are threaded.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- A growing periodic sequence covers the line. -/
theorem exists_mem_Ico_of_add {q : ℤ → ℝ} (hq : StrictMono q) {m : ℕ} {P : ℝ} (hP : 0 < P)
    (h : ∀ k, q (k + m) = q k + P) (u : ℝ) : ∃ k, u ∈ Ico (q k) (q (k + 1)) := by
  have hmul : ∀ i : ℤ, q (i * m) = q 0 + i * P := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [add_mul, one_mul, h, ih]
      push_cast
      ring
    | pred i ih =>
      have h1 := h ((-(i : ℤ) - 1) * m)
      rw [← add_one_mul, sub_add_cancel, ih] at h1
      push_cast at h1 ⊢
      linarith
  obtain ⟨i, hi⟩ := exists_int_gt ((u - q 0) / P)
  obtain ⟨j, hj⟩ := exists_int_lt ((u - q 0) / P)
  rw [div_lt_iff₀ hP] at hi
  rw [lt_div_iff₀ hP] at hj
  obtain ⟨k, hk, hmax⟩ := Int.exists_greatest_of_bdd (P := fun k => q k ≤ u)
    ⟨i * m, fun z hz => (hq.lt_iff_lt.1 (hz.trans_lt (by rw [hmul]; linarith))).le⟩
    ⟨j * m, by rw [hmul]; exact le_sub_iff_add_le'.1 hj.le⟩
  exact ⟨k, hk, not_le.1 fun h1 => (hmax _ h1).not_gt (lt_add_one k)⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {γ : ℝ → M} {O : Set ℝ}
  {ψ : Fin n → ℝ → ℝ} {ε : ℝ} {m : ℕ} {p q θ : ℤ → ℝ}

namespace IsFingered

/-- The ends of the fingers grow. -/
theorem strictMono (hK : IsFingered π T γ ψ ε m p q θ) : StrictMono q :=
  strictMono_int_of_lt_succ fun k => (hK.right_lt k).trans (hK.left_lt (k + 1))

/-- After one period the fingers are the same. -/
theorem right_eq (hK : IsFingered π T γ ψ ε m p q θ) : q m = q 0 + 2 * Real.pi := by
  have h := hK.right_add 0
  rwa [zero_add] at h

/-- Exceptional points lie only in the root. -/
theorem eq_zero_of_mem (hK : IsFingered π T γ ψ ε m p q θ)
    (hO : ∀ u ∈ O, ∃ k, θ k = 0 ∧ u ∈ Ioo (q k) (p (k + 1))) {k : ℤ} {u : ℝ}
    (hu : u ∈ Icc (q k) (p (k + 1))) (huO : u ∈ O) : θ k = 0 := by
  obtain ⟨l, hl, hul⟩ := hO u huO
  have h1 := hK.strictMono.lt_iff_lt.1 (hu.1.trans_lt (hul.2.trans (hK.left_lt (l + 1))))
  have h2 := hK.strictMono.lt_iff_lt.1 (hul.1.trans_le (hu.2.trans (hK.left_lt (k + 1)).le))
  rwa [show k = l by omega]

/-- The arcs between the fingers are disjoint, but for those in the root. -/
theorem disjoint_arcs (hK : IsFingered π T γ ψ ε m p q θ) (hγ : IsEmbeddedOff γ O)
    (hO : ∀ u ∈ O, ∃ k, θ k = 0 ∧ u ∈ Ioo (q k) (p (k + 1))) {k l : ℤ} (hk : k ∈ Ico (0 : ℤ) m)
    (hl : l ∈ Ico (0 : ℤ) m) (hkl : k ≠ l) (hθ : θ k ≠ 0 ∨ θ l ≠ 0) :
    Disjoint (γ '' Icc (q k) (p (k + 1))) (γ '' Icc (q l) (p (l + 1))) := by
  wlog h : k < l generalizing k l
  · exact (this hl hk hkl.symm hθ.symm (lt_of_le_of_ne (not_lt.1 h) hkl.symm)).symm
  rw [Set.disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
  have hq := hK.strictMono.monotone
  have h1 : s < t := (hs.2.trans_lt (hK.left_lt (k + 1))).trans_le
    ((hq (Int.add_one_le_iff.2 h)).trans ht.1)
  have h2 : t < s + 2 * Real.pi := by
    have h3 := (ht.2.trans_lt (hK.left_lt (l + 1))).trans_le (hq (Int.add_one_le_iff.2 hl.2))
    have h4 := (hq hk.1).trans hs.1
    rw [hK.right_eq] at h3
    linarith
  obtain ⟨hs', ht'⟩ := (hγ.eq_or_mem_of_lt h1.le h2 hst.symm).resolve_left h1.ne
  exact hθ.elim (fun h => h (hK.eq_zero_of_mem hO hs hs')) fun h => h (hK.eq_zero_of_mem hO ht ht')

/-- **The phase of a fingered curve.**  In thin tubes it is the given phase of the place on the
binding, and near the arcs between the fingers it is constant. -/
theorem exists_phase [T2Space M] (hK : IsFingered π T γ ψ ε m p q θ) (hγ : IsEmbeddedOff γ O)
    (hO : ∀ u ∈ O, ∃ k, θ k = 0 ∧ u ∈ Ioo (q k) (p (k + 1))) :
    ∃ φ : M → ℝ, (∀ i (x : ℝ × ℂ), ‖x.2‖ ≤ 3 / 2 * ε → φ (T i x) = ψ i x.1) ∧
      ∀ k ∈ Ico (0 : ℤ) m, ∀ u ∈ Icc (q k) (p (k + 1)), ∀ᶠ x in 𝓝 (γ u), φ x = θ k := by
  classical
  -- disjoint neighbourhoods of the arcs of different phases
  let A : θ '' Ico (0 : ℤ) m → Set M := fun τ =>
    ⋃ k ∈ {k ∈ Ico (0 : ℤ) m | θ k = τ}, γ '' Icc (q k) (p (k + 1))
  have hcomp : ∀ τ, IsCompact (A τ) := fun τ =>
    ((finite_Ico (0 : ℤ) m).subset fun _ hk => hk.1).isCompact_biUnion fun k _ =>
      isCompact_Icc.image hγ.contMDiff.continuous
  have hfin : Finite (θ '' Ico (0 : ℤ) m) := ((finite_Ico (0 : ℤ) m).image θ).to_subtype
  obtain ⟨s, hs, hsd⟩ := Pairwise.exists_mem_filter_of_disjoint (l := fun τ => 𝓝ˢ (A τ))
    fun τ τ' hτ => separatedNhds_iff_disjoint.1 (SeparatedNhds.of_isCompact_isCompact (hcomp τ)
      (hcomp τ') (by
        simp only [A, disjoint_iUnion_left, disjoint_iUnion_right]
        rintro l ⟨hl, hlτ⟩ k ⟨hk, hkτ⟩
        have h1 : θ k ≠ θ l := fun h => hτ (Subtype.ext (hkτ.symm.trans (h.trans hlτ)))
        exact hK.disjoint_arcs hγ hO hk hl (fun h => h1 (congrArg θ h))
          (by by_contra! h; exact h1 (h.1.trans h.2.symm))))
  let g : M → ℝ := fun x => if h : ∃ τ, x ∈ s τ then h.choose else 0
  have hg : ∀ τ, ∀ x ∈ s τ, g x = τ := fun τ x hx => by
    have h : ∃ τ, x ∈ s τ := ⟨τ, hx⟩
    have h1 : h.choose = τ := by_contra fun hne =>
      Set.disjoint_left.1 (hsd hne) h.choose_spec hx
    simp only [g, dif_pos h, h1]
  obtain ⟨φ, -, hφT, hφ⟩ := T.exists_replace (3 / 2 * ε) (A := ∅) (f := g) (continuousOn_empty _)
    (fun i x => ψ i x.1) (fun i => by simp) (fun i t _ => hK.phase_add i t) (by simp)
  refine ⟨φ, hφT, fun k hk' u hu => ?_⟩
  have hgu : ∀ᶠ x in 𝓝 (γ u), g x = θ k := by
    have hk : γ u ∈ A ⟨θ k, mem_image_of_mem θ hk'⟩ :=
      mem_iUnion₂.2 ⟨k, ⟨hk', rfl⟩, mem_image_of_mem γ hu⟩
    filter_upwards [nhds_le_nhdsSet hk (hs _)] with x hx
    exact hg _ x hx
  by_cases h : ∃ i, ∃ x : ℝ × ℂ, ‖x.2‖ ≤ 3 / 2 * ε ∧ T i x = γ u
  · obtain ⟨i, x, hx, hxu⟩ := h
    have h1 := hK.phase_eq k u hu i x.1 x.2 hxu.symm (by linarith [hK.radius_pos])
    have h2 := (T.isOpenMap i).image_mem_nhds (x := x) (continuous_fst.continuousAt.eventually h1)
    rw [hxu] at h2
    filter_upwards [hgu, h2] with y hy ⟨z, hz, hzy⟩
    by_cases hn : ‖z.2‖ ≤ 3 / 2 * ε
    · rw [← hzy, hφT i z hn]
      exact hz
    · rw [hφ y fun j z' hz' h' => hn ?_, hy]
      rwa [← (T.injective (h'.trans hzy.symm)).2.1]
  · have h1 := (T.isClosed_iUnion_image_closedBall (3 / 2 * ε)).isOpen_compl.mem_nhds
      (x := γ u) fun hx => h <| by
        obtain ⟨i, x, ⟨-, hx⟩, hxu⟩ := mem_iUnion.1 hx
        exact ⟨i, x, mem_closedBall_zero_iff.1 hx, hxu⟩
    filter_upwards [hgu, h1] with y hy hy'
    rw [hφ y fun j z hz h' => hy' (mem_iUnion.2 ⟨j, z, ⟨mem_univ _, mem_closedBall_zero_iff.2 hz⟩,
      h'⟩), hy]

/-- Inside a finger the angle of the curve is its phase. -/
theorem exists_apply_eq (hK : IsFingered π T γ ψ ε m p q θ) {k : ℤ} {u : ℝ}
    (hu : u ∈ Ioo (p k) (q k)) : ∃ (i : Fin n) (e σ : ℝ), 0 < σ ∧ σ < ε ∧
      γ u = T i (e, σ * Complex.exp (ψ i e * Complex.I)) := by
  obtain ⟨i, e, σ, -, -, h1, h2, -⟩ := hK.finger k u (Ioo_subset_Icc_self hu)
  exact ⟨i, e u, σ u, (h2 hu).1, (h2 hu).2, h1.self_of_nhds⟩

/-- The ends of the fingers lie on the binding. -/
theorem apply_mem (hK : IsFingered π T γ ψ ε m p q θ) {k : ℤ} {u : ℝ} (hu : u = p k ∨ u = q k) :
    γ u ∈ ⋃ i, range (L i) := by
  obtain ⟨i, e, σ, -, -, h1, -, h3⟩ := hK.finger k u (by
    rcases hu with rfl | rfl
    exacts [⟨le_rfl, (hK.left_lt k).le⟩, ⟨(hK.left_lt k).le, le_rfl⟩])
  rw [h1.self_of_nhds, (h3 hu).1, Complex.ofReal_zero, zero_mul, T.core]
  exact mem_iUnion.2 ⟨i, e u, rfl⟩

/-- The phase of an arc between the fingers is that of the end of the finger before it. -/
theorem phase_right (hK : IsFingered π T γ ψ ε m p q θ) {k : ℤ} {i : Fin n} {t : ℝ}
    (h : γ (q k) = L i t) : ψ i t = θ k :=
  (hK.phase_eq k (q k) ⟨le_rfl, (hK.right_lt k).le⟩ i t 0 (h.trans (T.core i t).symm) (by
    rw [norm_zero]
    exact mul_pos zero_lt_two hK.radius_pos)).self_of_nhds

/-- The phases of the arcs between the fingers are small. -/
theorem abs_phase_arc_lt (hK : IsFingered π T γ ψ ε m p q θ) (k : ℤ) : |θ k| < 1 / 4 := by
  obtain ⟨i, t, h⟩ := mem_iUnion.1 (hK.apply_mem (k := k) (Or.inr rfl))
  rw [← hK.phase_right h.symm]
  exact hK.abs_phase_lt i t

/-- Every parameter lies in a finger or between two fingers. -/
theorem exists_mem (hK : IsFingered π T γ ψ ε m p q θ) (u : ℝ) :
    ∃ k, u ∈ Icc (q k) (p (k + 1)) ∨ u ∈ Ioo (p (k + 1)) (q (k + 1)) := by
  obtain ⟨k, hk⟩ := exists_mem_Ico_of_add hK.strictMono Real.two_pi_pos hK.right_add u
  rcases le_or_gt u (p (k + 1)) with h | h
  exacts [⟨k, Or.inl ⟨hk.1, h⟩⟩, ⟨k, Or.inr ⟨h, hk.2⟩⟩]

/-- Every point of the curve lies in a finger or between two fingers of the first period. -/
theorem exists_of_mem_range (hK : IsFingered π T γ ψ ε m p q θ) (hγ : IsEmbeddedOff γ O) {x : M}
    (hx : x ∈ range γ) : (∃ k ∈ Ico (0 : ℤ) m, ∃ u ∈ Icc (q k) (p (k + 1)), γ u = x) ∨
      ∃ k, ∃ u ∈ Ioo (p k) (q k), γ u = x := by
  obtain ⟨u', rfl⟩ := hx
  obtain ⟨u, hu, hu'⟩ := hγ.exists_mem_Ico (q 0) u'
  rw [← hK.right_eq] at hu
  rw [← hu']
  obtain ⟨k, hk⟩ := hK.exists_mem u
  rcases hk with hk | hk
  · refine Or.inl ⟨k, ⟨?_, hK.strictMono.lt_iff_lt.1 (hk.1.trans_lt hu.2)⟩, u, hk, rfl⟩
    exact Int.lt_add_one_iff.1 (hK.strictMono.lt_iff_lt.1
      (hu.1.trans_lt (hk.2.trans_lt (hK.left_lt (k + 1)))))
  · exact Or.inr ⟨_, u, hk, rfl⟩

/-- The curve meets the binding only at the ends of the fingers, and there it is transverse. -/
theorem transverse [T2Space M] (hK : IsFingered π T γ ψ ε m p q θ)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {u : ℝ}
    (hu : γ u ∈ ⋃ i, range (L i)) : ∃ f, IsAcross π f (γ u) ∧ (show ℂ from
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f (γ u) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ u (1 : ℝ))) ≠ 0 := by
  obtain ⟨k, hk⟩ : ∃ k, u = p k ∨ u = q k := by
    obtain ⟨k, hk | hk⟩ := hK.exists_mem u
    · rcases hk.1.eq_or_lt with h | h
      · exact ⟨k, Or.inr h.symm⟩
      rcases hk.2.eq_or_lt with h' | h'
      · exact ⟨k + 1, Or.inl h'⟩
      · exact absurd hu (hK.page k u ⟨h, h'⟩).1
    · obtain ⟨i, e, σ, hσ, -, h⟩ := hK.exists_apply_eq hk
      rw [h] at hu
      exact absurd hu (FarFloer.Contact.notMem_iUnion_range_of_ne_zero T i _
        (mul_ne_zero (Complex.ofReal_ne_zero.2 hσ.ne') (Complex.exp_ne_zero _)))
  obtain ⟨i, e, σ, he, hσ, h1, -, h2⟩ := hK.finger k u (by
    rcases hk with rfl | rfl
    exacts [⟨le_rfl, (hK.left_lt k).le⟩, ⟨(hK.left_lt k).le, le_rfl⟩])
  obtain ⟨h0, hd⟩ := h2 hk
  have hKu : γ u = T i (e u, 0) := by
    rw [h1.self_of_nhds, h0, Complex.ofReal_zero, zero_mul]
  refine ⟨_, hKu ▸ isAcross_bookFunction hsm hπ i (e u), ?_⟩
  rw [← mfderiv_comp_apply u ((_root_.ContactClass.contMDiff_bookFunction hsm hπ).mdifferentiableAt
    (by simp)) (hγ.mdifferentiableAt (by simp)) (1 : ℝ)]
  -- near the binding the curve goes out along a ray
  let w : ℝ → ℂ := fun x => σ x * Complex.exp (ψ i (e x) * Complex.I)
  have hE : DifferentiableAt ℝ (fun x => Complex.exp (ψ i (e x) * Complex.I)) u :=
    ((Complex.ofRealCLM.differentiableAt.comp u (((hK.contDiff_phase i).differentiable (by simp)
      _).comp u (he.differentiableAt (by simp)))).mul_const Complex.I).cexp
  have hw : HasDerivAt w (deriv σ u * Complex.exp (ψ i (e u) * Complex.I)) u := by
    have h3 := ((hσ.differentiableAt (by simp)).hasDerivAt.ofReal_comp).mul hE.hasDerivAt
    rwa [h0, Complex.ofReal_zero, zero_mul, add_zero] at h3
  have hw0 : w u = 0 := by simp [w, h0]
  have h3 : _root_.ContactClass.bookFunction π T ∘ γ =ᶠ[𝓝 u] w := by
    have h4 : ∀ᶠ x in 𝓝 u, ‖w x‖ < 1 / 2 :=
      hw.continuousAt.norm.eventually_lt_const (by simp [hw0])
    filter_upwards [h1, h4] with x hx hx'
    rw [comp_apply, hx, _root_.ContactClass.bookFunction_apply]
    exact _root_.ContactClass.radialMap_of_le hx'.le
  rw [h3.mfderiv_eq, mfderiv_eq_fderiv]
  show fderiv ℝ w u 1 ≠ 0
  rw [fderiv_apply_one_eq_deriv, hw.deriv]
  exact mul_ne_zero (Complex.ofReal_ne_zero.2 hd) (Complex.exp_ne_zero _)

variable {φ : M → ℝ}

section Phase

variable (hK : IsFingered π T γ ψ ε m p q θ)
  (hφT : ∀ i (x : ℝ × ℂ), ‖x.2‖ ≤ 3 / 2 * ε → φ (T i x) = ψ i x.1)

include hK hφT

/-- In the thin tubes the phase is smooth, and it changes only along the binding. -/
theorem contMDiffAt_phase {i : Fin n} {x : ℝ × ℂ} (hx : ‖x.2‖ < 3 / 2 * ε) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ (T i x) ∧ ∀ y : ℝ × ℂ,
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ (T i x) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) x y)) =
        y.1 * deriv (ψ i) x.1 := by
  have h1 : φ ∘ T i =ᶠ[𝓝 x] fun z => ψ i z.1 := by
    filter_upwards [continuous_snd.norm.continuousAt.eventually_lt_const hx] with z hz
    exact hφT i z hz.le
  have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ (T i x) :=
    Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (T.contMDiff_self i x)
      (T.mfderiv_self_bijective i x) ((hK.contDiff_phase i).comp contDiff_fst).contMDiff.contMDiffAt
      h1
  refine ⟨h2, fun y => ?_⟩
  have h3 := mfderiv_comp_apply x (h2.mdifferentiableAt (by simp))
    ((T.contMDiff_self i).mdifferentiableAt (by simp)) y
  refine h3.symm.trans ?_
  have h4 : HasFDerivAt (fun z : ℝ × ℂ => ψ i z.1) _ x :=
    (((hK.contDiff_phase i).differentiable (by simp) x.1).hasDerivAt.hasFDerivAt).comp x
      hasFDerivAt_fst
  rw [h1.mfderiv_eq, mfderiv_eq_fderiv, h4.fderiv]
  rfl

/-- The fingers are positive. -/
theorem mem_positivePart (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {k : ℤ}
    {u : ℝ} (hu : u ∈ Ioo (p k) (q k)) :
    γ u ∈ positivePart (⋃ i, range (L i)) π φ (range γ) := by
  obtain ⟨i, e, σ, hσ, hσε, h⟩ := hK.exists_apply_eq hu
  have h0 : (σ : ℂ) * Complex.exp (ψ i e * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.2 hσ.ne') (Complex.exp_ne_zero _)
  have hn : ‖(σ : ℂ) * Complex.exp (ψ i e * Complex.I)‖ = σ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hσ.le]
  refine ⟨⟨u, rfl⟩, ?_, ?_⟩
  · rw [h]
    exact FarFloer.Contact.notMem_iUnion_range_of_ne_zero T i e h0
  · rw [h, hφT i _ (by rw [hn]; linarith), hπ i e _ h0, hn,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hσ.ne')]

end Phase

/-- Only the fingers are positive. -/
theorem exists_of_mem_positivePart (hK : IsFingered π T γ ψ ε m p q θ) (hγ : IsEmbeddedOff γ O)
    (hφK : ∀ k ∈ Ico (0 : ℤ) m, ∀ u ∈ Icc (q k) (p (k + 1)), ∀ᶠ x in 𝓝 (γ u), φ x = θ k) {x : M}
    (hx : x ∈ positivePart (⋃ i, range (L i)) π φ (range γ)) :
    ∃ k, ∃ u ∈ Ioo (p k) (q k), γ u = x := by
  refine (hK.exists_of_mem_range hγ hx.1).resolve_left ?_
  rintro ⟨k, hk, u, hu, rfl⟩
  rcases hu.1.eq_or_lt with h | h
  · exact hx.2.1 (hK.apply_mem (Or.inr h.symm))
  rcases hu.2.eq_or_lt with h' | h'
  · exact hx.2.1 (hK.apply_mem (Or.inl h'))
  have h1 := hx.2.2
  rw [(hφK k hk u hu).self_of_nhds, (hK.page k u ⟨h, h'⟩).2, neg_eq_iff_add_eq_zero, ← two_mul]
    at h1
  exact mul_ne_zero two_ne_zero (Complex.exp_ne_zero _) h1

end IsFingered

/-- **Fingers are not folded**: a turning field carries no point of a finger to another one. -/
theorem IsFingered.isUnfolded [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    (hK : IsFingered π T γ ψ ε m p q θ) (hγ : IsEmbeddedOff γ O) {φ : M → ℝ}
    (hφK : ∀ k ∈ Ico (0 : ℤ) m, ∀ u ∈ Icc (q k) (p (k + 1)), ∀ᶠ x in 𝓝 (γ u), φ x = θ k)
    {v : (x : M) → TangentSpace (𝓡 3) x} (hv : IsTurningField (⋃ i, range (L i)) π v)
    (hvT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
      v (T i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), Complex.I * p.2)) :
    IsUnfolded v (positivePart (⋃ i, range (L i)) π φ (range γ)) := by
  intro ζ hζ h0 t _ ht
  obtain ⟨Θ, -, -, -, -, hΘ, -, -⟩ := hv.exists_flow
  obtain ⟨k, u, hu, hu'⟩ := hK.exists_of_mem_positivePart hγ hφK h0
  obtain ⟨l, s, hs, hs'⟩ := hK.exists_of_mem_positivePart hγ hφK ht
  obtain ⟨i, e, σ, hσ, hσε, h1⟩ := hK.exists_apply_eq hu
  obtain ⟨j, e', σ', hσ', -, h2⟩ := hK.exists_apply_eq hs
  have huniq : ∀ δ : ℝ → M, IsMIntegralCurve δ v → δ t = Θ t (δ 0) := fun δ hδ =>
    hΘ δ (-(|t| + 1)) (|t| + 1) ⟨by linarith [abs_nonneg t], add_pos_of_nonneg_of_pos (abs_nonneg t)
        zero_lt_one⟩
      (hδ.isMIntegralCurveOn _) t ⟨by linarith [neg_abs_le t], lt_add_of_le_of_pos (le_abs_self t)
          zero_lt_one⟩
  have h3 := huniq _ (isMIntegralCurve_turn hvT i e (w := σ * Complex.exp (ψ i e * Complex.I)) (by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hσ.le]
    linarith [hK.radius_le]))
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h3
  rw [← h1, hu', ← huniq ζ hζ, ← hs', h2] at h3
  obtain ⟨rfl, hw, c, hc⟩ := T.injective h3
  have h4 : ψ i e = ψ i e' := by
    rw [sub_eq_iff_eq_add'.1 hc]
    exact Function.Periodic.int_mul (hK.phase_add i) c e'
  have h5 : σ = σ' := by
    have h6 := congrArg norm hw
    simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hσ, abs_of_pos hσ'] using h6
  rw [← hs', ← hu', h1, h2, T.apply_eq_iff]
  exact ⟨rfl, by rw [h4, h5], -c, by push_cast; linarith⟩

/-- **Fingered curves are threaded**, and the turning field, bent along the binding, moves them
forward.  The root consists of the arcs between the fingers with the phase zero. -/
theorem IsFingered.exists_isThreaded [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M}
    (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π) (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {v : (x : M) → TangentSpace (𝓡 3) x} (hv : IsTurningField (⋃ i, range (L i)) π v)
    (hvT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
      v (T i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), Complex.I * p.2))
    (hK : IsFingered π T γ ψ ε m p q θ) (hγ : IsEmbeddedOff γ O)
    (hO : ∀ u ∈ O, ∃ k, θ k = 0 ∧ u ∈ Ioo (q k) (p (k + 1))) :
    ∃ φ : M → ℝ, IsThreaded (⋃ i, range (L i)) π v (range γ)
        (⋃ k ∈ {k ∈ Finset.Ico (0 : ℤ) m | θ k = 0}, γ '' Icc (q k) (p (k + 1))) φ
        {k ∈ Finset.Ico (0 : ℤ) m | θ k ≠ 0} (fun k s => γ (q k + s * (p (k + 1) - q k))) θ ∧
      ∀ {N : (x : M) → TangentSpace (𝓡 3) x} {χ : ℂ → ℝ},
        ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, N x⟩ : TangentBundle (𝓡 3) M)) →
        (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
          N (T i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p (χ p.2, Complex.I * p.2)) →
        (∀ x ∉ T.closedTube, N x = v x) → 0 < χ 0 →
        (∀ w i e, χ w * deriv (ψ i) e < 1) →
        IsForward o (⋃ i, range (L i)) π (range γ) φ N := by
  obtain ⟨φ, hφT, hφK⟩ := hK.exists_phase hγ hO
  have hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x := fun x hx => (hB.1 x hx).1
  have hlt : ∀ k, p (k + 1) < q k + 2 * Real.pi := fun k => by
    rw [← hK.right_add]
    refine (hK.left_lt (k + 1)).trans_le (hK.strictMono.monotone ?_)
    have := hK.pos
    omega
  -- on the fingers the phase changes along the binding, elsewhere it is constant
  have hcase : ∀ x ∈ range γ, (∃ τ, |τ| < 1 / 4 ∧ ∀ᶠ y in 𝓝 x, φ y = τ) ∨
      ∃ i, ∃ z : ℝ × ℂ, ‖z.2‖ < ε ∧ T i z = x := by
    intro x hx
    rcases hK.exists_of_mem_range hγ hx with ⟨k, hk, u, hu, rfl⟩ | ⟨k, u, hu, rfl⟩
    · exact Or.inl ⟨θ k, hK.abs_phase_arc_lt k, hφK k hk u hu⟩
    · obtain ⟨i, e, σ, hσ, hσε, h⟩ := hK.exists_apply_eq hu
      refine Or.inr ⟨i, _, ?_, h.symm⟩
      rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hσ.le]
  have hpos : ∀ {k u}, u ∈ Ioo (p k) (q k) →
      γ u ∈ positivePart (⋃ i, range (L i)) π φ (range γ) := hK.mem_positivePart hφT hπ
  have hchord : ∀ k, (fun s => γ (q k + s * (p (k + 1) - q k))) '' Icc 0 1 =
      γ '' Icc (q k) (p (k + 1)) := fun k => image_affine_arc γ (hK.right_lt k)
  have harc : ∀ k, IsCompact (γ '' Icc (q k) (p (k + 1))) := fun k =>
    isCompact_Icc.image hγ.contMDiff.continuous
  refine ⟨φ, ⟨?_, ?_, ?_, ?_, hK.isUnfolded hγ hφK hv hvT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [← hγ.periodic.image_Icc Real.two_pi_pos 0]
    exact isCompact_Icc.image hγ.contMDiff.continuous
  · rw [eventually_nhdsSet_iff_forall]
    intro x hx
    rcases hcase x hx with ⟨τ, -, h⟩ | ⟨i, z, hz, rfl⟩
    · filter_upwards [h.eventually_nhds] with y hy
      exact contMDiffAt_const.congr_of_eventuallyEq hy
    · filter_upwards [(T.isOpenMap i).image_mem_nhds
        (continuous_snd.norm.continuousAt.eventually_lt_const hz)]
      rintro _ ⟨z', hz', rfl⟩
      exact (hK.contMDiffAt_phase hφT (hz'.trans
          (lt_mul_of_one_lt_left hK.radius_pos (by norm_num)))).1
  · intro x hx
    rcases hcase x hx with ⟨τ, hτ, h⟩ | ⟨i, z, hz, rfl⟩
    · rw [h.self_of_nhds]
      exact hτ.trans_le (by norm_num)
    · rw [hφT i z (hz.le.trans (le_mul_of_one_le_left hK.radius_pos.le (by norm_num)))]
      exact (hK.abs_phase_lt i z.1).trans_le (by norm_num)
  · intro x hx
    rcases hcase x hx with ⟨τ, -, h⟩ | ⟨i, z, hz, rfl⟩
    · rw [EventuallyEq.mfderiv_eq h, mfderiv_const]
      rfl
    · rw [hvT i z (by linarith [hK.radius_le, hK.radius_pos])]
      exact ((hK.contMDiffAt_phase hφT (hz.trans
          (lt_mul_of_one_lt_left hK.radius_pos (by norm_num)))).2 _).trans
        (zero_mul _)
  · intro k hk
    obtain ⟨hk, hk0⟩ := Finset.mem_filter.1 hk
    refine hγ.isChord (η := min (q k - p k) (q (k + 1) - p (k + 1))) (hK.right_lt k) (hlt k)
      (fun u hu huO => hk0 (hK.eq_zero_of_mem hO hu huO))
      (hK.apply_mem (Or.inr rfl)) (hK.apply_mem (Or.inl rfl)) (hK.page k)
      (lt_min (sub_pos.2 (hK.left_lt k)) (sub_pos.2 (hK.left_lt (k + 1)))) ?_
      (hφK k (Finset.mem_Ico.1 hk)) fun u hu => hK.transverse hγ.contMDiff hsm hπ hu
    rintro u (hu | hu)
    · exact hpos ⟨by linarith [hu.1, min_le_left (q k - p k) (q (k + 1) - p (k + 1))], hu.2⟩
    · exact hpos ⟨hu.1, by linarith [hu.2, min_le_right (q k - p k) (q (k + 1) - p (k + 1))]⟩
  · intro k hk l hl hkl
    obtain ⟨hk, hk0⟩ := Finset.mem_filter.1 hk
    simpa only [onFun, hchord] using hK.disjoint_arcs hγ hO (Finset.mem_Ico.1 hk)
      (Finset.mem_Ico.1 (Finset.mem_filter.1 hl).1) hkl (Or.inl hk0)
  · exact (Finset.finite_toSet _).isClosed_biUnion fun k _ => (harc k).isClosed
  · exact iUnion₂_subset fun k _ => image_subset_range _ _
  · rw [eventually_nhdsSet_iff_forall]
    intro x hx
    obtain ⟨k, hk, u, hu, rfl⟩ := mem_iUnion₂.1 hx
    obtain ⟨hk, hk0⟩ := Finset.mem_filter.1 hk
    rw [← hk0]
    exact hφK k (Finset.mem_Ico.1 hk) u hu
  · intro x hx
    obtain ⟨k, hk, u, hu, rfl⟩ := mem_iUnion₂.1 hx
    rcases hu.1.eq_or_lt with h | h
    · exact Or.inl (hK.apply_mem (Or.inr h.symm))
    rcases hu.2.eq_or_lt with h' | h'
    · exact Or.inl (hK.apply_mem (Or.inl h'))
    · refine Or.inr ((hK.page k u ⟨h, h'⟩).2.trans ?_)
      rw [(Finset.mem_filter.1 hk).2, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  · intro k hk
    obtain ⟨hk, hk0⟩ := Finset.mem_filter.1 hk
    rw [hchord]
    refine disjoint_iUnion₂_right.2 fun l hl => ?_
    obtain ⟨hl, hl0⟩ := Finset.mem_filter.1 hl
    exact hK.disjoint_arcs hγ hO (Finset.mem_Ico.1 hk) (Finset.mem_Ico.1 hl)
      (fun h => hk0 (h ▸ hl0)) (Or.inl hk0)
  · intro x hx
    rcases hK.exists_of_mem_range hγ hx with ⟨k, hk, u, hu, rfl⟩ | ⟨k, u, hu, rfl⟩
    · have hk' := Finset.mem_Ico.2 hk
      by_cases h : θ k = 0
      · exact Or.inl (mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨hk', h⟩, u, hu, rfl⟩)
      · exact Or.inr (Or.inr ⟨k, Finset.mem_filter.2 ⟨hk', h⟩, (hchord k).ge ⟨u, hu, rfl⟩⟩)
    · exact Or.inr (Or.inl (hpos hu))
  · intro N χ hN hNT hNv hχ0 hχψ
    refine ⟨hN, fun x hx hxB => ?_, fun x _ hxB => ?_⟩
    · -- the field turns the pages at unit speed
      have h1 : (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x (N x)) = Complex.I * π x := by
        rw [← hv.mfderiv_eq x hxB]
        by_cases h : x ∈ T.closedTube
        · obtain ⟨i, z, ⟨-, hz⟩, rfl⟩ := mem_iUnion.1 h
          have hz' := mem_closedBall_zero_iff.1 hz
          rw [hNT i z hz', hvT i z hz']
          exact mfderiv_angle_tube hsm hπ i (fun h0 => hxB (mem_iUnion.2 ⟨i, z.1, by
            rw [← T.core, ← h0]⟩)) _
        · rw [hNv x h]
      have h2 : (starRingEnd ℂ (π x) * (Complex.I * π x)).im = 1 := by
        rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
          (hB.1 x hxB).2.1]
        simp
      rw [h1, h2]
      rcases hcase x hx with ⟨τ, -, h⟩ | ⟨i, z, hz, rfl⟩
      · rw [EventuallyEq.mfderiv_eq h, mfderiv_const]
        exact zero_lt_one (α := ℝ)
      · rw [hNT i z (by linarith [hK.radius_le, hK.radius_pos])]
        exact ((hK.contMDiffAt_phase hφT (hz.trans
            (lt_mul_of_one_lt_left hK.radius_pos (by norm_num)))).2 _).trans_lt
          (hχψ z.2 i z.1)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hxB
      rw [← T.core, hNT i (t, 0) (by simp), mul_zero]
      exact isBindingVector_core hsm hπ hT i t hχ0

/-- **Fingered knots are threaded**, and the turning field, bent along the binding, moves them
forward. -/
theorem IsFingered.exists_isThreadedKnot [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1}
    (hB : Manifold3.IsSupportingOpenBook.IsOpenBook o L π) (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    {v : (x : M) → TangentSpace (𝓡 3) x} (hv : IsTurningField (⋃ i, range (L i)) π v)
    (hvT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
      v (T i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), Complex.I * p.2))
    (hK : IsFingered π T (K 0) ψ ε m p q θ) (h0 : θ 0 = 0) (hθ : ∀ k ∈ Ioo (0 : ℤ) m, θ k ≠ 0) :
    ∃ φ : M → ℝ, IsThreadedKnot (⋃ i, range (L i)) π v K (q 0) (p 1) φ (Finset.Ioo (0 : ℤ) m)
        (fun k s => K 0 (q k + s * (p (k + 1) - q k))) θ ∧
      ∀ {N : (x : M) → TangentSpace (𝓡 3) x} {χ : ℂ → ℝ},
        ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, N x⟩ : TangentBundle (𝓡 3) M)) →
        (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
          N (T i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p (χ p.2, Complex.I * p.2)) →
        (∀ x ∉ T.closedTube, N x = v x) → 0 < χ 0 →
        (∀ w i e, χ w * deriv (ψ i) e < 1) →
        IsForward o (⋃ i, range (L i)) π (range (K 0)) φ N := by
  obtain ⟨φ, hφ, hN⟩ := hK.exists_isThreaded hB hT hπ hv hvT (isEmbeddedOff_knot K)
    fun _ hu => hu.elim
  have hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x := fun x hx => (hB.1 x hx).1
  have hm : (0 : ℤ) < m := by exact_mod_cast hK.pos
  have h1 : {k ∈ Finset.Ico (0 : ℤ) m | θ k = 0} = {0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    refine ⟨fun h => by_contra fun hk => hθ k ⟨by omega, h.1.2⟩ h.2, ?_⟩
    rintro rfl
    exact ⟨⟨le_rfl, hm⟩, h0⟩
  have h2 : {k ∈ Finset.Ico (0 : ℤ) m | θ k ≠ 0} = Finset.Ioo (0 : ℤ) m := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioo]
    refine ⟨fun h => ⟨lt_of_le_of_ne h.1.1 fun hk => h.2 (hk ▸ h0), h.1.2⟩, fun h =>
      ⟨⟨h.1.le, h.2⟩, hθ k h⟩⟩
  have h3 : (q 0 : ℝ) < p 1 := by simpa using hK.right_lt 0
  rw [h1, h2] at hφ
  refine ⟨φ, ⟨by simpa using hφ, h3, ?_, hK.apply_mem (Or.inr rfl), hK.apply_mem (Or.inl rfl),
    fun u hu => (hK.page 0 u (by simpa using hu)).1,
    fun u hu => hK.transverse (K.contMDiff 0) hsm hπ hu⟩, hN⟩
  rw [← hK.right_eq]
  exact (hK.left_lt 1).trans_le (hK.strictMono.monotone (by omega))

end FurtherProofs.ContactClass
