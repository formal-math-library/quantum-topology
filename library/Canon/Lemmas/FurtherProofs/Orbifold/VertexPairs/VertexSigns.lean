/-
The action of the moves near a vertex of a three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Singular
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.NearStratum
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Moves near a vertex

Let a point of a three-dimensional orbifold have a local group of order four, and let the groups of
the points round it have order at most two.  If the singular points round it have twisted fibres in
a bundle of quaternion algebras, then there are three coordinates near the point and three
imaginary units in the fibre such that each move changes two signs or none, of the coordinates and
of the units in the same way.

## Main results

* `FurtherProofs.Orbifold.IsLinearFrame.exists_ne_of_isTwistedAt`: moves which keep a point with
  a twisted fibre.
* `FurtherProofs.Orbifold.IsLinearFrame.exists_signs`: the signs.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace
open Filter Metric Module Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- **Rotations in odd dimensions** keep a vector. -/
private theorem exists_axis {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : Odd (finrank ℝ V)) {a : V ≃ₗᵢ[ℝ] V}
    (ha : LinearMap.det (a.toLinearEquiv : V →ₗ[ℝ] V) = 1) : ∃ v ≠ 0, a v = v := by
  set A : V →ₗ[ℝ] V := (a.toLinearEquiv : V →ₗ[ℝ] V)
  have h1 : LinearMap.adjoint A * A = 1 := LinearMap.ext fun v => ext_inner_right ℝ fun w => by
    simp [A, LinearMap.adjoint_inner_left]
  have h2 (B : V →ₗ[ℝ] V) : LinearMap.det (LinearMap.adjoint B) = LinearMap.det B := by
    have b := stdOrthonormalBasis ℝ V
    rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint, Matrix.det_conjTranspose,
      LinearMap.det_toMatrix, star_trivial]
  have h3 : LinearMap.det (A - 1) = 0 := by
    have h4 : LinearMap.det (1 - A) = LinearMap.det (A - 1) := by
      rw [← h2 (1 - A), map_sub, ← one_mul (LinearMap.det _), ← ha, mul_comm, ← map_mul, sub_mul,
        h1]
      simp
    have h5 := LinearMap.det_smul (-1) (A - 1)
    rw [neg_one_smul, neg_sub, h4, hV.neg_one_pow] at h5
    linarith
  obtain ⟨v, hv, h0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h3)
  exact ⟨v, h0, sub_eq_zero.1 hv⟩

/-- Two commuting involutions of the quaternions, which are different and the second of which is not
the identity, have a common eigenvector for the signs `1` and `-1`. -/
private theorem exists_eigenvector {A B : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]} (hA : ∀ p q, A (p * q) = A p * A q)
    (hB : ∀ p q, B (p * q) = B p * B q) (hAA : ∀ q, A (A q) = q) (hBB : ∀ q, B (B q) = q)
    (hAB : ∀ q, A (B q) = B (A q)) (hB1 : ∃ q, B q ≠ q) (hAB1 : ∃ q, A q ≠ B q) :
    ∃ q ≠ 0, A q = q ∧ B q = -q := by
  obtain ⟨x, hx⟩ := hB1
  obtain ⟨y, hy⟩ := hAB1
  by_contra! h
  -- a vector on which both are `-1`
  have h1 : A (x - B x) = -(x - B x) := by
    by_contra h1
    refine h (x - B x + A (x - B x)) (fun h2 => h1 (eq_neg_of_add_eq_zero_right h2)) ?_ ?_
    · rw [map_add, hAA, add_comm]
    · simp only [map_sub, map_add, hBB, hAB]
      abel
  have h2 : A (A y - B y) = -(A y - B y) := by
    by_contra h2
    refine h (A y - B y + A (A y - B y)) (fun h3 => h2 (eq_neg_of_add_eq_zero_right h3)) ?_ ?_
    · rw [map_add, hAA, add_comm]
    · simp only [map_sub, map_add, hBB, hAA, hAB]
      abel
  refine h ((x - B x) * (A y - B y)) (mul_ne_zero (sub_ne_zero.2 (Ne.symm hx)) (sub_ne_zero.2 hy))
    ?_ ?_
  · rw [hA, h1, h2, neg_mul_neg]
  · have h3 : B (A y - B y) = A y - B y := by
      rw [map_sub, hAA, hAB] at h2
      rw [map_sub, hBB, ← neg_sub y, h2, neg_neg]
    rw [hB, h3, ← neg_mul]
    congr 1
    rw [map_sub, hBB, neg_sub]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [I.Boundaryless] {n : ℕ} {T : MetricFrame I X n}
  {k : T.cover.Index} {p : EuclideanSpace ℝ (Fin n) → T.cover.piece k}
  {r : T.cover.piece k → EuclideanSpace ℝ (Fin n)} {R θ : ℝ} {s : Finset (Move I X)}
  {L : Move I X → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}

namespace IsLinearChart

variable (h : IsLinearChart T k p r R θ s L) {m m' : Move I X} (hm : m ∈ s) (hm' : m' ∈ s)
  {z : EuclideanSpace ℝ (Fin n)}
include h

/-- There are regular points near each point of the ball. -/
private theorem exists_regular (hz : z ∈ ball 0 R) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : U ∈ 𝓝 z) : ∃ z' ∈ U, z' ∈ ball 0 R ∧ (p z' : Cover I X) ∈ regular := by
  obtain ⟨z', h1, h2⟩ := mem_closure_iff_nhds.1 (h.subset_closure hz) U hU
  exact ⟨z', h1, h2⟩

/-- The ball has regular points. -/
private theorem exists_mem_ball_regular : ∃ z ∈ ball 0 R, (p z : Cover I X) ∈ regular := by
  obtain ⟨z, -, h1⟩ := h.exists_regular (mem_ball_self h.pos) univ_mem
  exact ⟨z, h1⟩

omit [I.Boundaryless] in
include hm in
/-- The moves keep the points below. -/
theorem proj_isometry (hz : z ∈ ball 0 R) :
    proj (p (L m z) : Cover I X) = proj (p z : Cover I X) := by
  rw [h.apply_isometry hm hz, proj_move _ (h.isUniformized.subset_source hm ⟨z, hz, rfl⟩)]

include hm hm'

omit [I.Boundaryless] in
/-- Moves which agree at a regular point are equal. -/
theorem eq_of_apply_eq (hz : z ∈ ball 0 R) (hr : (p z : Cover I X) ∈ regular)
    (e : L m z = L m' z) : m = m' := by
  refine h.isUniformized.injOn ⟨z, hz, rfl⟩ hr hm hm' ?_
  simp only
  rw [← h.apply_isometry hm hz, ← h.apply_isometry hm' hz, e]

/-- Moves with the same isometry are equal. -/
theorem eq_of_isometry_eq (e : L m = L m') : m = m' := by
  obtain ⟨z, hz, hr⟩ := h.exists_mem_ball_regular
  exact h.eq_of_apply_eq hm hm' hz hr (by rw [e])

omit [I.Boundaryless] in
/-- The isometries of the moves are a group. -/
theorem exists_comp : ∃ m'' ∈ s, L m'' = (L m').trans (L m) :=
  h.exists_isometry_eq fun _ hz =>
    (h.proj_isometry hm (by simpa using hz)).trans (h.proj_isometry hm' hz)

/-- **At a point with a small local group** two moves which keep it are equal or trivial. -/
theorem eq_of_isDoubleAt (hz : z ∈ ball 0 R) (hd : IsDoubleAt I (p z : Cover I X))
    (e : L m z = z) (e' : L m' z = z) : L m = 1 ∨ L m' = 1 ∨ m = m' := by
  obtain ⟨W, hW, h1⟩ := hd
  obtain ⟨m₁, hm₁, h2⟩ := h.exists_isometry_eq (a := 1) fun _ _ => rfl
  have h3 {m : Move I X} (e : L m z = z) : ∀ᶠ y in 𝓝 z, (p (L m y) : Cover I X) ∈ W :=
    (ContinuousAt.comp (g := fun y => (p y : Cover I X)) (by
      rw [e]; exact (h.contMDiffAt_val hz).continuousAt) (L m).continuous.continuousAt)
      |>.eventually_mem (by rwa [Function.comp_apply, e])
  obtain ⟨y, ⟨⟨h4, h5⟩, h6⟩, hy, hr⟩ := h.exists_regular hz
    (inter_mem (inter_mem (h3 (m := m₁) (by rw [h2]; rfl)) (h3 e)) (h3 e'))
  by_contra! h7
  have hL (m : Move I X) : L m y ∈ ball 0 R := by simpa using hy
  have h8 {m m' : Move I X} (hm : m ∈ s) (hm' : m' ∈ s) (h8 : m ≠ m') :
      (p (L m y) : Cover I X) ≠ p (L m' y) := fun e =>
    h8 (h.eq_of_apply_eq hm hm' hy hr (h.eq_of_val_eq (hL m) (hL m') e))
  have h9 : ({(p (L m₁ y) : Cover I X), ↑(p (L m y)), ↑(p (L m' y))} : Set (Cover I X)).encard =
      3 := encard_eq_three.2 ⟨_, _, _, h8 hm₁ hm fun e => h7.1 (e ▸ h2),
    h8 hm₁ hm' fun e => h7.2.1 (e ▸ h2), h8 hm hm' h7.2.2, rfl⟩
  have h10 {m : Move I X} (hm : m ∈ s) := h.proj_isometry hm hy
  have h11 := (encard_le_encard (s := {(p (L m₁ y) : Cover I X), ↑(p (L m y)), ↑(p (L m' y))})
    (t := W ∩ proj ⁻¹' {proj (p (L m₁ y) : Cover I X)}) (by
      rintro _ (rfl | rfl | rfl)
      exacts [⟨h4, rfl⟩, ⟨h5, (h10 hm).trans (h10 hm₁).symm⟩,
        ⟨h6, (h10 hm').trans (h10 hm₁).symm⟩])).trans (h1 _ h4)
  rw [h9] at h11
  exact absurd h11 (by decide)

end IsLinearChart

namespace IsLinearFrame

variable {F : QuaternionBundle T} {G : EuclideanSpace ℝ (Fin n) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {C : Move I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : IsLinearFrame F p R s L G C)
  (hp : IsLinearChart T k p r R θ s L) {m m' m'' : Move I X} (hm : m ∈ s) (hm' : m' ∈ s)
  (hm'' : m'' ∈ s)
include h hp hm

/-- The constant maps of the moves respect products. -/
theorem map_mul_const (a b : ℍ[ℝ]) : C m (a * b) = C m a * C m b := by
  obtain ⟨z, hz, hr⟩ := hp.exists_mem_ball_regular
  obtain ⟨a, rfl⟩ := (G z).surjective a
  obtain ⟨b, rfl⟩ := (G z).surjective b
  rw [← h.map_mul, ← h.apply_isometry hm hz hr, ← h.apply_isometry hm hz hr,
    ← h.apply_isometry hm hz hr, h.map_mul]

include hm' hm'' in
/-- They compose as the moves. -/
theorem eq_trans (e : L m'' = (L m').trans (L m)) : C m'' = (C m').trans (C m) := by
  obtain ⟨z, hz, hr⟩ := hp.exists_mem_ball_regular
  refine LinearIsometryEquiv.ext fun q => ?_
  obtain ⟨q, rfl⟩ := (G z).surjective q
  have h1 : (p (L m' z) : Cover I X) ∈ regular := by
    rw [hp.apply_isometry hm' hz]
    exact (move_mem_regular_iff m' (hp.isUniformized.subset_source hm' ⟨z, hz, rfl⟩)).2 hr
  rw [← h.apply_isometry hm'' hz hr, e]
  exact (h.apply_isometry hm (by simpa using hz) h1 q).trans
    (congrArg (C m) (h.apply_isometry hm' hz hr q))

/-- A trivial move acts trivially on the values. -/
theorem eq_one (e : L m = 1) : C m = 1 := by
  obtain ⟨z, hz, hr⟩ := hp.exists_mem_ball_regular
  refine LinearIsometryEquiv.ext fun q => ?_
  obtain ⟨q, rfl⟩ := (G z).surjective q
  rw [← h.apply_isometry hm hz hr, e]
  rfl

/-- **A move which keeps a point with a twisted fibre** and a small local group acts on the
values. -/
theorem exists_ne_of_isTwistedAt {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R)
    (hd : IsDoubleAt I (p z : Cover I X)) (hF : F.IsTwistedAt (proj (p z : Cover I X)))
    (hm1 : L m ≠ 1) (hmz : L m z = z) : ∃ q, C m q ≠ q := by
  classical
  by_contra! h1
  obtain ⟨v, hv⟩ := hF
  obtain ⟨m₁, hm₁, h2⟩ := hp.exists_isometry_eq (a := 1) fun _ _ => rfl
  -- the images of the point are isolated
  obtain ⟨ε, h3, hε⟩ : ∃ ε : ℝ, (∀ n ∈ s, ∀ n' ∈ s, ‖L n z - L n' z‖ < 2 * ε → L n z = L n' z) ∧
      0 < ε := by
    refine (((Finset.eventually_all s).2 fun n _ => (Finset.eventually_all s).2 fun n' _ =>
      ?_).and (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    by_cases e : L n z = L n' z
    · exact .of_forall fun _ _ => e
    · have h3 : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] 0) (𝓝 0) := ((continuous_const.mul
        continuous_id).tendsto' 0 0 (mul_zero 2)).mono_left nhdsWithin_le_nhds
      filter_upwards [h3.eventually (gt_mem_nhds (norm_pos_iff.2 (sub_ne_zero.2 e)))] with ε h4 h5
      exact absurd h5 h4.not_gt
  -- moves with the same image of the point have the same constant map
  have h4 {n n' : Move I X} (hn : n ∈ s) (hn' : n' ∈ s) (e : L n z = L n' z) : C n = C n' := by
    obtain ⟨l, hl, h4⟩ := hp.exists_isometry_eq (a := (L n).trans (L n').symm) fun y hy => by
      rw [← hp.proj_isometry hn' (by simpa using hy), ← hp.proj_isometry hn hy]
      simp
    have h5 : L n = (L l).trans (L n') := by
      rw [h4]
      ext y
      simp
    rw [h.eq_trans hp hn' hl hn h5]
    have h6 : C l = 1 := by
      have h7 : L l z = z := by simp [h4, e]
      rcases hp.eq_of_isDoubleAt hm hl hz hd hmz h7 with h8 | h8 | rfl
      exacts [absurd h8 hm1, h.eq_one hp hl h8, LinearIsometryEquiv.ext h1]
    rw [h6]
    rfl
  let w (y : EuclideanSpace ℝ (Fin n)) : ℍ[ℝ] :=
    if hy : ∃ n ∈ s, ‖y - L n z‖ < ε then C hy.choose (G z v) else 0
  have hw {n : Move I X} (hn : n ∈ s) {y : EuclideanSpace ℝ (Fin _)} (hy : ‖y - L n z‖ < ε) :
      w y = C n (G z v) := by
    have h5 : ∃ n ∈ s, ‖y - L n z‖ < ε := ⟨n, hn, hy⟩
    simp only [w, dif_pos h5]
    rw [h4 h5.choose_spec.1 hn (h3 _ h5.choose_spec.1 _ hn ?_)]
    have h6 := norm_sub_le (y - L n z) (y - L h5.choose z)
    rw [sub_sub_sub_cancel_left] at h6
    linarith [h5.choose_spec.2]
  obtain ⟨f, hf, -⟩ := h.exists_section w 0
  have h5 {y : EuclideanSpace ℝ (Fin _)} (hy : y ∈ ball 0 R) (hyz : ‖y - z‖ < ε) :
      G y (f (proj (p y : Cover I X))) = G z v := by
    have h6 : w y = G z v := by
      rw [hw hm₁ (by rwa [h2]), h.eq_one hp hm₁ h2]
      rfl
    rw [hf y hy fun n hn => ?_, h6]
    rw [h6, hw hn (by rwa [← map_sub, (L n).norm_map])]
  refine hv f ((h.isSmoothAt_iff hz).2 ((contDiffAt_const (c := G z v)).congr_of_eventuallyEq ?_))
    ((G z).injective (h5 hz (by simpa)))
  filter_upwards [isOpen_ball.mem_nhds hz, ball_mem_nhds z hε] with y hy hyz
  exact h5 hy (by rwa [← dist_eq_norm])

end IsLinearFrame

/-- Eigenvectors of two isometries for different signs are orthogonal. -/
private theorem exists_orthonormal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b : V ≃ₗᵢ[ℝ] V} {x y z : V} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hax : a x = x)
    (hbx : b x = -x) (hay : a y = -y) (hby : b y = y) (haz : a z = -z) (hbz : b z = -z) :
    ∃ u : Fin 3 → V, Orthonormal ℝ u ∧ ∀ i,
      a (u i) = (((![1, -1, -1] : Fin 3 → ℤˣ) i : ℤ) : ℝ) • u i ∧
      b (u i) = (((![-1, 1, -1] : Fin 3 → ℤˣ) i : ℤ) : ℝ) • u i := by
  have h1 {c : V ≃ₗᵢ[ℝ] V} {v w : V} (hv : c v = v) (hw : c w = -w) : ⟪v, w⟫ = 0 := by
    have h2 := c.inner_map_map v w
    rw [hv, hw, inner_neg_right] at h2
    linarith
  have h2 {v : V} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  refine ⟨![‖x‖⁻¹ • x, ‖y‖⁻¹ • y, ‖z‖⁻¹ • z], ⟨fun i => ?_, fun i j hij => ?_⟩, fun i => ?_⟩
  · fin_cases i
    exacts [h2 hx, h2 hy, h2 hz]
  · have h3 := h1 hax hay
    have h4 := h1 hax haz
    have h5 := h1 hby hbz
    fin_cases i <;> fin_cases j <;>
      simp_all [inner_smul_left, inner_smul_right, real_inner_comm]
  · fin_cases i <;> simp [hax, hbx, hay, hby, haz, hbz]

section

variable {T : MetricFrame I X 3} {k : T.cover.Index}
  {p : EuclideanSpace ℝ (Fin 3) → T.cover.piece k}
  {r : T.cover.piece k → EuclideanSpace ℝ (Fin 3)}
  {L : Move I X → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
  (hp : IsLinearChart T k p r R θ s L)
  (hd : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) R, z ≠ 0 → IsDoubleAt I (p z : Cover I X))
include hp

omit [I.Boundaryless] in
/-- Vectors can be moved into the ball. -/
private theorem exists_smul_mem {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ∃ t : ℝ, t • v ∈ ball 0 R ∧ t • v ≠ 0 := by
  have h3 : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
    have h4 : Continuous fun t : ℝ => t • v := by fun_prop
    exact (h4.tendsto' 0 0 (zero_smul ℝ v)).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, h⟩ := (eventually_mem_nhdsWithin.and
    (h3.eventually (ball_mem_nhds 0 hp.pos))).exists
  exact ⟨t, h, smul_ne_zero (ne_of_gt ht) hv⟩

include hd

/-- Two moves which keep a vector are equal or trivial. -/
private theorem eq_of_apply_eq_self {m m' : Move I X} (hm : m ∈ s) (hm' : m' ∈ s)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) (e : L m v = v) (e' : L m' v = v) :
    L m = 1 ∨ L m' = 1 ∨ m = m' := by
  obtain ⟨t, ht, h0⟩ := exists_smul_mem hp hv
  exact hp.eq_of_isDoubleAt hm hm' ht (hd _ ht h0) (by rw [map_smul, e]) (by rw [map_smul, e'])

/-- The moves are involutions. -/
private theorem apply_apply {m : Move I X} (hm : m ∈ s) (v : EuclideanSpace ℝ (Fin 3)) :
    L m (L m v) = v := by
  obtain ⟨u, hu, h1⟩ := exists_axis (by rw [finrank_euclideanSpace_fin]; decide)
    (hp.det_isometry hm)
  obtain ⟨m', hm', h2⟩ := hp.exists_comp hm hm
  have h3 : L m' = 1 := by
    rcases eq_of_apply_eq_self hp hd hm hm' hu h1 (by simp [h2, h1]) with h3 | h3 | h3
    · rw [h2, h3]; rfl
    · exact h3
    · subst h3
      refine LinearIsometryEquiv.ext fun v => (L m).injective ?_
      exact (congrArg (fun a : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] _ => a v) h2).symm
  exact (congrArg (fun a : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] _ => a v) h2).symm.trans
    (by rw [h3]; rfl)

/-- The moves commute. -/
private theorem apply_comm {m m' : Move I X} (hm : m ∈ s) (hm' : m' ∈ s)
    (v : EuclideanSpace ℝ (Fin 3)) : L m (L m' v) = L m' (L m v) := by
  obtain ⟨l, hl, h1⟩ := hp.exists_comp hm hm'
  have h2 (v) : L l v = L m (L m' v) := by rw [h1]; rfl
  have h3 := apply_apply hp hd hl (L m' (L m v))
  rw [h2, h2, apply_apply hp hd hm', apply_apply hp hd hm] at h3
  exact h3

/-- Other moves change the signs of the vectors which a move keeps. -/
private theorem apply_eq_neg {m m' : Move I X} (hm : m ∈ s) (hm' : m' ∈ s) (h1 : L m ≠ 1)
    (h1' : L m' ≠ 1) (h2 : m ≠ m') {v : EuclideanSpace ℝ (Fin 3)} (hv : L m v = v) :
    L m' v = -v := by
  refine eq_neg_of_add_eq_zero_right (by_contra fun h3 => ?_)
  rcases eq_of_apply_eq_self hp hd hm hm' h3 (by rw [map_add, hv, apply_comm hp hd hm hm', hv])
    (by rw [map_add, apply_apply hp hd hm', add_comm]) with h | h | h
  exacts [h1 h, h1' h, h2 h]

variable {F : QuaternionBundle T} {G : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {C : Move I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : IsLinearFrame F p R s L G C)
  (ht : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) R, z ≠ 0 →
    proj (p z : Cover I X) ∈ singularSet I X → F.IsTwistedAt (proj (p z : Cover I X)))
include h

omit hd in
/-- Composites of moves, in the chart and on the values. -/
private theorem apply_apply_const {m m' : Move I X} (hm : m ∈ s) (hm' : m' ∈ s) : ∃ m'' ∈ s,
    (∀ v, L m'' v = L m (L m' v)) ∧ ∀ q, C m'' q = C m (C m' q) := by
  obtain ⟨l, hl, h1⟩ := hp.exists_comp hm hm'
  exact ⟨l, hl, fun v => by rw [h1]; rfl, fun q => by rw [h.eq_trans hp hm hm' hl h1]; rfl⟩

include ht

/-- The moves act on the values. -/
private theorem exists_const_ne {m : Move I X} (hm : m ∈ s) (h1 : L m ≠ 1) : ∃ q, C m q ≠ q := by
  obtain ⟨u, hu, h2⟩ := exists_axis (by rw [finrank_euclideanSpace_fin]; decide)
    (hp.det_isometry hm)
  obtain ⟨t, h3, h0⟩ := exists_smul_mem hp hu
  have h4 : L m (t • u) = t • u := by rw [map_smul, h2]
  refine h.exists_ne_of_isTwistedAt hp hm h3 (hd _ h3 h0) (ht _ h3 h0
    (proj_mem_singularSet.2 fun W hW hi => ?_)) h1 h4
  obtain ⟨m₁, hm₁, h5⟩ := hp.exists_isometry_eq (a := 1) fun _ _ => rfl
  have h6 : ContinuousAt (fun y => (p y : Cover I X)) (t • u) :=
    (hp.contMDiffAt_val h3).continuousAt
  have h7 : ContinuousAt (fun y => (p (L m y) : Cover I X)) (t • u) :=
    ContinuousAt.comp (g := fun y => (p y : Cover I X)) (by rwa [h4]) (L m).continuous.continuousAt
  obtain ⟨y, ⟨h8, h9⟩, hy, hr⟩ := hp.exists_regular h3
    (inter_mem (h6.preimage_mem_nhds hW) (h7.preimage_mem_nhds (by simpa only [h4] using hW)))
  refine h1 (h5 ▸ congrArg L (hp.eq_of_apply_eq hm hm₁ hy hr ?_))
  rw [h5]
  exact hp.eq_of_val_eq (by simpa using hy) hy (hi h9 h8 (hp.proj_isometry hm hy))

/-- **Coordinates near a vertex**: the moves change the signs of the coordinates, and those of
three units in the fibre in the same way. -/
theorem IsLinearFrame.exists_signs (hs : s.card = 4) :
    ∃ (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (e : Fin 3 → ℍ[ℝ]),
      Orthonormal ℝ e ∧ (∀ i, (e i).re = 0) ∧
      (∀ m ∈ s, ∃ σ : Fin 3 → ℤˣ, ∏ i, σ i = 1 ∧ ∀ i, L m (b i) = ((σ i : ℤ) : ℝ) • b i ∧
        C m (e i) = ((σ i : ℤ) : ℝ) • e i) ∧
      ∀ σ : Fin 3 → ℤˣ, ∏ i, σ i = 1 → ∃ m ∈ s, ∀ i, L m (b i) = ((σ i : ℤ) : ℝ) • b i := by
  classical
  obtain ⟨o, ho, ho1⟩ := hp.exists_isometry_eq (a := 1) fun _ _ => rfl
  have h1 {m : Move I X} (hm : m ∈ s) (hmo : m ≠ o) : L m ≠ 1 := fun e =>
    hmo (hp.eq_of_isometry_eq hm ho (e.trans ho1.symm))
  obtain ⟨a, ha, hao⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) o
  obtain ⟨b, hb, hboa⟩ : ∃ b ∈ s, b ∉ ({o, a} : Finset (Move I X)) :=
    Finset.exists_mem_notMem_of_card_lt_card ((Finset.card_le_two).trans_lt (by omega))
  obtain ⟨hbo, hba⟩ : b ≠ o ∧ b ≠ a := by simpa using hboa
  obtain ⟨c, hc, hcL, hcC⟩ := apply_apply_const hp h ha hb
  have h2 {m : Move I X} (hm : m ∈ s) (q : ℍ[ℝ]) : C m (C m q) = q := by
    obtain ⟨l, hl, h3, h4⟩ := apply_apply_const hp h hm hm
    rw [← h4, h.eq_one hp hl (LinearIsometryEquiv.ext fun v => by
      rw [h3, apply_apply hp hd hm]; rfl)]
    rfl
  have h3 (q : ℍ[ℝ]) : C a (C b q) = C b (C a q) := by
    obtain ⟨l, hl, h3, h4⟩ := apply_apply_const hp h hb ha
    rw [← h4, ← hcC, hp.eq_of_isometry_eq hl hc (LinearIsometryEquiv.ext fun v => by
      rw [h3, hcL, apply_comm hp hd ha hb])]
  have hco : c ≠ o := fun e => hba (hp.eq_of_isometry_eq hb ha (LinearIsometryEquiv.ext fun v =>
    (L a).injective (by rw [← hcL, apply_apply hp hd ha, e, ho1]; rfl)))
  have hca : c ≠ a := fun e => h1 hb hbo (LinearIsometryEquiv.ext fun v =>
    (L a).injective (by rw [← hcL, e]; rfl))
  have hcb : c ≠ b := fun e => h1 ha hao (LinearIsometryEquiv.ext fun v =>
    (L b).injective (by rw [← apply_comm hp hd ha hb, ← hcL, e]; rfl))
  have hs' : s = {o, a, b, c} := by
    refine (Finset.eq_of_subset_of_card_le (fun m hm => ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> assumption
    · rw [hs, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hcb.symm]
        <;> simp [hao.symm, hbo.symm, hco.symm, hba.symm, hca.symm]
  -- the axes
  have h4 {m : Move I X} (hm : m ∈ s) : ∃ v ≠ 0, L m v = v :=
    exists_axis (by rw [finrank_euclideanSpace_fin]; decide) (hp.det_isometry hm)
  obtain ⟨x, hx, hax⟩ := h4 ha
  obtain ⟨y, hy, hby⟩ := h4 hb
  obtain ⟨z, hz, hcz⟩ := h4 hc
  have h5 {m m' : Move I X} (hm : m ∈ s) (hm' : m' ∈ s) (h5 : m ≠ o) (h6 : m' ≠ o) (h7 : m ≠ m')
      {v : EuclideanSpace ℝ (Fin 3)} (hv : L m v = v) : L m' v = -v :=
    apply_eq_neg hp hd hm hm' (h1 hm h5) (h1 hm' h6) h7 hv
  obtain ⟨u, hu, hu'⟩ := exists_orthonormal hx hy hz hax (h5 ha hb hao hbo hba.symm hax)
    (h5 hb ha hbo hao hba hby) hby (h5 hc ha hco hao hca hcz) (h5 hc hb hco hbo hcb hcz)
  -- the units
  have h6 {m : Move I X} (hm : m ∈ s) (hmo : m ≠ o) := exists_const_ne hp hd h ht hm (h1 hm hmo)
  have h7 : ∃ q, C a q ≠ C b q := by
    by_contra! h7
    obtain ⟨q, hq⟩ := h6 hc hco
    exact hq (by rw [hcC, ← h7, h2 ha])
  obtain ⟨x', hx', hax', hbx'⟩ := exists_eigenvector
    (A := (C a).toLinearEquiv.toLinearMap)
    (B := (C b).toLinearEquiv.toLinearMap) (h.map_mul_const hp ha) (h.map_mul_const hp hb) (h2 ha)
    (h2 hb) h3 (h6 hb hbo) h7
  obtain ⟨y', hy', hby', hay'⟩ := exists_eigenvector
    (A := (C b).toLinearEquiv.toLinearMap)
    (B := (C a).toLinearEquiv.toLinearMap) (h.map_mul_const hp hb) (h.map_mul_const hp ha) (h2 hb)
    (h2 ha) (fun q => (h3 q).symm) (h6 ha hao) (h7.imp fun q hq => hq.symm)
  replace hax' : C a x' = x' := hax'
  replace hbx' : C b x' = -x' := hbx'
  replace hay' : C a y' = -y' := hay'
  replace hby' : C b y' = y' := hby'
  obtain ⟨e, he, he'⟩ := exists_orthonormal hx' hy' (mul_ne_zero hx' hy') hax' hbx' hay' hby'
    (by rw [h.map_mul_const hp ha, hax', hay', mul_neg])
    (by rw [h.map_mul_const hp hb, hbx', hby', neg_mul])
  have h8 {m : Move I X} (hm : m ∈ s) {q : ℍ[ℝ]} (hq : C m q = -q) : q.re = 0 := by
    have h9 : C m 1 = 1 := (mul_eq_left₀ (show C m 1 ≠ 0 by simp)).1 (by
      rw [← h.map_mul_const hp hm, mul_one])
    have h10 := (C m).inner_map_map 1 q
    rw [h9, hq, inner_neg_right] at h10
    have h11 : ⟪(1 : ℍ[ℝ]), q⟫ = q.re := by simp [Quaternion.inner_def]
    linarith
  have hu'' : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) ≤ Submodule.span ℝ (Set.range u) := by
    rw [hu.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)]
  refine ⟨.mk hu hu'', e, he, fun i => ?_, fun m hm => ?_, fun σ hσ => ?_⟩
  · fin_cases i
    · exact h8 hb (by simpa using (he' 0).2)
    · exact h8 ha (by simpa using (he' 1).1)
    · exact h8 ha (by simpa using (he' 2).1)
  · simp only [OrthonormalBasis.coe_mk]
    rw [hs'] at hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨1, by simp, fun i => by simp [ho1, h.eq_one hp ho ho1]⟩
    · exact ⟨![1, -1, -1], by decide, fun i => ⟨(hu' i).1, (he' i).1⟩⟩
    · exact ⟨![-1, 1, -1], by decide, fun i => ⟨(hu' i).2, (he' i).2⟩⟩
    · refine ⟨![-1, -1, 1], by decide, fun i => ?_⟩
      rw [hcL, hcC, (hu' i).2, (he' i).2, map_smul, map_smul, (hu' i).1, (he' i).1]
      fin_cases i <;> simp
  · simp only [OrthonormalBasis.coe_mk]
    have h9 : ∀ σ : Fin 3 → ℤˣ, ∏ i, σ i = 1 → σ = 1 ∨ σ = ![1, -1, -1] ∨ σ = ![-1, 1, -1] ∨
        σ = ![-1, -1, 1] := by decide
    rcases h9 σ hσ with rfl | rfl | rfl | rfl
    · exact ⟨o, ho, fun i => by simp [ho1]⟩
    · exact ⟨a, ha, fun i => (hu' i).1⟩
    · exact ⟨b, hb, fun i => (hu' i).2⟩
    · refine ⟨c, hc, fun i => ?_⟩
      rw [hcL, (hu' i).2, map_smul, (hu' i).1]
      fin_cases i <;> simp

end

end FurtherProofs.Orbifold
