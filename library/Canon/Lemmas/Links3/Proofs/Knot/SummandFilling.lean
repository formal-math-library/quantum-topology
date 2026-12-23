import Canon.Lemmas.Kirby.TraceBoundary
import Canon.Lemmas.Links3.Knot.SolidTorusFilling
import Canon.Lemmas.Links3.Proofs.Knot.PatternHomeomorph

/-!
# Summands of a knot exterior are knot exteriors

Let the exterior of a knot in the 3-sphere be cut into a disc with holes times a circle and pieces
that are glued to the tori over the holes, the circle factor running along the meridians.  Each
piece is the exterior of a knot in the 3-sphere again, such that the circle factor runs along its
meridians: by `Published3.exists_filling` what lies outside the piece can be replaced by a solid
torus.

## Main results

* `Published3.Links.CompositeExterior.exists_neighbourhood`: the knot of a piece.
-/

open Metric Set Function Topology
open Knot (neighbourhoodExterior)

noncomputable section

namespace Published3.Links.CompositeExterior

/-- The direction of a complex number. -/
def unitPart (v : ℂ) : Circle := if h : v = 0 then 1 else direction v h

theorem norm_mul_unitPart (v : ℂ) : (‖v‖ : ℂ) * unitPart v = v := by
  rw [unitPart]
  split_ifs with h
  · simp [h]
  · exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))

theorem unitPart_of_norm_eq_one {v : ℂ} (h : ‖v‖ = 1) : (unitPart v : ℂ) = v := by
  simpa [h] using norm_mul_unitPart v

theorem unitPart_mul_coe {r : ℝ} (hr : 0 < r) (w : Circle) : unitPart (r * w) = w := by
  have h := norm_mul_unitPart (r * w)
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le] at h
  exact Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h)

theorem continuousOn_unitPart : ContinuousOn unitPart {v | v ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h (v : {v : ℂ | v ≠ 0}) : unitPart v = direction v v.2 := dif_neg v.2
  refine Continuous.congr (f := fun v : {v : ℂ | v ≠ 0} => direction v v.2) ?_ fun v => (h v).symm
  exact (continuous_subtype_val.div (by fun_prop) fun v =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 v.2)).subtype_mk _

/-- An injective continuous map of an open part of a 3-manifold to the 3-sphere has an open
image. -/
theorem isOpen_range_sphere {N : Type*} [TopologicalSpace N]
    (hN : ∀ p : N, ∃ φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3)), p ∈ φ.source)
    {U : Set N} (hU : IsOpen U) {g : U → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hg : Continuous g) (hi : Injective g) : IsOpen (range g) :=
  (isOpenEmbedding_sphere (fun p => by
    obtain ⟨φ, hφ⟩ := hN p
    exact ⟨φ.subtypeRestr (s := ⟨U, hU⟩) ⟨p⟩, by simpa using hφ⟩) hg hi).isOpen_range

theorem exists_chart_solidTorus (p : Circle × ℂ) :
    ∃ φ : OpenPartialHomeomorph (Circle × ℂ) (EuclideanSpace ℝ (Fin 3)), p ∈ φ.source :=
  TopManifold.exists_chart_prod (k := 1) (m := 2) (TopManifold.exists_chart_circle p.1)
    ⟨Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph, by simp⟩

variable {n : ℕ}

/-- Round holes of which one is in the centre and the others lie in the lower half of the disc. -/
theorem exists_centred_holes (i : Fin n) : ∃ (c : Fin n → ℂ) (r : Fin n → ℝ), (∀ j, 0 < r j) ∧
    (∀ j, dist (c j) 0 + r j < 1) ∧ (∀ j k, j ≠ k → r j + r k < dist (c j) (c k)) ∧
    c i = 0 ∧ r i = 1 / 2 ∧ ∀ p : ℂ, 1 / 2 ≤ ‖p‖ → ‖p‖ ≤ 1 →
      (-(1 / 10) < p.im ∨ ‖p‖ < 11 / 20) → p ∈ roundHoles c r := by
  have hn : (0 : ℝ) < n := cast_pos i
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast i.pos
  let x (j : Fin n) : ℝ := (2 * (j : ℕ) + 1 - n) / (4 * n)
  let a (j : Fin n) : ℂ := ⟨x j, -(7 / 10)⟩
  have hx (j) : |x j| ≤ 1 / 4 := by
    have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
    have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * n), div_le_iff₀ (by positivity), abs_le]
    constructor <;> linarith
  have ha1 (j) : 7 / 10 ≤ ‖a j‖ := by
    have := Complex.abs_im_le_norm (a j)
    rwa [show (a j).im = -(7 / 10) from rfl, abs_neg, abs_of_pos (by norm_num)] at this
  have ha2 (j) : ‖a j‖ ≤ 3 / 4 := by
    have h := Complex.sq_norm (a j)
    rw [Complex.normSq_apply, show (a j).re = x j from rfl, show (a j).im = -(7 / 10) from rfl] at h
    have := abs_le.1 (hx j)
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    nlinarith
  have ha3 (j k) (h : j ≠ k) : 1 / (2 * n) ≤ dist (a j) (a k) := by
    have h1 := Complex.abs_re_le_norm (a j - a k)
    rw [Complex.sub_re, show (a j).re = x j from rfl, show (a k).re = x k from rfl,
      show x j - x k = ((j : ℕ) - (k : ℕ) : ℝ) / (2 * n) by simp only [x]; field_simp; ring,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)] at h1
    have h2 : (1 : ℤ) ≤ |((j : ℕ) : ℤ) - (k : ℕ)| :=
      Int.one_le_abs (sub_ne_zero.2 fun e => h (Fin.ext (by exact_mod_cast e)))
    have h3 : (1 : ℝ) ≤ |((j : ℕ) : ℝ) - (k : ℕ)| := by exact_mod_cast h2
    rw [dist_eq_norm]
    refine le_trans ?_ h1
    gcongr
  have hr : 1 / (8 * (n : ℝ)) ≤ 1 / 8 := by
    gcongr
    linarith
  refine ⟨fun j => if j = i then 0 else a j, fun j => if j = i then 1 / 2 else 1 / (8 * n),
    fun j => ?_, fun j => ?_, fun j k hjk => ?_, if_pos rfl, if_pos rfl, fun p h1 h2 h3 =>
      ⟨mem_closedBall_zero_iff.2 h2, fun h => ?_⟩⟩
  · dsimp only
    split_ifs <;> positivity
  · dsimp only
    split_ifs
    · norm_num
    · rw [dist_zero_right]
      linarith [ha2 j]
  · dsimp only
    split_ifs with e e' e'
    · exact absurd (e.trans e'.symm) hjk
    · rw [dist_zero_left]
      linarith [ha1 k]
    · rw [dist_zero_right]
      linarith [ha1 j]
    · refine lt_of_lt_of_le ?_ (ha3 j k hjk)
      rw [← two_mul, mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    dsimp only at hj
    split_ifs at hj
    · rw [mem_ball_zero_iff] at hj
      linarith
    · rw [mem_ball_iff_norm] at hj
      have h4 := Complex.abs_im_le_norm (p - a j)
      rw [Complex.sub_im, show (a j).im = -(7 / 10) from rfl] at h4
      have h5 := (abs_le.1 (h4.trans (hj.le.trans hr))).2
      have h6 := norm_le_norm_add_norm_sub' (a j) p
      rw [norm_sub_rev] at h6
      rcases h3 with h3 | h3
      · linarith
      · linarith [ha1 j]

variable {ν f : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- What an open solid torus leaves of the 3-sphere is closed and connected. -/
theorem isPreconnected_exterior (hf : IsOpenEmbedding f) :
    IsClosed (neighbourhoodExterior f) ∧ IsPreconnected (neighbourhoodExterior f) := by
  have h1 : IsClosed (neighbourhoodExterior f) :=
    (hf.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) _ _)
  have h2 : neighbourhoodExterior f ∩ f '' (univ ×ˢ closedBall 0 1) =
      range fun p : Circle × Circle => f (p.1, p.2) := by
    ext x
    constructor
    · rintro ⟨hx, p, ⟨-, hp⟩, rfl⟩
      refine ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 ?_⟩), rfl⟩
      exact (mem_closedBall_zero_iff.1 hp).antisymm (not_lt.1 fun h => hx ⟨p, h, rfl⟩)
    · rintro ⟨p, rfl⟩
      refine ⟨fun ⟨q, hq, h⟩ => ?_, _, ⟨trivial, mem_closedBall_zero_iff.2 p.2.norm_coe.le⟩, rfl⟩
      rw [hf.injective h] at hq
      exact (p.2.norm_coe ▸ hq : (1 : ℝ) < 1).false
  refine ⟨h1, isPreconnected_of_finite_closed_cover (ι := Unit)
    (C := fun _ => f '' (univ ×ˢ closedBall 0 1)) h1
    (fun _ => ((isCompact_univ.prod (isCompact_closedBall _ _)).image hf.continuous).isClosed)
    (fun x => ?_) (fun i j h => absurd (Subsingleton.elim i j) h) (fun _ => ?_) fun _ => ?_⟩
  · by_cases hx : x ∈ neighbourhoodExterior f
    · exact .inl hx
    · obtain ⟨p, hp, rfl⟩ := not_not.1 hx
      exact .inr ⟨(), p, ⟨trivial, mem_closedBall_zero_iff.2 (le_of_lt hp)⟩, rfl⟩
  · rw [h2]
    exact isPreconnected_range (hf.continuous.comp (by fun_prop))
  · rw [h2]
    exact range_nonempty _

/-- Maps of three layers of `S¹ × ℂ` that fit together. -/
theorem continuousOn_layers {Y : Type*} [TopologicalSpace Y] {S : Set (Circle × ℂ)}
    {a b c : Circle × ℂ → Y} (ha : Continuous a)
    (hb : ContinuousOn b {p | p ∈ S ∧ 1 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 2}) (hc : ContinuousOn c {p | 2 ≤ ‖p.2‖})
    (hab : ∀ p ∈ S, ‖p.2‖ = 1 → a p = b p) (hbc : ∀ p ∈ S, ‖p.2‖ = 2 → b p = c p) :
    ContinuousOn (fun p => if ‖p.2‖ ≤ 1 then a p else if ‖p.2‖ ≤ 2 then b p else c p) S := by
  have hn : Continuous fun p : Circle × ℂ => ‖p.2‖ := by fun_prop
  have hcl (r : ℝ) : closure {p : Circle × ℂ | ¬‖p.2‖ ≤ r} ⊆ {p | r ≤ ‖p.2‖} :=
    closure_minimal (fun p hp => (not_le.1 hp).le) (isClosed_le continuous_const hn)
  have hfr (r : ℝ) : frontier {p : Circle × ℂ | ‖p.2‖ ≤ r} ⊆ {p | ‖p.2‖ = r} :=
    frontier_le_subset_eq hn continuous_const
  refine ContinuousOn.if (fun p hp => ?_) ha.continuousOn (ContinuousOn.if
    (fun p hp => hbc p hp.1.1 (hfr 2 hp.2)) (hb.mono fun p hp => ⟨hp.1.1, hcl 1 hp.1.2, ?_⟩)
    (hc.mono fun p hp => hcl 2 hp.2))
  · have h := hfr 1 hp.2
    rw [if_pos (h.le.trans one_le_two), hab p hp.1 h]
  · exact closure_minimal (t := {p : Circle × ℂ | ‖p.2‖ ≤ 2}) (fun _ => id)
      (isClosed_le hn continuous_const) hp.2

/-- The outside of a solid torus in `S¹ × ℂ`, as the outside of a smaller one in other
coordinates. -/
def recoordinate (q : Circle × Circle ≃ₜ Circle × Circle) (p : Circle × ℂ) : Circle × ℂ :=
  ((q (p.1, unitPart p.2)).1, ((‖p.2‖ - 1 : ℝ) : ℂ) * (q (p.1, unitPart p.2)).2)

variable (q : Circle × Circle ≃ₜ Circle × Circle)

theorem norm_recoordinate {p : Circle × ℂ} (hp : 1 ≤ ‖p.2‖) :
    ‖(recoordinate q p).2‖ = ‖p.2‖ - 1 := by
  rw [recoordinate, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by linarith)]

theorem continuousOn_recoordinate : ContinuousOn (recoordinate q) {p | 1 ≤ ‖p.2‖} := by
  have h : ContinuousOn (fun p : Circle × ℂ => q (p.1, unitPart p.2)) {p | 1 ≤ ‖p.2‖} :=
    q.continuous.comp_continuousOn (continuousOn_fst.prodMk (continuousOn_unitPart.comp
      continuousOn_snd fun p hp => norm_pos_iff.1 (one_pos.trans_le hp)))
  exact (continuous_fst.comp_continuousOn h).prodMk (ContinuousOn.mul (by fun_prop)
    (continuous_subtype_val.comp_continuousOn (continuous_snd.comp_continuousOn h)))

theorem ext_unitPart {v w : ℂ} (h : ‖v‖ = ‖w‖) (h' : unitPart v = unitPart w) : v = w := by
  rw [← norm_mul_unitPart v, h, h', norm_mul_unitPart]

theorem injOn_recoordinate : InjOn (recoordinate q) {p | 1 < ‖p.2‖} := fun p hp p' hp' h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h3 := congrArg norm h2
  rw [norm_recoordinate q (le_of_lt hp), norm_recoordinate q (le_of_lt hp')] at h3
  have h4 : ‖p.2‖ = ‖p'.2‖ := by linarith
  obtain ⟨h5, h6⟩ := Prod.ext_iff.1 (q.injective (Prod.ext h1 (Circle.ext (mul_left_cancel₀
    (Complex.ofReal_ne_zero.2 (sub_ne_zero.2 (ne_of_gt hp)))
    (h2.trans (by simp only [recoordinate, h4]))))))
  exact Prod.ext h5 (ext_unitPart h4 h6)

/-- **The frame of a piece.**  Let `P` be a plane domain times a circle in the exterior of `ν`, with
the boundary torus of `ν` over the unit circle, and `Q` the exterior of `f`, embedded there such
that it meets the product in the torus over the circle of radius `1/2`.  Then `ν`, a part of the
product and a collar in `Q` together are a piece of a solid torus. -/
theorem exists_frame_map (hν : IsOpenEmbedding ν) (hf : IsOpenEmbedding f) {D : Set ℂ}
    (hD : ∀ p : ℂ, 1 / 2 ≤ ‖p‖ → ‖p‖ ≤ 1 → (-(1 / 10) < p.im ∨ ‖p‖ < 11 / 20) → p ∈ D)
    {P : D × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hP : Continuous P)
    (hPi : Injective P) (hPν : ∀ x, P x ∈ neighbourhoodExterior ν)
    (hPo : ∀ (p : D) (z w : Circle), (p : ℂ) = z → P (p, w) = ν (z, w))
    {Q : neighbourhoodExterior f → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hQ : Continuous Q)
    (hQi : Injective Q) (hQν : ∀ x, Q x ∈ neighbourhoodExterior ν)
    (hPQ : ∀ (p : D) (w : Circle) (x : neighbourhoodExterior f), P (p, w) = Q x ↔
      ∃ z : Circle, (p : ℂ) = (1 / 2 : ℝ) * z ∧ f ((q (z, w)).1, (q (z, w)).2) = x) :
    ∃ Φ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ContinuousOn Φ frame ∧
      InjOn Φ frame ∧ (∀ p ∈ frame, Φ p ∈ range Q ↔ 2 ≤ ‖p.2‖) ∧
      ∀ (p) (x : neighbourhoodExterior f), 2 ≤ ‖p.2‖ → f (recoordinate q p) = x → Φ p = Q x := by
  classical
  let m (p : Circle × ℂ) : ℂ := (((3 - ‖p.2‖) / 2 : ℝ) : ℂ) * p.1
  let P' (x : ℂ × Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    if h : x.1 ∈ D then P (⟨x.1, h⟩, x.2) else ν (1, 0)
  let Q' (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    if h : x ∈ neighbourhoodExterior f then Q ⟨x, h⟩ else x
  have hP' {x : ℂ × Circle} (h : x.1 ∈ D) : P' x = P (⟨x.1, h⟩, x.2) := dif_pos h
  have hQ' {x} (h : x ∈ neighbourhoodExterior f) : Q' x = Q ⟨x, h⟩ := dif_pos h
  let Φ (p : Circle × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    if ‖p.2‖ ≤ 1 then ν p else if ‖p.2‖ ≤ 2 then P' (m p, unitPart p.2) else
      Q' (f (recoordinate q p))
  have hmn {p : Circle × ℂ} (hp : ‖p.2‖ ≤ 2) : ‖m p‖ = (3 - ‖p.2‖) / 2 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hm {p : Circle × ℂ} (hp : p ∈ frame) (h1 : 1 ≤ ‖p.2‖) (h2 : ‖p.2‖ ≤ 2) : m p ∈ D := by
    refine hD _ (by rw [hmn h2]; linarith) (by rw [hmn h2]; linarith) (hp.imp (fun h => ?_)
      fun h => by rw [hmn h2]; linarith)
    rw [Complex.im_ofReal_mul]
    nlinarith
  have hk {p : Circle × ℂ} (hp : 2 ≤ ‖p.2‖) : f (recoordinate q p) ∈ neighbourhoodExterior f := by
    rintro ⟨p', hp', h⟩
    rw [hf.injective h, mem_ofPred_eq, norm_recoordinate q (by linarith)] at hp'
    linarith
  -- the values of `Φ`
  have hΦ1 {p : Circle × ℂ} (h : ‖p.2‖ ≤ 1) : Φ p = ν p := if_pos h
  have hab {p : Circle × ℂ} (hp : p ∈ frame) (h : ‖p.2‖ = 1) : ν p = P' (m p, unitPart p.2) := by
    rw [hP' (hm hp h.ge (by linarith)), hPo _ p.1 _ (by simp only [m, h]; norm_num),
      unitPart_of_norm_eq_one h]
  have hbc {p : Circle × ℂ} (hp : p ∈ frame) (h : ‖p.2‖ = 2) :
      P' (m p, unitPart p.2) = Q' (f (recoordinate q p)) := by
    rw [hP' (hm hp (by linarith) h.le), hQ' (hk h.ge), hPQ]
    refine ⟨p.1, by simp only [m, h]; norm_num, ?_⟩
    simp only [recoordinate, h]
    norm_num
  have hΦ2 {p : Circle × ℂ} (hp : p ∈ frame) (h1 : 1 ≤ ‖p.2‖) (h2 : ‖p.2‖ ≤ 2) :
      Φ p = P (⟨m p, hm hp h1 h2⟩, unitPart p.2) := by
    rw [← hP' (x := (m p, _))]
    rcases h1.eq_or_lt with h | h
    · rw [hΦ1 h.ge, hab hp h.symm]
    · exact (if_neg h.not_ge).trans (if_pos h2)
  have hΦ3 {p : Circle × ℂ} (h2 : 2 ≤ ‖p.2‖) : Φ p = Q ⟨f (recoordinate q p), hk h2⟩ := by
    rw [← hQ']
    rcases h2.eq_or_lt with h | h
    · have hp : p ∈ frame := .inr (by linarith)
      rw [hΦ2 hp (by linarith) h.ge, ← hbc hp h.symm, hP']
    · exact (if_neg (by linarith)).trans (if_neg h.not_ge)
  have hΦν {p : Circle × ℂ} (h : ‖p.2‖ < 1) : Φ p ∉ neighbourhoodExterior ν := fun h' =>
    h' ⟨p, h, (hΦ1 h.le).symm⟩
  have hΦν' {p : Circle × ℂ} (hp : p ∈ frame) (h : 1 ≤ ‖p.2‖) : Φ p ∈ neighbourhoodExterior ν := by
    rcases le_total ‖p.2‖ 2 with h2 | h2
    · exact hΦ2 hp h h2 ▸ hPν _
    · exact hΦ3 h2 ▸ hQν _
  have hX {p : Circle × ℂ} (hp : p ∈ frame) : Φ p ∈ range Q ↔ 2 ≤ ‖p.2‖ := by
    refine ⟨fun ⟨x, hx⟩ => not_lt.1 fun h2 => ?_, fun h2 => ⟨_, (hΦ3 h2).symm⟩⟩
    have h1 : 1 ≤ ‖p.2‖ := not_lt.1 fun h => hΦν h (hx ▸ hQν x)
    rw [hΦ2 hp h1 h2.le, eq_comm, hPQ] at hx
    obtain ⟨z, hz, -⟩ := hx
    have h3 := congrArg norm hz
    rw [hmn h2.le, norm_mul, Circle.norm_coe, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)] at h3
    linarith
  refine ⟨Φ, continuousOn_layers hν.continuous ?_ ?_ (fun p => hab) fun p => hbc,
    fun p hp p' hp' h => ?_, fun p => hX, fun p x h2 hx => ?_⟩
  · have h : ContinuousOn P' (D ×ˢ univ) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact Continuous.congr (by fun_prop) fun x => (hP' x.2.1).symm
    exact h.comp (ContinuousOn.prodMk (by fun_prop) (continuousOn_unitPart.comp continuousOn_snd
      fun p hp => norm_pos_iff.1 (one_pos.trans_le hp.2.1)))
      fun p hp => ⟨hm hp.1 hp.2.1 hp.2.2, trivial⟩
  · have h : ContinuousOn Q' (neighbourhoodExterior f) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hQ.congr fun x => (hQ' x.2).symm
    exact h.comp (hf.continuous.comp_continuousOn ((continuousOn_recoordinate q).mono
      fun p hp => one_le_two.trans (show 2 ≤ ‖p.2‖ from hp))) fun p hp => hk hp
  · rcases lt_or_ge ‖p.2‖ 1 with h1 | h1
    · have h1' : ‖p'.2‖ < 1 := not_le.1 fun h' => hΦν h1 (h ▸ hΦν' hp' h')
      rw [hΦ1 h1.le, hΦ1 h1'.le] at h
      exact hν.injective h
    have h1' : 1 ≤ ‖p'.2‖ := not_lt.1 fun h' => hΦν h' (h ▸ hΦν' hp h1)
    rcases lt_or_ge ‖p.2‖ 2 with h2 | h2
    · have h2' : ‖p'.2‖ < 2 := not_le.1 fun h' => h2.not_ge ((hX hp).1 (h ▸ (hX hp').2 h'))
      rw [hΦ2 hp h1 h2.le, hΦ2 hp' h1' h2'.le] at h
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hPi h)
      have h5 : m p = m p' := congrArg Subtype.val h3
      have h6 := congrArg norm h5
      rw [hmn h2.le, hmn h2'.le] at h6
      have h7 : ‖p.2‖ = ‖p'.2‖ := by linarith
      refine Prod.ext (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ?_)
        (h5.trans (by simp only [m, h7])))) (ext_unitPart h7 h4)
      linarith
    · have h2' : 2 ≤ ‖p'.2‖ := (hX hp').1 (h ▸ (hX hp).2 h2)
      rw [hΦ3 h2, hΦ3 h2'] at h
      exact injOn_recoordinate q (one_lt_two.trans_le h2) (one_lt_two.trans_le h2')
        (hf.injective (congrArg Subtype.val (hQi h)))
  · exact (hΦ3 h2).trans (congrArg Q (Subtype.ext hx))

/-- The circle in one of its two directions. -/
def signedCircle (s : ℤˣ) : Circle ≃ₜ Circle :=
  have h (z : Circle) : (z ^ (s : ℤ)) ^ (s : ℤ) = z := by
    rw [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  { toFun z := z ^ (s : ℤ)
    invFun z := z ^ (s : ℤ)
    left_inv := h
    right_inv := h
    continuous_toFun := continuous_zpow _
    continuous_invFun := continuous_zpow _ }

/-- **The knot of a piece.**  Let `P` be a disc with holes times a circle in the exterior of `ν`,
with the boundary torus of `ν` over the outer circle, and `Q` the exterior of `f`, embedded there
such that it meets the product in the torus over the `i`-th hole, in some coordinates `q`.  Then the
piece `Q` is the exterior of a solid torus of the sphere with these coordinates. -/
theorem exists_neighbourhood (hν : IsOpenEmbedding ν) (hf : IsOpenEmbedding f) {i : Fin n}
    {P : discWithHoles n × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hP : Continuous P)
    (hPi : Injective P) (hPν : ∀ x, P x ∈ neighbourhoodExterior ν)
    (hPo : ∀ (p : discWithHoles n) (z w : Circle), (p : ℂ) = z → P (p, w) = ν (z, w))
    {Q : neighbourhoodExterior f → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hQ : Continuous Q)
    (hQi : Injective Q) (hQν : ∀ x, Q x ∈ neighbourhoodExterior ν)
    (hPQ : ∀ (p : discWithHoles n) (w : Circle) (x : neighbourhoodExterior f), P (p, w) = Q x ↔
      ∃ z : Circle, n * (p : ℂ) = (i : ℕ) + z / 4 ∧ f ((q (z, w)).1, (q (z, w)).2) = x) :
    ∃ μ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, IsOpenEmbedding μ ∧
      neighbourhoodExterior μ = range Q ∧ ∀ (z w : Circle) (x : neighbourhoodExterior f),
        f ((q (z, w)).1, (q (z, w)).2) = x → Q x = μ (z, w) := by
  obtain ⟨c, r, hr, hin, hd, hci, hri, hcr⟩ := exists_centred_holes i
  obtain ⟨H, s, hH, hHi⟩ := exists_homeomorph_roundHoles c r hr hin hd
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (cast_pos i).ne'
  have hss (z : Circle) : (z ^ (s i : ℤ)) ^ (s i : ℤ) = z := (signedCircle (s i)).symm_apply_apply z
  have hz (z : Circle) : ‖(1 / 2 : ℝ) * (z : ℂ)‖ = 1 / 2 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
    norm_num
  have hw (z : Circle) : (1 / 2 : ℝ) * (z : ℂ) = c i + r i * z := by rw [hci, hri, zero_add]
  let q' := ((signedCircle (s i)).prodCongr (.refl _)).trans q
  have hq (z w : Circle) : q' (z ^ (s i : ℤ), w) = q (z, w) := congrArg (fun z => q (z, w)) (hss z)
  obtain ⟨Φ, hΦ, hΦi, hΦQ, hΦ2⟩ := exists_frame_map q' hν hf hcr
    (P := fun x => P (H x.1, x.2)) (by fun_prop)
    (fun x y h => Prod.ext (H.injective (Prod.ext_iff.1 (hPi h)).1) (Prod.ext_iff.1 (hPi h)).2)
    (fun x => hPν _) (fun p z w h => hPo _ z w (hH p z h)) hQ hQi hQν fun p w x => by
      rw [hPQ]
      constructor
      · rintro ⟨z, hzp, hzx⟩
        refine ⟨z ^ (s i : ℤ), ?_, ?_⟩
        · have h1 := hHi i ⟨_, hcr _ (hz _).ge (by rw [hz]; norm_num)
            (.inr (by rw [hz]; norm_num))⟩ _ (hw (z ^ (s i : ℤ)))
          rw [hss, ← hzp] at h1
          exact (congrArg Subtype.val (H.injective (Subtype.ext (mul_left_cancel₀ hn h1)))).symm
        · rw [hq, hzx]
      · rintro ⟨z, hzp, hzx⟩
        exact ⟨z ^ (s i : ℤ), hHi i p z (hzp.trans (hw z)), hzx⟩
  have hcl := isPreconnected_exterior hf
  have : PreconnectedSpace (neighbourhoodExterior f) := isPreconnected_iff_preconnectedSpace.1 hcl.2
  have : CompactSpace (neighbourhoodExterior f) := isCompact_iff_compactSpace.1 hcl.1.isCompact
  have h2 (w : Circle) : ‖((2 : ℝ) : ℂ) * w‖ = 2 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_two]
  have hQΦ (z w : Circle) (x : neighbourhoodExterior f) (h : f ((q (z, w)).1, (q (z, w)).2) = x) :
      Q x = Φ (z ^ (s i : ℤ), (2 : ℝ) * w) := by
    refine (hΦ2 _ x (h2 w).ge ?_).symm
    rw [← h, recoordinate, unitPart_mul_coe two_pos, hq, h2]
    norm_num
  obtain ⟨μ, hμ, hμΦ, hμQ⟩ := exists_filling hΦ hΦi (isCompact_range hQ).isClosed
    (isPreconnected_range hQ) hΦQ fun x hx => by
      obtain ⟨⟨x, hx⟩, rfl⟩ := hx
      by_cases h : x ∈ f '' (univ ×ˢ closedBall 0 1)
      · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := h
        have hp1 : ‖p.2‖ = 1 := (mem_closedBall_zero_iff.1 hp).antisymm
          (not_lt.1 fun h => hx ⟨p, h, rfl⟩)
        have hfr : {p : Circle × ℂ | 39 / 20 < ‖p.2‖} ⊆ frame := fun p hp =>
          .inr (lt_trans (by norm_num) hp)
        have h3 := isOpen_range_sphere exists_chart_solidTorus
          (isOpen_lt continuous_const (by fun_prop)) (continuousOn_iff_continuous_domRestrict.1
            (hΦ.mono hfr)) (injOn_iff_injective.1 (hΦi.mono hfr))
        rw [range_domRestrict] at h3
        let w : Circle := ⟨p.2, mem_sphere_zero_iff_norm.2 hp1⟩
        refine Filter.mem_of_superset (h3.mem_nhds ⟨_, ?_, (hQΦ (q.symm (p.1, w)).1
          (q.symm (p.1, w)).2 _ ?_).symm⟩) subset_union_right
        · rw [mem_ofPred_eq, h2]
          norm_num
        · rw [Prod.mk.eta, q.apply_symm_apply]
      · have hU : IsOpen (f '' (univ ×ˢ closedBall 0 1))ᶜ := ((isCompact_univ.prod
          (isCompact_closedBall _ _)).image hf.continuous).isClosed.isOpen_compl
        have hUf : (f '' (univ ×ˢ closedBall 0 1))ᶜ ⊆ neighbourhoodExterior f :=
          compl_subset_compl.2 (image_mono fun p hp =>
            ⟨trivial, mem_closedBall_zero_iff.2 (le_of_lt hp)⟩)
        refine Filter.mem_of_superset ((isOpen_range_sphere (fun p => ⟨chartAt _ p,
          mem_chart_source _ p⟩) hU (g := fun y => Q (inclusion hUf y)) (by fun_prop)
          (hQi.comp (inclusion_injective hUf))).mem_nhds ⟨⟨x, h⟩, rfl⟩) (subset_union_of_subset_left
            (range_subset_iff.2 fun y => mem_range_self _) _)
  let T : Circle × ℂ ≃ₜ Circle × ℂ := (signedCircle (s i)).prodCongr
    (Homeomorph.mulLeft₀ ((2 : ℝ) : ℂ) (Complex.ofReal_ne_zero.2 two_ne_zero))
  have hT : {p : Circle × ℂ | ‖p.2‖ < 1} = T ⁻¹' {p | ‖p.2‖ < 2} := by
    ext p
    change ‖p.2‖ < 1 ↔ ‖((2 : ℝ) : ℂ) * p.2‖ < 2
    rw [norm_mul, Complex.norm_real, Real.norm_two]
    constructor <;> intro h <;> linarith
  refine ⟨μ ∘ T, hμ.comp T.isOpenEmbedding, ?_,
    fun z w x h => (hQΦ z w x h).trans (hμΦ _ (h2 w).ge).symm⟩
  rw [← hμQ, neighbourhoodExterior, image_comp, hT, image_preimage_eq _ T.surjective]

end Published3.Links.CompositeExterior
