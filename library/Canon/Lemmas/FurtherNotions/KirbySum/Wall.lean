/-
Two embeddings of space with disjoint images, on the two sides of a wall.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Heights

/-!
# The two sides of a wall

The picture of a relative 2-handlebody built on `M_{s,t}` is put to the left of a wall, and another
picture to the right of it.  Below, the wall stands to the right of the `s` handles on the floor;
above, it stands to the right of the `t` handles on the ceiling.  Both pictures are compressed to
the height `1`.

## Main definitions

* `FurtherNotions.KirbySum.IsPositiveEmbedding`: embeddings of space that preserve the orientation.
* `FurtherNotions.KirbySum.wall`: the place of the wall.
* `FurtherNotions.KirbySum.putLeft`, `FurtherNotions.KirbySum.putRight`: the two embeddings.

## Main results

* `FurtherNotions.KirbySum.isPositiveEmbedding_putLeft`,
  `FurtherNotions.KirbySum.isPositiveEmbedding_putRight`
* `FurtherNotions.KirbySum.putLeft_ne_putRight`: the images are disjoint.
-/

open Set Function Topology
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbySum

open RelativeHandlebody

/-- A smooth function that rises from `0` to `1` between the heights `1 / 4` and `3 / 4`. -/
def rise (z : ℝ) : ℝ :=
  Real.smoothTransition (2 * z - 1 / 2)

/-- Up to the height `1 / 4` the function `rise` is `0`. -/
theorem rise_of_le {z : ℝ} (hz : z ≤ 1 / 4) : rise z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- From the height `3 / 4` on the function `rise` is `1`. -/
theorem rise_of_ge {z : ℝ} (hz : 3 / 4 ≤ z) : rise z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The function `rise` is smooth. -/
theorem contDiff_rise : ContDiff ℝ ∞ rise :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The function `rise` does not decrease. -/
theorem monotone_rise : Monotone rise := fun x y h =>
  Real.smoothTransition.monotone (by linarith)

/-- The slab of height `1` is stretched to the slab of height `h`, by translations near the floor
and near the ceiling. -/
def stretch (h z : ℝ) : ℝ :=
  z + (h - 1) * rise z

/-- The change of heights `stretch h` is smooth. -/
theorem contDiff_stretch (h : ℝ) : ContDiff ℝ ∞ (stretch h) :=
  contDiff_id.add (contDiff_const.mul contDiff_rise)

/-- Up to `1 / 4` the heights are not changed. -/
theorem stretch_of_le (h : ℝ) {z : ℝ} (hz : z ≤ 1 / 4) : stretch h z = z := by
  rw [stretch, rise_of_le hz, mul_zero, add_zero]

/-- From `3 / 4` on the heights are translated by `h - 1`. -/
theorem stretch_of_ge (h : ℝ) {z : ℝ} (hz : 3 / 4 ≤ z) : stretch h z = z + (h - 1) := by
  rw [stretch, rise_of_ge hz, mul_one]

/-- For `1 ≤ h` the new height has a positive derivative. -/
theorem deriv_stretch_pos {h : ℝ} (hh : 1 ≤ h) (z : ℝ) : 0 < deriv (stretch h) z := by
  have e : deriv (stretch h) z = 1 + (h - 1) * deriv rise z :=
    ((hasDerivAt_id' z).fun_add
      ((contDiff_rise.differentiable (by simp) z).hasDerivAt.const_mul (h - 1))).deriv
  rw [e]
  linarith [mul_nonneg (sub_nonneg.2 hh) (monotone_rise.deriv_nonneg (x := z))]

/-- The slab of height `h` is compressed to the slab of height `1`. -/
def compress (h : ℝ) : ℝ → ℝ :=
  invFun (stretch h)

/-- For `1 ≤ h` the function `compress h` is smooth and inverse to `stretch h`. -/
theorem contDiff_compress {h : ℝ} (hh : 1 ≤ h) : ContDiff ℝ ∞ (compress h) ∧
    LeftInverse (compress h) (stretch h) ∧ RightInverse (compress h) (stretch h) := by
  obtain ⟨g, hg, hl, hr⟩ := exists_contDiff_inverse (contDiff_stretch h) (deriv_stretch_pos hh)
    (surjective_of_ends (contDiff_stretch h).continuous (a := 1 / 4) (b := 3 / 4)
      (fun z => stretch_of_le h) fun z => stretch_of_ge h)
  have e : compress h = g := (leftInverse_invFun hl.injective).eq_rightInverse hr
  rw [e]
  exact ⟨hg, hl, hr⟩

/-- For `1 ≤ h` the compressed height has a positive derivative. -/
theorem deriv_compress_pos {h : ℝ} (hh : 1 ≤ h) (y : ℝ) : 0 < deriv (compress h) y := by
  obtain ⟨hg, -, hr⟩ := contDiff_compress hh
  have hd := (((contDiff_stretch h).differentiable (by simp) (compress h y)).hasDerivAt).comp y
    (hg.differentiable (by simp) y).hasDerivAt
  rw [show stretch h ∘ compress h = id from funext hr] at hd
  exact (pos_iff_pos_of_mul_pos (by rw [hd.unique (hasDerivAt_id y)]; exact one_pos)).1
    (deriv_stretch_pos hh (compress h y))

/-- Up to `1 / 4` the heights are not compressed. -/
theorem compress_of_le {h : ℝ} (hh : 1 ≤ h) {z : ℝ} (hz : z ≤ 1 / 4) : compress h z = z := by
  conv_lhs => rw [← stretch_of_le h hz]
  exact (contDiff_compress hh).2.1 z

/-- From `h - 1 / 4` on the heights are translated by `1 - h`. -/
theorem compress_of_ge {h : ℝ} (hh : 1 ≤ h) {z : ℝ} (hz : h - 1 / 4 ≤ z) :
    compress h z = z - (h - 1) := by
  have e := stretch_of_ge h (z := z - (h - 1)) (by linarith)
  rw [sub_add_cancel] at e
  conv_lhs => rw [← e]
  exact (contDiff_compress hh).2.1 _

/-- The inner heights of the slab of height `h` become inner heights of the slab of height `1`. -/
theorem compress_mem_Ioo {h : ℝ} (hh : 1 ≤ h) {z : ℝ} (hz : z ∈ Ioo 0 h) :
    compress h z ∈ Ioo 0 1 := by
  have hm : StrictMono (compress h) := strictMono_of_deriv_pos (deriv_compress_pos hh)
  have h0 := hm hz.1
  have h1 := hm hz.2
  rw [compress_of_le hh (by norm_num)] at h0
  rw [compress_of_ge hh (z := h) (by linarith), sub_sub_cancel] at h1
  exact ⟨h0, h1⟩

/-- A smooth increasing function with positive values which is the identity from `1 / 4` on. -/
def squeeze (x : ℝ) : ℝ :=
  (1 - Real.smoothTransition (8 * x - 1)) * (Real.exp x / 16) +
    Real.smoothTransition (8 * x - 1) * x

/-- From `1 / 4` on the function `squeeze` is the identity. -/
theorem squeeze_of_ge {x : ℝ} (hx : 1 / 4 ≤ x) : squeeze x = x := by
  rw [squeeze, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Up to `1 / 8` the function `squeeze` is a multiple of the exponential function. -/
theorem squeeze_of_le {x : ℝ} (hx : x ≤ 1 / 8) : squeeze x = Real.exp x / 16 := by
  rw [squeeze, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The function `squeeze` is smooth. -/
theorem contDiff_squeeze : ContDiff ℝ ∞ squeeze := by
  have h : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition (8 * x - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact ((contDiff_const.sub h).mul (Real.contDiff_exp.div_const 16)).add (h.mul contDiff_id)

/-- The function `squeeze` has positive values. -/
theorem squeeze_pos (x : ℝ) : 0 < squeeze x := by
  rcases le_total x (1 / 8) with hx | hx
  · rw [squeeze_of_le hx]
    positivity
  · have h0 := Real.smoothTransition.nonneg (8 * x - 1)
    have h1 := Real.smoothTransition.le_one (8 * x - 1)
    have h2 := Real.exp_pos x
    rw [squeeze]
    rcases h0.eq_or_lt with h0 | h0
    · rw [← h0]
      linarith
    · have := mul_pos h0 (by linarith : 0 < x)
      have := mul_nonneg (sub_nonneg.2 h1) (by linarith : 0 ≤ Real.exp x / 16)
      linarith

/-- The function `squeeze` has a positive derivative. -/
theorem deriv_squeeze_pos (x : ℝ) : 0 < deriv squeeze x := by
  rcases lt_or_ge x (1 / 8) with hx | hx
  · have e : squeeze =ᶠ[𝓝 x] fun y => Real.exp y / 16 := by
      filter_upwards [Iio_mem_nhds hx] with y hy using squeeze_of_le (le_of_lt hy)
    rw [e.deriv_eq, ((Real.hasDerivAt_exp x).div_const 16).deriv]
    positivity
  rcases lt_or_ge (1 / 4) x with hx' | hx'
  · have e : squeeze =ᶠ[𝓝 x] id := by
      filter_upwards [Ioi_mem_nhds hx'] with y hy using squeeze_of_ge (le_of_lt hy)
    rw [e.deriv_eq, deriv_id]
    exact one_pos
  set θ := fun y : ℝ => Real.smoothTransition (8 * y - 1)
  have hθ : HasDerivAt θ (deriv θ x) x := ((Real.smoothTransition.contDiff (n := 1)).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)).differentiable (by simp) x |>.hasDerivAt
  have h0 : 0 ≤ deriv θ x := Monotone.deriv_nonneg fun a b h =>
    Real.smoothTransition.monotone (by linarith)
  have h1 : 0 ≤ θ x := Real.smoothTransition.nonneg _
  have h2 : θ x ≤ 1 := Real.smoothTransition.le_one _
  have h3 : Real.exp x ≤ 2 := by
    refine (Real.exp_bound_div_one_sub_of_interval (by linarith) (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have e := (((hasDerivAt_const x 1).fun_sub hθ).fun_mul
    ((Real.hasDerivAt_exp x).div_const 16)).fun_add (hθ.fun_mul (hasDerivAt_id' x))
  have e' : deriv squeeze x = _ := e.deriv
  rw [e']
  have h4 := Real.exp_pos x
  have h5 := mul_nonneg h0 (by linarith : 0 ≤ x - Real.exp x / 16)
  rcases h1.eq_or_lt with h1 | h1
  · rw [← h1] at *
    linarith
  · have := mul_nonneg (sub_nonneg.2 h2) (by linarith : 0 ≤ Real.exp x / 16)
    linarith

/-- The map of space that changes the heights by `k` and, in the plane of the new height `z`, the
first coordinates by `f z`. -/
def warp (f : ℝ → ℝ → ℝ) (k : ℝ → ℝ) (p : Space) : Space :=
  !₂[f (k (p 2)) (p 0), p 1, k (p 2)]

section Warp

variable {f : ℝ → ℝ → ℝ} {k : ℝ → ℝ}

/-- If both changes of coordinates are smooth, then so is the map of space. -/
theorem contDiff_warp (hf : ContDiff ℝ ∞ fun q : ℝ × ℝ => f q.1 q.2) (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (warp f k) := by
  have hp : ∀ i, ContDiff ℝ ∞ fun p : Space => p i := contDiff_euclidean.1 contDiff_id
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact hf.comp ((hk.comp (hp 2)).prodMk (hp 0))
  · exact hp 1
  · exact hk.comp (hp 2)

/-- If both changes of coordinates are injective, then so is the map of space. -/
theorem injective_warp (hf : ∀ z, Injective (f z)) (hk : Injective k) : Injective (warp f k) := by
  intro p q h
  have h0 : warp f k p 0 = warp f k q 0 := congrArg (fun r : Space => r 0) h
  have h1 : warp f k p 1 = warp f k q 1 := congrArg (fun r : Space => r 1) h
  have h2 : warp f k p 2 = warp f k q 2 := congrArg (fun r : Space => r 2) h
  have h2 : p 2 = q 2 := hk h2
  have h0 : f (k (p 2)) (p 0) = f (k (q 2)) (q 0) := h0
  rw [h2] at h0
  ext i
  fin_cases i
  exacts [hf _ h0, h1, h2]

/-- If both changes of coordinates have positive derivatives, then the map of space preserves the
orientation. -/
theorem det_fderiv_warp_pos (hf : ContDiff ℝ ∞ fun q : ℝ × ℝ => f q.1 q.2)
    (hf' : ∀ z x, 0 < deriv (f z) x) (hk : ContDiff ℝ ∞ k) (hk' : ∀ z, 0 < deriv k z) (p : Space) :
    0 < (fderiv ℝ (warp f k) p).det := by
  have hg : DifferentiableAt ℝ (warp f k) p := (contDiff_warp hf hk).differentiable (by simp) p
  have key : ∀ i j {g : ℝ → ℝ} {x c : ℝ}, HasDerivAt g c x →
      (∀ t, warp f k (p + t • EuclideanSpace.single j 1) i = g (x + t)) →
        fderiv ℝ (warp f k) p (EuclideanSpace.single j 1) i = c := fun i j g x c h e => by
    have h1 : HasDerivAt (fun t : ℝ => p + t • EuclideanSpace.single j (1 : ℝ))
        (EuclideanSpace.single j 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add p
    have h2 := ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp p
      hg.hasFDerivAt).comp_hasDerivAt_of_eq 0 h1 (by simp)
    have h3 : HasDerivAt (fun t => g (x + t)) c 0 := by
      simpa using HasDerivAt.comp_const_add x 0 (by simpa using h)
    exact h2.unique (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall e))
  have h00 := key 0 0 (x := p 0) (((hf.comp (contDiff_const.prodMk contDiff_id)).differentiable
    (by simp) (p 0)).hasDerivAt (f := f (k (p 2)))) fun t => by simp [warp]
  have h10 := key 1 0 (hasDerivAt_const (0 : ℝ) (p 1)) fun t => by simp [warp]
  have h20 := key 2 0 (hasDerivAt_const (0 : ℝ) (k (p 2))) fun t => by simp [warp]
  have h01 := key 0 1 (hasDerivAt_const (0 : ℝ) (f (k (p 2)) (p 0))) fun t => by simp [warp]
  have h11 := key 1 1 (hasDerivAt_id (p 1)) fun t => by simp [warp]
  have h21 := key 2 1 (hasDerivAt_const (0 : ℝ) (k (p 2))) fun t => by simp [warp]
  have h12 := key 1 2 (hasDerivAt_const (0 : ℝ) (p 1)) fun t => by simp [warp]
  have h22 := key 2 2 (hk.differentiable (by simp) (p 2)).hasDerivAt fun t => by simp [warp]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, h00, h10, h20, h01, h11, h21, h12, h22, hf', hk']

end Warp

/-- The map `g` is a smooth embedding of space in itself that preserves the orientation. -/
structure IsPositiveEmbedding (g : Space → Space) : Prop where
  contDiff : ContDiff ℝ ∞ g
  injective : Injective g
  det_pos : ∀ p, 0 < (fderiv ℝ g p).det

/-- The derivatives of an embedding that preserves the orientation are injective. -/
theorem IsPositiveEmbedding.injective_fderiv {g : Space → Space} (hg : IsPositiveEmbedding g)
    (p : Space) : Injective (fderiv ℝ g p) :=
  ((fderiv ℝ g p).toContinuousLinearEquivOfDetNeZero (hg.det_pos p).ne').injective

/-- If both changes of coordinates are smooth with positive derivatives, then the map of space is an
embedding that preserves the orientation. -/
theorem isPositiveEmbedding_warp {f : ℝ → ℝ → ℝ} {k : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ fun q : ℝ × ℝ => f q.1 q.2) (hf' : ∀ z x, 0 < deriv (f z) x)
    (hk : ContDiff ℝ ∞ k) (hk' : ∀ z, 0 < deriv k z) : IsPositiveEmbedding (warp f k) :=
  ⟨contDiff_warp hf hk, injective_warp (fun z => (strictMono_of_deriv_pos (hf' z)).injective)
    (strictMono_of_deriv_pos hk').injective, det_fderiv_warp_pos hf hf' hk hk'⟩

/-- The attaching maps `F`, carried by the map `g` of space. -/
def mapFeet (g : Space → Space) (F : Set AttachingMap) : Set AttachingMap :=
  (fun φ b v => g (φ b v)) '' F

/-- An embedding that preserves the orientation carries feet of 1-handles to feet of 1-handles. -/
theorem IsPositiveEmbedding.isFeet_mapFeet {g : Space → Space} (hg : IsPositiveEmbedding g)
    {F : Set AttachingMap} (h : IsFeet F) : IsFeet (mapFeet g F) := by
  have hd : ∀ φ ∈ F, ∀ b v, (fderiv ℝ (fun v => g (φ b v)) v).det =
      (fderiv ℝ g (φ b v)).det * (fderiv ℝ (φ b) v).det := fun φ hφ b v => by
    rw [← comp_def g, fderiv_comp v (hg.contDiff.differentiable (by simp) _)
      ((h.contDiff φ hφ b).differentiable (by simp) v)]
    exact LinearMap.det_comp _ _
  exact
    { finite := h.finite.image _
      contDiff := by
        rintro _ ⟨φ, hφ, rfl⟩ b
        exact hg.contDiff.comp (h.contDiff φ hφ b)
      injective := by
        rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩ b c v hv w hw e
        obtain ⟨rfl, h1, h2⟩ := h.injective φ hφ ψ hψ b c v hv w hw (hg.injective e)
        exact ⟨rfl, h1, h2⟩
      det_false_pos := by
        rintro _ ⟨φ, hφ, rfl⟩ v hv
        rw [hd φ hφ]
        exact mul_pos (hg.det_pos _) (h.det_false_pos φ hφ v hv)
      det_true_neg := by
        rintro _ ⟨φ, hφ, rfl⟩ v hv
        rw [hd φ hφ]
        exact mul_neg_of_pos_of_neg (hg.det_pos _) (h.det_true_neg φ hφ v hv) }

/-! ### The two sides of the wall -/

/-- The first coordinate at the height `z` of the wall to the right of a picture with `s` handles on
the floor and `t` handles on the ceiling. -/
def wall (s t : ℕ) (z : ℝ) : ℝ :=
  2 * s + 2 * (t - s) * rise z

/-- The place of the wall depends smoothly on the height. -/
theorem contDiff_wall (s t : ℕ) : ContDiff ℝ ∞ (wall s t) :=
  contDiff_const.add (contDiff_const.mul contDiff_rise)

/-- Up to the height `1 / 4` the wall stands to the right of the `s` handles on the floor. -/
theorem wall_of_le (s t : ℕ) {z : ℝ} (hz : z ≤ 1 / 4) : wall s t z = 2 * s := by
  rw [wall, rise_of_le hz, mul_zero, add_zero]

/-- From the height `3 / 4` on the wall stands to the right of the `t` handles on the ceiling. -/
theorem wall_of_ge (s t : ℕ) {z : ℝ} (hz : 3 / 4 ≤ z) : wall s t z = 2 * t := by
  rw [wall, rise_of_ge hz]
  ring

/-- Space with a slab of height `h` is put to the left of the wall, the slab into the slab of height
`1`. -/
def putLeft (s t : ℕ) (h : ℝ) : Space → Space :=
  warp (fun z x => wall s t z - squeeze (wall s t z - x)) (compress h)

/-- Space with a slab of height `h` is put to the right of the wall, the slab into the slab of
height `1`. -/
def putRight (s t : ℕ) (h : ℝ) : Space → Space :=
  warp (fun z x => wall s t z + squeeze x) (compress h)

variable {s t : ℕ} {h : ℝ}

/-- The map to the left side of the wall is an embedding that preserves the orientation. -/
theorem isPositiveEmbedding_putLeft (s t : ℕ) (hh : 1 ≤ h) :
    IsPositiveEmbedding (putLeft s t h) := by
  have hw : ContDiff ℝ ∞ fun q : ℝ × ℝ => wall s t q.1 := (contDiff_wall s t).comp contDiff_fst
  refine isPositiveEmbedding_warp (hw.sub (contDiff_squeeze.comp (hw.sub contDiff_snd)))
    (fun z x => ?_) (contDiff_compress hh).1 (deriv_compress_pos hh)
  have e := ((contDiff_squeeze.differentiable (by simp) (wall s t z - x)).hasDerivAt.comp x
    ((hasDerivAt_id' x).const_sub (wall s t z))).const_sub (wall s t z)
  have e' : 0 < -(deriv squeeze (wall s t z - x) * -1) := by
    linarith [deriv_squeeze_pos (wall s t z - x)]
  exact e'.trans_eq e.deriv.symm

/-- The map to the right side of the wall is an embedding that preserves the orientation. -/
theorem isPositiveEmbedding_putRight (s t : ℕ) (hh : 1 ≤ h) :
    IsPositiveEmbedding (putRight s t h) := by
  have hw : ContDiff ℝ ∞ fun q : ℝ × ℝ => wall s t q.1 := (contDiff_wall s t).comp contDiff_fst
  refine isPositiveEmbedding_warp (hw.add (contDiff_squeeze.comp contDiff_snd))
    (fun z x => ?_) (contDiff_compress hh).1 (deriv_compress_pos hh)
  rw [deriv_const_add]
  exact deriv_squeeze_pos x

/-- The points put to the left lie to the left of the wall. -/
theorem putLeft_apply_zero_lt (p : Space) : putLeft s t h p 0 < wall s t (putLeft s t h p 2) :=
  sub_lt_self _ (squeeze_pos _)

/-- The points put to the right lie to the right of the wall. -/
theorem lt_putRight_apply_zero (p : Space) : wall s t (putRight s t h p 2) < putRight s t h p 0 :=
  lt_add_of_pos_right _ (squeeze_pos _)

/-- The two sides of the wall are disjoint. -/
theorem putLeft_ne_putRight {h' : ℝ} (p q : Space) : putLeft s t h p ≠ putRight s t h' q := fun e =>
  ((putLeft_apply_zero_lt (s := s) (t := t) (h := h) p).trans_eq (by rw [e])).asymm
    ((lt_putRight_apply_zero q).trans_eq (by rw [e]))

end FurtherNotions.KirbySum

end
