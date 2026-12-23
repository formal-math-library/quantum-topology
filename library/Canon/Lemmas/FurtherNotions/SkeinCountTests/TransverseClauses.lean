/-
Maps of the disc to ℂ³ that turn about an axis, and the conditions of transversality to `ℝ³`.
-/
import Canon.Lemmas.SkeinCount.DiscModel
import Canon.Lemmas.SkeinCount.FlatBrane

/-!
# Transversality to the flat brane in coordinates

The flat brane `ℝ³` with its field and its chain in coordinates, and the conditions of
transversality for the maps `z ↦ (x - i a y, y + i a x, i b)` of the disc, where `a` and `b` are
functions of `|z|²`, and for those obtained from them by a cyclic permutation of the coordinates.
No curves are used, only maps.

## Main definitions

* `FurtherNotions.SkeinCountTests.spunMap`: the maps.

## Main results

* `FurtherNotions.SkeinCountTests.surjective_sumDeriv_iff`: transversality to the chain.
* `FurtherNotions.SkeinCountTests.mapsTo_spunMap_iff`, `form_spunMap`, `linearIndependent_spunMap_iff`,
  `notMem_range_spunMap`, `surjective_spunMap_iff`: the conditions for the maps of the disc.
-/

noncomputable section

open Complex Set Module SkeinsOnBranes SkeinsOnBranes.Disc
open Canon.Models.CayleyDisc
open scoped Manifold ContDiff

namespace FurtherNotions.SkeinCountTests

/-- The coordinates `(y₁, y₂)`, which vanish on the chain of the flat brane. -/
def imPair : (Fin 3 → ℂ) →ₗ[ℝ] ℝ × ℝ :=
  (Complex.imLm.comp (LinearMap.proj 0)).prod (Complex.imLm.comp (LinearMap.proj 1))

/-- The flat brane is where the imaginary parts vanish. -/
theorem mem_range_flat {z : Fin 3 → ℂ} :
    z ∈ range (Flat.brane.map 0) ↔ ∀ k, (z k).im = 0 :=
  ⟨fun ⟨_, h⟩ _ => h ▸ Complex.ofReal_im _, fun h => ⟨WithLp.toLp 2 fun k => (z k).re,
    funext fun k => Complex.ext rfl (h k).symm⟩⟩

/-- The field of the flat brane. -/
theorem mfderiv_field_flat (m : EuclideanSpace ℝ (Fin 3)) :
    (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (Flat.brane.map 0) m
      (Flat.brane.vectorField 0 m)) = ![0, 0, 1] := by
  show mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) Flat.real m Flat.field = _
  rw [mfderiv_eq_fderiv, Flat.real.fderiv]
  exact funext fun k => (Flat.real_apply _ k).trans (by fin_cases k <;> simp [Flat.field])

/-- The chain lies where `y₁ = y₂ = 0`. -/
theorem exists_halfLinear_iff {z : Fin 3 → ℂ} {e : ℝ} (he : e ≠ 0) :
    (∃ ν, Flat.halfLinear e ν = z) ↔ imPair z = 0 := by
  constructor
  · rintro ⟨ν, rfl⟩
    rw [Flat.halfLinear_apply]
    exact Prod.ext (by simp [imPair]) (by simp [imPair])
  · intro h
    obtain ⟨h0, h1⟩ := Prod.ext_iff.1 h
    refine ⟨WithLp.toLp 2 ![(z 2).im / e, (z 0).re, (z 1).re, (z 2).re], ?_⟩
    rw [Flat.halfLinear_apply]
    funext k
    fin_cases k
    · exact Complex.ext rfl h0.symm
    · exact Complex.ext rfl h1.symm
    · apply Complex.ext <;> simp [he]

/-- The points of the chain are those with `y₁ = y₂ = 0`. -/
theorem exists_chainMap_iff {z : Fin 3 → ℂ} : (∃ w, z = Flat.chainMap w) ↔ imPair z = 0 := by
  constructor
  · rintro ⟨v | v, rfl⟩
    · exact (exists_halfLinear_iff one_ne_zero).1 ⟨v.1, rfl⟩
    · exact (exists_halfLinear_iff (by norm_num : (-1 : ℝ) ≠ 0)).1 ⟨v.1, rfl⟩
  · intro h
    rcases le_total 0 (z 2).im with h2 | h2
    · obtain ⟨ν, hν⟩ := (exists_halfLinear_iff one_ne_zero).2 h
      refine ⟨Sum.inl ⟨ν, ?_⟩, hν.symm⟩
      rw [← hν, Flat.halfLinear_apply] at h2
      simpa using h2
    · obtain ⟨ν, hν⟩ := (exists_halfLinear_iff (by norm_num : (-1 : ℝ) ≠ 0)).2 h
      refine ⟨Sum.inr ⟨ν, ?_⟩, hν.symm⟩
      rw [← hν, Flat.halfLinear_apply] at h2
      simpa using h2

/-- A surface is transverse to the chain if `(y₁, y₂)` has a surjective differential on it. -/
theorem surjective_sumDeriv_iff {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] (f : S → Fin 3 → ℂ) (p : S) (w : Flat.Chain) :
    Function.Surjective (Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) f Flat.chainMap p w) ↔
      Function.Surjective fun v => imPair (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) f p v) := by
  obtain ⟨e, he, hd⟩ : ∃ e : ℝ, e ≠ 0 ∧ ∀ ν, mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) Flat.chainMap w ν =
      Flat.halfLinear e ν := by
    rcases w with v | v
    · exact ⟨1, one_ne_zero, Flat.mfderiv_chainMap_inl v⟩
    · exact ⟨-1, by norm_num, Flat.mfderiv_chainMap_inr v⟩
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin 3 → ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) f p
  have hs : ∀ v ν, Manifold.sumDeriv (𝓡∂ 2) (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) f Flat.chainMap p w (v, ν) =
      D v + Flat.halfLinear e ν := fun v ν => congrArg (D v + ·) (hd ν)
  constructor
  · intro h b
    obtain ⟨⟨v, ν⟩, hv⟩ := h ![⟨0, b.1⟩, ⟨0, b.2⟩, 0]
    refine ⟨v, (add_zero _).symm.trans ?_⟩
    rw [← (exists_halfLinear_iff he).1 ⟨ν, rfl⟩]
    exact (map_add imPair (D v) _).symm.trans (congrArg imPair ((hs v ν).symm.trans hv))
  · intro h z
    obtain ⟨v, hv⟩ := h (imPair z)
    obtain ⟨ν, hν⟩ := (exists_halfLinear_iff (z := z - D v) he).2
      (by rw [map_sub, sub_eq_zero]; exact hv.symm)
    exact ⟨(v, ν), (hs v ν).trans (by rw [hν, add_sub_cancel])⟩

/-- A map of the plane to the plane is onto if its determinant is not zero. -/
theorem surjective_imPair_iff (D : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin 3 → ℂ) :
    (Function.Surjective fun v => imPair (D v)) ↔
      (D (EuclideanSpace.single 1 1) 0).im * (D (EuclideanSpace.single 0 1) 1).im ≠
        (D (EuclideanSpace.single 0 1) 0).im * (D (EuclideanSpace.single 1 1) 1).im := by
  have hv : ∀ v : EuclideanSpace ℝ (Fin 2), v = v 0 • EuclideanSpace.single 0 1 +
      v 1 • EuclideanSpace.single 1 1 := fun v => by
    ext k
    fin_cases k <;> simp
  set A := D (EuclideanSpace.single 0 1)
  set B := D (EuclideanSpace.single 1 1)
  have hD : ∀ v, imPair (D v) = (v 0 * (A 0).im + v 1 * (B 0).im,
      v 0 * (A 1).im + v 1 * (B 1).im) := fun v => by
    conv_lhs => rw [hv v, map_add, map_smul, map_smul]
    simp [imPair, A, B]
  simp only [hD]
  constructor
  · intro h h0
    obtain ⟨v, hv⟩ := h (1, 0)
    obtain ⟨w, hw⟩ := h (0, 1)
    simp only [Prod.mk.injEq] at hv hw
    have h1 : (v 0 * w 1 - v 1 * w 0) * ((A 0).im * (B 1).im - (B 0).im * (A 1).im) = 1 := by
      linear_combination (w 0 * (A 1).im + w 1 * (B 1).im) * hv.1 -
        (w 0 * (A 0).im + w 1 * (B 0).im) * hv.2 + hw.2
    rw [← h0, sub_self, mul_zero] at h1
    exact zero_ne_one h1
  · intro h w
    have h' : (A 0).im * (B 1).im - (B 0).im * (A 1).im ≠ 0 := fun e => h (sub_eq_zero.1 e).symm
    refine ⟨WithLp.toLp 2 ![(w.1 * (B 1).im - w.2 * (B 0).im) /
      ((A 0).im * (B 1).im - (B 0).im * (A 1).im), (w.2 * (A 0).im - w.1 * (A 1).im) /
        ((A 0).im * (B 1).im - (B 0).im * (A 1).im)], ?_⟩
    refine Prod.ext ?_ ?_ <;>
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_mul_eq_mul_div, ← add_div]
      rw [div_eq_iff h']
      ring

variable {a b : ℝ → ℝ} {j : Fin 3} {p : Surface}

/-- The map `z ↦ (x - i a y, y + i a x, i b)` of the plane, with `a` and `b` functions of `|z|²`. -/
def spun (a b : ℝ → ℝ) (z : ℂ) : Fin 3 → ℂ :=
  ![⟨z.re, -(a (normSq z) * z.im)⟩, ⟨z.im, a (normSq z) * z.re⟩, ⟨0, b (normSq z)⟩]

/-- The same map of the disc, with the coordinates permuted cyclically. -/
def spunMap (a b : ℝ → ℝ) (j : Fin 3) (p : Surface) : Fin 3 → ℂ :=
  fun k => spun a b (val p) (k + j)

/-- The map of the plane is smooth. -/
theorem contDiff_spun (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (spun a b) := by
  have hr : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have hi : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  have hn : ContDiff ℝ ∞ fun z : ℂ => normSq z := (hr.mul hr).add (hi.mul hi)
  have mk : ∀ {f g : ℂ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun z => (⟨f z, g z⟩ : ℂ) := fun hf hg =>
    Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · exact mk hr ((ha.comp hn).mul hi).neg
  · exact mk hi ((ha.comp hn).mul hr)
  · exact mk contDiff_const (hb.comp hn)

/-- So is the map with permuted coordinates. -/
theorem contDiff_spun_add (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (j : Fin 3) :
    ContDiff ℝ ∞ fun z k => spun a b z (k + j) :=
  contDiff_pi.2 fun k => contDiff_pi.1 (contDiff_spun ha hb) (k + j)

/-- The derivative of the map of the plane. -/
theorem fderiv_spun (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (z h : ℂ) :
    fderiv ℝ (spun a b) z h =
      ![⟨h.re, -(deriv a (normSq z) * (2 * dot z h) * z.im + a (normSq z) * h.im)⟩,
        ⟨h.im, deriv a (normSq z) * (2 * dot z h) * z.re + a (normSq z) * h.re⟩,
        ⟨0, deriv b (normSq z) * (2 * dot z h)⟩] := by
  have h1 : HasFDerivAt (spun a b) (fderiv ℝ (spun a b) z) z :=
    ((contDiff_spun ha hb).differentiable (by simp) z).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => z + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add z
  have h3 : HasDerivAt (fun t : ℝ => spun a b (z + t • h)) (fderiv ℝ (spun a b) z h) 0 :=
    h1.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)
  have hx : HasDerivAt (fun t : ℝ => (z + t • h).re) h.re 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h.re).const_add z.re
  have hy : HasDerivAt (fun t : ℝ => (z + t • h).im) h.im 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const h.im).const_add z.im
  have hn : HasDerivAt (fun t : ℝ => normSq (z + t • h)) (2 * dot z h) 0 := by
    refine ((hx.mul hx).add (hy.mul hy)).congr_deriv ?_
    simp [dot]
    ring
  have h0 : normSq (z + (0 : ℝ) • h) = normSq z := by simp
  have hc : ∀ {g : ℝ → ℝ}, ContDiff ℝ ∞ g →
      HasDerivAt (fun t : ℝ => g (normSq (z + t • h))) (deriv g (normSq z) * (2 * dot z h)) 0 :=
    fun {g} hg => HasDerivAt.comp (h₂ := g) (0 : ℝ)
      (h0.symm ▸ (hg.differentiable (by simp) (normSq z)).hasDerivAt) hn
  have mk : ∀ {f g : ℝ → ℝ} {f' g' : ℝ}, HasDerivAt f f' 0 → HasDerivAt g g' 0 →
      HasDerivAt (fun t => (⟨f t, g t⟩ : ℂ)) ⟨f', g'⟩ 0 := fun hf hg =>
    Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hf.prodMk hg)
  refine h3.unique (hasDerivAt_pi.2 fun k => ?_)
  fin_cases k
  · exact (mk hx ((hc ha).mul hy).neg).congr_deriv (by simp)
  · exact (mk hy ((hc ha).mul hx)).congr_deriv (by simp)
  · exact mk (hasDerivAt_const 0 0) (hc hb)

/-- The derivative of the map of the disc. -/
theorem mfderiv_spunMap (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (j : Fin 3) (p : Surface)
    (v : EuclideanSpace ℝ (Fin 2)) (k : Fin 3) :
    (show Fin 3 → ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (spunMap a b j) p v) k =
      fderiv ℝ (spun a b) (val p) (scale (index p) (val p) * planeEquiv v) (k + j) := by
  let σ : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (k + j)
  have h := ((σ.hasFDerivAt (x := spun a b (val p))).comp (val p)
    ((contDiff_spun ha hb).differentiable (by simp) (val p)).hasFDerivAt).hasMFDerivAt.comp p
      ((contMDiff_val.mdifferentiable (by simp)) p).hasMFDerivAt
  refine (congrFun (DFunLike.congr_fun h.mfderiv v) k).trans ?_
  show fderiv ℝ (spun a b) (val p) (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) val p v) (k + j) = _
  rw [mfderiv_val]

/-- The boundary of the disc goes to the flat brane if `a` and `b` vanish at one. -/
theorem mapsTo_spunMap_iff :
    MapsTo (spunMap a b j) ((𝓡∂ 2).boundary Surface) (range (Flat.brane.map 0)) ↔
      a 1 = 0 ∧ b 1 = 0 := by
  have hn : ∀ {p}, p ∈ (𝓡∂ 2).boundary Surface → normSq (val p) = 1 := fun {p} hp => by
    rw [← Complex.sq_norm, (mem_boundary_iff p).1 hp, one_pow]
  constructor
  · intro h
    have hp : pole true ∈ (𝓡∂ 2).boundary Surface :=
      (mem_boundary_iff _).2 ((congrArg norm (val_pole true)).trans (norm_centre true))
    have h0 : ∀ k, (spun a b 1 k).im = 0 := fun k => by
      simpa [spunMap, val_pole, centre] using mem_range_flat.1 (h hp) (k - j)
    exact ⟨by simpa [spun] using h0 1, by simpa [spun] using h0 2⟩
  · rintro ⟨ha, hb⟩ p hp
    refine mem_range_flat.2 fun k => ?_
    have h0 : ∀ k, (spun a b (val p) k).im = 0 := fun k => by
      fin_cases k <;> simp [spun, hn hp, ha, hb]
    exact h0 (k + j)

/-- The boundary of the disc goes to the unit circle. -/
theorem spunMap_boundary (ha : a 1 = 0) (hb : b 1 = 0) (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    spunMap a b 0 p = Flat.real !₂[(val p).re, (val p).im, 0] := by
  have hn : normSq (val p) = 1 := by rw [← Complex.sq_norm, (mem_boundary_iff p).1 hp, one_pow]
  funext k
  fin_cases k <;> apply Complex.ext <;> simp [spunMap, spun, hn, ha, hb, Flat.real_apply]

/-- The derivative along the boundary. -/
theorem mfderiv_spunMap_along (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (j : Fin 3)
    (h1 : a 1 = 0) (hp : p ∈ (𝓡∂ 2).boundary Surface) (k : Fin 3) :
    (show Fin 3 → ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (spunMap a b j) p
      (EuclideanSpace.single 1 (1 : ℝ))) k =
        ((stretch p * ![-(val p).im, (val p).re, 0] (k + j) : ℝ) : ℂ) := by
  have hn : normSq (val p) = 1 := by rw [← Complex.sq_norm, (mem_boundary_iff p).1 hp, one_pow]
  rw [mfderiv_spunMap ha hb, planeEquiv_single_one, mul_one,
    scale_boundary _ ((mem_boundary_iff p).1 hp), fderiv_spun ha hb, hn, h1]
  rw [show ‖centre (index p) - val p‖ ^ 2 / 2 = stretch p from rfl]
  have hd : dot (val p) ((stretch p : ℂ) * (Complex.I * val p)) = 0 := by
    simp [dot]
    ring
  rw [hd]
  generalize k + j = i
  fin_cases i <;> apply Complex.ext <;> simp

/-- The derivative into the disc. -/
theorem mfderiv_spunMap_into (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (j : Fin 3)
    (h1 : a 1 = 0) (hp : p ∈ (𝓡∂ 2).boundary Surface) (k : Fin 3) :
    ((show Fin 3 → ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (spunMap a b j) p
      (EuclideanSpace.single 0 (1 : ℝ))) k).im = -2 * stretch p *
        ![-(deriv a 1 * (val p).im), deriv a 1 * (val p).re, deriv b 1] (k + j) := by
  have hn : normSq (val p) = 1 := by rw [← Complex.sq_norm, (mem_boundary_iff p).1 hp, one_pow]
  rw [mfderiv_spunMap ha hb, planeEquiv_single_zero,
    scale_boundary _ ((mem_boundary_iff p).1 hp), fderiv_spun ha hb, hn, h1]
  rw [show ‖centre (index p) - val p‖ ^ 2 / 2 = stretch p from rfl]
  have hd : dot (val p) ((stretch p : ℂ) * (Complex.I * val p) * Complex.I) = -stretch p := by
    have h2 := sq_add_sq hp
    simp [dot]
    linear_combination -stretch p * h2
  rw [hd]
  generalize k + j = i
  fin_cases i <;> simp <;> ring

/-- The area spanned along the boundary. -/
theorem form_spunMap (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (j : Fin 3)
    (h1 : a 1 = 0) (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    Flat.form ![(show Fin 3 → ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (spunMap a b j) p
        (EuclideanSpace.single 1 (1 : ℝ))),
      (show Fin 3 → ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (spunMap a b j) p
        (EuclideanSpace.single 0 (1 : ℝ)))] = 2 * stretch p ^ 2 * -deriv a 1 := by
  rw [Flat.form_apply]
  simp_rw [mfderiv_spunMap_along ha hb j h1 hp, mfderiv_spunMap_into ha hb j h1 hp,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  refine (Equiv.sum_comp (Equiv.addRight j) fun i => stretch p * ![-(val p).im, (val p).re, 0] i *
    (-2 * stretch p * ![-(deriv a 1 * (val p).im), deriv a 1 * (val p).re, deriv b 1] i)).trans ?_
  have h2 := sq_add_sq hp
  simp [Fin.sum_univ_three]
  linear_combination -2 * stretch p ^ 2 * deriv a 1 * h2

/-- It is positive if `a` decreases at one. -/
theorem form_spunMap_pos (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (j : Fin 3)
    (h1 : a 1 = 0) (h2 : deriv a 1 < 0) (hp : p ∈ (𝓡∂ 2).boundary Surface) :
    0 < Flat.form ![(show Fin 3 → ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (spunMap a b j) p
        (EuclideanSpace.single 1 (1 : ℝ))),
      (show Fin 3 → ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (spunMap a b j) p
        (EuclideanSpace.single 0 (1 : ℝ)))] := by
  rw [form_spunMap ha hb j h1 hp]
  exact mul_pos (mul_pos two_pos (pow_pos (stretch_pos p) 2)) (neg_pos.2 h2)

/-- The boundary is nowhere parallel to the third axis if the coordinates are not permuted. -/
theorem linearIndependent_spunMap_iff (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (j : Fin 3)
    (h1 : a 1 = 0) : (∀ p ∈ (𝓡∂ 2).boundary Surface, LinearIndependent ℝ
      ![(show Fin 3 → ℂ from mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (spunMap a b j) p
        (EuclideanSpace.single 1 (1 : ℝ))), ![0, 0, 1]]) ↔ j = 0 := by
  constructor
  · intro h
    have key : ∀ p ∈ (𝓡∂ 2).boundary Surface, ∀ c : ℝ,
        (∀ k, ![-(val p).im, (val p).re, 0] (k + j) = (![0, 0, c] : Fin 3 → ℝ) k) → False := by
      intro p hp c hc
      refine one_ne_zero (LinearIndependent.pair_iff.1 (h p hp) 1 (-(stretch p * c))
        (funext fun k => ?_)).1
      refine (congrArg (fun x => (1 : ℝ) • x + -(stretch p * c) • (![0, 0, 1] : Fin 3 → ℂ) k)
        (mfderiv_spunMap_along ha hb j h1 hp k)).trans ?_
      rw [hc]
      fin_cases k <;> simp
    fin_cases j
    · rfl
    · refine (key ⟨I, mem_closedBall_zero_iff.2 norm_I.le⟩ ((mem_boundary_iff _).2 norm_I) (-1)
        fun k => ?_).elim
      have h0 : val ⟨I, mem_closedBall_zero_iff.2 norm_I.le⟩ = I := rfl
      rw [h0]
      fin_cases k <;> simp
    · refine (key (pole true) ((mem_boundary_iff _).2
        ((congrArg norm (val_pole true)).trans (norm_centre true))) 1 fun k => ?_).elim
      rw [val_pole]
      fin_cases k <;> simp [centre]
  · rintro rfl p hp
    rw [LinearIndependent.pair_iff]
    intro r s h
    have hk : ∀ k, r * (stretch p * ![-(val p).im, (val p).re, 0] k) +
        s * (![0, 0, 1] : Fin 3 → ℝ) k = 0 := fun k => by
      have e := (congrArg (r • · + s • (![0, 0, 1] : Fin 3 → ℂ) k)
        (mfderiv_spunMap_along ha hb 0 h1 hp k)).symm.trans (congrFun h k)
      have e' := congrArg Complex.re e
      fin_cases k <;> simpa using e'
    have hs := (stretch_pos p).ne'
    have h2 := sq_add_sq hp
    refine ⟨by_contra fun hr => ?_, by simpa using hk 2⟩
    have e0 : (val p).im = 0 := by simpa [hr, hs] using hk 0
    have e1 : (val p).re = 0 := by simpa [hr, hs] using hk 1
    simp [e0, e1] at h2

/-- Inside, the disc is nowhere on the flat brane. -/
theorem notMem_range_spunMap (h0 : b 0 ≠ 0) (h1 : ∀ r ∈ Ioo (0 : ℝ) 1, a r ≠ 0)
    (hp : p ∈ (𝓡∂ 2).interior Surface) : spunMap a b j p ∉ range (Flat.brane.map 0) := by
  intro h
  have h2 : ∀ k, (spun a b (val p) k).im = 0 := fun k => by
    simpa [spunMap] using mem_range_flat.1 h (k - j)
  have hlt : normSq (val p) < 1 := (normSq_apply _).trans_lt (by nlinarith [norm_lt_one hp])
  rcases eq_or_ne (val p) 0 with h3 | h3
  · exact h0 (by simpa [spun, h3] using h2 2)
  · have ha := h1 _ ⟨normSq_pos.2 h3, hlt⟩
    refine h3 (Complex.ext ?_ ?_)
    · simpa [spun, ha] using h2 1
    · simpa [spun, ha] using h2 0

/-- The interior of the disc is transverse to the chain if `a` has no zero below one. -/
theorem surjective_spunMap_iff (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    (∀ p ∈ (𝓡∂ 2).interior Surface, imPair (spunMap a b 0 p) = 0 → Function.Surjective fun v =>
      imPair (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (spunMap a b 0) p v)) ↔
        ∀ r ∈ Ico (0 : ℝ) 1, a r ≠ 0 := by
  have hd : ∀ p v, imPair (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (spunMap a b 0) p v) =
      imPair (fderiv ℝ (spun a b) (val p) (scale (index p) (val p) * planeEquiv v)) := fun p v =>
    Prod.ext (congrArg im (mfderiv_spunMap ha hb 0 p v 0))
      (congrArg im (mfderiv_spunMap ha hb 0 p v 1))
  constructor
  · intro h r hr h0
    have hn : ‖(√r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg r), Real.sqrt_lt' one_pos]
      simpa using hr.2
    let p : Surface := ⟨√r, mem_closedBall_zero_iff.2 hn.le⟩
    have hp : p ∈ (𝓡∂ 2).interior Surface := by
      rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff, mem_boundary_iff]
      exact hn.ne
    have hr' : normSq (val p) = r := by
      show normSq (√r : ℂ) = r
      rw [normSq_ofReal, Real.mul_self_sqrt hr.1]
    have hi : (val p).im = 0 := Complex.ofReal_im _
    obtain ⟨v, hv⟩ := h p hp (by simp [imPair, spunMap, spun, hr', h0]) (1, 0)
    have hv' := (hd p v).symm.trans hv
    rw [fderiv_spun ha hb, hr', h0, hi] at hv'
    simpa [imPair] using congrArg Prod.fst hv'
  · intro h p hp h0 w
    have hlt : normSq (val p) < 1 := (normSq_apply _).trans_lt (by nlinarith [norm_lt_one hp])
    have ha' := h _ ⟨normSq_nonneg _, hlt⟩
    have e0 := congrArg Prod.fst h0
    have e1 := congrArg Prod.snd h0
    simp [imPair, spunMap, spun, ha'] at e0 e1
    have hz : val p = 0 := Complex.ext e1 e0
    have hs : scale (index p) (val p) ≠ 0 := by
      rw [hz, scale]
      have := centre_ne_zero (index p)
      simp [this]
    have ha0 : a 0 ≠ 0 := h 0 ⟨le_rfl, one_pos⟩
    refine ⟨planeEquiv.symm (⟨w.2 / a 0, -(w.1 / a 0)⟩ / scale (index p) (val p)),
      (hd p _).trans ?_⟩
    rw [ContinuousLinearEquiv.apply_symm_apply, mul_div_cancel₀ _ hs, fderiv_spun ha hb, hz]
    refine Prod.ext ?_ ?_ <;> simp [imPair] <;> field_simp

end FurtherNotions.SkeinCountTests
