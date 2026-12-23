/-
A congruence family of disjoint hemispheres in hyperbolic 3-space and the region above them.
-/
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.HalfSpaceRegions
import Canon.Lemmas.Hyperbolic.PicardVolume
import Canon.Lemmas.Hyperbolic.TetrahedronVolume
import Canon.Lemmas.MeasureTheory.DisjointTranslates

/-!
# Hemispheres of a congruence family

A triple `(a, b, c)` with integers `a`, `c` and a Gaussian integer `b` gives the Hermitian form
`a (|z|² + t²) + 2 Re (z conj b) + c` on hyperbolic 3-space. If `a c - |b|² = -1` and `a ≠ 0` it
vanishes on the hemisphere of centre `- b / a` and radius `1 / |a|`. The hemispheres of the triples
congruent to `(1, 0, -1)` modulo `5` are pairwise disjoint, as twice the polar form of two such
triples is congruent to `-2` modulo `5`, so never of absolute value less than `2`. The region
above all of them is closed, convex, bounded by whole planes, and contains the horoball `1 ≤ t`.
The principal congruence subgroup of level `5` of the Picard group permutes the forms, and an
element of it maps the region onto itself or onto a region with which it shares a null set. So the
orbit space of the region by its stabiliser has finite volume, though the region has not.

## Main definitions

* `Hyperbolic.CongruenceSpheres.domain`: the region above the hemispheres.
* `Hyperbolic.CongruenceSpheres.levelFive`: the congruence group of level `5`, as isometries.
* `Hyperbolic.CongruenceSpheres.stabilizer`: its elements that map the region to itself.

## Main results

* `Hyperbolic.CongruenceSpheres.exists_isometry_of_mem_frontier`: through every frontier point
  there is a plane inside the frontier.
* `Hyperbolic.CongruenceSpheres.exists_volume_bound`: a finite bound for the volume of the
  measurable parts of the region that are disjoint from their translates by the stabiliser.
* `Hyperbolic.CongruenceSpheres.volume_domain`: the region has infinite volume.
-/

open Matrix Complex Set MeasureTheory
open scoped ComplexConjugate Pointwise

noncomputable section

namespace Hyperbolic.CongruenceSpheres

open UpperHalfSpace

/-! ### Forms -/

/-- The triples `(a, b, c)` of determinant `-1` congruent to `(1, 0, -1)` modulo `5`. -/
def family : Set (ℤ × GaussianInt × ℤ) :=
  {x | (x.1 : ZMod 5) = 1 ∧ (x.2.1.re : ZMod 5) = 0 ∧ (x.2.1.im : ZMod 5) = 0 ∧
    (x.2.2 : ZMod 5) = -1 ∧ x.1 * x.2.2 - x.2.1.norm = -1}

/-- The Hermitian form of a triple at a point of the upper half-space. -/
def form (x : ℤ × GaussianInt × ℤ) (p : UpperHalfSpace) : ℝ :=
  x.1 * (normSq p.z + p.t ^ 2) + 2 * (conj (x.2.1 : ℂ) * p.z).re + x.2.2

/-- The region above the hemispheres of the family. -/
def domain : Set UpperHalfSpace :=
  {p | ∀ x ∈ family, 0 ≤ (x.1 : ℝ) * form x p}

/-- The first entry of a triple of the family is not zero. -/
theorem fst_ne_zero {x : ℤ × GaussianInt × ℤ} (hx : x ∈ family) : x.1 ≠ 0 := by
  intro h
  have h1 := hx.1
  rw [h, Int.cast_zero] at h1
  exact absurd h1 (by decide)

/-- The form times its first entry is `|a z + b|² + a² t² - 1`. -/
theorem mul_form {x : ℤ × GaussianInt × ℤ} (hx : x ∈ family) (p : UpperHalfSpace) :
    (x.1 : ℝ) * form x p =
      normSq ((x.1 : ℂ) * p.z + (x.2.1 : ℂ)) + (x.1 : ℝ) ^ 2 * p.t ^ 2 - 1 := by
  have h : (x.1 : ℝ) * x.2.2 - ((x.2.1.re : ℝ) * x.2.1.re + (x.2.1.im : ℝ) * x.2.1.im) = -1 := by
    have h1 := congrArg (fun n : ℤ => (n : ℝ)) hx.2.2.2.2
    simp only [Zsqrtd.norm_def] at h1
    push_cast at h1
    linarith
  simp only [form, normSq_apply, mul_re, mul_im, add_re, add_im, conj_re, conj_im, intCast_re,
    intCast_im, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
  linear_combination h

/-- A form is continuous. -/
theorem continuous_form (x : ℤ × GaussianInt × ℤ) : Continuous (form x) := by
  have hz : Continuous fun p : UpperHalfSpace => p.z := continuous_fst_coord
  have ht : Continuous fun p : UpperHalfSpace => p.t := continuous_snd_coord
  unfold form
  fun_prop

/-- Two forms of the family that vanish at one point are equal. -/
theorem eq_of_form_eq_zero {x y : ℤ × GaussianInt × ℤ} (hx : x ∈ family) (hy : y ∈ family)
    {p : UpperHalfSpace} (hxp : form x p = 0) (hyp : form y p = 0) : x = y := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨a', b', c'⟩ := y
  have e1 := mul_form hx p
  have e2 := mul_form hy p
  rw [hxp, mul_zero] at e1
  rw [hyp, mul_zero] at e2
  simp only [form, normSq_apply, mul_re, conj_re, conj_im, ← GaussianInt.intCast_re,
    ← GaussianInt.intCast_im] at hxp hyp
  simp only [normSq_apply, mul_re, mul_im, add_re, add_im, intCast_re, intCast_im,
    ← GaussianInt.intCast_re, ← GaussianInt.intCast_im] at e1 e2
  obtain ⟨ha, hbr, hbi, hc, hd⟩ := hx
  obtain ⟨ha', hbr', hbi', hc', hd'⟩ := hy
  simp only at ha hbr hbi hc hd ha' hbr' hbi' hc' hd'
  set m : ℤ := a' * c + a * c' - 2 * (b.re * b'.re + b.im * b'.im) with hm
  have hmR : (m : ℝ) = a' * c + a * c' - 2 * (b.re * b'.re + b.im * b'.im) := by
    rw [hm]
    push_cast
    ring
  set u₁ : ℝ := a * p.z.re + b.re with hu₁
  set u₂ : ℝ := a * p.z.im + b.im with hu₂
  set v₁ : ℝ := a' * p.z.re + b'.re with hv₁
  set v₂ : ℝ := a' * p.z.im + b'.im with hv₂
  have hsub : (u₁ - v₁) ^ 2 + (u₂ - v₂) ^ 2 + ((a : ℝ) - a') ^ 2 * p.t ^ 2 = 2 + m := by
    rw [hmR]
    simp only [hu₁, hu₂, hv₁, hv₂]
    linear_combination -e1 - e2 - (a' : ℝ) * hxp - (a : ℝ) * hyp
  have hadd : (u₁ + v₁) ^ 2 + (u₂ + v₂) ^ 2 + ((a : ℝ) + a') ^ 2 * p.t ^ 2 = 2 - m := by
    rw [hmR]
    simp only [hu₁, hu₂, hv₁, hv₂]
    linear_combination -e1 - e2 + (a' : ℝ) * hxp + (a : ℝ) * hyp
  have h1 : -2 ≤ m := by
    have : (-2 : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  have h2 : m ≤ 2 := by
    have : (m : ℝ) ≤ 2 := by nlinarith
    exact_mod_cast this
  have h5 : (5 : ℤ) ∣ m + 2 := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 ?_
    rw [hm]
    push_cast
    rw [ha, hbr, hbi, hc, ha', hc']
    ring
  have hm2 : m = -2 := by omega
  have hz : (u₁ - v₁) ^ 2 + (u₂ - v₂) ^ 2 + ((a : ℝ) - a') ^ 2 * p.t ^ 2 = 0 := by
    rw [hsub, hm2]
    norm_num
  have hs₁ := sq_nonneg (u₁ - v₁)
  have hs₂ := sq_nonneg (u₂ - v₂)
  have hs₃ : 0 ≤ ((a : ℝ) - a') ^ 2 * p.t ^ 2 := by positivity
  have haa : a = a' := by
    have h3 : ((a : ℝ) - a') ^ 2 * p.t ^ 2 = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact_mod_cast sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h4) p.t_pos.ne'
  subst haa
  have hre : b.re = b'.re := by
    have h3 : u₁ - v₁ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    simp only [hu₁, hv₁, add_sub_add_left_eq_sub, sub_eq_zero] at h3
    exact_mod_cast h3
  have him : b.im = b'.im := by
    have h3 : u₂ - v₂ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    simp only [hu₂, hv₂, add_sub_add_left_eq_sub, sub_eq_zero] at h3
    exact_mod_cast h3
  have hb : b = b' := Zsqrtd.ext hre him
  subst hb
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at ha
    exact absurd ha (by decide)
  have : c = c' := mul_left_cancel₀ ha0 (by linarith)
  rw [this]

/-- There are countably many Gaussian integers. -/
theorem countable_gaussianInt : Countable GaussianInt :=
  Function.Injective.countable (f := fun u : GaussianInt => (u.re, u.im))
    fun _ _ h => Zsqrtd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-! ### Planes -/

/-- The squared absolute value of the complex coordinate plus the squared height of the image of
a point under the Poincaré extension. -/
theorem normSq_smul_z_add (g : SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) :
    normSq (g • p).z + (g • p).t ^ 2 =
      (normSq (g 0 0 * p.z + g 0 1) + normSq (g 0 0) * p.t ^ 2) / denom g p := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := HalfSpaceAux.det_entries g
  have hden := denom_pos g p
  set u := g 0 0 * p.z + g 0 1 with hu
  set v := g 1 0 * p.z + g 1 1 with hv
  have huv : g 0 0 * v - g 1 0 * u = 1 := by
    rw [hu, hv]
    linear_combination hdet
  have key : ∀ (u v α γ : ℂ) (T : ℝ),
      normSq (u * conj v + α * conj γ * (T : ℂ)) + T * normSq (α * v - γ * u) =
        (normSq u + normSq α * T) * (normSq v + normSq γ * T) := by
    intro u v α γ T
    simp only [normSq_apply, mul_re, mul_im, add_re, add_im, sub_re, sub_im, conj_re, conj_im,
      ofReal_re, ofReal_im]
    ring
  have h := key u v (g 0 0) (g 1 0) (p.t ^ 2)
  rw [huv, normSq_one, mul_one] at h
  rw [smul_z, smul_t, normSq_div, normSq_ofReal]
  rw [ofReal_pow] at h
  have hd : denom g p = normSq v + normSq (g 1 0) * p.t ^ 2 := rfl
  rw [← hd] at h
  clear_value u v
  rw [← hu, ← hv]
  field_simp
  linear_combination h

/-- The matrix that carries the imaginary axis to the circle of radius `1 / 2` about `0`. -/
def cayley : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1 / 2, -1 / 2; 1, 1], by rw [Matrix.det_fin_two]; norm_num⟩

/-- An isometry that carries the plane over the imaginary axis to the hemisphere of a triple. -/
def toSphere (x : ℤ × GaussianInt × ℤ) (hx : x ∈ family) : UpperHalfSpace ≃ᵢ UpperHalfSpace :=
  similarity (LinearIsometryEquiv.refl ℝ ℂ) (2 / |(x.1 : ℝ)|)
      (div_pos two_pos (abs_pos.2 (Int.cast_ne_zero.2 (fst_ne_zero hx))))
      (-((x.2.1 : ℂ) / (x.1 : ℂ))) *
    moebius cayley

/-- The form of a triple, times its first entry, at the image of `(z, t)` under `toSphere` is a
negative multiple of `Re z`. -/
theorem mul_form_toSphere {x : ℤ × GaussianInt × ℤ} (hx : x ∈ family) (p : UpperHalfSpace) :
    (x.1 : ℝ) * form x (toSphere x hx p) = -4 * p.z.re / denom cayley p := by
  have ha : (x.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (fst_ne_zero hx)
  have hc : (x.1 : ℂ) ≠ 0 := Int.cast_ne_zero.2 (fst_ne_zero hx)
  have hsq : (x.1 : ℝ) ^ 2 * (2 / |(x.1 : ℝ)|) ^ 2 = 4 := by
    rw [div_pow, sq_abs]
    field_simp
    norm_num
  have h := normSq_smul_z_add cayley p
  rw [mul_form hx, toSphere, IsometryEquiv.mul_apply, moebius_apply, similarity_apply_z,
    similarity_apply_t]
  set q := cayley • p with hq
  have e : (x.1 : ℂ) * (((2 / |(x.1 : ℝ)|) • (LinearIsometryEquiv.refl ℝ ℂ) q.z) +
      -((x.2.1 : ℂ) / (x.1 : ℂ))) + (x.2.1 : ℂ) =
      ((((x.1 : ℝ) * (2 / |(x.1 : ℝ)|)) : ℝ) : ℂ) * q.z := by
    rw [LinearIsometryEquiv.coe_refl, id, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_intCast]
    field_simp
    ring
  rw [e, normSq_mul, normSq_ofReal]
  have hden := denom_pos cayley p
  have hden' : denom cayley p = normSq (p.z + 1) + p.t ^ 2 := by
    simp [denom, cayley]
  have hnum : normSq (cayley 0 0 * p.z + cayley 0 1) + normSq (cayley 0 0) * p.t ^ 2 =
      (normSq (p.z - 1) + p.t ^ 2) / 4 := by
    simp [cayley, normSq_apply]
    ring
  rw [hnum, hden'] at h
  rw [hden'] at hden ⊢
  have : (x.1 : ℝ) * (2 / |(x.1 : ℝ)|) * ((x.1 : ℝ) * (2 / |(x.1 : ℝ)|)) * normSq q.z +
      (x.1 : ℝ) ^ 2 * (2 / |(x.1 : ℝ)| * q.t) ^ 2 - 1 = 4 * (normSq q.z + q.t ^ 2) - 1 := by
    linear_combination (normSq q.z + q.t ^ 2) * hsq
  rw [this, h]
  field_simp
  simp only [normSq_apply, add_re, add_im, sub_re, sub_im, one_re, one_im]
  ring

/-- The closed outer side of a hemisphere is the image of the half-space `Re z ≤ 0`. -/
theorem outside_eq {x : ℤ × GaussianInt × ℤ} (hx : x ∈ family) :
    {p | 0 ≤ (x.1 : ℝ) * form x p} = toSphere x hx '' {p | p.z.re ≤ 0} := by
  ext q
  obtain ⟨p, rfl⟩ := (toSphere x hx).surjective q
  have h := mul_form_toSphere hx p
  have hden := denom_pos cayley p
  rw [mem_ofPred_eq, h, (toSphere x hx).injective.mem_set_image, mem_ofPred_eq, le_div_iff₀ hden]
  constructor <;> intro h' <;> linarith

/-- A hemisphere of the family is the image of the plane `Re z = 0`. -/
theorem sphere_eq {x : ℤ × GaussianInt × ℤ} (hx : x ∈ family) :
    {p | form x p = 0} = toSphere x hx '' {p | p.z.re = 0} := by
  ext q
  obtain ⟨p, rfl⟩ := (toSphere x hx).surjective q
  have h := mul_form_toSphere hx p
  have hden := denom_pos cayley p
  have ha : (x.1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 (fst_ne_zero hx)
  rw [mem_ofPred_eq, (toSphere x hx).injective.mem_set_image, mem_ofPred_eq]
  constructor <;> intro h'
  · rw [h', mul_zero, eq_comm, div_eq_zero_iff] at h
    rcases h with h | h
    · linarith
    · exact absurd h hden.ne'
  · rw [h', mul_zero, zero_div] at h
    exact (mul_eq_zero.1 h).resolve_left ha

/-- The plane `Re z = 0` is connected. -/
theorem isPreconnected_re_eq_zero : IsPreconnected {p : UpperHalfSpace | p.z.re = 0} := by
  rw [← isOpenEmbedding_coords.isInducing.isPreconnected_image]
  have e : coords '' {p : UpperHalfSpace | p.z.re = 0} = {w : ℂ | w.re = 0} ×ˢ Ioi (0 : ℝ) := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp, p.t_pos⟩
    · rintro ⟨h1, h2⟩
      exact ⟨UpperHalfSpace.mk q.1 q.2 h2, h1, rfl⟩
  rw [e]
  exact ((convex_hyperplane (Complex.reLm.isLinear) 0).prod (convex_Ioi 0)).isPreconnected

/-! ### The region -/

/-- The region is closed. -/
theorem isClosed_domain : IsClosed domain := by
  have e : domain = ⋂ x ∈ family, {p | 0 ≤ (x.1 : ℝ) * form x p} := by
    ext p
    simp [domain]
  rw [e]
  exact isClosed_biInter fun x _ => isClosed_le continuous_const
    (continuous_const.mul (continuous_form x))

/-- The region contains the geodesic segment of two of its points. -/
theorem domain_convex {p q r : UpperHalfSpace} (hp : p ∈ domain) (hq : q ∈ domain)
    (h : dist p r + dist r q = dist p q) : r ∈ domain := by
  intro x hx
  have key : ∀ s : UpperHalfSpace, 0 ≤ (x.1 : ℝ) * form x s ↔ ((toSphere x hx).symm s).z.re ≤ 0 := by
    intro s
    have e := Set.ext_iff.1 (outside_eq hx) s
    rw [mem_ofPred_eq, ← IsometryEquiv.coe_toEquiv, Equiv.image_eq_preimage_symm] at e
    exact e
  rw [key]
  refine re_le_of_dist_add_eq ((key p).1 (hp x hx)) ((key q).1 (hq x hx)) ?_
  rw [IsometryEquiv.dist_eq, IsometryEquiv.dist_eq, IsometryEquiv.dist_eq]
  exact h

/-- The horoball `1 ≤ t` lies in the region. -/
theorem mem_domain_of_one_le_t {p : UpperHalfSpace} (h : 1 ≤ p.t) : p ∈ domain := by
  intro x hx
  rw [mul_form hx]
  have h1 : (1 : ℝ) ≤ (x.1 : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ x.1 ^ 2 := by
      have := fst_ne_zero hx
      nlinarith [Int.one_le_abs this, sq_abs x.1]
    exact_mod_cast this
  nlinarith [normSq_nonneg ((x.1 : ℂ) * p.z + (x.2.1 : ℂ))]

/-- The open horoball `1 < t` lies in the interior of the region. -/
theorem mem_interior_domain_of_one_lt_t {p : UpperHalfSpace} (h : 1 < p.t) :
    p ∈ interior domain :=
  mem_interior.2 ⟨{q | 1 < q.t}, fun _ hq => mem_domain_of_one_le_t (le_of_lt hq),
    isOpen_lt continuous_const continuous_snd_coord, h⟩

/-- At an interior point of the region every form is strictly positive after multiplication by
its first entry. -/
theorem mul_form_pos_of_mem_interior {p : UpperHalfSpace} (hp : p ∈ interior domain)
    {x : ℤ × GaussianInt × ℤ} (hx : x ∈ family) : 0 < (x.1 : ℝ) * form x p := by
  have h1 : domain ⊆ toSphere x hx '' {p | p.z.re ≤ 0} := fun q hq => by
    rw [← outside_eq hx]
    exact hq x hx
  refine lt_of_le_of_ne (interior_subset hp x hx) fun h0 => ?_
  have h2 : p ∈ toSphere x hx '' {p | p.z.re = 0} := by
    rw [← sphere_eq hx]
    exact (mul_eq_zero.1 h0.symm).resolve_left (Int.cast_ne_zero.2 (fst_ne_zero hx))
  have h3 : p ∈ toSphere x hx '' frontier {p : UpperHalfSpace | p.z.re ≤ 0} := by
    rwa [frontier_re_le]
  have h4 := (toSphere x hx).toHomeomorph.image_frontier {p : UpperHalfSpace | p.z.re ≤ 0}
  rw [IsometryEquiv.coe_toHomeomorph] at h4
  rw [h4] at h3
  exact h3.2 (interior_mono h1 hp)

/-- A frontier point of the region lies on one of the hemispheres. -/
theorem exists_form_eq_zero {p : UpperHalfSpace} (hp : p ∈ frontier domain) :
    ∃ x ∈ family, form x p = 0 := by
  by_contra hne
  have hpD : p ∈ domain := isClosed_domain.frontier_subset hp
  have ht := p.t_pos
  set A : ℤ := ⌊4 / p.t ^ 2⌋ with hA
  set B : ℤ := ⌊2 + 2 * (4 / p.t ^ 2) * (normSq p.z + 1)⌋ with hB
  set S : Set (ℤ × GaussianInt × ℤ) := {x | x ∈ family ∧ x.1 ^ 2 ≤ A ∧ x.2.1.norm ≤ B} with hS
  have hSfin : S.Finite := by
    refine Set.Finite.of_finite_image (f := fun x => (x.1, x.2.1)) ?_ ?_
    · refine ((finite_Icc (-A) A).prod (Picard.finite_gaussianInt_norm_le B)).subset ?_
      rintro _ ⟨x, ⟨-, hxA, hxB⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, hxB⟩ <;> nlinarith [sq_nonneg (x.1 - 1), sq_nonneg (x.1 + 1), sq_nonneg x.1]
    · rintro ⟨a, b, c⟩ ⟨hx, -⟩ ⟨a', b', c'⟩ ⟨hx', -⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have h1 := hx.2.2.2.2
      have h2 := hx'.2.2.2.2
      simp only at h1 h2
      rw [mul_left_cancel₀ (fst_ne_zero hx : a ≠ 0) (show a * c = a * c' by linarith)]
  set U : Set UpperHalfSpace := {q | p.t / 2 < q.t} ∩ {q | normSq q.z < normSq p.z + 1} ∩
    ⋂ x ∈ S, {q | 0 < (x.1 : ℝ) * form x q} with hU
  refine hp.2 (mem_interior.2 ⟨U, fun q hq x hx => ?_, ?_, ⟨⟨?_, ?_⟩, ?_⟩⟩)
  · by_contra hlt
    rw [not_le] at hlt
    have e := mul_form hx q
    obtain ⟨⟨h1, h2⟩, h3⟩ := hq
    have h1' : p.t / 2 < q.t := h1
    have h2' : normSq q.z < normSq p.z + 1 := h2
    have hn := normSq_nonneg ((x.1 : ℂ) * q.z + (x.2.1 : ℂ))
    have hat : (x.1 : ℝ) ^ 2 * q.t ^ 2 < 1 := by linarith
    have haA : (x.1 : ℝ) ^ 2 ≤ 4 / p.t ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (x.1 : ℝ), mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) h1'.le 2) (sq_nonneg (x.1 : ℝ))]
    have hbn : normSq (x.2.1 : ℂ) ≤
        2 * normSq ((x.1 : ℂ) * q.z + (x.2.1 : ℂ)) + 2 * (x.1 : ℝ) ^ 2 * normSq q.z := by
      simp only [normSq_apply, mul_re, mul_im, add_re, add_im, intCast_re, intCast_im]
      nlinarith [sq_nonneg (2 * (x.1 : ℝ) * q.z.re + (x.2.1 : ℂ).re),
        sq_nonneg (2 * (x.1 : ℝ) * q.z.im + (x.2.1 : ℂ).im)]
    have hxS : x ∈ S := by
      refine ⟨hx, ?_, ?_⟩
      · rw [hA, Int.le_floor]
        exact_mod_cast haA
      · rw [hB, Int.le_floor, GaussianInt.intCast_real_norm]
        nlinarith [normSq_nonneg q.z, sq_nonneg (x.1 : ℝ),
          mul_le_mul haA h2'.le (normSq_nonneg q.z) (by positivity)]
    have h4 : q ∈ {q | 0 < (x.1 : ℝ) * form x q} := mem_iInter₂.1 h3 x hxS
    exact absurd h4 (not_lt.2 hlt.le)
  · exact ((isOpen_lt continuous_const continuous_snd_coord).inter
      (isOpen_lt (continuous_normSq.comp continuous_fst_coord) continuous_const)).inter
      (hSfin.isOpen_biInter fun x _ => isOpen_lt continuous_const
        (continuous_const.mul (continuous_form x)))
  · exact half_lt_self ht
  · exact lt_add_one (normSq p.z)
  · refine mem_iInter₂.2 fun x hx => lt_of_le_of_ne (hpD x hx.1) fun h0 => hne ⟨x, hx.1, ?_⟩
    exact (mul_eq_zero.1 h0.symm).resolve_left (Int.cast_ne_zero.2 (fst_ne_zero hx.1))

/-- The frontier of the region lies in countably many hemispheres. -/
theorem frontier_domain_subset : frontier domain ⊆ ⋃ x ∈ family, {p | form x p = 0} :=
  fun _ hp => by
    obtain ⟨x, hx, h⟩ := exists_form_eq_zero hp
    exact mem_iUnion₂.2 ⟨x, hx, h⟩

/-- A hemisphere that meets the region lies in its frontier. -/
theorem sphere_subset_frontier {x : ℤ × GaussianInt × ℤ} (hx : x ∈ family) {p : UpperHalfSpace}
    (hp : p ∈ domain) (h : form x p = 0) : {q | form x q = 0} ⊆ frontier domain := by
  intro q hq
  have hq' : form x q = 0 := hq
  refine ⟨subset_closure fun y hy => ?_, fun hint => ?_⟩
  · rcases eq_or_ne y x with rfl | hne
    · rw [hq', mul_zero]
    by_contra hlt
    rw [not_le] at hlt
    have hcon : IsPreconnected {q | form x q = 0} := by
      rw [sphere_eq hx]
      exact isPreconnected_re_eq_zero.image _ (toSphere x hx).continuous.continuousOn
    obtain ⟨r, hr, h0⟩ := hcon.intermediate_value₂ hq' h
      (continuous_const.mul (continuous_form y)).continuousOn continuousOn_const
      (show (y.1 : ℝ) * form y q ≤ 0 from hlt.le) (hp y hy)
    exact hne (eq_of_form_eq_zero hy hx
      ((mul_eq_zero.1 h0).resolve_left (Int.cast_ne_zero.2 (fst_ne_zero hy))) hr)
  · have := mul_form_pos_of_mem_interior hint hx
    rw [hq', mul_zero] at this
    exact lt_irrefl _ this

/-- Through a frontier point of the region there is a plane inside the frontier. -/
theorem exists_isometry_of_mem_frontier {p : UpperHalfSpace} (hp : p ∈ frontier domain) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, p ∈ g '' {q | q.z.re = 0} ∧
      g '' {q | q.z.re = 0} ⊆ frontier domain := by
  obtain ⟨x, hx, h⟩ := exists_form_eq_zero hp
  refine ⟨toSphere x hx, ?_, ?_⟩ <;> rw [← sphere_eq hx]
  · exact h
  · exact sphere_subset_frontier hx (isClosed_domain.frontier_subset hp) h

/-- The frontier of the region is not empty: it holds the top `(0, 1)` of the unit hemisphere. -/
theorem frontier_domain_nonempty : (frontier domain).Nonempty := by
  have hx : ((1 : ℤ), (0 : GaussianInt), (-1 : ℤ)) ∈ family := by
    refine ⟨by simp, by simp, by simp, by simp, by simp⟩
  refine ⟨UpperHalfSpace.mk 0 1 one_pos, sphere_subset_frontier hx
    (mem_domain_of_one_le_t (p := UpperHalfSpace.mk 0 1 one_pos) le_rfl) ?_ ?_⟩ <;>
  · change form _ _ = 0
    simp [form, UpperHalfSpace.mk, UpperHalfSpace.z, UpperHalfSpace.t]

/-- The frontier of the region has volume zero. -/
theorem volume_frontier_domain : volume (frontier domain) = 0 := by
  have := countable_gaussianInt
  refine measure_mono_null frontier_domain_subset
    ((measure_biUnion_null_iff family.to_countable).2 fun x hx => ?_)
  rw [sphere_eq hx, volume_image_isometryEquiv]
  refine volume_setOf_z_mem_eq_zero (N := {w : ℂ | w.re = 0}) ?_
  have e : {w : ℂ | w.re = 0} = Complex.measurableEquivRealProd ⁻¹' ({(0 : ℝ)} ×ˢ univ) := by
    ext w
    simp
  rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_singleton (0 : ℝ)).prod MeasurableSet.univ).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- The region has infinite volume. -/
theorem volume_domain : volume domain = ⊤ := by
  refine measure_mono_top (s₁ := {p : UpperHalfSpace | p.z ∈ (univ : Set ℂ) ∧ 1 < p.t})
    (fun p hp => mem_domain_of_one_le_t hp.2.le) ?_
  rw [volume_setOf_z_mem_and_lt_t MeasurableSet.univ one_pos,
    measure_univ_of_isAddLeftInvariant]
  exact ENNReal.top_mul (by simp)

/-! ### The congruence group of level five -/

/-- The reductions modulo `2 + i` and `2 - i` together: the reduction modulo `5`. -/
def reduce : GaussianInt →+* ZMod 5 × ZMod 5 :=
  Picard.red5.prod (Picard.red5.comp (starRingEnd GaussianInt))

/-- The value of the reduction modulo `5` on a Gaussian integer. -/
theorem reduce_apply (u : GaussianInt) :
    reduce u = ((u.re : ZMod 5) + u.im * 3, (u.re : ZMod 5) - u.im * 3) := by
  have hs : starRingEnd GaussianInt u = star u := rfl
  simp only [reduce, RingHom.prod_apply, RingHom.comp_apply, hs, Picard.red5_apply,
    Zsqrtd.re_star, Zsqrtd.im_star, Int.cast_neg, neg_mul, sub_eq_add_neg]

/-- The principal congruence subgroup of level `5` of the Picard group. -/
def kernelFive : Subgroup (SpecialLinearGroup (Fin 2) GaussianInt) :=
  (SpecialLinearGroup.map reduce).ker

/-- The congruence subgroup of level `5` has finite index. -/
theorem finiteIndex_kernelFive : kernelFive.FiniteIndex := by
  unfold kernelFive
  infer_instance

/-- The congruence subgroup of level `5`, as a group of isometries. -/
def levelFive : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  kernelFive.map (moebius.comp Picard.toSL)

/-- The entries of a matrix congruent to the identity modulo `5`. -/
theorem cast_entries {g : SpecialLinearGroup (Fin 2) GaussianInt} (hg : g ∈ kernelFive)
    (i j : Fin 2) :
    ((g i j).re : ZMod 5) = (if i = j then 1 else 0) ∧ ((g i j).im : ZMod 5) = 0 := by
  have h := congrArg (fun m : SpecialLinearGroup (Fin 2) (ZMod 5 × ZMod 5) => m i j)
    (MonoidHom.mem_ker.1 hg)
  change reduce (g i j) = (1 : Matrix (Fin 2) (Fin 2) (ZMod 5 × ZMod 5)) i j at h
  rw [Matrix.one_apply, reduce_apply] at h
  have key : ∀ r s : ZMod 5, (r + s * 3 = 1 → r - s * 3 = 1 → r = 1 ∧ s = 0) ∧
      (r + s * 3 = 0 → r - s * 3 = 0 → r = 0 ∧ s = 0) := by decide
  split_ifs at h ⊢ with hij
  · exact (key _ _).1 (congrArg Prod.fst h) (congrArg Prod.snd h)
  · exact (key _ _).2 (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- The congruence subgroup of level `5` lies in that of level `2 + i`. -/
theorem kernelFive_le_gamma : kernelFive ≤ Picard.Gamma := by
  intro g hg
  rw [Picard.mem_Gamma_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [Picard.red5_apply, (cast_entries hg _ _).1, (cast_entries hg _ _).2] <;> simp

/-- The congruence group of level `5` lies in that of level `2 + i`, so acts freely and properly
discontinuously. -/
theorem levelFive_le_isomGamma : levelFive ≤ Picard.isomGamma :=
  Subgroup.map_mono kernelFive_le_gamma

/-- The triple of the transpose conjugate congruence `g* H g` of the form of a triple `H`. -/
def act (g : SpecialLinearGroup (Fin 2) GaussianInt) (x : ℤ × GaussianInt × ℤ) :
    ℤ × GaussianInt × ℤ :=
  (x.1 * (g 0 0).norm + 2 * (star x.2.1 * g 0 0 * star (g 1 0)).re + x.2.2 * (g 1 0).norm,
    (x.1 : GaussianInt) * (star (g 0 0) * g 0 1) + x.2.1 * (star (g 0 0) * g 1 1) +
      star x.2.1 * (star (g 1 0) * g 0 1) + (x.2.2 : GaussianInt) * (star (g 1 0) * g 1 1),
    x.1 * (g 0 1).norm + 2 * (star x.2.1 * g 0 1 * star (g 1 1)).re + x.2.2 * (g 1 1).norm)

/-- The congruence group maps the family of triples to itself. -/
theorem act_mem {g : SpecialLinearGroup (Fin 2) GaussianInt} (hg : g ∈ kernelFive)
    {x : ℤ × GaussianInt × ℤ} (hx : x ∈ family) : act g x ∈ family := by
  obtain ⟨h00, h00'⟩ := cast_entries hg 0 0
  obtain ⟨h01, h01'⟩ := cast_entries hg 0 1
  obtain ⟨h10, h10'⟩ := cast_entries hg 1 0
  obtain ⟨h11, h11'⟩ := cast_entries hg 1 1
  simp only [↓reduceIte, Fin.isValue, zero_ne_one, one_ne_zero] at h00 h01 h10 h11
  obtain ⟨a, b, c⟩ := x
  obtain ⟨ha, hbr, hbi, hc, hd⟩ := hx
  simp only at ha hbr hbi hc hd
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]
    exact g.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [act, Zsqrtd.norm_def, Zsqrtd.re_mul, Zsqrtd.im_mul, ha, hbr, hbi, hc, h00, h00', h10,
      h10']
  · simp [act, Zsqrtd.re_mul, Zsqrtd.im_mul, ha, hbr, hbi, hc, h00, h00', h01, h01', h10, h10',
      h11, h11']
  · simp [act, Zsqrtd.re_mul, Zsqrtd.im_mul, ha, hbr, hbi, hc, h00, h00', h01, h01', h10, h10',
      h11, h11']
  · simp [act, Zsqrtd.norm_def, Zsqrtd.re_mul, Zsqrtd.im_mul, ha, hbr, hbi, hc, h01, h01', h11,
      h11']
  · have key : (act g (a, b, c)).1 * (act g (a, b, c)).2.2 - (act g (a, b, c)).2.1.norm =
        (a * c - b.norm) * (g 0 0 * g 1 1 - g 0 1 * g 1 0).norm := by
      simp only [act, Zsqrtd.norm_def, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add,
        Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_intCast,
        Zsqrtd.im_intCast]
      ring
    rw [key, hdet, hd, Zsqrtd.norm_one, mul_one]

/-- The form at the image of a point is the transformed form at the point, over the denominator
of the Poincaré extension. -/
theorem form_smul (g : SpecialLinearGroup (Fin 2) GaussianInt) (x : ℤ × GaussianInt × ℤ)
    (p : UpperHalfSpace) :
    form x (Picard.toSL g • p) = form (act g x) p / denom (Picard.toSL g) p := by
  have hden := denom_pos (Picard.toSL g) p
  obtain ⟨a, b, c⟩ := x
  rw [eq_div_iff hden.ne']
  have h := normSq_smul_z_add (Picard.toSL g) p
  rw [eq_div_iff hden.ne'] at h
  have hz : conj (b : ℂ) * (Picard.toSL g • p).z * ((denom (Picard.toSL g) p : ℝ) : ℂ) =
      conj (b : ℂ) * ((Picard.toSL g 0 0 * p.z + Picard.toSL g 0 1) *
        conj (Picard.toSL g 1 0 * p.z + Picard.toSL g 1 1) +
          Picard.toSL g 0 0 * conj (Picard.toSL g 1 0) * (p.t : ℂ) ^ 2) := by
    rw [smul_z, mul_assoc, div_mul_cancel₀ _ (ofReal_ne_zero.2 hden.ne')]
  have hz' := congrArg Complex.re hz
  simp only [Picard.toSL_apply] at h hz'
  rw [re_mul_ofReal] at hz'
  have hd : denom (Picard.toSL g) p =
      normSq ((g 1 0 : ℂ) * p.z + (g 1 1 : ℂ)) + normSq (g 1 0 : ℂ) * p.t ^ 2 := rfl
  calc form (a, b, c) (Picard.toSL g • p) * denom (Picard.toSL g) p
      = (a : ℝ) * ((normSq (Picard.toSL g • p).z + (Picard.toSL g • p).t ^ 2) *
            denom (Picard.toSL g) p) +
          2 * ((conj (b : ℂ) * (Picard.toSL g • p).z).re * denom (Picard.toSL g) p) +
          c * denom (Picard.toSL g) p := by
        simp only [form]
        ring
    _ = form (act g (a, b, c)) p := by
        rw [h, hz', hd]
        simp only [form, act, normSq_apply, mul_re, mul_im, add_re, add_im, conj_re, conj_im,
          pow_two, ofReal_re, ofReal_im, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im,
          Zsqrtd.norm_def, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_add, Zsqrtd.im_add,
          Zsqrtd.re_star, Zsqrtd.im_star, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
        push_cast
        ring

/-- An element of the congruence group that moves an interior point of the region to an interior
point maps the region into itself. -/
theorem mapsTo_domain {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ levelFive)
    {p : UpperHalfSpace} (hp : p ∈ interior domain) (hgp : g p ∈ interior domain) :
    MapsTo g domain domain := by
  obtain ⟨γ, hγ, rfl⟩ := hg
  intro q hq x hx
  have happ : ∀ r, (moebius.comp Picard.toSL) γ r = Picard.toSL γ • r := fun r => moebius_apply _ r
  have hd := denom_pos (Picard.toSL γ) p
  have hd' := denom_pos (Picard.toSL γ) q
  have h1 := mul_form_pos_of_mem_interior hgp hx
  have h2 := mul_form_pos_of_mem_interior hp (act_mem hγ hx)
  have h3 := hq _ (act_mem hγ hx)
  rw [happ, form_smul, ← mul_div_assoc, lt_div_iff₀ hd, zero_mul] at h1
  rw [happ, form_smul, ← mul_div_assoc, le_div_iff₀ hd', zero_mul]
  set a := (x.1 : ℝ)
  set a' := ((act γ x).1 : ℝ)
  have hpos : 0 < a * a' := by
    by_contra hle
    rw [not_lt] at hle
    nlinarith [mul_pos h1 h2, mul_nonneg (neg_nonneg.2 hle) (sq_nonneg (form (act γ x) p))]
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [mul_nonpos_of_nonneg_of_nonpos h3 hlt.le, mul_nonneg hpos.le
    (sq_nonneg (form (act γ x) q)), mul_pos hpos hpos]

/-- An element of the congruence group that moves an interior point of the region to an interior
point maps the region onto itself. -/
theorem image_domain_eq {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ levelFive)
    {p : UpperHalfSpace} (hp : p ∈ interior domain) (hgp : g p ∈ interior domain) :
    g '' domain = domain := by
  refine Subset.antisymm (mapsTo_domain hg hp hgp).image_subset fun q hq => ?_
  refine ⟨g⁻¹ q, mapsTo_domain (inv_mem hg) hgp ?_ hq, g.apply_symm_apply q⟩
  rwa [show g⁻¹ (g p) = p from g.symm_apply_apply p]

/-- The elements of the congruence group that map the region onto itself. -/
def stabilizer : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) where
  carrier := {g | g ∈ levelFive ∧ g '' domain = domain}
  one_mem' := ⟨one_mem _, image_id _⟩
  mul_mem' {g h} hg hh := ⟨mul_mem hg.1 hh.1, by
    rw [IsometryEquiv.coe_mul, image_comp, hh.2, hg.2]⟩
  inv_mem' {g} hg := ⟨inv_mem hg.1, by
    conv_lhs => rw [← hg.2, ← image_comp, show ⇑g⁻¹ ∘ ⇑g = id from
      funext g.symm_apply_apply, image_id]⟩

/-- The translation by `5` is a nontrivial element of the stabiliser. -/
theorem stabilizer_ne_bot : stabilizer ≠ ⊥ := by
  have hg : (Picard.transl 5 : SpecialLinearGroup (Fin 2) GaussianInt) ∈ kernelFive := by
    refine MonoidHom.mem_ker.2 (Subtype.ext (Matrix.ext fun i j => ?_))
    change reduce (Picard.transl 5 i j) = _
    fin_cases i <;> fin_cases j <;> simp [Picard.transl, reduce_apply]
    decide
  set g := (moebius.comp Picard.toSL) (Picard.transl 5) with hgdef
  have hgL : g ∈ levelFive := ⟨_, hg, rfl⟩
  have ht : ∀ q, (g q).t = q.t := fun q => by
    rw [hgdef, MonoidHom.comp_apply, moebius_apply, Picard.transl_smul_t]
  have hgS : g ∈ stabilizer := ⟨hgL, image_domain_eq hgL
    (p := UpperHalfSpace.mk 0 2 two_pos) (mem_interior_domain_of_one_lt_t one_lt_two)
    (mem_interior_domain_of_one_lt_t (by rw [ht]; exact one_lt_two))⟩
  intro h
  rw [h, Subgroup.mem_bot] at hgS
  have h1 : (g basePoint).z = basePoint.z := by rw [hgS]; rfl
  rw [hgdef, MonoidHom.comp_apply, moebius_apply, Picard.transl_smul_z, basePoint_z,
    zero_add] at h1
  rw [GaussianInt.toComplex_eq_zero] at h1
  exact absurd h1 (by decide)

/-- Some finite number bounds the volume of every measurable part of the region that is disjoint
from its translates by the stabiliser. -/
theorem exists_volume_bound : ∃ V : ENNReal, V < ⊤ ∧ ∀ B : Set UpperHalfSpace, MeasurableSet B →
    B ⊆ domain → (∀ g ∈ stabilizer, g ≠ 1 → Disjoint (g '' B) B) → volume B ≤ V := by
  have := finiteIndex_kernelFive
  have hN : kernelFive.Normal := by
    unfold kernelFive
    infer_instance
  have : Finite (SpecialLinearGroup (Fin 2) GaussianInt ⧸ kernelFive) :=
    Subgroup.finite_quotient_of_finiteIndex
  have := Fintype.ofFinite (SpecialLinearGroup (Fin 2) GaussianInt ⧸ kernelFive)
  set F : Set UpperHalfSpace := ⋃ q : SpecialLinearGroup (Fin 2) GaussianInt ⧸ kernelFive,
    (fun p : UpperHalfSpace => Picard.toSL (Quotient.out q) • p) '' Picard.fundSet with hF
  have hFm : MeasurableSet F :=
    MeasurableSet.iUnion fun q => (Picard.isClosed_smul_fundSet _).measurableSet
  refine ⟨volume F, ?_, fun B hBm hBD hB => ?_⟩
  · refine lt_of_le_of_lt (measure_iUnion_le _) ?_
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.2 fun q _ => lt_of_le_of_lt
      (volume_image_isometryEquiv (moebius (Picard.toSL (Quotient.out q))) _).le
      Picard.volume_fundSet_lt_top
  have := countable_gaussianInt
  have : Countable (SpecialLinearGroup (Fin 2) GaussianInt) :=
    Subtype.val_injective.countable (β := Fin 2 → Fin 2 → GaussianInt)
  have : Countable levelFive := by
    refine Function.Surjective.countable (f := fun γ : kernelFive =>
      (⟨(moebius.comp Picard.toSL) γ, γ, γ.2, rfl⟩ : levelFive)) ?_
    rintro ⟨_, γ, hγ, rfl⟩
    exact ⟨⟨γ, hγ⟩, rfl⟩
  have : MeasurableConstSMul levelFive UpperHalfSpace := ⟨fun g => g.1.continuous.measurable⟩
  have : SMulInvariantMeasure levelFive UpperHalfSpace (volume : Measure UpperHalfSpace) :=
    ⟨fun g _ hs => (measurePreserving_isometryEquiv g.1).measure_preimage hs.nullMeasurableSet⟩
  have hcov : ∀ p : UpperHalfSpace, ∃ g : levelFive, g • p ∈ F := by
    intro p
    obtain ⟨h, hh⟩ := Picard.exists_smul_mem_fundSet p
    set s := Quotient.out (QuotientGroup.mk h⁻¹ :
      SpecialLinearGroup (Fin 2) GaussianInt ⧸ kernelFive) with hs
    have h1 : s⁻¹ * h⁻¹ ∈ kernelFive := by
      rw [← QuotientGroup.eq]
      exact QuotientGroup.out_eq' _
    have h2 : s * h ∈ kernelFive := by
      simpa [mul_assoc] using hN.conj_mem _ (kernelFive.inv_mem h1) s
    refine ⟨⟨_, s * h, h2, rfl⟩,
      mem_iUnion.2 ⟨QuotientGroup.mk h⁻¹, Picard.toSL h • p, hh, ?_⟩⟩
    change Picard.toSL s • Picard.toSL h • p = (moebius.comp Picard.toSL) (s * h) p
    rw [MonoidHom.comp_apply, moebius_apply, map_mul, mul_smul]
  have hB' : ∀ g : levelFive, g ≠ 1 →
      Disjoint (g • (B ∩ interior domain)) (B ∩ interior domain) := by
    intro g hg
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hgp
    have hst : g.1 ∈ stabilizer := ⟨g.2, image_domain_eq g.2 hp.2 hgp.2⟩
    exact Set.disjoint_left.1 (hB _ hst fun h => hg (Subtype.ext h)) ⟨p, hp.1, rfl⟩ hgp.1
  calc volume B ≤ volume (B ∩ interior domain ∪ frontier domain) :=
        measure_mono fun p hp => (em (p ∈ interior domain)).elim (fun h => Or.inl ⟨hp, h⟩)
          fun h => Or.inr ⟨subset_closure (hBD hp), h⟩
    _ ≤ volume (B ∩ interior domain) + volume (frontier domain) := measure_union_le _ _
    _ = volume (B ∩ interior domain) := by rw [volume_frontier_domain, add_zero]
    _ ≤ volume F := measure_le_of_forall_disjoint_of_covers
        (hBm.inter isOpen_interior.measurableSet) hB' hFm hcov

end Hyperbolic.CongruenceSpheres
