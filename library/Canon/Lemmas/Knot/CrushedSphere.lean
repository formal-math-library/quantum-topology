/-
The sphere with the components of a link crushed to points.
-/
import Canon.Knot.LinkTuraevViro
import Canon.Knot.Complement
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.SphereTubeMap
import Canon.Lemmas.PL.ConeNeighborhood

/-!
# The sphere with the components of a link crushed to points

The space `Knot.Link.IsTuraevViroInvariant.CrushedSphere L` is the quotient of the 3-sphere in
which each component of the link `L` is crushed to a point.

For every link: two points of the sphere give the same point of the quotient exactly when they
are equal or lie on one component (`Knot.Link.CrushedSphere.mk_eq_mk_iff`); the complement of the
link is embedded as an open subset (`Knot.Link.CrushedSphere.isOpenEmbedding_mk_compl`); and so
every point off the link has a neighbourhood in the quotient that is a cone over the 2-sphere
(`Knot.Link.CrushedSphere.exists_isConeNeighborhood_sphere`).

For the great circle `t ↦ (cos t, sin t, 0, 0)`: the point to which the circle is crushed has a
neighbourhood that is a cone over the torus
(`Knot.Link.CrushedSphere.exists_isConeNeighborhood_torus`), it is a singular point
(`Knot.Link.CrushedSphere.isConeSingularPoint_mk_greatCircle`), and the crushed sphere is a pseudo
3-manifold (`Knot.Link.CrushedSphere.isPseudoThreeManifold_greatCircle`).  In the coordinates
`(z, w)` of `ℝ⁴ = ℂ²` the circle is `w = 0`, and the map `(z, w) ↦ ((|w| / |z|) z, w)` carries the
part `|w| ≤ 1/2` of the quotient onto the part of the cone over the torus within the radius `1/2`.
-/

open scoped Manifold
open Metric Set Topology

namespace Knot

namespace Link

namespace CrushedSphere

open IsTuraevViroInvariant Knot.SphereTube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-! ### Every link -/

/-- Two points of the sphere give the same point of the crushed sphere exactly when they are
equal or lie on one component of the link. -/
theorem mk_eq_mk_iff (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    CrushedSphere.mk L x = CrushedSphere.mk L y ↔
      x = y ∨ ∃ i, x ∈ range (L i) ∧ y ∈ range (L i) := by
  refine Quot.eq.trans ⟨fun h => ?_, ?_⟩
  · induction h with
    | rel a b hab => exact Or.inr hab
    | refl a => exact Or.inl rfl
    | symm a b _ ih =>
      rcases ih with h' | ⟨i, h1, h2⟩
      · exact Or.inl h'.symm
      · exact Or.inr ⟨i, h2, h1⟩
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with rfl | ⟨i, h1, h2⟩
      · exact ih2
      · rcases ih2 with rfl | ⟨j, h3, h4⟩
        · exact Or.inr ⟨i, h1, h2⟩
        · obtain ⟨s, hs⟩ := h2
          obtain ⟨t, ht⟩ := h3
          obtain rfl := (L.injective (hs.trans ht.symm)).1
          exact Or.inr ⟨i, h1, h4⟩
  · rintro (rfl | h)
    · exact .refl _
    · exact .rel _ _ h

/-- A point off the link is identified with no other point of the sphere. -/
theorem mk_eq_mk_iff_of_notMem_carrier {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∉ L.carrier) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    CrushedSphere.mk L x = CrushedSphere.mk L y ↔ x = y := by
  rw [mk_eq_mk_iff]
  refine ⟨?_, Or.inl⟩
  rintro (h | ⟨i, hi, -⟩)
  · exact h
  · exact absurd (mem_iUnion.2 ⟨i, hi⟩) hx

/-- The crushed sphere is a quotient space of the sphere. -/
theorem isQuotientMap_mk (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsQuotientMap (CrushedSphere.mk L) :=
  isQuotientMap_quot_mk

/-- The complement of the link is embedded in the crushed sphere as an open subset, and what it
misses are the points to which the components are crushed. -/
theorem isOpenEmbedding_mk_compl (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    IsOpenEmbedding (fun x : ↥L.complement => CrushedSphere.mk L x.1) ∧
      range (fun x : ↥L.complement => CrushedSphere.mk L x.1) =
        {p | ∀ i t, p ≠ CrushedSphere.mk L (L i t)} := by
  have hq : IsQuotientMap (CrushedSphere.mk L) := isQuotientMap_mk L
  have hpre : CrushedSphere.mk L ⁻¹' {p | ∀ i t, p ≠ CrushedSphere.mk L (L i t)} =
      L.carrierᶜ := by
    ext x
    simp only [mem_preimage, Set.mem_ofPred_eq, mem_compl_iff, carrier, mem_iUnion, mem_range,
      not_exists]
    constructor
    · intro h i t ht
      exact h i t (by rw [ht])
    · intro h i t heq
      rcases (mk_eq_mk_iff L x (L i t)).1 heq with h' | ⟨j, ⟨s, hs⟩, -⟩
      · exact h i t h'.symm
      · exact h j s hs
  have hrange : range (fun x : ↥L.complement => CrushedSphere.mk L x.1) =
      {p | ∀ i t, p ≠ CrushedSphere.mk L (L i t)} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      have : x.1 ∈ CrushedSphere.mk L ⁻¹' {p | ∀ i t, p ≠ CrushedSphere.mk L (L i t)} := by
        rw [hpre]
        exact x.2
      exact this
    · intro hp
      obtain ⟨x, rfl⟩ := hq.surjective p
      have hx : x ∈ L.carrierᶜ := by
        rw [← hpre]
        exact hp
      exact ⟨⟨x, hx⟩, rfl⟩
  refine ⟨?_, hrange⟩
  have hinj : Function.Injective (fun x : ↥L.complement => CrushedSphere.mk L x.1) :=
    fun x y h => Subtype.ext ((mk_eq_mk_iff_of_notMem_carrier x.2 y.1).1 h)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hq.continuous.comp continuous_subtype_val) hinj fun U hU => ?_
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  have himg : (fun x : ↥L.complement => CrushedSphere.mk L x.1) '' (Subtype.val ⁻¹' V) =
      CrushedSphere.mk L '' (V ∩ L.carrierᶜ) := by
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, ⟨hx, x.2⟩, rfl⟩
    · rintro ⟨x, ⟨hxV, hx⟩, rfl⟩
      exact ⟨⟨x, hx⟩, hxV, rfl⟩
  rw [himg, ← hq.isOpen_preimage]
  have hsat : CrushedSphere.mk L ⁻¹' (CrushedSphere.mk L '' (V ∩ L.carrierᶜ)) =
      V ∩ L.carrierᶜ := by
    ext y
    constructor
    · rintro ⟨x, ⟨hxV, hx⟩, hxy⟩
      obtain rfl := (mk_eq_mk_iff_of_notMem_carrier hx y).1 hxy
      exact ⟨hxV, hx⟩
    · intro hy
      exact ⟨y, hy, rfl⟩
  rw [hsat]
  exact hV.inter L.isClosed_carrier.isOpen_compl

/-- A point off the link is a manifold point of the crushed sphere: it has a neighbourhood that
is a cone over the 2-sphere. -/
theorem exists_isConeNeighborhood_sphere {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∉ L.carrier) :
    ∃ U : Set (CrushedSphere L),
      IsConeNeighborhood (CrushedSphere.mk L x) U (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨U, hU⟩ := IsConeNeighborhood.exists_of_chartedSpace (E := EuclideanSpace ℝ (Fin 3))
    (⟨x, hx⟩ : ↥L.complement)
  exact ⟨_, hU.image (f := fun x : ↥L.complement => CrushedSphere.mk L x.1)
    (isOpenEmbedding_mk_compl L).1⟩

/-! ### The great circle -/

/-- The coordinates of a point of the unit sphere of `ℝ⁴ = ℂ²` satisfy `|z|² + |w|² = 1`. -/
theorem norm_zCoord_sq_add_norm_wCoord_sq (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖zCoord y.1‖ ^ 2 + ‖wCoord y.1‖ ^ 2 = 1 := by
  have h : ‖(y : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
  have h2 : ‖(y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 1 := by rw [h]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h2
  simp only [Real.norm_eq_abs, sq_abs] at h2
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [zCoord, wCoord]
  linarith

/-- A point of `ℝ⁴ = ℂ²` is determined by its two complex coordinates. -/
theorem eq_of_zCoord_eq_of_wCoord_eq {x y : EuclideanSpace ℝ (Fin 4)}
    (hz : zCoord x = zCoord y) (hw : wCoord x = wCoord y) : x = y := by
  have h0 : x 0 = y 0 := congrArg Complex.re hz
  have h1 : x 1 = y 1 := congrArg Complex.im hz
  have h2 : x 2 = y 2 := congrArg Complex.re hw
  have h3 : x 3 = y 3 := congrArg Complex.im hw
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-- Where `|w| ≤ 1/2` on the unit sphere, `|z| ≥ 1/2`. -/
theorem one_half_le_norm_zCoord {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : ‖wCoord y.1‖ ≤ 1 / 2) : 1 / 2 ≤ ‖zCoord y.1‖ := by
  have h1 := norm_zCoord_sq_add_norm_wCoord_sq y
  have h2 := norm_nonneg (wCoord y.1)
  have h3 := norm_nonneg (zCoord y.1)
  nlinarith

/-- The great circle is the circle `w = 0` of the sphere. -/
theorem mem_range_greatCircle_iff (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    y ∈ range (greatCircle 0) ↔ wCoord y.1 = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [coe_greatCircle]
    apply Complex.ext <;> simp [wCoord]
  · intro hw
    have hz : ‖zCoord y.1‖ = 1 := by
      have h := norm_zCoord_sq_add_norm_wCoord_sq y
      rw [hw, norm_zero] at h
      have h1 : ‖zCoord y.1‖ ^ 2 = 1 := by linarith
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
    have hexp := Complex.norm_mul_exp_arg_mul_I (zCoord y.1)
    rw [hz, Complex.ofReal_one, one_mul] at hexp
    have hre : Real.cos (Complex.arg (zCoord y.1)) = (y : EuclideanSpace ℝ (Fin 4)) 0 := by
      have := congrArg Complex.re hexp
      rwa [Complex.exp_ofReal_mul_I_re] at this
    have him : Real.sin (Complex.arg (zCoord y.1)) = (y : EuclideanSpace ℝ (Fin 4)) 1 := by
      have := congrArg Complex.im hexp
      rwa [Complex.exp_ofReal_mul_I_im] at this
    have hw2 : (y : EuclideanSpace ℝ (Fin 4)) 2 = 0 := congrArg Complex.re hw
    have hw3 : (y : EuclideanSpace ℝ (Fin 4)) 3 = 0 := congrArg Complex.im hw
    refine ⟨Complex.arg (zCoord y.1), Subtype.ext ?_⟩
    rw [coe_greatCircle]
    ext i
    fin_cases i
    · simpa using hre
    · simpa using him
    · simpa using hw2.symm
    · simpa using hw3.symm

/-- The coordinate `w` on the crushed sphere of the great circle; it vanishes on the circle. -/
def wQuot : CrushedSphere greatCircle → ℂ :=
  Quot.lift (fun y => wCoord y.1) fun x y ⟨i, hx, hy⟩ => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [(mem_range_greatCircle_iff x).1 hx, (mem_range_greatCircle_iff y).1 hy]

/-- The coordinate `w` of the class of a point. -/
theorem wQuot_mk (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    wQuot (CrushedSphere.mk greatCircle y) = wCoord y.1 :=
  rfl

/-- The coordinate `w` is continuous on the crushed sphere. -/
theorem continuous_wQuot : Continuous wQuot :=
  continuous_quot_lift _ (differentiable_wCoord.continuous.comp continuous_subtype_val)

/-- The coordinate `w` vanishes only at the point to which the circle is crushed. -/
theorem wQuot_eq_zero_iff (q : CrushedSphere greatCircle) :
    wQuot q = 0 ↔ q = CrushedSphere.mk greatCircle (greatCircle 0 0) := by
  obtain ⟨y, rfl⟩ := (isQuotientMap_mk greatCircle).surjective q
  rw [wQuot_mk, ← mem_range_greatCircle_iff, mk_eq_mk_iff]
  constructor
  · intro hy
    exact Or.inr ⟨0, hy, mem_range_self 0⟩
  · rintro (rfl | ⟨i, hy, -⟩)
    · exact mem_range_self 0
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      exact hy

/-- The cone coordinate of the sphere, `(z, w) ↦ ((|w| / |z|) z, w)` where `|z| ≥ 1/2`: the
norms of its two components are equal there. -/
noncomputable def coneCoord (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ × ℂ :=
  ((‖wCoord y.1‖ / max ‖zCoord y.1‖ (1 / 2)) • zCoord y.1, wCoord y.1)

/-- The cone coordinate is continuous. -/
theorem continuous_coneCoord : Continuous coneCoord := by
  have hz : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => zCoord y.1 :=
    differentiable_zCoord.continuous.comp continuous_subtype_val
  have hw : Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => wCoord y.1 :=
    differentiable_wCoord.continuous.comp continuous_subtype_val
  refine Continuous.prodMk (Continuous.smul (Continuous.div hw.norm
    (hz.norm.max continuous_const) fun y => ?_) hz) hw
  exact (lt_of_lt_of_le (by norm_num) (le_max_right _ _)).ne'

/-- The first component of the cone coordinate has the norm of `w` where `|w| ≤ 1/2`. -/
theorem norm_coneCoord_fst {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : ‖wCoord y.1‖ ≤ 1 / 2) : ‖(coneCoord y).1‖ = ‖wCoord y.1‖ := by
  have hz := one_half_le_norm_zCoord h
  have hz0 : ‖zCoord y.1‖ ≠ 0 := by linarith
  change ‖(‖wCoord y.1‖ / max ‖zCoord y.1‖ (1 / 2)) • zCoord y.1‖ = _
  rw [max_eq_left hz, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    div_mul_cancel₀ _ hz0]

/-- The cone coordinate on the crushed sphere of the great circle; the point to which the circle
is crushed goes to the origin. -/
noncomputable def coneQuot : CrushedSphere greatCircle → ℂ × ℂ :=
  Quot.lift coneCoord fun x y ⟨i, hx, hy⟩ => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hx0 := (mem_range_greatCircle_iff x).1 hx
    have hy0 := (mem_range_greatCircle_iff y).1 hy
    simp [coneCoord, hx0, hy0]

/-- The cone coordinate of the class of a point. -/
theorem coneQuot_mk (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    coneQuot (CrushedSphere.mk greatCircle y) = coneCoord y :=
  rfl

/-- The cone coordinate is continuous on the crushed sphere. -/
theorem continuous_coneQuot : Continuous coneQuot :=
  continuous_quot_lift _ continuous_coneCoord

/-- The second component of the cone coordinate is the coordinate `w`. -/
theorem coneQuot_snd (q : CrushedSphere greatCircle) : (coneQuot q).2 = wQuot q := by
  obtain ⟨y, rfl⟩ := (isQuotientMap_mk greatCircle).surjective q
  rfl

/-- The part `|w| ≤ 1/2` of the crushed sphere of the great circle. -/
def coneNhd : Set (CrushedSphere greatCircle) :=
  {q | ‖wQuot q‖ ≤ 1 / 2}

/-- The part `|w| ≤ 1/2` of the crushed sphere is closed. -/
theorem isClosed_coneNhd : IsClosed coneNhd :=
  isClosed_le continuous_wQuot.norm continuous_const

/-- The part `|w| ≤ 1/2` of the crushed sphere is a neighbourhood of the point to which the
circle is crushed. -/
theorem coneNhd_mem_nhds : coneNhd ∈ 𝓝 (CrushedSphere.mk greatCircle (greatCircle 0 0)) := by
  have ho : IsOpen {q : CrushedSphere greatCircle | ‖wQuot q‖ < 1 / 2} :=
    isOpen_lt continuous_wQuot.norm continuous_const
  refine Filter.mem_of_superset (ho.mem_nhds ?_)
    fun q (hq : ‖wQuot q‖ < 1 / 2) => (hq.le : ‖wQuot q‖ ≤ 1 / 2)
  change ‖wQuot _‖ < 1 / 2
  rw [(wQuot_eq_zero_iff _).2 rfl, norm_zero]
  norm_num

/-- On the part `|w| ≤ 1/2` the two components of the cone coordinate have the same norm. -/
theorem norm_coneQuot_fst {q : CrushedSphere greatCircle} (h : q ∈ coneNhd) :
    ‖(coneQuot q).1‖ = ‖wQuot q‖ := by
  obtain ⟨y, rfl⟩ := (isQuotientMap_mk greatCircle).surjective q
  exact norm_coneCoord_fst h

/-- The cone coordinate, as a map of the part `|w| ≤ 1/2` of the crushed sphere into the part of
the cone over the torus within the radius `1/2`. -/
noncomputable def coneMap (q : coneNhd) : ConeQuotient.torusConeBall (1 / 2) :=
  ⟨⟨coneQuot q.1, (norm_coneQuot_fst q.2).trans (by rw [coneQuot_snd])⟩,
    (norm_coneQuot_fst q.2).le.trans q.2⟩

/-- The cone map is continuous. -/
theorem continuous_coneMap : Continuous coneMap :=
  Continuous.subtype_mk
    (Continuous.subtype_mk (continuous_coneQuot.comp continuous_subtype_val) _) _

/-- The cone map is injective. -/
theorem coneMap_injective : Function.Injective coneMap := by
  rintro ⟨q1, h1⟩ ⟨q2, h2⟩ h
  have h' : coneQuot q1 = coneQuot q2 :=
    congrArg (fun u : ConeQuotient.torusConeBall (1 / 2) =>
      ((u : ConeQuotient.torusCone) : ℂ × ℂ)) h
  apply Subtype.ext
  obtain ⟨x, rfl⟩ := (isQuotientMap_mk greatCircle).surjective q1
  obtain ⟨y, rfl⟩ := (isQuotientMap_mk greatCircle).surjective q2
  change ‖wCoord x.1‖ ≤ 1 / 2 at h1
  change ‖wCoord y.1‖ ≤ 1 / 2 at h2
  rw [coneQuot_mk, coneQuot_mk] at h'
  have hw : wCoord x.1 = wCoord y.1 := congrArg Prod.snd h'
  by_cases hw0 : wCoord x.1 = 0
  · exact Quot.sound ⟨0, (mem_range_greatCircle_iff x).2 hw0,
      (mem_range_greatCircle_iff y).2 (hw ▸ hw0)⟩
  · have hzx := one_half_le_norm_zCoord h1
    have hzy := one_half_le_norm_zCoord h2
    have hnorm : ‖zCoord x.1‖ = ‖zCoord y.1‖ := by
      have hx := norm_zCoord_sq_add_norm_wCoord_sq x
      have hy := norm_zCoord_sq_add_norm_wCoord_sq y
      rw [hw] at hx
      have : ‖zCoord x.1‖ ^ 2 = ‖zCoord y.1‖ ^ 2 := by linarith
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
    have h1' : (‖wCoord x.1‖ / ‖zCoord x.1‖) • zCoord x.1 =
        (‖wCoord x.1‖ / ‖zCoord x.1‖) • zCoord y.1 := by
      have := congrArg Prod.fst h'
      simp only [coneCoord] at this
      rwa [max_eq_left hzx, max_eq_left hzy, ← hw, ← hnorm] at this
    have hc : ‖wCoord x.1‖ / ‖zCoord x.1‖ ≠ 0 :=
      div_ne_zero (norm_ne_zero_iff.2 hw0) (by linarith)
    have hz : zCoord x.1 = zCoord y.1 := smul_right_injective ℂ hc h1'
    change CrushedSphere.mk greatCircle x = CrushedSphere.mk greatCircle y
    rw [Subtype.ext (eq_of_zCoord_eq_of_wCoord_eq hz hw)]

/-- The cone map is surjective. -/
theorem coneMap_surjective : Function.Surjective coneMap := by
  rintro ⟨⟨⟨a, b⟩, hab⟩, hball⟩
  change ‖a‖ = ‖b‖ at hab
  change ‖a‖ ≤ 1 / 2 at hball
  by_cases ha : a = 0
  · have hb : b = 0 := norm_eq_zero.1 (by rw [← hab, ha, norm_zero])
    refine ⟨⟨CrushedSphere.mk greatCircle (greatCircle 0 0),
      mem_of_mem_nhds coneNhd_mem_nhds⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change coneQuot (CrushedSphere.mk greatCircle (greatCircle 0 0)) = (a, b)
    have hw0 := (mem_range_greatCircle_iff (greatCircle 0 0)).1 (mem_range_self 0)
    rw [coneQuot_mk, ha, hb]
    simp [coneCoord, hw0]
  · have hρ : 0 < ‖a‖ := norm_pos_iff.2 ha
    have hsq : 0 < 1 - ‖a‖ ^ 2 := by nlinarith
    set s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2) / ‖a‖ with hs
    have hs0 : 0 < s := div_pos (Real.sqrt_pos.2 hsq) hρ
    have hs2 : s ^ 2 * ‖a‖ ^ 2 = 1 - ‖a‖ ^ 2 := by
      rw [hs, div_pow, Real.sq_sqrt hsq.le, div_mul_cancel₀ _ (pow_ne_zero 2 hρ.ne')]
    have ha2 : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hb2 : ‖a‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
      rw [hab, Complex.sq_norm, Complex.normSq_apply]
      ring
    let y0 : EuclideanSpace ℝ (Fin 4) := !₂[s * a.re, s * a.im, b.re, b.im]
    have hy0 : y0 ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
      rw [mem_sphere_zero_iff_norm]
      have h2 : ‖y0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [y0, Real.norm_eq_abs, sq_abs]
        simp
        nlinarith
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
    have hz0 : zCoord y0 = s • a := by
      apply Complex.ext <;> simp [zCoord, y0]
    have hw0 : wCoord y0 = b := by
      apply Complex.ext <;> simp [wCoord, y0]
    have hmem : ‖wCoord (⟨y0, hy0⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1).1‖ ≤ 1 / 2 := by
      rw [hw0, ← hab]
      exact hball
    refine ⟨⟨CrushedSphere.mk greatCircle ⟨y0, hy0⟩, hmem⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change coneCoord ⟨y0, hy0⟩ = (a, b)
    have hz := one_half_le_norm_zCoord hmem
    simp only [coneCoord]
    rw [max_eq_left hz, hz0, hw0, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, ← hab, smul_smul]
    refine Prod.ext ?_ rfl
    have : ‖a‖ / (s * ‖a‖) * s = 1 := by
      field_simp
    simp only
    rw [this, one_smul]

/-- **The crushed great circle is a cone point over the torus**: the point to which the great
circle is crushed has a neighbourhood in the crushed sphere that is a cone over the torus. -/
theorem exists_isConeNeighborhood_torus :
    ∃ U : Set (CrushedSphere greatCircle),
      IsConeNeighborhood (CrushedSphere.mk greatCircle (greatCircle 0 0)) U (Circle × Circle) := by
  have : CompactSpace (CrushedSphere greatCircle) := Quot.compactSpace
  have : CompactSpace coneNhd := isCompact_iff_compactSpace.1 isClosed_coneNhd.isCompact
  let e : coneNhd ≃ₜ ConeQuotient.torusConeBall (1 / 2) :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective coneMap ⟨coneMap_injective, coneMap_surjective⟩) continuous_coneMap
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨coneNhd, IsConeNeighborhood.of_homeomorph coneNhd_mem_nhds
    ((ConeQuotient.torusConeHomeo hr).trans e.symm) (1, 1) ?_⟩
  refine congrArg Subtype.val ((Homeomorph.symm_apply_eq (h := e)
    (x := ⟨_, mem_of_mem_nhds coneNhd_mem_nhds⟩)).2 ?_)
  refine Subtype.ext ((ConeQuotient.torusConeHomeo_vertex hr (1, 1)).trans (Subtype.ext ?_))
  change (0 : ℂ × ℂ) = coneCoord (greatCircle 0 0)
  have hw0 := (mem_range_greatCircle_iff (greatCircle 0 0)).1 (mem_range_self 0)
  rw [show coneCoord (greatCircle 0 0) = (0, 0) by simp [coneCoord, hw0]]
  rfl

/-- Every neighbourhood of the point to which the great circle is crushed contains all points
with small `|w|`. -/
theorem exists_norm_wQuot_lt_subset {U : Set (CrushedSphere greatCircle)}
    (hU : U ∈ 𝓝 (CrushedSphere.mk greatCircle (greatCircle 0 0))) :
    ∃ δ > 0, ∀ q, ‖wQuot q‖ < δ → q ∈ U := by
  have : CompactSpace (CrushedSphere greatCircle) := Quot.compactSpace
  obtain ⟨O, hOU, hO, hpO⟩ := mem_nhds_iff.1 hU
  by_cases hne : (Oᶜ).Nonempty
  · obtain ⟨q0, hq0, hmin⟩ := hO.isClosed_compl.isCompact.exists_isMinOn hne
      continuous_wQuot.norm.continuousOn
    have hpos : 0 < ‖wQuot q0‖ := by
      rw [norm_pos_iff, Ne, wQuot_eq_zero_iff]
      rintro rfl
      exact hq0 hpO
    refine ⟨‖wQuot q0‖, hpos, fun q hq => hOU ?_⟩
    by_contra hqO
    exact absurd (isMinOn_iff.1 hmin q hqO) (not_le.2 hq)
  · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
    exact ⟨1, one_pos, fun q _ => hOU (hne ▸ mem_univ q)⟩

/-- **The crushed great circle is a singular point**: the point to which the great circle is
crushed has no neighbourhood in the crushed sphere that is a cone over the 2-sphere.  A small
circle around the great circle, in a disc across it, is a loop off the point that is not
null-homotopic there, the coordinate `w / |w|` carrying it once around the circle. -/
theorem isConeSingularPoint_mk_greatCircle :
    IsConeSingularPoint (CrushedSphere.mk greatCircle (greatCircle 0 0)) := by
  rintro ⟨U, hU⟩
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hsc := hU.simplyConnectedSpace_ne
  obtain ⟨δ, hδ, hsub⟩ := exists_norm_wQuot_lt_subset hU.mem_nhds
  have hc : 0 < δ / 2 := by positivity
  -- the map to the circle
  have hne : ∀ u : {u : U // u ≠ ⟨_, mem_of_mem_nhds hU.mem_nhds⟩},
      ‖wQuot (u.1 : CrushedSphere greatCircle)‖ ≠ 0 := by
    rintro ⟨u, hu⟩ h0
    exact hu (Subtype.ext ((wQuot_eq_zero_iff _).1 (norm_eq_zero.1 h0)))
  let ρ : C({u : U // u ≠ ⟨_, mem_of_mem_nhds hU.mem_nhds⟩}, Circle) :=
    ⟨fun u => ⟨(‖wQuot (u.1 : CrushedSphere greatCircle)‖⁻¹ : ℝ) •
          wQuot (u.1 : CrushedSphere greatCircle),
        mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne u)])⟩,
      Continuous.subtype_mk (Continuous.smul
        (Continuous.inv₀ (continuous_norm.comp
          (continuous_wQuot.comp (continuous_subtype_val.comp continuous_subtype_val))) hne)
        (continuous_wQuot.comp (continuous_subtype_val.comp continuous_subtype_val))) _⟩
  -- the loop
  let R : ℝ := Real.sqrt (1 + (δ / 2) ^ 2)
  have hR : 1 ≤ R := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (δ / 2)])
  have hR0 : 0 < R := by linarith
  have hc' : 0 < R⁻¹ * (δ / 2) := by positivity
  have hcδ : R⁻¹ * (δ / 2) < δ := by
    have : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
    nlinarith
  let y : unitInterval → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun s =>
    tubeMap 0 (0, (δ / 2) • (Circle.exp (2 * Real.pi * s) : ℂ))
  have hrho : ∀ s : unitInterval,
      rho (0, (δ / 2) • (Circle.exp (2 * Real.pi * s) : ℂ)) = R := fun s => by
    unfold rho
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hc.le]
  have hw : ∀ s : unitInterval, wCoord (y s).1 =
      (R⁻¹ * (δ / 2)) • (Circle.exp (2 * Real.pi * s) : ℂ) := fun s => by
    change wCoord (tubeFun 0 _) = _
    rw [wCoord_tubeFun, hrho]
    simp [twist, mul_smul]
  have hnorm : ∀ s : unitInterval, ‖wCoord (y s).1‖ = R⁻¹ * (δ / 2) := fun s => by
    rw [hw, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hc'.le]
  have hy : Continuous y := by
    have h1 : Continuous fun s : unitInterval => (Circle.exp (2 * Real.pi * s) : ℂ) :=
      continuous_subtype_val.comp
        (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val))
    exact (contMDiff_tubeMap 0).continuous.comp (continuous_const.prodMk (h1.const_smul (δ / 2)))
  let γ : unitInterval → {u : U // u ≠ ⟨_, mem_of_mem_nhds hU.mem_nhds⟩} := fun s =>
    ⟨⟨CrushedSphere.mk greatCircle (y s), hsub _ (by rw [wQuot_mk, hnorm]; exact hcδ)⟩,
      fun h0 => by
        have h1 := (wQuot_eq_zero_iff _).2 (congrArg Subtype.val h0)
        have h2 := hnorm s
        rw [wQuot_mk] at h1
        rw [h1, norm_zero] at h2
        exact hc'.ne h2⟩
  have hγ : Continuous γ :=
    Continuous.subtype_mk (Continuous.subtype_mk
      ((isQuotientMap_mk greatCircle).continuous.comp hy) _) _
  let π : Path (γ 0) (γ 0) :=
    { toFun := γ
      continuous_toFun := hγ
      source' := rfl
      target' := by
        apply Subtype.ext
        apply Subtype.ext
        simp [γ, y] }
  refine Path.not_homotopic_refl_of_circle_exp π ρ (fun s => ?_)
    (SimplyConnectedSpace.paths_homotopic _ _)
  apply Circle.ext
  change (‖wQuot (CrushedSphere.mk greatCircle (y s))‖⁻¹ : ℝ) •
    wQuot (CrushedSphere.mk greatCircle (y s)) = _
  rw [wQuot_mk, hnorm, hw, smul_smul, inv_mul_cancel₀ hc'.ne', one_smul]

/-- The point of the crushed sphere of the great circle given by a point of the sphere is
singular exactly when the point lies on the circle: the crushed sphere has one singular point. -/
theorem isConeSingularPoint_mk_greatCircle_iff (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsConeSingularPoint (CrushedSphere.mk greatCircle y) ↔ y ∈ greatCircle.carrier := by
  constructor
  · intro h
    by_contra hy
    exact h (exists_isConeNeighborhood_sphere hy)
  · intro hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hq : CrushedSphere.mk greatCircle y =
        CrushedSphere.mk greatCircle (greatCircle 0 0) :=
      Quot.sound ⟨0, hi, mem_range_self 0⟩
    rw [hq]
    exact isConeSingularPoint_mk_greatCircle

/-- **The crushed sphere of the great circle is a pseudo 3-manifold**: the point to which the
circle is crushed has a neighbourhood that is a cone over the torus, and every other point one
that is a cone over the 2-sphere. -/
theorem isPseudoThreeManifold_greatCircle :
    IsPseudoThreeManifold (CrushedSphere greatCircle) := by
  intro q
  obtain ⟨y, rfl⟩ := (isQuotientMap_mk greatCircle).surjective q
  by_cases hy : y ∈ greatCircle.carrier
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hq : CrushedSphere.mk greatCircle y =
        CrushedSphere.mk greatCircle (greatCircle 0 0) :=
      Quot.sound ⟨0, hi, mem_range_self 0⟩
    rw [hq]
    obtain ⟨U, hU⟩ := exists_isConeNeighborhood_torus
    exact ⟨Circle × Circle, inferInstance, ConeQuotient.chartedSpaceTorus, inferInstance,
      inferInstance, inferInstance, U, hU⟩
  · obtain ⟨U, hU⟩ := exists_isConeNeighborhood_sphere hy
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    exact ⟨sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, inferInstance, inferInstance, inferInstance,
      inferInstance, connectedSpace_sphere_three, U, hU⟩

end CrushedSphere

end Link

end Knot
