import Canon.Lemmas.Links2.Surface.CrushedBalls
import Canon.Lemmas.Surface.PeripheralAroundChart
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.CutCapData
import Canon.Published2.Surface.CutAndCap

/-!
# Cutting along a collared circle and capping

In the proofs about the complexity of surfaces a surface `Y` with two marked points is obtained from
`X` by cutting along a circle with a collar and capping if `Y` without the points is `X` without the
circle, and the two sides of the collar run into the points. Officially the surface `X` is cut open
along the circle and two discs are glued to the new boundary circles. Each of the two comes from the
other: the open collar shrinks to a boundary circle, and a disc shrinks to its centre.

## Main definitions

* `Published2.Links.CutAndCap.capMap`: a cylinder with a point added at one end, as a disc.
* `Published2.Links.CutAndCap.squeeze`: the radial map of the plane onto a disc of radius `R > 1`
  that keeps the unit circle.

## Main results

* `Published2.Links.CutAndCap.exists_isCutAndCap_iff`: the two notions agree for all Hausdorff
  spaces.
-/

open Set Metric Topology Filter Function Canon.Collar Published2.Links.CrushedBalls

noncomputable section

universe u

namespace Published2.Links.CutAndCap

section Cap

/-- Polar coordinates of the plane without the origin. -/
def polar : ({0}ᶜ : Set ℂ) ≃ₜ Circle × Ioi (0 : ℝ) := homeomorphUnitSphereProd ℂ

/-- The second polar coordinate is the norm. -/
theorem polar_snd (w : ({0}ᶜ : Set ℂ)) : ((polar w).2 : ℝ) = ‖(w : ℂ)‖ := div_one _

variable {Y : Type*} (g : Circle × Ioi (0 : ℝ) → Y) (p : Y)

/-- The cylinder `g` with the point `p` added at its lower end, as a map of the plane. -/
def capMap (w : ℂ) : Y := open scoped Classical in if hw : w = 0 then p else g (polar ⟨w, hw⟩)

/-- The added point is the centre. -/
theorem capMap_zero : capMap g p 0 = p := dif_pos rfl

/-- The other points are those of the cylinder. -/
theorem capMap_of_ne {w : ℂ} (hw : w ≠ 0) : capMap g p w = g (polar ⟨w, hw⟩) := dif_neg hw

variable {g p} [TopologicalSpace Y]

/-- If the cylinder is open in the surface and runs into the point, then the map is an open
embedding of the plane. -/
theorem isOpenEmbedding_capMap (hg : IsOpenEmbedding g) (hp : p ∉ range g)
    (hpi : p ∈ Canon.manifoldInterior 2 Y) (ht : Tendsto g (Canon.towardWall (Ioi 0)) (𝓝 p)) :
    IsOpenEmbedding (capMap g p) := by
  have hgp := hg.comp polar.isOpenEmbedding
  have hc : Continuous (capMap g p) := continuous_iff_continuousAt.2 fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · intro W hW
      rw [capMap_zero] at hW
      obtain ⟨A, hA, hAW⟩ := ht hW
      obtain ⟨ε, hε, hεA⟩ := Metric.mem_nhds_iff.1 hA
      refine Metric.mem_nhds_iff.2 ⟨ε, hε, fun v hv => ?_⟩
      show capMap g p v ∈ W
      rcases eq_or_ne v 0 with rfl | hv0
      · exact (capMap_zero g p).symm ▸ mem_of_mem_nhds hW
      · rw [capMap_of_ne g p hv0]
        exact hAW (hεA (by simpa [polar_snd] using hv))
    · refine ContinuousOn.continuousAt ?_ (isOpen_compl_singleton.mem_nhds hw)
      exact continuousOn_iff_continuous_domRestrict.2
        (hgp.continuous.congr fun v => (capMap_of_ne g p v.2).symm)
  have hi : Injective (capMap g p) := fun v w h => by
    rcases eq_or_ne v 0 with rfl | hv <;> rcases eq_or_ne w 0 with rfl | hw
    · rfl
    · exact absurd ⟨_, (capMap_of_ne g p hw).symm.trans (h.symm.trans (capMap_zero g p))⟩ hp
    · exact absurd ⟨_, (capMap_of_ne g p hv).symm.trans (h.trans (capMap_zero g p))⟩ hp
    · rw [capMap_of_ne g p hv, capMap_of_ne g p hw] at h
      exact congrArg Subtype.val (hgp.injective h)
  -- all values are interior points of the surface
  have hU : IsOpen (Canon.manifoldInterior 2 Y) := isOpen_iff_mem_nhds.2 fun y ⟨φ, hφ⟩ =>
    mem_of_superset (φ.open_source.mem_nhds hφ) fun z hz => ⟨φ, hz⟩
  have hm : ∀ w, capMap g p w ∈ Canon.manifoldInterior 2 Y := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · exact (capMap_zero g p).symm ▸ hpi
    · rw [capMap_of_ne g p hw]
      have h : Surface.IsPlanarAt (⟨w, hw⟩ : ({0}ᶜ : Set ℂ)) :=
        (Surface.isPlanarAt_subtype_iff isOpen_compl_singleton).1
          ((Surface.isPlanarAt_homeomorph_iff Complex.orthonormalBasisOneI.repr.toHomeomorph).1
            (Surface.isPlanarAt_euclideanSpace _))
      exact h.map hgp
  exact hU.isOpenEmbedding_subtypeVal.comp (Surface.isOpenEmbedding_of_injective_of_isPlanarAt
    (fun x => (Surface.isPlanarAt_subtype_iff hU).1 x.2) (hc.subtype_mk hm)
    fun v w h => hi (congrArg Subtype.val h))

omit [TopologicalSpace Y] in
/-- The points over a set of the plane that is given by a condition on the norm. -/
theorem mem_image_capMap {W : Set ℂ} {P : ℝ → Prop} (hW : ∀ w, w ∈ W ↔ P ‖w‖) {y : Y} :
    y ∈ capMap g p '' W ↔ P 0 ∧ p = y ∨ ∃ z, P z.2 ∧ g z = y := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases eq_or_ne w 0 with rfl | h
    · exact .inl ⟨by simpa using (hW 0).1 hw, (capMap_zero g p).symm⟩
    · exact .inr ⟨_, (polar_snd ⟨w, h⟩).symm ▸ (hW w).1 hw, (capMap_of_ne g p h).symm⟩
  · rintro (⟨h, rfl⟩ | ⟨z, hz, rfl⟩)
    · exact ⟨0, (hW 0).2 (by simpa using h), capMap_zero g p⟩
    · obtain ⟨w, rfl⟩ := polar.surjective z
      exact ⟨w, (hW w).2 (polar_snd w ▸ hz), capMap_of_ne g p w.2⟩

end Cap

section OfCollar

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] {e : C(Circle × ℝ, X)}
  (he : IsOpenEmbedding e) (j : C(rest e, Y))

/-- The signs of the two sides of a collar. -/
def sideSign : Fin 2 → ℝ := ![1, -1]

/-- The signs have absolute value one. -/
theorem abs_sideSign (i : Fin 2) : |sideSign i| = 1 := by fin_cases i <;> simp [sideSign]

/-- The signs are not zero. -/
theorem sideSign_ne_zero (i : Fin 2) : sideSign i ≠ 0 := fun h => by simpa [h] using abs_sideSign i

/-- The two signs differ. -/
theorem sideSign_injective : Injective sideSign := fun i k h => by
  fin_cases i <;> fin_cases k <;> first | rfl | (norm_num [sideSign] at h)

/-- A level of the collar lies on one of the two sides. -/
theorem exists_sideSign_mul_abs {t : ℝ} (ht : t ≠ 0) : ∃ i, sideSign i * |t| = t := by
  rcases ht.lt_or_gt with h | h
  · exact ⟨1, by simp [sideSign, abs_of_neg h]⟩
  · exact ⟨0, by simp [sideSign, abs_of_pos h]⟩

/-- One side of the collar in the new surface. -/
def sideMap (i : Fin 2) (z : Circle × Ioi (0 : ℝ)) : Y :=
  j ⟨e (z.1, sideSign i * z.2), apply_mem_rest he _ (mul_ne_zero (sideSign_ne_zero i) z.2.2.ne')⟩

variable {j}

/-- A side of the collar is open in the new surface. -/
theorem isOpenEmbedding_sideMap (hj : IsOpenEmbedding j) (i : Fin 2) :
    IsOpenEmbedding (sideMap he j i) := by
  refine hj.comp (.of_comp _ (Canon.isClosed_wall e).isOpen_compl.isOpenEmbedding_subtypeVal
    (he.comp (IsOpenEmbedding.id.prodMap ((Homeomorph.mulLeft₀ _
      (sideSign_ne_zero i)).isOpenEmbedding.comp isOpen_Ioi.isOpenEmbedding_subtypeVal))))

variable {p q : Y}

omit [T2Space X] in
/-- The surface without the two points is the old surface without the circle if the two sides of the
collar run into the points. -/
theorem isCutAndCap_of_tendsto (hj : IsOpenEmbedding j) (hpq : p ≠ q)
    (hp : p ∈ Canon.manifoldInterior 2 Y) (hq : q ∈ Canon.manifoldInterior 2 Y)
    (hr : range j = {p, q}ᶜ) (h0 : Tendsto (sideMap he j 0) (Canon.towardWall (Ioi 0)) (𝓝 p))
    (h1 : Tendsto (sideMap he j 1) (Canon.towardWall (Ioi 0)) (𝓝 q)) :
    Canon.IsCutAndCap he j p q where
  isOpenEmbedding := hj
  ne := hpq
  mem_interior_left := hp
  mem_interior_right := hq
  range_eq := hr
  tendsto_left := h0.congr fun z => congrArg j (Subtype.ext (by simp [sideSign, side]))
  tendsto_right := by
    let ν : Circle × Iio (0 : ℝ) → Circle × Ioi (0 : ℝ) := fun z =>
      (z.1, ⟨-(z.2 : ℝ), mem_Ioi.2 (neg_pos.2 z.2.2)⟩)
    have hν : Tendsto ν (Canon.towardWall (Iio 0)) (Canon.towardWall (Ioi 0)) :=
      tendsto_comap_iff.2 (by
        simpa [Canon.towardWall, Function.comp_def, ν] using (continuous_neg.tendsto (0 : ℝ)).comp
          (tendsto_comap (f := fun z : Circle × Iio (0 : ℝ) => (z.2 : ℝ)) (x := 𝓝 0)))
    exact (h1.comp hν).congr fun z => congrArg j (Subtype.ext (by simp [sideSign, side, ν]))

variable (h : Canon.IsCutAndCap he j p q)
include h

omit [T2Space X] in
/-- The two sides of the collar run into the two points. -/
theorem tendsto_sideMap (i : Fin 2) :
    Tendsto (sideMap he j i) (Canon.towardWall (Ioi 0)) (𝓝 (![p, q] i)) := by
  fin_cases i
  · refine h.tendsto_left.congr fun z => congrArg j (Subtype.ext ?_)
    simp [sideSign, side]
  · let ν : Circle × Ioi (0 : ℝ) → Circle × Iio (0 : ℝ) := fun z =>
      (z.1, ⟨-(z.2 : ℝ), mem_Iio.2 (neg_lt_zero.2 z.2.2)⟩)
    have hν : Tendsto ν (Canon.towardWall (Ioi 0)) (Canon.towardWall (Iio 0)) :=
      tendsto_comap_iff.2 (by
        simpa [Canon.towardWall, Function.comp_def, ν] using (continuous_neg.tendsto (0 : ℝ)).comp
          (tendsto_comap (f := fun z : Circle × Ioi (0 : ℝ) => (z.2 : ℝ)) (x := 𝓝 0)))
    refine (h.tendsto_right.comp hν).congr fun z => congrArg j (Subtype.ext ?_)
    simp [sideSign, side, ν]

/-- A surface that is cut along a collared circle and capped in the sense of the proofs is so in the
official sense. -/
theorem exists_isCutAndCap : ∃ (S : Set X) (π : S → X) (ι : S → Y) (D : Fin 2 → ℂ → Y),
    Surface.IsCutAndCap (e '' (univ ×ˢ {0})) π ι D ∧ ∀ i, D i 0 = ![p, q] i := by
  let S : Set X := (e '' (univ ×ˢ ball 0 1))ᶜ
  have hS : IsClosed S := (he.isOpenMap _ (isOpen_univ.prod isOpen_ball)).isClosed_compl
  have hSr : ∀ x ∈ S, x ∈ rest e := fun x hx h => hx (image_mono (prod_mono_right
    (singleton_subset_iff.2 (mem_ball_self one_pos))) h)
  let ι : S → Y := fun s => j ⟨s, hSr s s.2⟩
  let D : Fin 2 → ℂ → Y := fun i => capMap (sideMap he j i) (![p, q] i)
  have hpj : ∀ i x, j x ≠ ![p, q] i := fun i x hx => by
    have : j x ∈ ({p, q}ᶜ : Set Y) := h.range_eq ▸ mem_range_self x
    fin_cases i
    exacts [this (.inl hx), this (.inr hx)]
  have hD : ∀ i, IsOpenEmbedding (D i) := fun i => isOpenEmbedding_capMap
    (isOpenEmbedding_sideMap he h.isOpenEmbedding i) (fun ⟨z, hz⟩ => hpj i _ hz)
    (by fin_cases i; exacts [h.mem_interior_left, h.mem_interior_right]) (tendsto_sideMap he h i)
  -- the points of the old surface in the discs
  have hjD : ∀ i x {W : Set ℂ} {P : ℝ → Prop}, (∀ w, w ∈ W ↔ P ‖w‖) →
      (j x ∈ D i '' W ↔ ∃ (z : Circle) (t : ℝ), 0 < t ∧ P t ∧ e (z, sideSign i * t) = x) := by
    intro i x W P hW
    rw [mem_image_capMap hW]
    constructor
    · rintro (⟨-, hx⟩ | ⟨z, hz, hx⟩)
      · exact absurd hx.symm (hpj i x)
      · exact ⟨z.1, z.2, z.2.2, hz, congrArg Subtype.val (h.isOpenEmbedding.injective hx)⟩
    · rintro ⟨z, t, ht, hP, hx⟩
      exact .inr ⟨(z, ⟨t, ht⟩), hP, congrArg j (Subtype.ext hx)⟩
  have hSe : ∀ (z : Circle) (t : ℝ), 1 ≤ |t| → e (z, t) ∈ S := fun z t ht ⟨x, hx, hxe⟩ => by
    rw [he.injective hxe] at hx
    exact (mem_ball_zero_iff.1 hx.2).not_ge ht
  have hcc : ∀ i (s : S), s ∈ Surface.cappedCircle ι D i ↔ ∃ z, e (z, sideSign i) = s := by
    intro i s
    refine (hjD i _ (P := (· = 1)) fun w => mem_sphere_zero_iff_norm).trans
      ⟨fun ⟨z, t, _, ht, hx⟩ => ⟨z, ?_⟩, fun ⟨z, hz⟩ => ⟨z, 1, one_pos, rfl, by rwa [mul_one]⟩⟩
    rwa [ht, mul_one] at hx
  have hrange : range ι = (⋃ i, D i '' ball 0 1)ᶜ := by
    refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨s, rfl⟩ hs
      obtain ⟨i, hi⟩ := mem_iUnion.1 hs
      obtain ⟨z, t, ht, ht1, hx⟩ := (hjD i _ (P := (· < 1)) fun w => mem_ball_zero_iff).1 hi
      refine s.2 ⟨_, ⟨trivial, mem_ball_zero_iff.2 ?_⟩, hx⟩
      rwa [Real.norm_eq_abs, abs_mul, abs_sideSign, one_mul, abs_of_pos ht]
    · obtain ⟨x, rfl⟩ : y ∈ range j := by
        rw [h.range_eq]
        rintro (rfl | rfl)
        exacts [hy (mem_iUnion.2 ⟨0, 0, mem_ball_self one_pos, capMap_zero _ _⟩),
          hy (mem_iUnion.2 ⟨1, 0, mem_ball_self one_pos, capMap_zero _ _⟩)]
      refine ⟨⟨x, ?_⟩, rfl⟩
      rintro ⟨⟨z, t⟩, ⟨-, ht⟩, hx⟩
      have ht0 : t ≠ 0 := fun h0 => x.2 ⟨(z, t), ⟨trivial, h0⟩, hx⟩
      obtain ⟨i, hi⟩ := exists_sideSign_mul_abs ht0
      exact hy (mem_iUnion.2 ⟨i, (hjD i _ (P := (· < 1)) fun w => mem_ball_zero_iff).2
        ⟨z, |t|, abs_pos.2 ht0, mem_ball_zero_iff.1 ht, hi.symm ▸ hx⟩⟩)
  refine ⟨S, fun s => crushAt he s, ι, D, ⟨?_, ⟨⟨h.isOpenEmbedding.isEmbedding.comp
    (IsEmbedding.inclusion hSr), ?_⟩, hD, ?_, locallyFinite_of_finite _, hrange⟩, fun i => ?_, ?_⟩,
    fun i => capMap_zero _ _⟩
  · refine ((isClosedMap_crushAt he).comp hS.isClosedEmbedding_subtypeVal.isClosedMap).isQuotientMap
      ((continuous_crushAt he).comp continuous_subtype_val) fun x => ?_
    by_cases hx : x ∈ e '' (univ ×ˢ {0})
    · obtain ⟨⟨z, _⟩, ⟨-, rfl⟩, rfl⟩ := hx
      refine ⟨⟨e (z, 1), hSe z 1 (by simp)⟩, (crushAt_apply he z 1).trans ?_⟩
      rw [crush_of_norm_le (by simp)]
    · obtain ⟨y, hy, hyx⟩ := (bijOn_crushAt he).surjOn hx
      exact ⟨⟨y, fun h => hy (image_mono (prod_mono_right ball_subset_closedBall) h)⟩, hyx⟩
  · rw [hrange]
    exact (isOpen_iUnion fun i => (hD i).isOpenMap _ isOpen_ball).isClosed_compl
  · intro i k hik
    refine disjoint_left.2 fun y hy hy' => ?_
    rw [mem_image_capMap (P := (· ≤ 1)) fun w => mem_closedBall_zero_iff] at hy hy'
    rcases hy with ⟨-, rfl⟩ | ⟨z, -, rfl⟩ <;> rcases hy' with ⟨-, h'⟩ | ⟨z', -, h'⟩
    · fin_cases i <;> fin_cases k
      exacts [hik rfl, h.ne h'.symm, h.ne h', hik rfl]
    · exact hpj i _ h'
    · exact hpj k _ h'.symm
    · have h1 : sideSign k * z'.2 = sideSign i * z.2 := congrArg Prod.snd
        (he.injective (congrArg Subtype.val (h.isOpenEmbedding.injective h')))
      have h2 : (z'.2 : ℝ) = z.2 := by
        have := congrArg abs h1
        rwa [abs_mul, abs_mul, abs_sideSign, abs_sideSign, one_mul, one_mul,
          abs_of_pos z.2.2.out, abs_of_pos z'.2.2.out] at this
      rw [h2] at h1
      exact hik (sideSign_injective (mul_right_cancel₀ z.2.2.out.ne' h1)).symm
  · have hcr : ∀ z, crushAt he (e (z, sideSign i)) = e (z, 0) := fun z => by
      rw [crushAt_apply, crush_of_norm_le (abs_sideSign i).le]
    refine ⟨fun s hs => ?_, fun s hs s' hs' hss => ?_, ?_⟩
    · obtain ⟨z, hz⟩ := (hcc i s).1 hs
      exact ⟨(z, 0), ⟨trivial, rfl⟩, (hcr z).symm.trans (congrArg (crushAt he) hz)⟩
    · obtain ⟨z, hz⟩ := (hcc i s).1 hs
      obtain ⟨z', hz'⟩ := (hcc i s').1 hs'
      simp only [← hz, ← hz', hcr] at hss
      obtain rfl : z = z' := congrArg Prod.fst (he.injective hss)
      exact Subtype.ext (hz.symm.trans hz')
    · rintro _ ⟨⟨z, _⟩, ⟨-, rfl⟩, rfl⟩
      exact ⟨⟨e (z, sideSign i), hSe z _ (abs_sideSign i).ge⟩, (hcc i _).2 ⟨z, rfl⟩, hcr z⟩
  · have hs : ∀ s : S, s ∉ ⋃ i, Surface.cappedCircle ι D i ↔
        s.1 ∈ (e '' (univ ×ˢ closedBall 0 1))ᶜ := fun s => by
      refine not_congr ⟨fun hs => ?_, ?_⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hs
        obtain ⟨z, hz⟩ := (hcc i s).1 hi
        exact ⟨_, ⟨trivial, mem_closedBall_zero_iff.2 (abs_sideSign i).le⟩, hz⟩
      · rintro ⟨⟨z, t⟩, ⟨-, ht⟩, hx⟩
        have ht1 : |t| = 1 := le_antisymm (mem_closedBall_zero_iff.1 ht) (not_lt.1 fun h =>
          s.2 ⟨(z, t), ⟨trivial, mem_ball_zero_iff.2 h⟩, hx⟩)
        rcases (abs_eq zero_le_one).1 ht1 with rfl | rfl
        exacts [mem_iUnion.2 ⟨0, (hcc 0 s).2 ⟨z, hx⟩⟩, mem_iUnion.2 ⟨1, (hcc 1 s).2 ⟨z, hx⟩⟩]
    refine ⟨fun s h => (bijOn_crushAt he).mapsTo ((hs s).1 h), fun s h s' h' e =>
      Subtype.ext ((bijOn_crushAt he).injOn ((hs s).1 h) ((hs s').1 h') e), fun y hy => ?_⟩
    obtain ⟨x, hx, hxy⟩ := (bijOn_crushAt he).surjOn hy
    let s : S := ⟨x, fun h => hx (image_mono (prod_mono_right ball_subset_closedBall) h)⟩
    exact ⟨s, (hs s).2 hx, hxy⟩

end OfCollar

section Squeeze

variable {R : ℝ}

/-- The radial map of the plane onto the disc of radius `R` that keeps the unit circle. -/
def squeeze (R : ℝ) (w : ℂ) : ℂ := (R / (R - 1 + ‖w‖)) • w

/-- The norm of the image. -/
theorem norm_squeeze (hR : 1 < R) (w : ℂ) : ‖squeeze R w‖ = R * ‖w‖ / (R - 1 + ‖w‖) := by
  have h : 0 < R - 1 + ‖w‖ := by linarith [norm_nonneg w]
  rw [squeeze, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) h.le)]
  ring

/-- The images lie in the open disc of radius `R`. -/
theorem norm_squeeze_lt (hR : 1 < R) (w : ℂ) : ‖squeeze R w‖ < R := by
  have h : 0 < R - 1 + ‖w‖ := by linarith [norm_nonneg w]
  rw [norm_squeeze hR, div_lt_iff₀ h]
  nlinarith

/-- Only the points of the unit disc go to the unit disc. -/
theorem norm_squeeze_le_one_iff (hR : 1 < R) {w : ℂ} : ‖squeeze R w‖ ≤ 1 ↔ ‖w‖ ≤ 1 := by
  have h : 0 < R - 1 + ‖w‖ := by linarith [norm_nonneg w]
  rw [norm_squeeze hR, div_le_one h]
  constructor <;> intro h' <;> nlinarith

/-- The unit disc is the image of itself. -/
theorem squeeze_surjOn (hR : 1 < R) : SurjOn (squeeze R) (closedBall 0 1) (closedBall 0 1) := by
  intro v hv
  have hv1 := mem_closedBall_zero_iff.1 hv
  have h : 0 < R - ‖v‖ := by linarith
  have h1 : squeeze R (((R - 1) / (R - ‖v‖)) • v) = v := by
    have h2 : 0 ≤ (R - 1) / (R - ‖v‖) := div_nonneg (by linarith) h.le
    rw [squeeze, norm_smul, Real.norm_of_nonneg h2, smul_smul]
    convert one_smul ℝ v
    have h3 : R - 1 + (R - 1) / (R - ‖v‖) * ‖v‖ = (R - 1) * R / (R - ‖v‖) := by
      field_simp
      ring
    have h4 : R - 1 ≠ 0 := by linarith
    have h5 : R ≠ 0 := by linarith
    rw [h3]
    field_simp
  exact ⟨_, mem_closedBall_zero_iff.2 ((norm_squeeze_le_one_iff hR).1
    ((congrArg norm h1).trans_le hv1)), h1⟩

/-- The map is an open embedding. -/
theorem isOpenEmbedding_squeeze (hR : 1 < R) : IsOpenEmbedding (squeeze R) := by
  have h : ∀ w : ℂ, R - 1 + ‖w‖ ≠ 0 := fun w => by linarith [norm_nonneg w]
  refine Surface.isOpenEmbedding_of_injective_of_isPlanarAt (fun w =>
    (Surface.isPlanarAt_homeomorph_iff Complex.orthonormalBasisOneI.repr.toHomeomorph).1
      (Surface.isPlanarAt_euclideanSpace _)) ?_ fun v w hvw => ?_
  · unfold squeeze
    fun_prop (disch := exact h _)
  · have h1 := congrArg norm hvw
    rw [norm_squeeze hR, norm_squeeze hR, div_eq_div_iff (h v) (h w)] at h1
    have h2 : ‖v‖ = ‖w‖ := by
      have h3 : (R * (R - 1)) * (‖v‖ - ‖w‖) = 0 := by linear_combination h1
      have h4 : R * (R - 1) ≠ 0 := by nlinarith
      linarith [(mul_eq_zero.1 h3).resolve_left h4]
    rw [squeeze, squeeze, h2] at hvw
    exact smul_right_injective ℂ (div_ne_zero (by linarith) (h w)) hvw

end Squeeze

section Side

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y]

omit [TopologicalSpace Y] [T2Space Y] in
/-- Something holds near the lower end of the cylinder if it holds up to some height. -/
theorem eventually_towardWall {P : Circle × Ioi (0 : ℝ) → Prop} :
    (∀ᶠ z in Canon.towardWall (Ioi 0), P z) ↔ ∃ ε > 0, ∀ z, (z.2 : ℝ) < ε → P z := by
  rw [Canon.towardWall, (nhds_basis_ball.comap _).eventually_iff]
  refine exists_congr fun ε => and_congr_right fun _ => forall_congr' fun z => ?_
  rw [mem_preimage, mem_ball_zero_iff, Real.norm_of_nonneg z.2.2.out.le]

/-- A cylinder whose lower end runs into two points runs into one of them. -/
theorem tendsto_or_tendsto {g : Circle × Ioi (0 : ℝ) → Y} (hg : Continuous g) {p q : Y}
    (hpq : p ≠ q) (h : ∀ W, IsOpen W → p ∈ W → q ∈ W → ∀ᶠ z in Canon.towardWall (Ioi 0), g z ∈ W) :
    Tendsto g (Canon.towardWall (Ioi 0)) (𝓝 p) ∨ Tendsto g (Canon.towardWall (Ioi 0)) (𝓝 q) := by
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation hpq
  obtain ⟨ε, hε, hεW⟩ := eventually_towardWall.1 (h _ (hU.union hV) (.inl hpU) (.inr hqV))
  have hconn : IsPreconnected {z : Circle × Ioi (0 : ℝ) | (z.2 : ℝ) < ε} := by
    have h1 : IsPreconnected {t : Ioi (0 : ℝ) | (t : ℝ) < ε} := by
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      convert isPreconnected_Ioo (a := (0 : ℝ)) (b := ε) using 1
      ext t
      simp [and_comm]
    convert (isPreconnected_univ (α := Circle)).prod h1 using 1
    ext z
    simp
  rcases (hconn.image g hg.continuousOn).subset_or_subset hU hV hUV (image_subset_iff.2 hεW)
    with h1 | h1
  · refine .inl fun W hW => ?_
    obtain ⟨W', hW', hW'o, hpW'⟩ := mem_nhds_iff.1 hW
    filter_upwards [h _ (hW'o.union hV) (.inl hpW') (.inr hqV), eventually_towardWall.2
      ⟨ε, hε, fun z hz => image_subset_iff.1 h1 hz⟩] with z hz hzU
    exact hz.elim (fun h => hW' h) fun h => absurd h (disjoint_left.1 hUV hzU)
  · refine .inr fun W hW => ?_
    obtain ⟨W', hW', hW'o, hqW'⟩ := mem_nhds_iff.1 hW
    filter_upwards [h _ (hU.union hW'o) (.inl hpU) (.inr hqW'), eventually_towardWall.2
      ⟨ε, hε, fun z hz => image_subset_iff.1 h1 hz⟩] with z hz hzV
    exact hz.elim (fun h => absurd hzV (disjoint_left.1 hUV h)) fun h => hW' h

end Side

section OfOfficial

variable {X Y S : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]
  [T2Space Y] {π : S → X} {ι : S → Y} {D : Fin 2 → ℂ → Y}

/-- The planes around the discs that cap a surface can be shrunk until they are disjoint. -/
theorem exists_isOpenEmbedding_squeeze (h : Surface.IsCapping ι D) :
    ∃ R > 1, IsOpenEmbedding fun p : Fin 2 × ℂ => D p.1 (squeeze R p.2) := by
  have hK : ∀ i, IsCompact (D i '' closedBall 0 1) := fun i =>
    (isCompact_closedBall 0 1).image (h.isOpenEmbedding i).continuous
  obtain ⟨U, V, hU, hV, hKU, hKV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact (hK 0) (hK 1)
    (h.disjoint zero_ne_one)
  have hδ : ∀ (i : Fin 2) (W : Set Y), IsOpen W → D i '' closedBall 0 1 ⊆ W →
      ∃ δ > 0, closedBall 0 (1 + δ) ⊆ D i ⁻¹' W := fun i W hW hi => by
    obtain ⟨δ, hδ, h'⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
      (hW.preimage (h.isOpenEmbedding i).continuous) (image_subset_iff.1 hi)
    rw [cthickening_closedBall hδ.le zero_le_one, add_comm] at h'
    exact ⟨δ, hδ, h'⟩
  obtain ⟨δ, hδ0, hδU⟩ := hδ 0 U hU hKU
  obtain ⟨δ', hδ'0, hδV⟩ := hδ 1 V hV hKV
  have hR : 1 < 1 + min δ δ' := by linarith [lt_min hδ0 hδ'0]
  have hsq := isOpenEmbedding_squeeze hR
  have hmem : ∀ w, squeeze (1 + min δ δ') w ∈ closedBall 0 (1 + δ) ∩ closedBall 0 (1 + δ') :=
    fun w => by
      have := (norm_squeeze_lt hR w).le
      exact ⟨mem_closedBall_zero_iff.2 (this.trans (by gcongr; exact min_le_left _ _)),
        mem_closedBall_zero_iff.2 (this.trans (by gcongr; exact min_le_right _ _))⟩
  have hne : ∀ v w, D 0 (squeeze (1 + min δ δ') v) ≠ D 1 (squeeze (1 + min δ δ') w) :=
    fun v w => disjoint_iff_forall_ne.1 hUV (hδU (hmem v).1) (hδV (hmem w).2)
  refine ⟨1 + min δ δ', hR, .of_continuous_injective_isOpenMap
    (continuous_prod_of_discrete_left.2 fun i =>
      (h.isOpenEmbedding i).continuous.comp hsq.continuous) ?_ fun O hO => ?_⟩
  · rintro ⟨i, v⟩ ⟨k, w⟩ hvw
    have hik : i = k := by
      fin_cases i <;> fin_cases k
      exacts [rfl, absurd hvw (hne v w), absurd hvw.symm (hne w v), rfl]
    subst hik
    exact Prod.ext rfl (hsq.injective ((h.isOpenEmbedding i).injective hvw))
  · have : (fun p : Fin 2 × ℂ => D p.1 (squeeze (1 + min δ δ') p.2)) '' O =
        ⋃ i, (D i ∘ squeeze (1 + min δ δ')) '' (Prod.mk i ⁻¹' O) := by
      ext y
      simp
    rw [this]
    exact isOpen_iUnion fun i => ((h.isOpenEmbedding i).comp hsq).isOpenMap _
      (hO.preimage (by fun_prop))

/-- A quotient map that is injective off a closed set is a homeomorphism there. -/
theorem isHomeomorph_restrictPreimage {c : Set X} (hπ : IsQuotientMap π) (hc : IsClosed c)
    (hi : InjOn π (π ⁻¹' c)ᶜ) : IsHomeomorph (cᶜ.restrictPreimage π) :=
  isHomeomorph_iff_isQuotientMap_injective.2 ⟨hπ.restrictPreimage_isOpen hc.isOpen_compl,
    fun x y h => Subtype.ext (hi x.2 y.2 (congrArg Subtype.val h))⟩

variable [T2Space X] {e : C(Circle × ℝ, X)} (he : IsOpenEmbedding e)

/-- A surface that is cut along a collared circle and capped in the official sense is so in the
sense of the proofs. -/
theorem exists_isCutAndCap_of_official (h : Surface.IsCutAndCap (e '' (univ ×ˢ {0})) π ι D) :
    ∃ j : C(rest e, Y), Canon.IsCutAndCap he j (D 0 0) (D 1 0) ∨
      Canon.IsCutAndCap he j (D 1 0) (D 0 0) := by
  obtain ⟨R, hR, hE⟩ := exists_isOpenEmbedding_squeeze h.isCapping
  let E : Fin 2 × ℂ → Y := fun p => D p.1 (squeeze R p.2)
  let f : S → Y := fun s => crushAt hE (ι s)
  let c : Set X := e '' (univ ×ˢ {0})
  let P : Set Y := E '' (univ ×ˢ {0})
  let C : Set S := ⋃ i, Surface.cappedCircle ι D i
  have hE1 : E '' (univ ×ˢ closedBall 0 1) = ⋃ i, D i '' closedBall 0 1 := by
    ext y
    constructor
    · rintro ⟨⟨i, w⟩, ⟨-, hw⟩, rfl⟩
      exact mem_iUnion.2 ⟨i, _, mem_closedBall_zero_iff.2 ((norm_squeeze_le_one_iff hR).2
        (mem_closedBall_zero_iff.1 hw)), rfl⟩
    · intro hy
      obtain ⟨i, v, hv, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨w, hw, rfl⟩ := squeeze_surjOn hR hv
      exact ⟨(i, w), ⟨trivial, hw⟩, rfl⟩
  have hιC : ∀ s, ι s ∈ E '' (univ ×ˢ closedBall 0 1) ↔ s ∈ C := fun s => by
    rw [hE1]
    constructor
    · intro hs
      obtain ⟨i, v, hv, hvs⟩ := mem_iUnion.1 hs
      refine mem_iUnion.2 ⟨i, v, mem_sphere_zero_iff_norm.2 ((mem_closedBall_zero_iff.1
        hv).antisymm (not_lt.1 fun hlt => ?_)), hvs⟩
      have : ι s ∈ (⋃ i, D i '' ball 0 1)ᶜ := h.isCapping.range_eq ▸ mem_range_self s
      exact this (mem_iUnion.2 ⟨i, v, mem_ball_zero_iff.2 hlt, hvs⟩)
    · intro hs
      obtain ⟨i, hi⟩ := mem_iUnion.1 hs
      exact mem_iUnion.2 ⟨i, image_mono sphere_subset_closedBall hi⟩
  have hπC : π ⁻¹' c = C := by
    ext s
    refine ⟨fun hs => by_contra fun hn => h.bijOn_compl.mapsTo hn hs, fun hs => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hs
    exact (h.bijOn_circle i).mapsTo hi
  have hfC : f ⁻¹' P = C := by
    ext s
    refine ⟨fun hs => by_contra fun hn => (bijOn_crushAt hE).mapsTo
      (fun h' => hn ((hιC s).1 h')) hs, fun hs => ?_⟩
    obtain ⟨⟨i, w⟩, ⟨-, hw⟩, hws⟩ := (hιC s).2 hs
    refine ⟨(i, 0), ⟨trivial, rfl⟩, ?_⟩
    show E (i, 0) = crushAt hE (ι s)
    rw [← hws]
    exact ((crushAt_apply hE i w).trans (by
      rw [crush_of_norm_le (mem_closedBall_zero_iff.1 hw)])).symm
  have hr : ∀ i w, 1 ≤ ‖w‖ → E (i, w) ∈ range ι := fun i w hw => by
    rw [h.isCapping.range_eq]
    intro hy
    obtain ⟨k, v, hv, hvw⟩ := mem_iUnion.1 hy
    obtain ⟨u, hu, rfl⟩ := squeeze_surjOn hR (ball_subset_closedBall hv)
    obtain rfl : u = w := congrArg Prod.snd (hE.injective (a₁ := (k, u)) (a₂ := (i, w)) hvw)
    have hu1 : ‖squeeze R u‖ < 1 := mem_ball_zero_iff.1 hv
    rw [norm_squeeze hR, div_lt_one (by linarith)] at hu1
    nlinarith
  have hf : IsQuotientMap f := by
    refine ((isClosedMap_crushAt hE).comp h.isCapping.isClosedEmbedding.isClosedMap).isQuotientMap
      ((continuous_crushAt hE).comp h.isCapping.isClosedEmbedding.continuous) fun y => ?_
    by_cases hy : y ∈ P
    · obtain ⟨⟨i, _⟩, ⟨-, rfl⟩, rfl⟩ := hy
      obtain ⟨s, hs⟩ := hr i 1 (by simp)
      refine ⟨s, ?_⟩
      show crushAt hE (ι s) = _
      rw [hs]
      exact (crushAt_apply hE i 1).trans (by rw [crush_of_norm_le (by simp)])
    · obtain ⟨x, hx, hxy⟩ := (bijOn_crushAt hE).surjOn hy
      obtain ⟨s, rfl⟩ : x ∈ range ι := by
        rw [h.isCapping.range_eq]
        exact fun h' => hx (hE1 ▸ iUnion_mono (fun i => image_mono ball_subset_closedBall) h')
      exact ⟨s, hxy⟩
  have hc : IsClosed c := Canon.isClosed_wall e
  have hP : IsClosed P := ((isCompact_univ.prod isCompact_singleton).image hE.continuous).isClosed
  -- the surfaces without the curve and without the two points
  have hφ := isHomeomorph_restrictPreimage h.isQuotientMap hc (hπC ▸ h.bijOn_compl.injOn)
  have hψ := isHomeomorph_restrictPreimage hf hP (hfC ▸ fun s hs t ht hst =>
    h.isCapping.isClosedEmbedding.injective ((bijOn_crushAt hE).injOn
      (fun h' => hs ((hιC s).1 h')) (fun h' => ht ((hιC t).1 h')) hst))
  have hpre : π ⁻¹' cᶜ = f ⁻¹' Pᶜ := by rw [preimage_compl, preimage_compl, hπC, hfC]
  let J : ↥cᶜ ≃ₜ ↥Pᶜ :=
    (hφ.homeomorph _).symm.trans ((Homeomorph.setCongr hpre).trans (hψ.homeomorph _))
  have hJ : ∀ s (hs : π s ∈ cᶜ), (J ⟨π s, hs⟩ : Y) = f s := fun s hs => by
    have : (hφ.homeomorph _).symm ⟨π s, hs⟩ = ⟨s, hs⟩ :=
      (hφ.homeomorph _).symm_apply_eq.2 rfl
    show ((hψ.homeomorph _) (Homeomorph.setCongr hpre ((hφ.homeomorph _).symm ⟨π s, hs⟩)) : Y) = _
    rw [this]
    rfl
  let j : C(rest e, Y) := ⟨fun x => J x, continuous_subtype_val.comp J.continuous⟩
  have hj : IsOpenEmbedding j :=
    hP.isOpen_compl.isOpenEmbedding_subtypeVal.comp J.isOpenEmbedding
  have hE0 : ∀ i, E (i, 0) = D i 0 := fun i => congrArg (D i) (smul_zero _)
  have hP' : P = {D 0 0, D 1 0} := by
    ext y
    constructor
    · rintro ⟨⟨i, _⟩, ⟨-, rfl⟩, rfl⟩
      fin_cases i
      exacts [.inl (hE0 0), .inr (hE0 1)]
    · rintro (rfl | rfl)
      exacts [⟨(0, 0), ⟨trivial, rfl⟩, hE0 0⟩, ⟨(1, 0), ⟨trivial, rfl⟩, hE0 1⟩]
  have hne : D 0 0 ≠ D 1 0 := fun h' => zero_ne_one (congrArg Prod.fst (hE.injective
    (a₁ := ((0 : Fin 2), (0 : ℂ))) (a₂ := (1, 0)) ((hE0 0).trans (h'.trans (hE0 1).symm))))
  have hrange : range j = {D 0 0, D 1 0}ᶜ := by
    rw [← hP']
    exact (J.surjective.range_comp Subtype.val).trans Subtype.range_coe
  -- near the curve the values are near the two points
  have hside : ∀ W, IsOpen W → P ⊆ W → ∃ ε > 0, ∀ i (z : Circle × Ioi (0 : ℝ)), (z.2 : ℝ) < ε →
      sideMap he j i z ∈ W := by
    intro W hW hPW
    have hsat : π ⁻¹' (π '' (f ⁻¹' W)) = f ⁻¹' W := by
      refine subset_antisymm ?_ (subset_preimage_image _ _)
      rintro s ⟨s', hs', hss⟩
      by_cases hs : s ∈ C
      · exact hPW (hfC.symm ▸ hs : s ∈ f ⁻¹' P)
      · have hs'C : s' ∉ C := fun h' => hs (hπC.subset
          (show π s ∈ c from hss ▸ (hπC.symm.subset h' : π s' ∈ c)))
        exact h.bijOn_compl.injOn hs'C hs hss ▸ hs'
    have hO : IsOpen (π '' (f ⁻¹' W)) :=
      h.isQuotientMap.isOpen_preimage.1 (hsat.symm ▸ hW.preimage hf.continuous)
    have hcO : c ⊆ π '' (f ⁻¹' W) := fun x hx => by
      obtain ⟨s, hs, rfl⟩ := (h.bijOn_circle 0).surjOn hx
      exact ⟨s, hPW (hfC.symm.subset (mem_iUnion.2 ⟨0, hs⟩) : f s ∈ P), rfl⟩
    obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
      (hO.preimage e.continuous) (image_subset_iff.1 hcO)
    obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
    refine ⟨ε, hε, fun i z hz => ?_⟩
    have hz' : sideSign i * z.2 ∈ ball 0 ε := by
      rwa [mem_ball_zero_iff, norm_mul, Real.norm_eq_abs, abs_sideSign, one_mul,
        Real.norm_of_nonneg z.2.2.out.le]
    obtain ⟨s, hs, hsz⟩ := huv (mk_mem_prod (hu (mem_univ z.1)) (hεv hz'))
    have hsc : π s ∈ cᶜ :=
      hsz ▸ apply_mem_rest he _ (mul_ne_zero (sideSign_ne_zero i) z.2.2.out.ne')
    have : sideMap he j i z = f s :=
      (congrArg j (Subtype.ext hsz.symm : _ = (⟨π s, hsc⟩ : rest e))).trans (hJ s hsc)
    exact this ▸ hs
  have hlim : ∀ i, Tendsto (sideMap he j i) (Canon.towardWall (Ioi 0)) (𝓝 (D 0 0)) ∨
      Tendsto (sideMap he j i) (Canon.towardWall (Ioi 0)) (𝓝 (D 1 0)) := fun i =>
    tendsto_or_tendsto (isOpenEmbedding_sideMap he hj i).continuous hne fun W hW h0 h1 => by
      obtain ⟨ε, hε, hεW⟩ := hside W hW (hP' ▸ pair_subset h0 h1)
      exact eventually_towardWall.2 ⟨ε, hε, hεW i⟩
  -- each of the two points is the limit of one side
  have hexcl : ∀ k y, y ≠ D k 0 →
      ¬ ∀ i, Tendsto (sideMap he j i) (Canon.towardWall (Ioi 0)) (𝓝 y) := by
    intro k y hy hall
    obtain ⟨U, V, hU, hV, hyU, hkV, hUV⟩ := t2_separation hy
    have hε : ∀ i, ∃ ε > 0, ∀ z : Circle × Ioi (0 : ℝ), (z.2 : ℝ) < ε → sideMap he j i z ∈ U :=
      fun i => eventually_towardWall.1 ((hall i).eventually (hU.mem_nhds hyU))
    choose ε hε hεU using hε
    let δ := min (ε 0) (ε 1)
    have hδ : ∀ i, δ ≤ ε i := Fin.forall_fin_two.2 ⟨min_le_left _ _, min_le_right _ _⟩
    have hN : IsOpen (π ⁻¹' (e '' (univ ×ˢ ball 0 δ)) ∩ f ⁻¹' V) :=
      ((he.isOpenMap _ (isOpen_univ.prod isOpen_ball)).preimage h.isQuotientMap.continuous).inter
        (hV.preimage hf.continuous)
    obtain ⟨N, hNo, hNe⟩ := h.isCapping.isClosedEmbedding.isInducing.isOpen_iff.1 hN
    -- a point of the circle around the point that is no limit
    obtain ⟨s₁, hs₁⟩ := hr k 1 (by simp)
    have hs₁N : E (k, 1) ∈ N := by
      rw [← hs₁]
      refine (hNe.symm ▸ ⟨?_, ?_⟩ : s₁ ∈ ι ⁻¹' N)
      · have : π s₁ ∈ c := hπC.symm.subset ((hιC s₁).1 (hs₁ ▸ ⟨(k, 1), ⟨trivial, by simp⟩, rfl⟩))
        exact image_mono (prod_mono_right (singleton_subset_iff.2
          (mem_ball_self (lt_min (hε 0) (hε 1))))) this
      · show crushAt hE (ι s₁) ∈ V
        rw [hs₁]
        have h1 : crushAt hE (E (k, 1)) = D k 0 := (crushAt_apply hE k 1).trans
          ((congrArg (fun w => E (k, w)) (crush_of_norm_le (by simp))).trans (hE0 k))
        exact h1 ▸ hkV
    have hEc : Continuous fun r : ℝ => E (k, (r : ℂ)) := hE.continuous.comp (by fun_prop)
    obtain ⟨r, hrN, hr1⟩ := ((hEc.continuousWithinAt (s := Ioi 1) (x := 1)).eventually
      (hNo.mem_nhds (by simpa using hs₁N)) |>.and self_mem_nhdsWithin).exists
    have hr1' : 1 < ‖(r : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (le_of_lt hr1))]
      exact hr1
    obtain ⟨s, hs⟩ := hr k r hr1'.le
    obtain ⟨hsO, hsV⟩ : s ∈ π ⁻¹' (e '' (univ ×ˢ ball 0 δ)) ∩ f ⁻¹' V :=
      hNe ▸ (hs ▸ hrN : ι s ∈ N)
    have hsC : s ∉ C := fun h' => by
      obtain ⟨x, hx, hxs⟩ := (hιC s).2 h'
      have : x.2 = r := congrArg Prod.snd (hE.injective (hxs.trans hs))
      exact (mem_closedBall_zero_iff.1 hx.2).not_gt (this ▸ hr1')
    obtain ⟨⟨z, t⟩, ⟨-, ht⟩, hzt⟩ := hsO
    have hsc : π s ∈ cᶜ := fun h' => hsC (hπC.subset h')
    have ht0 : t ≠ 0 := fun h0 => hsc ⟨(z, t), ⟨trivial, h0⟩, hzt⟩
    obtain ⟨i, hi⟩ := exists_sideSign_mul_abs ht0
    have h1 := hεU i (z, ⟨|t|, abs_pos.2 ht0⟩) ((mem_ball_zero_iff.1 ht).trans_le (hδ i))
    have h2 : sideMap he j i (z, ⟨|t|, abs_pos.2 ht0⟩) = f s :=
      (congrArg j (Subtype.ext (by simp only [hi, hzt]) : _ = (⟨π s, hsc⟩ : rest e))).trans
        (hJ s hsc)
    exact disjoint_left.1 hUV (h2 ▸ h1) hsV
  have hint : ∀ i, D i 0 ∈ Canon.manifoldInterior 2 Y := fun i =>
    ((Surface.isPlanarAt_homeomorph_iff Complex.orthonormalBasisOneI.repr.toHomeomorph).1
      (Surface.isPlanarAt_euclideanSpace _)).map (h.isCapping.isOpenEmbedding i)
  refine ⟨j, ?_⟩
  rcases hlim 0 with h0 | h0 <;> rcases hlim 1 with h1 | h1
  · exact absurd (Fin.forall_fin_two.2 ⟨h0, h1⟩) (hexcl 1 _ hne)
  · exact .inl (isCutAndCap_of_tendsto he hj hne (hint 0) (hint 1) hrange h0 h1)
  · exact .inr (isCutAndCap_of_tendsto he hj hne.symm (hint 1) (hint 0)
      (hrange.trans (by rw [pair_comm])) h0 h1)
  · exact absurd (Fin.forall_fin_two.2 ⟨h0, h1⟩) (hexcl 0 _ hne.symm)

end OfOfficial

/-- **A surface `Y` with the points `p` and `q` is obtained by cutting `X` along a collared circle
and capping in the sense of the proofs, for one of the two orders of the points, if and only if it
is obtained so in the official sense**, the two points being the centres of the new discs. -/
theorem exists_isCutAndCap_iff {X : Type u} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] {e : C(Circle × ℝ, X)} (he : IsOpenEmbedding e) {p q : Y} :
    (∃ j, Canon.IsCutAndCap he j p q ∨ Canon.IsCutAndCap he j q p) ↔
      ∃ (S : Type u) (_ : TopologicalSpace S) (π : S → X) (ι : S → Y) (D : Fin 2 → ℂ → Y),
        Surface.IsCutAndCap (e '' (univ ×ˢ {0})) π ι D ∧ (range fun i => D i 0) = {p, q} := by
  have hr : ∀ D : Fin 2 → ℂ → Y, (range fun i => D i 0) = {D 0 0, D 1 0} := fun D => by
    ext y
    simp [Fin.exists_fin_two, eq_comm]
  constructor
  · rintro ⟨j, h | h⟩
    · obtain ⟨S, π, ι, D, hS, hD⟩ := exists_isCutAndCap he h
      exact ⟨S, inferInstance, π, ι, D, hS, by rw [hr, hD, hD]; rfl⟩
    · obtain ⟨S, π, ι, D, hS, hD⟩ := exists_isCutAndCap he h
      exact ⟨S, inferInstance, π, ι, D, hS, by rw [hr, hD, hD, pair_comm]; rfl⟩
  · rintro ⟨S, _, π, ι, D, hS, hD⟩
    obtain ⟨j, hj⟩ := exists_isCutAndCap_of_official he hS
    rw [hr, pair_eq_pair_iff] at hD
    rcases hD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨j, hj⟩, ⟨j, hj.symm⟩]

end Published2.Links.CutAndCap

end
