/-
The standard surface of genus two without a band round one hole.
-/
import Canon.Lemmas.GaugeAnalysis.PreferredClosure.GenusTwo.Radial
import Canon.Lemmas.Surface.GenusTwoCurves
import Canon.Lemmas.Surface.HoledTorus
import Canon.Lemmas.Surface.StandardModel
import Canon.Lemmas.Surface.TypeBoundary
import Canon.Lemmas.TopManifold.Boundary

/-!
# A genus two surface cut round a hole

On each sheet of the standard surface of genus two the band round the hole about `1/2` is a disc
once that hole is filled.  Centring the other hole sheet by sheet therefore carries the surface
without the band onto the standard torus without two discs, so it has type `(1, 2, 0)`, and its
boundary is the edge of the band.

## Main results

* `GaugeAnalysis.GenusTwoModel.isOfType_outside`: the type.
* `GaugeAnalysis.GenusTwoModel.mem_boundary_outside_iff`: the boundary.
-/

open Set Metric Topology
open Surface (standard point₃ planePoint)

noncomputable section

namespace GaugeAnalysis.GenusTwoModel

/-- The first two coordinates as a complex number. -/
def base (q : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨q 0, q 1⟩

/-- The factor of the equation of genus two for the hole about `1/2`. -/
def holeForm (w : ℂ) : ℝ := ‖w - 1 / 2‖ ^ 2 - 1 / 36

/-- The right-hand side of the equation of genus two. -/
def formTwo (w : ℂ) : ℝ := (1 - ‖w‖ ^ 2) * ((‖w + 1 / 2‖ ^ 2 - 1 / 36) * holeForm w)

/-- The right-hand side of the equation of genus one. -/
def formOne (w : ℂ) : ℝ := (1 - ‖w‖ ^ 2) * (‖w‖ ^ 2 - 1 / 9)

/-- The square root with the sign of `z`, positive for zero. -/
def signedRoot (z t : ℝ) : ℝ := if 0 ≤ z then √t else -√t

/-- The part of the surface of genus two outside the band. -/
abbrev Outside : Type := ↥{q : standard 2 | 1 / 128 ≤ holeForm (base q)}

/-- The part of the torus that corresponds to it. -/
abbrev TorusOutside : Type :=
  ↥{p : standard 1 | 1 / 128 ≤ holeForm (uncentreHole (base p))}

/-- The projection is continuous. -/
theorem continuous_base : Continuous base := by
  have h : Continuous fun q : EuclideanSpace ℝ (Fin 3) =>
      Complex.equivRealProdCLM.symm (q 0, q 1) := by fun_prop
  exact h

/-- The forms are continuous. -/
theorem continuous_forms : Continuous formTwo ∧ Continuous formOne := by
  refine ⟨?_, ?_⟩
  · unfold formTwo holeForm
    fun_prop
  · unfold formOne
    fun_prop

/-- The plane coordinates in a sheet are continuous. -/
theorem continuous_discChart : Continuous fun p : EuclideanSpace ℝ (Fin 3) =>
    planePoint ((uncentreHole (base p) - 1 / 2).re / √(1 / 128 + 1 / 36))
      ((uncentreHole (base p) - 1 / 2).im / √(1 / 128 + 1 / 36)) := by
  have h : Continuous fun p => uncentreHole (base p) := continuous_uncentreHole.comp continuous_base
  have hf : Continuous fun w : ℂ => planePoint ((w - 1 / 2).re / √(1 / 128 + 1 / 36))
      ((w - 1 / 2).im / √(1 / 128 + 1 / 36)) := by
    unfold Surface.planePoint
    fun_prop
  exact hf.comp h

/-- A point lies on the surface of genus two when its squared height is the form there. -/
theorem mem_standard_two {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ standard 2 ↔ q 2 ^ 2 = formTwo (base q) := by
  rw [Surface.GenusTwo.mem_iff, formTwo, holeForm, Complex.sq_norm, Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [base, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  norm_num
  constructor <;> intro h <;> rw [h] <;> ring

/-- A point lies on the torus when its squared height is the form there. -/
theorem mem_standard_one {q : EuclideanSpace ℝ (Fin 3)} :
    q ∈ standard 1 ↔ q 2 ^ 2 = formOne (base q) := by
  rw [Surface.mem_standard_one_iff, formOne, Complex.sq_norm, Complex.normSq_apply]
  simp only [base]
  constructor <;> intro h <;> rw [h] <;> ring

/-- Over the surface of genus two: inside the disc, outside both holes. -/
theorem base_mem_two (q : standard 2) :
    ‖base q‖ ≤ 1 ∧ 1 / 6 ≤ ‖base q + 1 / 2‖ ∧ 0 ≤ holeForm (base q) := by
  have h : 0 ≤ Surface.StandardModel.profile 2 ((q : EuclideanSpace ℝ (Fin 3)) 0)
      ((q : EuclideanSpace ℝ (Fin 3)) 1) := by
    rw [show Surface.StandardModel.profile 2 _ _ = (q : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 from
      q.2.symm]
    positivity
  obtain ⟨h1, h2⟩ := Surface.StandardModel.profile_nonneg_iff.1 h
  have e0 := h2 0
  have e1 := h2 1
  norm_num [Surface.StandardModel.hole] at e0 e1
  refine ⟨(sq_le_one_iff₀ (norm_nonneg _)).1 ?_, ?_, ?_⟩
  · rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [base]
    linarith
  · refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [base, Complex.add_re, Complex.add_im]
    norm_num
    nlinarith
  · rw [holeForm, Complex.sq_norm, Complex.normSq_apply]
    simp only [base, Complex.sub_re, Complex.sub_im]
    norm_num
    nlinarith

/-- Over the torus: the round annulus. -/
theorem base_mem_one (p : standard 1) : 1 / 3 ≤ ‖base p‖ ∧ ‖base p‖ ≤ 1 := by
  have h := mem_standard_one.1 p.2
  have hn := norm_nonneg (base p)
  have h0 : 0 ≤ formOne (base p) := h ▸ sq_nonneg _
  unfold formOne at h0
  constructor <;> refine le_of_not_gt fun hlt => ?_
  · have : 0 < 1 - ‖base p‖ ^ 2 := by nlinarith
    have : ‖base p‖ ^ 2 - 1 / 9 < 0 := by nlinarith
    nlinarith
  · have : 1 - ‖base p‖ ^ 2 < 0 := by nlinarith
    have : 0 < ‖base p‖ ^ 2 - 1 / 9 := by nlinarith
    nlinarith

/-- The signed root of a square is its square root with that sign. -/
theorem signedRoot_sq (z : ℝ) : signedRoot z (z ^ 2) = z := by
  rw [signedRoot, Real.sqrt_sq_eq_abs]
  split_ifs with h
  · exact abs_of_nonneg h
  · rw [abs_of_neg (not_le.1 h), neg_neg]

/-- The square of a signed root. -/
theorem sq_signedRoot (z : ℝ) {t : ℝ} (ht : 0 ≤ t) : signedRoot z t ^ 2 = t := by
  rw [signedRoot]
  split_ifs <;> simp [Real.sq_sqrt ht]

/-- A signed root of a positive number has the sign. -/
theorem signedRoot_signedRoot {z t u : ℝ} (h : z ≠ 0 → 0 < t) :
    signedRoot (signedRoot z t) u = signedRoot z u := by
  unfold signedRoot
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Real.sqrt_nonneg t) h2
  · linarith [Real.sqrt_pos.2 (h fun e => h1 e.ge)]
  · rfl

/-- A signed root is continuous where it vanishes at height zero. -/
theorem continuous_signedRoot {X : Type*} [TopologicalSpace X] {z t : X → ℝ} (hz : Continuous z)
    (ht : Continuous t) (h : ∀ x, z x = 0 → t x = 0) :
    Continuous fun x => signedRoot (z x) (t x) :=
  continuous_if_le continuous_const hz (Real.continuous_sqrt.comp ht).continuousOn
    (Real.continuous_sqrt.comp ht).neg.continuousOn fun x hx => by simp [h x hx.symm]

/-- The height of a point of `ℝ³` by its three coordinates is continuous. -/
theorem continuous_point {X : Type*} [TopologicalSpace X] {w : X → ℂ} {z : X → ℝ}
    (hw : Continuous w) (hz : Continuous z) :
    Continuous fun x => point₃ (w x).re (w x).im (z x) := by
  unfold point₃
  fun_prop

@[simp] theorem base_point (w : ℂ) (z : ℝ) : base (point₃ w.re w.im z) = w := rfl

/-- The form of the torus over a centred point. -/
theorem formOne_centreHole {w : ℂ} (hd : 1 / 6 ≤ ‖w + 1 / 2‖) (hw : ‖w‖ ≤ 1) :
    0 ≤ formOne (centreHole w) ∧
      (formOne (centreHole w) = 0 ↔ ‖w‖ = 1 ∨ ‖w + 1 / 2‖ = 1 / 6) := by
  obtain ⟨h3, h3', h1, h1', -⟩ := centreHole_spec hd
  have hle := h1.2 hw
  have hn := norm_nonneg (centreHole w)
  refine ⟨mul_nonneg (by nlinarith) (by nlinarith), ?_⟩
  rw [formOne, mul_eq_zero]
  constructor <;> rintro (h | h)
  · exact Or.inl (h1'.1 (by nlinarith))
  · exact Or.inr (h3'.1 (by nlinarith))
  · exact Or.inl (by rw [h1'.2 h]; norm_num)
  · exact Or.inr (by rw [h3'.2 h]; norm_num)

/-- The form of genus two over a point of the disc outside the holes. -/
theorem formTwo_spec {w : ℂ} (hd : 1 / 6 ≤ ‖w + 1 / 2‖) (hw : ‖w‖ ≤ 1)
    (hh : 1 / 128 ≤ holeForm w) :
    0 ≤ formTwo w ∧ (formTwo w = 0 ↔ ‖w‖ = 1 ∨ ‖w + 1 / 2‖ = 1 / 6) := by
  have hn := norm_nonneg w
  have hv := norm_nonneg (w + 1 / 2)
  refine ⟨mul_nonneg (by nlinarith) (mul_nonneg (by nlinarith) (by linarith)), ?_⟩
  rw [formTwo, mul_eq_zero, mul_eq_zero, or_iff_left (show holeForm w ≠ 0 by linarith)]
  constructor <;> rintro (h | h)
  · exact Or.inl (by nlinarith)
  · exact Or.inr (by nlinarith)
  · exact Or.inl (by rw [h]; norm_num)
  · exact Or.inr (by rw [h]; norm_num)

/-- What the two forms are over a point of the outside. -/
theorem outside_spec (x : Outside) :
    0 ≤ formOne (centreHole (base x.1)) ∧ uncentreHole (centreHole (base x.1)) = base x.1 ∧
      ((x.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 ↔ formOne (centreHole (base x.1)) = 0) := by
  obtain ⟨h1, h2, -⟩ := base_mem_two x.1
  obtain ⟨ha, hb⟩ := formOne_centreHole h2 h1
  refine ⟨ha, (centreHole_spec h2).2.2.2.2, ?_⟩
  rw [hb, ← (formTwo_spec h2 h1 x.2).2, ← mem_standard_two.1 x.1.2, sq_eq_zero_iff]

/-- What the two forms are over a point of the part of the torus. -/
theorem torusOutside_spec (y : TorusOutside) :
    0 ≤ formTwo (uncentreHole (base y.1)) ∧ centreHole (uncentreHole (base y.1)) = base y.1 ∧
      ((y.1 : EuclideanSpace ℝ (Fin 3)) 2 = 0 ↔ formTwo (uncentreHole (base y.1)) = 0) := by
  obtain ⟨h3, h1⟩ := base_mem_one y.1
  obtain ⟨hd, he⟩ := uncentreHole_spec h3
  have hw : ‖uncentreHole (base y.1)‖ ≤ 1 := (centreHole_spec hd).2.2.1.1 (by rwa [he])
  obtain ⟨ha, hb⟩ := formTwo_spec hd hw y.2
  refine ⟨ha, he, ?_⟩
  rw [hb, ← (formOne_centreHole hd hw).2, he, ← mem_standard_one.1 y.1.2, sq_eq_zero_iff]

/-- A point of the outside on the torus, with the hole centred. -/
def toTorusPoint (x : Outside) : standard 1 :=
  ⟨point₃ (centreHole (base x.1)).re (centreHole (base x.1)).im
    (signedRoot ((x.1 : EuclideanSpace ℝ (Fin 3)) 2) (formOne (centreHole (base x.1)))), by
    rw [mem_standard_one, Surface.point₃_two, sq_signedRoot _ (outside_spec x).1, base_point]⟩

/-- A point of the part of the torus, with the hole moved back. -/
def ofTorusPoint (y : TorusOutside) : standard 2 :=
  ⟨point₃ (uncentreHole (base y.1)).re (uncentreHole (base y.1)).im
    (signedRoot ((y.1 : EuclideanSpace ℝ (Fin 3)) 2) (formTwo (uncentreHole (base y.1)))), by
    rw [mem_standard_two, Surface.point₃_two, sq_signedRoot _ (torusOutside_spec y).1, base_point]⟩

/-- The outside is the torus outside two regions. -/
def centring : Outside ≃ₜ TorusOutside where
  toFun x := ⟨toTorusPoint x, by
    show 1 / 128 ≤ holeForm (uncentreHole (base (point₃ _ _ _)))
    rw [base_point, (outside_spec x).2.1]
    exact x.2⟩
  invFun y := ⟨ofTorusPoint y, by
    show 1 / 128 ≤ holeForm (base (point₃ _ _ _))
    rw [base_point]
    exact y.2⟩
  left_inv x := by
    refine Subtype.ext (Subtype.ext ?_)
    obtain ⟨h0, he, hz⟩ := outside_spec x
    show point₃ _ _ _ = _
    simp only [toTorusPoint, base_point, he, Surface.point₃_two]
    rw [signedRoot_signedRoot fun h => h0.lt_of_ne' fun h' => h (hz.2 h'),
      ← mem_standard_two.1 x.1.2, signedRoot_sq]
    exact Surface.point₃_eta _
  right_inv y := by
    refine Subtype.ext (Subtype.ext ?_)
    obtain ⟨h0, he, hz⟩ := torusOutside_spec y
    show point₃ _ _ _ = _
    simp only [ofTorusPoint, base_point, he, Surface.point₃_two]
    rw [signedRoot_signedRoot fun h => h0.lt_of_ne' fun h' => h (hz.2 h'),
      ← mem_standard_one.1 y.1.2, signedRoot_sq]
    exact Surface.point₃_eta _
  continuous_toFun := by
    have hb : Continuous fun x : Outside => centreHole (base x.1) :=
      continuous_centreHole.comp (continuous_base.comp (by fun_prop))
    exact ((continuous_point hb (continuous_signedRoot (by fun_prop)
      (continuous_forms.2.comp hb) fun x h => (outside_spec x).2.2.1 h)).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have hb : Continuous fun y : TorusOutside => uncentreHole (base y.1) :=
      continuous_uncentreHole.comp (continuous_base.comp (by fun_prop))
    exact ((continuous_point hb (continuous_signedRoot (by fun_prop)
      (continuous_forms.1.comp hb) fun y h => (torusOutside_spec y).2.2.1 h)).subtype_mk
        _).subtype_mk _

/-! ### The two discs -/

/-- The radius of the band. -/
def bandRadius : ℝ := √(1 / 128 + 1 / 36)

/-- The radius is less than `1/5`. -/
theorem bandRadius_bounds : 0 < bandRadius ∧ bandRadius < 1 / 5 := by
  refine ⟨Real.sqrt_pos.2 (by norm_num), ?_⟩
  rw [bandRadius, Real.sqrt_lt' (by norm_num)]
  norm_num

/-- A point of the plane as a complex number about the centre of the hole. -/
def aboutHole (v : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  1 / 2 + bandRadius • (⟨v 0, v 1⟩ : ℂ)

/-- The map of a plane disc to a sheet of the torus. -/
def discMap (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  point₃ (centreHole (aboutHole v)).re (centreHole (aboutHole v)).im
    (s * √(formOne (centreHole (aboutHole v))))

/-- Its inverse. -/
def discChart (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  planePoint ((uncentreHole (base p) - 1 / 2).re / bandRadius)
    ((uncentreHole (base p) - 1 / 2).im / bandRadius)

/-- The distance from the centre of the hole. -/
theorem norm_aboutHole_sub (v : EuclideanSpace ℝ (Fin 2)) :
    ‖aboutHole v - 1 / 2‖ = bandRadius * ‖v‖ := by
  rw [aboutHole, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos bandRadius_bounds.1]
  congr 1
  rw [Complex.norm_def, Complex.normSq_apply, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [sq]

/-- The big disc about the hole lies inside the unit circle away from the other hole. -/
theorem aboutHole_spec {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < 3 / 2) :
    1 / 6 < ‖aboutHole v + 1 / 2‖ ∧ ‖aboutHole v‖ < 1 := by
  obtain ⟨h0, h1⟩ := bandRadius_bounds
  have hb : ‖aboutHole v - 1 / 2‖ < 3 / 10 := by
    rw [norm_aboutHole_sub]
    nlinarith [norm_nonneg v]
  have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have ho : ‖(1 : ℂ)‖ = 1 := norm_one
  constructor
  · have := norm_sub_norm_le (1 : ℂ) (-(aboutHole v - 1 / 2))
    rw [norm_neg, ho, show (1 : ℂ) - -(aboutHole v - 1 / 2) = aboutHole v + 1 / 2 by ring] at this
    linarith
  · have := norm_add_le (aboutHole v - 1 / 2) (1 / 2)
    rw [sub_add_cancel, hh] at this
    linarith

/-- The disc goes into its open sheet. -/
theorem discMap_spec {s : ℝ} (hs : s * s = 1) {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ < 3 / 2) :
    discMap s v ∈ standard 1 ∧ 0 < s * discMap s v 2 ∧ discChart (discMap s v) = v := by
  obtain ⟨hd, hw⟩ := aboutHole_spec hv
  obtain ⟨hn, hz⟩ := formOne_centreHole hd.le hw.le
  have hp : 0 < formOne (centreHole (aboutHole v)) :=
    hn.lt_of_ne' fun h => (hz.1 h).elim hw.ne hd.ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_standard_one, discMap, Surface.point₃_two, base_point, mul_pow, sq s, hs, one_mul,
      Real.sq_sqrt hn]
  · rw [discMap, Surface.point₃_two, ← mul_assoc, hs, one_mul]
    exact Real.sqrt_pos.2 hp
  · rw [discChart, discMap, base_point, (centreHole_spec hd.le).2.2.2.2, aboutHole,
      add_sub_cancel_left, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul,
      mul_div_cancel_left₀ _ bandRadius_bounds.1.ne',
      mul_div_cancel_left₀ _ bandRadius_bounds.1.ne']
    exact Surface.planePoint_eta v

/-- The chart lands back on the point. -/
theorem discMap_discChart {s : ℝ} (hs : s * s = 1) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standard 1) (hsp : 0 < s * p 2) : discMap s (discChart p) = p := by
  have ha : aboutHole (discChart p) = uncentreHole (base p) := by
    refine Complex.ext ?_ ?_ <;>
      simp [aboutHole, discChart, mul_div_cancel₀ _ bandRadius_bounds.1.ne']
  rw [discMap, ha, (uncentreHole_spec (base_mem_one ⟨p, hp⟩).1).2, ← mem_standard_one.1 hp,
    Real.sqrt_sq_eq_abs]
  have hz : s * |p 2| = p 2 := by
    rcases mul_self_eq_one_iff.1 hs with rfl | rfl
    · rw [one_mul, abs_of_pos (by linarith)]
    · rw [abs_of_neg (by linarith)]
      ring
  rw [hz]
  exact Surface.point₃_eta _

/-- The factor of the hole compares with the level as the distance with the radius. -/
theorem holeForm_aboutHole (v : EuclideanSpace ℝ (Fin 2)) :
    holeForm (aboutHole v) = (1 / 128 + 1 / 36) * ‖v‖ ^ 2 - 1 / 36 := by
  rw [holeForm, norm_aboutHole_sub, mul_pow, bandRadius, Real.sq_sqrt (by norm_num)]

/-- The plane coordinates in a sheet give back the point about the hole. -/
theorem aboutHole_discChart (p : EuclideanSpace ℝ (Fin 3)) :
    aboutHole (discChart p) = uncentreHole (base p) := by
  refine Complex.ext ?_ ?_ <;>
    simp [aboutHole, discChart, mul_div_cancel₀ _ bandRadius_bounds.1.ne']

/-- The two discs of the torus: in the sheets, inside the edge of the band. -/
theorem exists_discs :
    ∃ D : Fin 2 → EuclideanSpace ℝ (Fin 2) → standard 1, (∀ j, IsOpenEmbedding (D j)) ∧
      Pairwise (fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1)) ∧
      (∀ p, p ∈ ⋃ j, D j '' ball 0 1 ↔ holeForm (uncentreHole (base p)) < 1 / 128) ∧
      ∀ p, p ∈ ⋃ j, D j '' sphere 0 1 ↔ holeForm (uncentreHole (base p)) = 1 / 128 := by
  let σ : Fin 2 → ℝ := ![1, -1]
  have hσ : ∀ j, σ j * σ j = 1 := fun j => by fin_cases j <;> simp [σ]
  have hW : ∀ s : ℝ, IsOpen {q : EuclideanSpace ℝ (Fin 3) | 0 < s * q 2 ∧
      ‖discChart q‖ < 3 / 2} := fun s => by
    have hc : Continuous discChart := continuous_discChart
    have hz : Continuous fun q : EuclideanSpace ℝ (Fin 3) => s * q 2 := by fun_prop
    exact (isOpen_lt continuous_const hz).inter (isOpen_lt hc.norm continuous_const)
  have hψ : ∀ s : ℝ, Continuous (discMap s) := fun s => by
    have ha : Continuous aboutHole :=
      continuous_const.add ((Complex.equivRealProdCLM.symm.continuous.comp
        ((by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 2) => (v 0, v 1)))).const_smul
          bandRadius)
    exact continuous_point (continuous_centreHole.comp ha) (continuous_const.mul
      (Real.continuous_sqrt.comp (continuous_forms.2.comp (continuous_centreHole.comp ha))))
  have hφ : Continuous discChart := continuous_discChart
  have h : ∀ j, ∃ D : EuclideanSpace ℝ (Fin 2) → standard 1, IsOpenEmbedding D ∧
      (∀ q, q ∈ D '' closedBall 0 1 ↔ 0 < σ j * q.1 2 ∧ ‖discChart q.1‖ ≤ 1) ∧
      ∀ q, q ∈ D '' ball 0 1 ↔ 0 < σ j * q.1 2 ∧ ‖discChart q.1‖ < 1 := by
    intro j
    obtain ⟨D, hD, hb, hc⟩ := Surface.exists_isOpenEmbedding_of_chart (S := standard 1) (hW (σ j))
      (hψ (σ j)) hφ
      (fun v hv => by
        obtain ⟨h1, h2, h3⟩ := discMap_spec (hσ j) hv
        exact ⟨h1, h2, by rw [h3]; exact hv⟩)
      (fun v hv => (discMap_spec (hσ j) hv).2.2)
      (fun q hq => discMap_discChart (hσ j) hq.1 hq.2.1)
    refine ⟨D, hD, fun q => ?_, fun q => ?_⟩
    · rw [hc]
      constructor
      · rintro ⟨v, hv, hq⟩
        rw [mem_closedBall_zero_iff] at hv
        obtain ⟨-, h2, h3⟩ := discMap_spec (hσ j) (v := v) (by linarith)
        rw [← hq]
        exact ⟨h2, h3.symm ▸ hv⟩
      · rintro ⟨hz, hn⟩
        exact ⟨_, mem_closedBall_zero_iff.2 hn, discMap_discChart (hσ j) q.2 hz⟩
    · rw [hb]
      constructor
      · rintro ⟨v, hv, hq⟩
        rw [mem_ball_zero_iff] at hv
        obtain ⟨-, h2, h3⟩ := discMap_spec (hσ j) (v := v) (by linarith)
        rw [← hq]
        exact ⟨h2, h3.symm ▸ hv⟩
      · rintro ⟨hz, hn⟩
        exact ⟨_, mem_ball_zero_iff.2 hn, discMap_discChart (hσ j) q.2 hz⟩
  choose D hD hc hb using h
  have hne : ∀ q : standard 1, ‖discChart q.1‖ ≤ 1 → q.1 2 ≠ 0 := by
    intro q hn h0
    obtain ⟨hd, hw⟩ := aboutHole_spec (v := discChart q.1) (by linarith)
    rw [aboutHole_discChart] at hd hw
    have he := (uncentreHole_spec (base_mem_one q).1).2
    refine ((formOne_centreHole hd.le hw.le).2.1 ?_).elim hw.ne hd.ne'
    rw [he, ← mem_standard_one.1 q.2, h0]
    norm_num
  have hlevel : ∀ q : standard 1, (holeForm (uncentreHole (base q)) < 1 / 128 ↔
      ‖discChart q.1‖ < 1) ∧ (holeForm (uncentreHole (base q)) = 1 / 128 ↔
        ‖discChart q.1‖ = 1) := fun q => by
    rw [← aboutHole_discChart, holeForm_aboutHole]
    have := norm_nonneg (discChart q.1)
    constructor <;> constructor <;> intro h <;> nlinarith
  refine ⟨D, hD, fun i j hij => Set.disjoint_left.2 fun q hi hj => ?_, fun p => ?_, fun p => ?_⟩
  · rw [hc] at hi hj
    have := hi.1
    have := hj.1
    fin_cases i <;> fin_cases j <;> simp [σ] at * <;> linarith
  · simp only [mem_iUnion, hb, (hlevel p).1]
    refine ⟨fun ⟨_, _, h⟩ => h, fun h => ?_⟩
    rcases lt_or_gt_of_ne (hne p h.le) with hz | hz
    · exact ⟨1, by simp [σ]; linarith, h⟩
    · exact ⟨0, by simp [σ]; linarith, h⟩
  · have hs : ∀ j, p ∈ D j '' sphere 0 1 ↔ 0 < σ j * p.1 2 ∧ ‖discChart p.1‖ = 1 := fun j => by
      rw [show sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 = closedBall 0 1 \ ball 0 1 from
        (closedBall_sdiff_ball).symm, image_sdiff (hD j).injective, mem_sdiff, hc, hb]
      constructor
      · rintro ⟨⟨hz, hle⟩, hn⟩
        exact ⟨hz, hle.antisymm (le_of_not_gt fun hlt => hn ⟨hz, hlt⟩)⟩
      · rintro ⟨hz, he⟩
        exact ⟨⟨hz, he.le⟩, fun h' => h'.2.ne he⟩
    simp only [mem_iUnion, hs, (hlevel p).2]
    refine ⟨fun ⟨_, _, h⟩ => h, fun h => ?_⟩
    rcases lt_or_gt_of_ne (hne p h.le) with hz | hz
    · exact ⟨1, by simp [σ]; linarith, h⟩
    · exact ⟨0, by simp [σ]; linarith, h⟩

/-- The outside has genus one and two boundary circles, which are the edge of the band. -/
theorem outside_type_boundary :
    Surface.IsOfType Outside 1 2 0 ∧
      ∀ x : Outside, x ∈ TopManifold.boundary 2 Outside ↔ holeForm (base x.1) = 1 / 128 := by
  obtain ⟨D, hD, hdisj, hball, hsphere⟩ := exists_discs
  have hset : {p : standard 1 | 1 / 128 ≤ holeForm (uncentreHole (base p))} =
      ((⋃ j, D j '' ball 0 1) ∪ (∅ : Set (standard 1)))ᶜ := by
    ext p
    rw [union_empty, mem_compl_iff, hball, not_lt]
    rfl
  let Φ := centring.trans (Homeomorph.setCongr hset)
  refine ⟨⟨D, ∅, hD, hdisj, fun _ => by simp, rfl,
    ⟨Φ.trans (Homeomorph.setCongr (by simp))⟩⟩, fun x => ?_⟩
  have hb := @Surface.mem_boundary_compl_discs_iff (standard 1) _ inferInstance 2 D ∅
    (Surface.StandardModel.exists_chart 1) hD hdisj finite_empty (fun _ => disjoint_empty _) (Φ x)
  rw [← TopManifold.preimage_boundary Φ, mem_preimage]
  refine hb.trans ((hsphere _).trans ?_)
  show holeForm (uncentreHole (base (toTorusPoint x : EuclideanSpace ℝ (Fin 3)))) = 1 / 128 ↔ _
  rw [show base (toTorusPoint x : EuclideanSpace ℝ (Fin 3)) = centreHole (base x.1) from
    base_point _ _, (outside_spec x).2.1]

/-- The outside of the band has type `(1, 2, 0)`. -/
theorem isOfType_outside : Surface.IsOfType Outside 1 2 0 := outside_type_boundary.1

/-- Its boundary is the edge of the band. -/
theorem mem_boundary_outside_iff (x : Outside) :
    x ∈ TopManifold.boundary 2 Outside ↔ holeForm (base x.1) = 1 / 128 :=
  outside_type_boundary.2 x

end GaugeAnalysis.GenusTwoModel

end
