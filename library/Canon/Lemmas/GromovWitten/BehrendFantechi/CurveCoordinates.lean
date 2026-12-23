import Canon.Lemmas.FurtherNotions.StableMap.AxesChart
import Canon.Lemmas.RingTheory.EtalePoint
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-!
# Coordinates at the points of a nodal curve

Let `E` be étale over the functions `O` of a curve and over those of the union of two axes. At a
point over the origin `O` has functions `s` and `w`, to first order the sum and the difference of
the coordinates of the axes: they generate the functions that vanish there up to second order,
`w ^ 2` is `s ^ 2` up to third order, and `s` vanishes on no branch. At the other points `O` has one
coordinate.

## Main results

* `GromovWitten.exists_nodeFunctions`: the two functions at a node.
* `GromovWitten.exists_coordinate`: the coordinate at a smooth point.
-/

universe u

noncomputable section

open EtalePoint

namespace GromovWitten

section Coordinates

variable {k : Type u} [Field k] {O E : Type u} [CommRing O] [CommRing E] [Algebra k O]
  [Algebra k E] [Algebra O E] [IsScalarTower k O E] (e : E →ₐ[k] k)

/-- Functions at a node: étale locally they are the sum and the difference of the coordinates of the
two axes. -/
theorem exists_nodeFunctions_of_etale (h2 : (2 : k) ≠ 0) {Q : Type u} [CommRing Q] [Algebra k Q]
    [Algebra Q E] [IsScalarTower k Q E] [Algebra.Etale O E] [Algebra.Etale Q E] {X Y : Q}
    (hQ : idealBelow Q e = Ideal.span {X, Y}) (hXY : X * Y = 0)
    (hX : ∀ a, X ^ 2 * a = 0 → a ∈ Ideal.span {Y}) (hY : ∀ a, Y ^ 2 * a = 0 → a ∈ Ideal.span {X})
    (hlin : ∀ a b : k, a • X + b • Y ∈ idealBelow Q e ^ 2 → a = 0 ∧ b = 0) :
    ∃ s ∈ idealBelow O e, ∃ w ∈ idealBelow O e,
      (∀ z ∈ idealBelow O e, ∃ a b : k, z - a • s - b • w ∈ idealBelow O e ^ 2) ∧
      (∀ a b : k, a • s + b • w ∈ idealBelow O e ^ 2 → a = 0 ∧ b = 0) ∧
      w ^ 2 - s ^ 2 ∈ idealBelow O e ^ 3 ∧
      ∀ z, s * z = 0 → ∃ g ∉ idealBelow O e, g * z = 0 := by
  have hN {a b : E} (ha : a ∈ RingHom.ker e) (hb : b ∈ RingHom.ker e) :
      a * b ∈ RingHom.ker e ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul ha hb
  have hc (c : E) : c - algebraMap k E (e c) ∈ RingHom.ker e := by
    simp [RingHom.mem_ker]
  have hsO (a : k) (x : O) : algebraMap O E (a • x) = algebraMap k E a * algebraMap O E x := by
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  have hsQ (a : k) (x : Q) : algebraMap Q E (a • x) = algebraMap k E a * algebraMap Q E x := by
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  set x := algebraMap Q E X with hx
  set y := algebraMap Q E Y with hy
  have hxy : x * y = 0 := by rw [hx, hy, ← map_mul, hXY, map_zero]
  have hxN : x ∈ RingHom.ker e := by
    have : X ∈ idealBelow Q e := hQ ▸ Ideal.subset_span (by simp)
    exact this
  have hyN : y ∈ RingHom.ker e := by
    have : Y ∈ idealBelow Q e := hQ ▸ Ideal.subset_span (by simp)
    exact this
  obtain ⟨x', hx', hxx⟩ := exists_sub_algebraMap_mem (O := O) e hxN
  obtain ⟨y', hy', hyy⟩ := exists_sub_algebraMap_mem (O := O) e hyN
  obtain ⟨r, hr, h⟩ := exists_mul_mem_map_pow (O := Q) e
  refine ⟨x' + y', add_mem hx' hy', x' - y', sub_mem hx' hy', ?_, ?_, ?_, ?_⟩
  · intro z hz
    have h1 := h 1 (algebraMap O E z) (by simpa using hz)
    rw [pow_one, pow_one, hQ, Ideal.map_span, Set.image_pair, Ideal.mem_span_pair] at h1
    obtain ⟨c, d, h1⟩ := h1
    have h2' : algebraMap k E 2 * algebraMap k E 2⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ h2, map_one]
    refine ⟨2⁻¹ * (e c + e d), 2⁻¹ * (e c - e d), mem_pow_of_algebraMap_mem e ?_⟩
    have : algebraMap O E (z - (2⁻¹ * (e c + e d)) • (x' + y') - (2⁻¹ * (e c - e d)) • (x' - y')) =
        (c - algebraMap k E (e c)) * x + (d - algebraMap k E (e d)) * y +
          algebraMap k E (e c) * (x - algebraMap O E x') +
          algebraMap k E (e d) * (y - algebraMap O E y') -
          (r - algebraMap k E (e r)) * algebraMap O E z := by
      rw [map_sub, map_sub, hsO, hsO, hr, map_one, map_add, map_sub, map_mul, map_mul, map_add,
        map_sub]
      rw [map_ofNat] at h2'
      linear_combination -h1 - (algebraMap k E (e c) * algebraMap O E x' +
        algebraMap k E (e d) * algebraMap O E y') * h2'
    rw [this]
    exact sub_mem (add_mem (add_mem (add_mem (hN (hc c) hxN) (hN (hc d) hyN))
      (Ideal.mul_mem_left _ _ hxx)) (Ideal.mul_mem_left _ _ hyy)) (hN (hc r) hz)
  · intro a b hab
    have h1 : algebraMap O E (a • (x' + y') + b • (x' - y')) ∈ RingHom.ker e ^ 2 := by
      have h3 := Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun x hx => hx :
        (idealBelow O e).map (algebraMap O E) ≤ RingHom.ker e) 2
      rw [← Ideal.map_pow] at h3
      exact h3 (Ideal.mem_map_of_mem _ hab)
    have h3 : (a + b) • X + (a - b) • Y ∈ idealBelow Q e ^ 2 := by
      refine mem_pow_of_algebraMap_mem e ?_
      have : algebraMap Q E ((a + b) • X + (a - b) • Y) =
          algebraMap O E (a • (x' + y') + b • (x' - y')) +
            algebraMap k E (a + b) * (x - algebraMap O E x') +
            algebraMap k E (a - b) * (y - algebraMap O E y') := by
        rw [map_add, map_add, hsO, hsO, hsQ, hsQ, map_add, map_sub, map_add, map_sub]
        ring
      rw [this]
      exact add_mem (add_mem h1 (Ideal.mul_mem_left _ _ hxx)) (Ideal.mul_mem_left _ _ hyy)
    obtain ⟨h4, h5⟩ := hlin _ _ h3
    have h6 : 2 * a = 0 := by linear_combination h4 + h5
    have ha : a = 0 := (mul_eq_zero.1 h6).resolve_left h2
    exact ⟨ha, by rw [← h4, ha, zero_add]⟩
  · refine mem_pow_of_algebraMap_mem e ?_
    have : algebraMap O E ((x' - y') ^ 2 - (x' + y') ^ 2) =
        4 * (x * (y - algebraMap O E y') + (x - algebraMap O E x') * algebraMap O E y') := by
      simp only [map_sub, map_add, map_pow]
      linear_combination -4 * hxy
    rw [this, pow_succ (RingHom.ker e) 2]
    refine Ideal.mul_mem_left _ _ (add_mem ?_ (Ideal.mul_mem_mul hxx hy'))
    rw [mul_comm x]
    exact Ideal.mul_mem_mul hyy hxN
  · intro z hz
    have hE {X Y : Q} (hX : ∀ a, X ^ 2 * a = 0 → a ∈ Ideal.span {Y}) {t : E}
        (ht : algebraMap Q E X ^ 2 * t = 0) : ∃ t', t = algebraMap Q E Y * t' := by
      obtain ⟨n, a, v, rfl, ha⟩ := Module.Flat.exists_eq_sum_of_mul_mem_map (I := (⊥ : Ideal Q))
        (r := X ^ 2) (z := t) (by rw [map_pow, ht]; exact zero_mem _)
      choose c hc using fun j => Ideal.mem_span_singleton'.1 (hX _ (ha j))
      refine ⟨∑ j, algebraMap Q E (c j) * v j, ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, ← hc, map_mul]
      ring
    have h3 := h 2 _ (add_mem hxx hyy)
    have h4 : idealBelow Q e ^ 2 ≤ Ideal.span {X ^ 2, Y ^ 2} := by
      rw [hQ, pow_two, Ideal.span_pair_mul_span_pair, Ideal.span_le]
      rintro _ (rfl | rfl | rfl | rfl)
      · exact Ideal.subset_span (by simp [pow_two])
      · rw [hXY]
        exact zero_mem _
      · rw [mul_comm, hXY]
        exact zero_mem _
      · exact Ideal.subset_span (by simp [pow_two])
    have h5 := Ideal.map_mono h4 h3
    rw [Ideal.map_span, Set.image_pair, Ideal.mem_span_pair] at h5
    obtain ⟨a, b, h5⟩ := h5
    rw [map_pow, map_pow, ← hx, ← hy] at h5
    have hz' : algebraMap O E (x' + y') * algebraMap O E z = 0 := by rw [← map_mul, hz, map_zero]
    rw [map_add] at hz'
    obtain ⟨t, ht⟩ := hE hX (t := (r ^ 2 - a * x) * algebraMap O E z) (by
      rw [← hx]
      linear_combination (-x * algebraMap O E z) * h5 + r ^ 2 * x * hz' -
        algebraMap O E z * (r ^ 2 - y * b) * hxy)
    obtain ⟨u, hu⟩ := hE hY (t := (r ^ 2 - b * y) * algebraMap O E z) (by
      rw [← hy]
      linear_combination (-y * algebraMap O E z) * h5 + r ^ 2 * y * hz' -
        algebraMap O E z * (r ^ 2 - x * a) * hxy)
    rw [← hy] at ht
    rw [← hx] at hu
    obtain ⟨v, hv⟩ := hE hX (t := (r ^ 2 - a * x) * u) (by
      rw [← hx]
      linear_combination (r ^ 2 - b * y) * x * ht - x * (r ^ 2 - a * x) * hu +
        (r ^ 2 - b * y) * t * hxy)
    rw [← hy] at hv
    obtain ⟨g, hg, hgz⟩ := exists_mul_mem (O := O) (I := ⊥) (d := z) e
      (h := (r ^ 2 - a * x) * (r ^ 2 - b * y)) (by
        rw [map_mul, map_sub, map_sub, map_mul, map_mul, map_pow, hr, show e x = 0 from hxN,
          show e y = 0 from hyN]
        simp) (by
        have : algebraMap O E z * ((r ^ 2 - a * x) * (r ^ 2 - b * y)) = 0 := by
          linear_combination (r ^ 2 - a * x) * hu + x * hv + v * hxy
        rw [this]
        exact zero_mem _)
    exact ⟨g, hg, by rw [mul_comm]; exact hgz⟩

/-- A coordinate at a smooth point of a curve: étale locally it is the given one. -/
theorem exists_coordinate_of_etale {Q : Type u} [CommRing Q] [Algebra k Q] [Algebra Q E]
    [IsScalarTower k Q E] [Algebra.Etale O E] [Algebra.Etale Q E] {T u : Q}
    (hT : T ∈ idealBelow Q e) (hu : u ∉ idealBelow Q e)
    (huT : ∀ z ∈ idealBelow Q e, u * z ∈ Ideal.span {T}) (h0 : ∀ z, T * z = 0 → z = 0)
    (hlin : ∀ a : k, a • T ∈ idealBelow Q e ^ 2 → a = 0) :
    ∃ t ∈ idealBelow O e, (∀ z ∈ idealBelow O e, ∃ a : k, z - a • t ∈ idealBelow O e ^ 2) ∧
      (∀ a : k, a • t ∈ idealBelow O e ^ 2 → a = 0) ∧
      ∀ z, t * z = 0 → ∃ g ∉ idealBelow O e, g * z = 0 := by
  have hN {a b : E} (ha : a ∈ RingHom.ker e) (hb : b ∈ RingHom.ker e) :
      a * b ∈ RingHom.ker e ^ 2 := by
    rw [pow_two]
    exact Ideal.mul_mem_mul ha hb
  have hc (c : E) : c - algebraMap k E (e c) ∈ RingHom.ker e := by
    simp [RingHom.mem_ker]
  have hsO (a : k) (x : O) : algebraMap O E (a • x) = algebraMap k E a * algebraMap O E x := by
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  have hsQ (a : k) (x : Q) : algebraMap Q E (a • x) = algebraMap k E a * algebraMap Q E x := by
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  set ξ := algebraMap Q E T with hξ
  set U := algebraMap Q E u with hU
  have hξN : ξ ∈ RingHom.ker e := hT
  have hU0 : e U ≠ 0 := hu
  obtain ⟨t, ht, hξt⟩ := exists_sub_algebraMap_mem (O := O) e hξN
  obtain ⟨r, hr, h⟩ := exists_mul_mem_map_pow (O := Q) e
  have hspan (i : ℕ) : Ideal.span {u ^ i} * idealBelow Q e ^ i ≤ Ideal.span {T ^ i} := by
    rw [← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow, ← mul_pow]
    exact Ideal.pow_right_mono (Ideal.span_singleton_mul_le_iff.2 huT) i
  have hmul {i : ℕ} {z : E} (hz : z ∈ RingHom.ker e ^ i) :
      ∃ b, U ^ i * (r ^ i * z) = ξ ^ i * b := by
    have h1 := Ideal.map_mono (f := algebraMap Q E) (hspan i)
    rw [Ideal.map_mul, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      map_pow, map_pow, ← hU, ← hξ] at h1
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1
      (h1 (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (h i z hz)))
    exact ⟨b, by rw [← hb, mul_comm]⟩
  refine ⟨t, ht, fun z hz => ?_, fun a ha => ?_, fun z hz => ?_⟩
  · obtain ⟨c, h1⟩ := hmul (i := 1) (z := algebraMap O E z) (by simpa using hz)
    simp only [pow_one] at h1
    refine ⟨(e U)⁻¹ * e c, mem_pow_of_algebraMap_mem e ?_⟩
    have h2 : algebraMap k E (e U) * algebraMap k E (e U)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hU0, map_one]
    have : algebraMap O E (z - ((e U)⁻¹ * e c) • t) =
        algebraMap k E ((e U)⁻¹ * e c) * (ξ - algebraMap O E t) +
        algebraMap k E (e U)⁻¹ * ((c - algebraMap k E (e c)) * ξ -
          (U * r - algebraMap k E (e (U * r))) * algebraMap O E z) := by
      rw [map_sub, hsO, map_mul, map_mul e, hr, mul_one]
      linear_combination -algebraMap O E z * h2 + algebraMap k E (e U)⁻¹ * h1
    rw [this]
    exact add_mem (Ideal.mul_mem_left _ _ hξt)
      (Ideal.mul_mem_left _ _ (sub_mem (hN (hc c) hξN) (hN (hc _) hz)))
  · have h1 : algebraMap O E (a • t) ∈ RingHom.ker e ^ 2 := by
      have h3 := Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun x hx => hx :
        (idealBelow O e).map (algebraMap O E) ≤ RingHom.ker e) 2
      rw [← Ideal.map_pow] at h3
      exact h3 (Ideal.mem_map_of_mem _ ha)
    refine hlin a (mem_pow_of_algebraMap_mem e ?_)
    have : algebraMap Q E (a • T) =
        algebraMap O E (a • t) + algebraMap k E a * (ξ - algebraMap O E t) := by
      rw [hsO, hsQ]
      ring
    rw [this]
    exact add_mem h1 (Ideal.mul_mem_left _ _ hξt)
  · have hE {w : E} (hw : ξ * w = 0) : w = 0 := by
      obtain ⟨n, a, v, rfl, ha⟩ := Module.Flat.exists_eq_sum_of_mul_mem_map (I := (⊥ : Ideal Q))
        (r := T) (z := w) (by rw [← hξ, hw]; exact zero_mem _)
      exact Finset.sum_eq_zero fun j _ => by rw [h0 _ (ha j), zero_smul]
    obtain ⟨b, hb⟩ := hmul hξt
    have hz' : algebraMap O E t * algebraMap O E z = 0 := by rw [← map_mul, hz, map_zero]
    have h1 : (U ^ 2 * r ^ 2 - ξ * b) * algebraMap O E z = 0 :=
      hE (by linear_combination algebraMap O E z * hb + U ^ 2 * r ^ 2 * hz')
    obtain ⟨g, hg, hgz⟩ := exists_mul_mem (O := O) (I := ⊥) (d := z) e
      (h := U ^ 2 * r ^ 2 - ξ * b) (by
        rw [map_sub, map_mul, map_mul, map_pow, map_pow, hr, show e ξ = 0 from hξN]
        simpa using hU0) (by
        rw [mul_comm, h1]
        exact zero_mem _)
    exact ⟨g, hg, by rw [mul_comm]; exact hgz⟩

end Coordinates

section Axes

open FurtherNotions.StableMap MvPolynomial

variable {E : Type} [CommRing E] [Algebra ℂ E] [Algebra AxesRing E] [IsScalarTower ℂ AxesRing E]

/-- The functions that vanish at a point of the axes. -/
theorem idealBelow_axes (e : E →ₐ[ℂ] ℂ) : idealBelow AxesRing e = Ideal.span (Set.range fun i =>
    axesCoord i - algebraMap ℂ AxesRing (e (algebraMap AxesRing E (axesCoord i)))) := by
  refine le_antisymm (fun q hq => ?_) ?_
  · set J := Ideal.span (Set.range fun i =>
      axesCoord i - algebraMap ℂ AxesRing (e (algebraMap AxesRing E (axesCoord i)))) with hJ
    have h : Ideal.Quotient.mkₐ ℂ J = (Algebra.ofId ℂ (AxesRing ⧸ J)).comp
        (e.comp (IsScalarTower.toAlgHom ℂ AxesRing E)) :=
      axesHom_ext (B := AxesRing ⧸ J) fun i => Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, rfl⟩)
    have h1 := DFunLike.congr_fun h q
    rw [AlgHom.comp_apply, RingHom.mem_ker.1 hq, map_zero] at h1
    exact Ideal.Quotient.eq_zero_iff_mem.1 h1
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change e (algebraMap AxesRing E _) = 0
    rw [map_sub, map_sub, ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
    exact sub_self _

/-- The functions that vanish at the origin of the axes. -/
theorem idealBelow_axes_zero {e : E →ₐ[ℂ] ℂ}
    (he : ∀ i, e (algebraMap AxesRing E (axesCoord i)) = 0) :
    idealBelow AxesRing e = Ideal.span {axesCoord 0, axesCoord 1} := by
  rw [idealBelow_axes]
  congr 1
  ext
  simp [he, Fin.exists_fin_two, eq_comm]

/-- The functions killed by the square of a coordinate are the multiples of the other one. -/
theorem mem_span_of_axesCoord_sq_mul {i j : Fin 2} (hij : i ≠ j) {a : AxesRing}
    (h : axesCoord i ^ 2 * a = 0) : a ∈ Ideal.span {axesCoord j} := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [axesCoord, ← map_pow, ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at h
  have h1 : (X j : MvPolynomial (Fin 2) ℂ) ∣ X i ^ 2 * p := by
    refine dvd_trans ?_ h
    fin_cases j
    exacts [dvd_mul_right _ _, dvd_mul_left _ _]
  have h2 : ¬(X j : MvPolynomial (Fin 2) ℂ) ∣ X i ^ 2 := fun h =>
    hij (X_dvd_X.1 (X_prime.dvd_of_dvd_pow h)).symm
  obtain ⟨q, rfl⟩ := (X_prime.dvd_or_dvd h1).resolve_left h2
  rw [map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

/-- The differentials of the coordinates at the origin are independent. -/
theorem eq_zero_of_axesCoord_mem {q : Ideal AxesRing}
    (hq : q = Ideal.span {axesCoord 0, axesCoord 1}) {a b : ℂ}
    (h : a • axesCoord 0 + b • axesCoord 1 ∈ q ^ 2) : a = 0 ∧ b = 0 := by
  have key (c d : ℂ) : a * c + b * d = 0 := by
    let φ : AxesRing →ₐ[ℂ] DualNumber ℂ :=
      axesPoint (.inr c) (.inr d) (TrivSqZeroExt.inr_mul_inr ..)
    have hφ : q ≤ (TrivSqZeroExt.kerIdeal ℂ ℂ).comap φ := by
      rw [hq, Ideal.span_le]
      rintro _ (rfl | rfl)
      · change (φ (axesCoord 0)).fst = 0
        rw [axesPoint_zero, TrivSqZeroExt.fst_inr]
      · change (φ (axesCoord 1)).fst = 0
        rw [axesPoint_one, TrivSqZeroExt.fst_inr]
    have h1 := (Ideal.pow_right_mono hφ 2).trans (Ideal.le_comap_pow _ 2) h
    rw [TrivSqZeroExt.kerIdeal_sq, Ideal.mem_comap, Ideal.mem_bot] at h1
    rw [map_add, map_smul, map_smul, axesPoint_zero, axesPoint_one] at h1
    simpa using congrArg TrivSqZeroExt.snd h1
  exact ⟨by simpa using key 1 0, by simpa using key 0 1⟩

/-- **The functions at a node**: the point of the axes is the origin. -/
theorem exists_nodeFunctions {O : Type} [CommRing O] [Algebra ℂ O] [Algebra O E]
    [IsScalarTower ℂ O E] [Algebra.Etale O E] [Algebra.Etale AxesRing E] {e : E →ₐ[ℂ] ℂ}
    (he : ∀ i, e (algebraMap AxesRing E (axesCoord i)) = 0) :
    ∃ s ∈ idealBelow O e, ∃ w ∈ idealBelow O e,
      (∀ z ∈ idealBelow O e, ∃ a b : ℂ, z - a • s - b • w ∈ idealBelow O e ^ 2) ∧
      (∀ a b : ℂ, a • s + b • w ∈ idealBelow O e ^ 2 → a = 0 ∧ b = 0) ∧
      w ^ 2 - s ^ 2 ∈ idealBelow O e ^ 3 ∧
      ∀ z, s * z = 0 → ∃ g ∉ idealBelow O e, g * z = 0 :=
  exists_nodeFunctions_of_etale e two_ne_zero (idealBelow_axes_zero he) axesCoord_mul
    (fun _ => mem_span_of_axesCoord_sq_mul zero_ne_one)
    (fun _ => mem_span_of_axesCoord_sq_mul one_ne_zero)
    fun _ _ => eq_zero_of_axesCoord_mem (idealBelow_axes_zero he)

/-- **The coordinate at a smooth point**: a coordinate of the axes does not vanish. -/
theorem exists_coordinate {O : Type} [CommRing O] [Algebra ℂ O] [Algebra O E]
    [IsScalarTower ℂ O E] [Algebra.Etale O E] [Algebra.Etale AxesRing E] (e : E →ₐ[ℂ] ℂ) {i : Fin 2}
    (hi : e (algebraMap AxesRing E (axesCoord i)) ≠ 0) :
    ∃ t ∈ idealBelow O e, (∀ z ∈ idealBelow O e, ∃ a : ℂ, z - a • t ∈ idealBelow O e ^ 2) ∧
      (∀ a : ℂ, a • t ∈ idealBelow O e ^ 2 → a = 0) ∧
      ∀ z, t * z = 0 → ∃ g ∉ idealBelow O e, g * z = 0 := by
  set c := e (algebraMap AxesRing E (axesCoord i)) with hc
  have h01 (j) (hj : j ≠ i) : axesCoord i * axesCoord j = 0 := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj | skip
    · exact axesCoord_mul
    · exact (mul_comm _ _).trans axesCoord_mul
  have hj (j) (hj : j ≠ i) : e (algebraMap AxesRing E (axesCoord j)) = 0 := by
    have := congrArg (fun z => e (algebraMap AxesRing E z)) (h01 j hj)
    simpa [← hc, hi] using this
  have hq : idealBelow AxesRing e ≤
      Ideal.span {axesCoord i - algebraMap ℂ AxesRing c} ⊔ Ideal.span {axesCoord (i + 1)} := by
    rw [idealBelow_axes, Ideal.span_le]
    rintro _ ⟨l, rfl⟩
    by_cases hl : l = i
    · rw [hl]
      exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    · have : l = i + 1 := by omega
      dsimp only
      rw [hj l hl, map_zero, sub_zero, this]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  refine exists_coordinate_of_etale e (Q := AxesRing) (T := axesCoord i - algebraMap ℂ AxesRing c)
    (u := axesCoord i) ?_ hi (fun z hz => ?_) (fun z hz => ?_) fun a ha => ?_
  · change e (algebraMap AxesRing E _) = 0
    rw [map_sub, map_sub, ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
    exact sub_self _
  · obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.1 (hq hz)
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hw
    rw [mul_add, mul_left_comm, h01 (i + 1) (by omega), mul_zero, add_zero]
    exact Ideal.mul_mem_left _ _ hy
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
    have h1 : (X i - C c) * p ∈ Ideal.span {(X 0 * X 1 : MvPolynomial (Fin 2) ℂ)} :=
      Ideal.Quotient.eq_zero_iff_mem.1 hz
    have h2 (l : Fin 2) : X l ∣ p := by
      refine (X_prime.dvd_or_dvd ((?_ : X l ∣ (X 0 * X 1 : MvPolynomial (Fin 2) ℂ)).trans
        (Ideal.mem_span_singleton.1 h1))).resolve_left ?_
      · fin_cases l
        exacts [dvd_mul_right _ _, dvd_mul_left _ _]
      · rintro ⟨q, hq⟩
        by_cases hl : l = i
        · have := congrArg (eval 0) hq
          simp [hl, hi] at this
        · have := congrArg (eval fun m => if m = i then c + 1 else 0) hq
          simp [hl] at this
    obtain ⟨q, rfl⟩ := h2 0
    obtain ⟨q, rfl⟩ := (X_prime.dvd_or_dvd (h2 1)).resolve_left fun h => by
      simpa using X_dvd_X.1 h
    refine Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨q, ?_⟩)
    ring
  · let v (l : Fin 2) : DualNumber ℂ := if l = i then .inl c + .inr 1 else 0
    have hv0 : v 0 * v 1 = 0 := by fin_cases i <;> simp [v]
    let φ : AxesRing →ₐ[ℂ] DualNumber ℂ := axesPoint (v 0) (v 1) hv0
    have hv : ∀ l, φ (axesCoord l) = v l :=
      Fin.forall_fin_two.2 ⟨axesPoint_zero .., axesPoint_one ..⟩
    have hal : algebraMap ℂ (DualNumber ℂ) c = .inl c := rfl
    have hφ : idealBelow AxesRing e ≤ (TrivSqZeroExt.kerIdeal ℂ ℂ).comap φ := by
      refine hq.trans (sup_le ?_ ?_) <;> rw [Ideal.span_singleton_le_iff_mem]
      · change (φ _).fst = 0
        rw [map_sub, AlgHom.commutes, hv, hal]
        simp [v]
      · change (φ _).fst = 0
        rw [hv]
        simp [v]
    have h1 := (Ideal.pow_right_mono hφ 2).trans (Ideal.le_comap_pow _ 2) ha
    rw [TrivSqZeroExt.kerIdeal_sq, Ideal.mem_comap, Ideal.mem_bot, map_smul, map_sub,
      AlgHom.commutes, hv, hal] at h1
    simpa [v] using congrArg TrivSqZeroExt.snd h1

end Axes

end GromovWitten
