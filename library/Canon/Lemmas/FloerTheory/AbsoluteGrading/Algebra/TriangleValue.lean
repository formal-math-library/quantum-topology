/-
The index of a triangle through the centred values of its vertices.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Algebra.PairValue

/-!
# The triangle identity for the centred values

Three systems `a`, `b`, `c` have isotropic spans `La`, `Lb`, `Lc` and winding vectors `ka`, `kb`,
`kc`.  A class of triangles from the points with data `(lx, gx)`, `(ly, gy)` to the point with data
`(lx + ly, gv)` has shifted index `gx + gy - gv + w lx ly`, up to the constant of the genus.  A
triply periodic class is a triple `A + B + C = 0`, and adding it to the triangle adds the circles
to the chains of the vertices; the pairing of two such triples is `w B C'`.

When the three points are torsion there is a triple `(A, B, C)`, a rational periodic class, such
that the shifted index is the sum of the centred values plus `w B C`, and the linear term of a
translate is `-2 w B C'`: the first Chern class is dual to `-2 (A, B, C)`, and the index less a
quarter of its square depends on the vertices alone.

## Main definitions

* `FloerTheory.AbsoluteGrading.translatedIndex`: the shifted index of a translated triangle.

## Main results

* `FloerTheory.AbsoluteGrading.exists_translatedIndex_eq`: the index of every translate.
* `FloerTheory.AbsoluteGrading.translatedIndex_zero_sub_sq_div_four`: the index less a quarter of
  the square of the first Chern class is the sum of the centred values.
-/

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {K H : Type*} [Field K] [AddCommGroup H] [Module K H]

/-- The shifted index of the triangle with vertices `(lx, gx)`, `(ly, gy)`, `(lx + ly, gv)` after
the translation by the periodic triple `(A, B, C)`, up to the constant of the genus. -/
def translatedIndex (w : LinearMap.BilinForm K H) (ka kb kc lx ly : H) (gx gy gv : K)
    (A B C : H) : K :=
  gx + chainShift w ka kb lx 0 B + (gy + chainShift w kb kc ly 0 C) -
    (gv + chainShift w ka kc (lx + ly) A 0) + w (lx - B) (ly - C)

variable {w : LinearMap.BilinForm K H} {La Lb Lc : Submodule K H} {ka kb kc lx ly : H}
  {gx gy gv : K}

/-- Before a translation the index is `gx + gy - gv + w lx ly`. -/
theorem translatedIndex_zero :
    translatedIndex w ka kb kc lx ly gx gy gv 0 0 0 = gx + gy - gv + w lx ly := by
  simp [translatedIndex, chainShift]

/-- The pairing `w B C'` of two periodic triples is symmetric. -/
theorem triplePairing_symm (hw : w.IsAlt) (hLa : ∀ a ∈ La, ∀ a' ∈ La, w a a' = 0)
    (hLb : ∀ b ∈ Lb, ∀ b' ∈ Lb, w b b' = 0) (hLc : ∀ c ∈ Lc, ∀ c' ∈ Lc, w c c' = 0)
    {A B C A' B' C' : H} (hA : A ∈ La) (hB : B ∈ Lb) (hC : C ∈ Lc) (h : A + B + C = 0)
    (hA' : A' ∈ La) (hB' : B' ∈ Lb) (hC' : C' ∈ Lc) (h' : A' + B' + C' = 0) :
    w B C' = w B' C := by
  have e := hLa A hA A' hA'
  rw [show A = -(B + C) by linear_combination (norm := module) h,
    show A' = -(B' + C') by linear_combination (norm := module) h'] at e
  simp only [map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply] at e
  linear_combination e - hLb B hB B' hB' - hLc C hC C' hC' + hw.neg_eq C B'

variable [CharZero K] (hw : w.IsAlt) (hLa : ∀ a ∈ La, ∀ a' ∈ La, w a a' = 0)
  (hLb : ∀ b ∈ Lb, ∀ b' ∈ Lb, w b b' = 0) (hLc : ∀ c ∈ Lc, ∀ c' ∈ Lc, w c c' = 0)

include hw hLa hLb hLc in
/-- The index of a triangle with vertices taken to the centres by given circles is the sum of the
centred values plus the square of the difference of those circles. -/
theorem triangle_eq_of_centred {Ax Bx By Cy Av Cv : H} (hAx : Ax ∈ La) (hBx : Bx ∈ Lb)
    (hBy : By ∈ Lb) (hCy : Cy ∈ Lc) (hAv : Av ∈ La) (hCv : Cv ∈ Lc)
    (hx : lx + Ax - Bx = centre (K := K) ka kb) (hy : ly + By - Cy = centre (K := K) kb kc)
    (hv : lx + ly + Av - Cv = centre (K := K) ka kc) :
    Av - Ax + (Bx - By) + (Cy - Cv) = 0 ∧
      gx + gy - gv + w lx ly = pairValue w La Lb ka kb lx gx + pairValue w Lb Lc kb kc ly gy -
        pairValue w La Lc ka kc (lx + ly) gv + w (Bx - By) (Cy - Cv) := by
  have hsum : Av - Ax + (Bx - By) + (Cy - Cv) = 0 := by
    linear_combination (norm := module) hv - hx - hy - centre_add (K := K) ka kb kc
  refine ⟨hsum, ?_⟩
  rw [pairValue_eq hw hLa hLb hAx hBx hx, pairValue_eq hw hLb hLc hBy hCy hy,
    pairValue_eq hw hLa hLc hAv hCv hv]
  have e : Av - Cv = Ax - Bx + By - Cy := by linear_combination (norm := module) hsum
  have rel : w Ax Bx - w Ax By + w Ax Cy - w Ax Cv = 0 := by
    rw [← map_sub, ← map_add, ← map_sub, show Bx - By + Cy - Cv = Ax - Av by
      linear_combination (norm := module) hsum, map_sub, hLa Ax hAx Ax hAx, hLa Ax hAx Av hAv,
      sub_zero]
  obtain rfl : Av = Ax - Bx + By - Cy + Cv := by linear_combination (norm := module) e
  obtain rfl : lx = centre (K := K) ka kb - Ax + Bx := by linear_combination (norm := module) hx
  obtain rfl : ly = centre (K := K) kb kc - By + Cy := by linear_combination (norm := module) hy
  simp only [chainShift, centre, map_add, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hw.self_eq_zero,
    hLb Bx hBx By hBy, hLb By hBy Bx hBx, hLc Cy hCy Cv hCv, hLc Cv hCv Cy hCy]
  linear_combination (1 / 2 : K) * hw.neg_eq ka By - (1 / 2 : K) * hw.neg_eq kb By -
    (1 / 2 : K) * hw.neg_eq ka Cy + (1 / 2 : K) * hw.neg_eq kb Cy + hw.neg_eq By Ax -
    hw.neg_eq Cy Ax - 2 * hw.neg_eq Bx Ax + 2 * hw.neg_eq Cv Ax - rel + hw.neg_eq Bx Cy -
    2 * hw.neg_eq By Cy - 2 * hw.neg_eq Cv Bx + 2 * hw.neg_eq Cv By

include hw hLa hLb hLc in
/-- **The triangle identity.**  For three torsion vertices there is a periodic triple `(A, B, C)`
with which the index of the translate by every periodic triple `(A', B', C')` is the sum of the
centred values plus the square of `(A - A', B - B', C - C')`. -/
theorem exists_translatedIndex_eq (hx : IsCentred La Lb ka kb lx)
    (hy : IsCentred Lb Lc kb kc ly) (hv : IsCentred La Lc ka kc (lx + ly)) :
    ∃ A ∈ La, ∃ B ∈ Lb, ∃ C ∈ Lc, A + B + C = 0 ∧
      ∀ A' ∈ La, ∀ B' ∈ Lb, ∀ C' ∈ Lc, A' + B' + C' = 0 →
        translatedIndex w ka kb kc lx ly gx gy gv A' B' C' =
          pairValue w La Lb ka kb lx gx + pairValue w Lb Lc kb kc ly gy -
            pairValue w La Lc ka kc (lx + ly) gv + w B C - 2 * w B C' + w B' C' := by
  have hx' := hx
  have hy' := hy
  have hv' := hv
  obtain ⟨Ax, hAx, Bx, hBx, ex⟩ := hx
  obtain ⟨By, hBy, Cy, hCy, ey⟩ := hy
  obtain ⟨Av, hAv, Cv, hCv, ev⟩ := hv
  have hsum : Av - Ax + (Bx - By) + (Cy - Cv) = 0 :=
    (triangle_eq_of_centred (gx := 0) (gy := 0) (gv := 0) hw hLa hLb hLc hAx hBx hBy hCy hAv hCv
      ex ey ev).1
  refine ⟨Av - Ax, sub_mem hAv hAx, Bx - By, sub_mem hBx hBy, Cy - Cv, sub_mem hCy hCv, hsum, ?_⟩
  intro A' hA' B' hB' C' hC' h'
  have elv : lx + 0 - B' + (ly + 0 - C') = lx + ly + A' - 0 := by
    linear_combination (norm := module) -h'
  have key := (triangle_eq_of_centred (gx := gx + chainShift w ka kb lx 0 B')
    (gy := gy + chainShift w kb kc ly 0 C') (gv := gv + chainShift w ka kc (lx + ly) A' 0)
    (lx := lx + 0 - B') (ly := ly + 0 - C') hw hLa hLb hLc hAx (sub_mem hBx hB') hBy
    (sub_mem hCy hC') (sub_mem hAv hA') hCv (by rw [← ex]; abel) (by rw [← ey]; abel)
    (by rw [elv, ← ev]; abel)).2
  rw [elv, pairValue_chainShift hw hLa hLb La.zero_mem hB' hx',
    pairValue_chainShift hw hLb hLc Lb.zero_mem hC' hy',
    pairValue_chainShift hw hLa hLc hA' Lc.zero_mem hv'] at key
  rw [translatedIndex, ← add_zero lx, ← add_zero ly] at *
  simp only [add_zero] at key ⊢
  rw [key]
  have hs := triplePairing_symm hw hLa hLb hLc (sub_mem hAv hAx) (sub_mem hBx hBy)
    (sub_mem hCy hCv) hsum hA' hB' hC' h'
  simp only [map_sub, LinearMap.sub_apply] at hs ⊢
  linear_combination hs

include hw hLa hLb hLc in
/-- If some non-zero multiple `P` of every periodic triple has half the difference of the indices
of its translates by `P` and `-P` equal to the pairing of `(Ar, Br, Cr) / m` with `P`, then the
index less a quarter of the square of `(Ar, Br, Cr) / m` is the sum of the centred values. -/
theorem translatedIndex_zero_sub_sq_div_four (hx : IsCentred La Lb ka kb lx)
    (hy : IsCentred Lb Lc kb kc ly) (hv : IsCentred La Lc ka kc (lx + ly)) {Ar Br Cr : H} {m : K}
    (hAr : Ar ∈ La) (hBr : Br ∈ Lb) (hCr : Cr ∈ Lc) (hr : Ar + Br + Cr = 0) (hm : m ≠ 0)
    (hdual : ∀ A ∈ La, ∀ B ∈ Lb, ∀ C ∈ Lc, A + B + C = 0 →
      ∃ t : K, t ≠ 0 ∧ 2 * w Br (t • C) =
        m * (translatedIndex w ka kb kc lx ly gx gy gv (t • A) (t • B) (t • C) -
          translatedIndex w ka kb kc lx ly gx gy gv (-(t • A)) (-(t • B)) (-(t • C)))) :
    translatedIndex w ka kb kc lx ly gx gy gv 0 0 0 - w Br Cr / m ^ 2 / 4 =
      pairValue w La Lb ka kb lx gx + pairValue w Lb Lc kb kc ly gy -
        pairValue w La Lc ka kc (lx + ly) gv := by
  obtain ⟨A, hA, B, hB, C, hC, hsum, h⟩ :=
    exists_translatedIndex_eq (gx := gx) (gy := gy) (gv := gv) hw hLa hLb hLc hx hy hv
  have hneg : ∀ {A' B' C' : H}, A' + B' + C' = 0 → -A' + -B' + -C' = 0 := fun h =>
    by linear_combination (norm := module) -h
  have hval : ∀ A' ∈ La, ∀ B' ∈ Lb, ∀ C' ∈ Lc, A' + B' + C' = 0 →
      w Br C' = -2 * m * w B C' := by
    intro A' hA' B' hB' C' hC' h'
    obtain ⟨t, ht, e⟩ := hdual A' hA' B' hB' C' hC' h'
    have htA := La.smul_mem t hA'
    have htB := Lb.smul_mem t hB'
    have htC := Lc.smul_mem t hC'
    have h'' : t • A' + t • B' + t • C' = 0 := by rw [← smul_add, ← smul_add, h', smul_zero]
    rw [h _ htA _ htB _ htC h'', h _ (La.neg_mem htA) _ (Lb.neg_mem htB) _ (Lc.neg_mem htC)
      (hneg h'')] at e
    simp only [map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul] at e
    refine mul_left_cancel₀ ht ?_
    linear_combination (1 / 2 : K) * e
  have hrr := hval Ar hAr Br hBr Cr hCr hr
  have hrz := hval A hA B hB C hC hsum
  have hs := triplePairing_symm hw hLa hLb hLc hA hB hC hsum hAr hBr hCr hr
  rw [h 0 La.zero_mem 0 Lb.zero_mem 0 Lc.zero_mem (by simp), hrr, hs, hrz]
  simp only [map_zero]
  field_simp
  ring

end FloerTheory.AbsoluteGrading
