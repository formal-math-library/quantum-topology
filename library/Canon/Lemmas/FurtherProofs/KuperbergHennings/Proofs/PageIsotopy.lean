/-
Isotopies of the plane which end in the monodromy of a planar open book.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.ArcCrossings
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.VerticalShift
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.SurgeryBook

/-!
# Isotopies of the page

The monodromy of the open book of a pure braid with framings `0` is the end of an isotopy of the
plane which carries the holes of the page around without turning them.  Such an isotopy can be
continued along the vertical lines, so that the images of the arcs of the page become horizontal
where they cross the vertical lines above the slots.  The crossings stay where they are.

## Main definitions

* `FurtherProofs.KuperbergHennings.PageIsotopy n`: the isotopies.
* `PageIsotopy.ofBraid`: the isotopy of a pure braid.
* `PageIsotopy.shift`: the isotopy, continued along the vertical lines.
* `PageIsotopy.slide`: the isotopy, after the page has been moved to the right.

## Main results

* `ReshetikhinTuraev.BookValue.IsBookMap.isotopy`: the open book of an isotopic monodromy.
* `ArcCrossings.exists_horizontal`: the isotopy of a pure braid can be continued so that the
  crossings become horizontal.
-/

open scoped ContDiff Topology
open Complex (I)
open Filter Set DefectTQFT.SurgeryHQFT.OpenBook ReshetikhinTuraev.BookValue
open Real (smoothTransition)

noncomputable section

namespace ReshetikhinTuraev.BookValue

/-- **The open book of an isotopic monodromy.**  The pages are moved by `R`; the new monodromy comes
after the last of these maps and before the inverse `S` of the first. -/
theorem IsBookMap.isotopy {M : Type*} [TopologicalSpace M] {n : ℕ} {φ : ℂ → ℂ} {Φ : ℂ × ℝ → M}
    (h : IsBookMap n φ Φ) {R S : ℝ → ℂ → ℂ} (hR : Continuous fun z : ℂ × ℝ => R z.2 z.1)
    (hSR : ∀ t p, S t (R t p) = p) (hRS : ∀ t p, R t (S t p) = p)
    (hout : ∀ t, ∀ p ∉ pageInterior n, R t p = p) :
    IsBookMap n (fun p => S 0 (φ (R 1 p))) fun z => Φ (R z.2 z.1, z.2) := by
  have hinj : ∀ t, Function.Injective (R t) := fun t => Function.LeftInverse.injective (hSR t)
  have hint : ∀ t p, R t p ∈ pageInterior n ↔ p ∈ pageInterior n := fun t p => by
    constructor
    · intro hp
      by_contra hc
      exact hc (hout t p hc ▸ hp)
    · intro hp
      by_contra hc
      exact hc ((hinj t (hout t _ hc)).symm ▸ hp)
  have hpage : ∀ t p, R t p ∈ page n ↔ p ∈ page n := fun t p => by
    by_cases hp : p ∈ pageInterior n
    · exact ⟨fun _ => pageInterior_subset_page n hp,
        fun _ => pageInterior_subset_page n ((hint t p).2 hp)⟩
    · rw [hout t p hp]
  have hmem : ∀ z : ℂ × ℝ, z ∈ page n ×ˢ Icc (0 : ℝ) 1 →
      (R z.2 z.1, z.2) ∈ page n ×ˢ Icc (0 : ℝ) 1 := fun z hz => ⟨(hpage _ _).2 hz.1, hz.2⟩
  refine ⟨h.continuousOn.comp (hR.prodMk continuous_snd).continuousOn hmem, fun y => ?_,
    fun {x y} hx hy => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := h.exists_eq y
    refine ⟨(S z.2 z.1, z.2), ⟨(hpage z.2 _).1 ?_, hz.2⟩, ?_⟩
    · rw [hRS]
      exact hz.1
    · simp [hRS]
  · rw [h.eq_iff (hmem x hx) (hmem y hy)]
    have key : ∀ x y : ℂ × ℝ, (x.2 = 1 ∧ (R y.2 y.1, y.2) = (φ (R x.2 x.1), (0 : ℝ))) ↔
        (x.2 = 1 ∧ y = (S 0 (φ (R 1 x.1)), 0)) := fun x y => by
      refine and_congr_right fun hx1 => ?_
      rw [hx1, Prod.mk.injEq, Prod.ext_iff]
      refine and_congr_left fun hy0 => ?_
      rw [hy0]
      exact ⟨fun h => by rw [← h, hSR], fun h => by rw [h, hRS]⟩
    refine or_congr ?_ (or_congr ?_ (or_congr (key x y) (key y x)))
    · rw [Prod.mk.injEq, Prod.ext_iff]
      refine and_congr_left fun ht => ?_
      rw [ht, (hinj y.2).eq_iff]
    · constructor
      · rintro ⟨he, hx'⟩
        have hy' : y.1 ∉ pageInterior n := fun hc => hx' (he ▸ (hint y.2 _).2 hc)
        have hx'' : x.1 ∉ pageInterior n := fun hc => hx' ((hint x.2 _).2 hc)
        rw [hout _ _ hx'', hout _ _ hy'] at he
        exact ⟨he, hx''⟩
      · rintro ⟨he, hx'⟩
        rw [hout _ _ hx', ← he, hout _ _ hx']
        exact ⟨rfl, hx'⟩

end ReshetikhinTuraev.BookValue

namespace FurtherProofs.KuperbergHennings

/-- An isotopy of the plane which ends in a monodromy of the page with `n` holes: it is the identity
outside the box about the slots, and it carries the holes around without turning them, back to their
places. -/
structure PageIsotopy (n : ℕ) where
  /-- The maps of the isotopy. -/
  toFun : ℝ → ℂ → ℂ
  /-- Their inverses. -/
  inv : ℝ → ℂ → ℂ
  /-- The ways of the slots. -/
  slot : Fin n → ℝ → ℂ
  contDiff_toFun : ContDiff ℝ ∞ fun z : ℝ × ℂ => toFun z.1 z.2
  contDiff_inv : ContDiff ℝ ∞ fun z : ℝ × ℂ => inv z.1 z.2
  inv_toFun : ∀ t p, inv t (toFun t p) = p
  toFun_inv : ∀ t p, toFun t (inv t p) = p
  toFun_zero : ∀ p, toFun 0 p = p
  toFun_of_notMem_box : ∀ t, ∀ p ∉ box n, toFun t p = p
  toFun_slot_add : ∀ k t o, ‖o‖ ≤ 1 / 15 → toFun t (k.val + o) = slot k t + o
  slot_one : ∀ k, slot k 1 = k.val

namespace PageIsotopy

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The isotopy of a pure braid. -/
def ofBraid (w : List (Fin (n - 1) × Bool)) (hw : Braid.strandPerm w = 1) : PageIsotopy n where
  toFun t := turn w (w.length * t)
  inv t := turnInv w (w.length * t)
  slot k t := Braid.strand w k (w.length * t)
  contDiff_toFun := contDiff_turn w (contDiff_const.mul contDiff_fst) contDiff_snd
  contDiff_inv := contDiff_turnInv w (contDiff_const.mul contDiff_fst) contDiff_snd
  inv_toFun _ _ := turnInv_turn w _ _
  toFun_inv _ _ := turn_turnInv w _ _
  toFun_zero _ := by rw [mul_zero, turn_zero]
  toFun_of_notMem_box _ _ hp := turn_of_notMem_box w _ hp
  toFun_slot_add k _ _ ho := turn_near w k _ (ho.trans (by norm_num))
  slot_one k := by rw [mul_one, Braid.strand_length, hw, Equiv.Perm.one_apply]

/-- The isotopy, continued along the vertical lines. -/
def shift (Ψ : PageIsotopy n) {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hg' : ∀ x : ℝ, LipschitzWith (1 / 2) fun y : ℝ => g (x + y * I))
    (hbox : ∀ p ∉ box n, g p = 0) (hslot : ∀ (k : Fin n) (p : ℂ), ‖p - k.val‖ ≤ 1 / 15 → g p = 0) :
    PageIsotopy n where
  toFun t p := verticalShift g (2 * t - 1) (Ψ.toFun (smoothTransition (2 * t)) p)
  inv t p := Ψ.inv (smoothTransition (2 * t))
    ((exists_contDiff_inverse_verticalShift hg hg').choose (2 * t - 1) p)
  slot k t := Ψ.slot k (smoothTransition (2 * t))
  contDiff_toFun := contDiff_verticalShift hg ((contDiff_const.mul contDiff_fst).sub contDiff_const)
    (Ψ.contDiff_toFun.comp ((Real.smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd))
  contDiff_inv := Ψ.contDiff_inv.comp ((Real.smoothTransition.contDiff.comp
    (contDiff_const.mul contDiff_fst)).prodMk
      ((exists_contDiff_inverse_verticalShift hg hg').choose_spec.1.comp
        (((contDiff_const.mul contDiff_fst).sub contDiff_const).prodMk contDiff_snd)))
  inv_toFun t p := by
    rw [(exists_contDiff_inverse_verticalShift hg hg').choose_spec.2.1, Ψ.inv_toFun]
  toFun_inv t p := by
    rw [Ψ.toFun_inv, (exists_contDiff_inverse_verticalShift hg hg').choose_spec.2.2]
  toFun_zero p := by
    rw [verticalShift_of_nonpos (by norm_num), mul_zero, Real.smoothTransition.zero, Ψ.toFun_zero]
  toFun_of_notMem_box t p hp := by
    rw [Ψ.toFun_of_notMem_box _ _ hp, verticalShift_of_eq_zero (hbox p hp)]
  toFun_slot_add k t o ho := by
    rcases le_or_gt t (1 / 2) with ht | ht
    · rw [verticalShift_of_nonpos (by linarith), Ψ.toFun_slot_add k _ o ho]
    · rw [Real.smoothTransition.one_of_one_le (by linarith), Ψ.toFun_slot_add k _ o ho, Ψ.slot_one,
        verticalShift_of_eq_zero (hslot k _ (by simpa using ho))]
  slot_one k := by
    rw [mul_one, Real.smoothTransition.one_of_one_le one_le_two, Ψ.slot_one]

/-- The isotopy, after the page has been moved to the right by the function `h`. -/
def slide (Ψ : PageIsotopy n) {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h) (hh' : LipschitzWith (1 / 2) h)
    (hbox : ∀ p ∉ box n, h p = 0) (hslot : ∀ (k : Fin n) (p : ℂ), ‖p - k.val‖ ≤ 1 / 15 → h p = 0) :
    PageIsotopy n where
  toFun t p := Ψ.toFun (smoothTransition (2 * t - 1)) (sideShift h (2 * t) p)
  inv t p := (exists_contDiff_inverse_sideShift hh hh').choose (2 * t)
    (Ψ.inv (smoothTransition (2 * t - 1)) p)
  slot k t := Ψ.slot k (smoothTransition (2 * t - 1))
  contDiff_toFun := Ψ.contDiff_toFun.comp ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk
      (contDiff_sideShift hh (contDiff_const.mul contDiff_fst) contDiff_snd))
  contDiff_inv := (exists_contDiff_inverse_sideShift hh hh').choose_spec.1.comp
    ((contDiff_const.mul contDiff_fst).prodMk (Ψ.contDiff_inv.comp
      ((Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd)))
  inv_toFun t p := by
    rw [Ψ.inv_toFun, (exists_contDiff_inverse_sideShift hh hh').choose_spec.2.1]
  toFun_inv t p := by
    rw [(exists_contDiff_inverse_sideShift hh hh').choose_spec.2.2, Ψ.toFun_inv]
  toFun_zero p := by
    rw [mul_zero, sideShift_of_nonpos le_rfl, zero_sub,
      Real.smoothTransition.zero_of_nonpos (by norm_num), Ψ.toFun_zero]
  toFun_of_notMem_box t p hp := by
    rw [sideShift_of_eq_zero (hbox p hp), Ψ.toFun_of_notMem_box _ _ hp]
  toFun_slot_add k t o ho := by
    rw [sideShift_of_eq_zero (hslot k _ (by simpa using ho)), Ψ.toFun_slot_add k _ o ho]
  slot_one k := by
    rw [mul_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.smoothTransition.one, Ψ.slot_one]

end PageIsotopy

section Crossings

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {κ : Fin n → ℤ} {d : ℝ} {m : ℕ}

/-- A crossing of the arcs lies in the box, away from the slots. -/
theorem ArcCrossings.mem_box (C : ArcCrossings w κ d m) (hw : Braid.strandPerm w = 1) (hd : 0 < d)
    (hd1 : d < 1) (x : Fin m) :
    (C.line x).val + C.height x * I ∈
      {p : ℂ | 0 < p.im} ∩ (box n ∩ {p : ℂ | ∀ k : Fin n, 1 / 15 < ‖p - k.val‖}) := by
  have hne : framedMonodromy w κ ((C.line x).val + C.height x * I) ≠
      (C.line x).val + C.height x * I := fun h => by
    rw [← C.underArc_eq x, underArc] at h
    have h1 := congrArg Complex.re ((framedMonodromy_injective κ h).symm.trans (C.underArc_eq x))
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero, Complex.natCast_re] at h1
    rcases lt_trichotomy (C.line x).val (C.image x).val with h2 | h2 | h2
    · have : ((C.line x).val : ℝ) + 1 ≤ (C.image x).val := by exact_mod_cast h2
      linarith
    · rw [h2] at h1
      linarith
    · have : ((C.image x).val : ℝ) + 1 ≤ (C.line x).val := by exact_mod_cast h2
      linarith
  have h0 : ((C.line x).val : ℝ) + 1 ≤ n := by exact_mod_cast (C.line x).isLt
  refine ⟨by simpa using C.height_pos x, ⟨?_, ?_, ?_⟩, fun k => ?_⟩
  · simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero,
      Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) (C.line x).val]
  · simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero,
      Complex.natCast_re]
    linarith
  · by_contra h1
    exact hne (by rw [← pageFlow_one, pageFlow_of_one_le (not_lt.1 h1)])
  · by_contra h1
    exact hne (framedMonodromy_of_near κ hw (not_lt.1 h1))

/-- **The crossings become horizontal**: there is a shift along the vertical lines after which the
images of the lines below the slots cross the vertical lines above the slots horizontally.  It
fixes the crossings, the points near the slots and those outside the box. -/
theorem ArcCrossings.exists_horizontal (C : ArcCrossings w κ d m) (hw : Braid.strandPerm w = 1)
    (hd : 0 < d) (hd1 : d < 1) (h : ∀ (k j : Fin n) (s : ℝ),
      (underArc w κ (k.val + d) s).re = j.val → (deriv (underArc w κ (k.val + d)) s).re ≠ 0) :
    ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ (∀ x : ℝ, LipschitzWith (1 / 2) fun y : ℝ => g (x + y * I)) ∧
      (∀ p ∉ box n, g p = 0) ∧ (∀ (k : Fin n) (p : ℂ), ‖p - k.val‖ ≤ 1 / 15 → g p = 0) ∧
      (∀ p, p.im ≤ 0 → g p = 0) ∧ ∀ x, g ((C.line x).val + C.height x * I) = 0 ∧
        (deriv (fun s => verticalShift g 1 (underArc w κ ((C.image x).val + d) s))
          (-C.depth x)).im = 0 := by
  have hU : IsOpen ({p : ℂ | 0 < p.im} ∩
      (box n ∩ {p : ℂ | ∀ k : Fin n, 1 / 15 < ‖p - k.val‖})) := by
    have h1 : IsOpen {p : ℂ | ∀ k : Fin n, 1 / 15 < ‖p - k.val‖} := by
      rw [show {p : ℂ | ∀ k : Fin n, 1 / 15 < ‖p - k.val‖} =
        ⋂ k : Fin n, {p : ℂ | 1 / 15 < ‖p - k.val‖} from Set.ext fun p => by simp]
      exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (by fun_prop)
    refine (isOpen_lt continuous_const Complex.continuous_im).inter (IsOpen.inter ?_ h1)
    exact (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt Complex.continuous_im.abs continuous_const))
  have hz : Function.Injective fun x => ((C.line x).val : ℂ) + C.height x * I := fun x y hxy => by
    refine C.label_injective x y (Fin.ext ?_) ?_
    · have := congrArg Complex.re hxy
      simpa using this
    · simpa using congrArg Complex.im hxy
  obtain ⟨g, hg, hg', hgU, hgx⟩ := exists_verticalProfile hz
    (fun x => -((deriv (underArc w κ ((C.image x).val + d)) (-C.depth x)).im /
      (deriv (underArc w κ ((C.image x).val + d)) (-C.depth x)).re)) hU (C.mem_box hw hd hd1)
  refine ⟨g, hg, hg', fun p hp => hgU p fun h => hp h.2.1, fun k p hp => hgU p fun h =>
    (h.2.2 k).not_ge hp, fun p hp => hgU p fun h => hp.not_gt h.1, fun x => ⟨(hgx x).1, ?_⟩⟩
  have h1 : (deriv (underArc w κ ((C.image x).val + d)) (-C.depth x)).re ≠ 0 :=
    h (C.image x) (C.line x) _ (by rw [C.underArc_eq]; simp)
  have h2 := (hasDerivAt_verticalShift_comp hg (((contDiff_underArc (w := w) (κ := κ)
    ((C.image x).val + d)).differentiable (by simp)) (-C.depth x)).hasDerivAt).deriv
  rw [C.underArc_eq x, (hgx x).2.fderiv] at h2
  rw [h2]
  simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  change _ + -(_ / _) * (deriv (underArc w κ ((C.image x).val + d)) (-C.depth x)).re = 0
  rw [neg_mul, div_mul_cancel₀ _ h1, add_neg_cancel]

/-- A shift along the vertical lines which fixes the crossings creates no others. -/
theorem ArcCrossings.verticalShift_underArc_eq_iff (C : ArcCrossings w κ d m) {g : ℂ → ℝ}
    (him : ∀ p : ℂ, p.im ≤ 0 → g p = 0) (hgx : ∀ x, g ((C.line x).val + C.height x * I) = 0)
    {j k : Fin n} {s t : ℝ} (ht : 0 < t) :
    verticalShift g 1 (underArc w κ (k.val + d) (-t)) = j.val + s * I ↔
      underArc w κ (k.val + d) (-t) = j.val + s * I := by
  have key : (underArc w κ (k.val + d) (-t)).re = j.val → g (underArc w κ (k.val + d) (-t)) = 0 :=
    fun h => by
    rcases le_or_gt (underArc w κ (k.val + d) (-t)).im 0 with h1 | h1
    · exact him _ h1
    · have he : underArc w κ (k.val + d) (-t) =
          j.val + ((underArc w κ (k.val + d) (-t)).im : ℝ) * I :=
        Complex.ext (by simpa using h) (by simp)
      obtain ⟨x, h2, h3, -⟩ := C.exists_label j k _ t h1 ht he
      rw [he, ← h3, ← h2]
      exact hgx x
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    rw [re_verticalShift] at h1
    rwa [verticalShift_of_eq_zero (key (by simpa using h1))] at h
  · intro h
    rw [verticalShift_of_eq_zero (key (by rw [h]; simp)), h]

end Crossings

end FurtherProofs.KuperbergHennings

end
