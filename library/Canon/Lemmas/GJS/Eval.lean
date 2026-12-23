/-
Rules for the images of lists of slices under a presentation.
-/
import Canon.Lemmas.GJS.Calculus
import Canon.Lemmas.GJS.WordBasics
import Canon.Lemmas.PlanarAlgebra.PresentationCongr
import Canon.Lemmas.PlanarAlgebra.TraceBasics

/-!
# Images of lists of slices

The image of a list of slices under a presentation is multiplicative, compatible with the
inclusions, invariant under isotopy and compatible with adjoints; a closed loop may be removed
at the price of the loop parameter; and a combination with image zero keeps image zero when it
is put, moved to the right, between two fixed lists.
-/

open scoped ComplexConjugate

namespace PlanarAlgebraB.GJS

universe u v

variable {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra ℂ (P k)]
  {incl : ∀ k, P k →ₐ[ℂ] P (k + 1)} (Φ : Presentation ℂ L P incl)

/-- The image of a list of slices that is a tangle on `k` strings. -/
theorem ev_of_valid {k : ℕ} {w : List (Slice L)} (h : Valid false k w k) :
    ev Φ k w = Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.ofWord w h)) :=
  dif_pos h

/-- The image of a list of slices that is not a tangle on `k` strings is zero. -/
theorem ev_of_not_valid {k : ℕ} {w : List (Slice L)} (h : ¬ Valid false k w k) :
    ev Φ k w = 0 :=
  dif_neg h

/-- The image of a formal combination is the combination of the images. -/
theorem evL_wd (k : ℕ) (w : List (Slice L)) : evL Φ k (WordCalc.wd w) = ev Φ k w :=
  ofWords_wd _ _

/-- The image of the empty list is the unit. -/
theorem ev_nil (k : ℕ) : ev Φ k ([] : List (Slice L)) = 1 := by
  rw [ev_of_valid Φ (w := []) (k := k) rfl]
  exact Φ.toFun_of_one k

/-- The image of two tangles one above the other is the product of the images. -/
theorem ev_append {k : ℕ} {w w' : List (Slice L)} (h : Valid false k w k)
    (h' : Valid false k w' k) : ev Φ k (w ++ w') = ev Φ k w * ev Φ k w' := by
  rw [ev_of_valid Φ h, ev_of_valid Φ h', ev_of_valid Φ (h.append h'), ← Φ.toFun_of_mul]
  rfl

/-- The image of a tangle with one more string on the right is the image under the inclusion. -/
theorem ev_succ {k : ℕ} {w : List (Slice L)} (h : Valid false k w k) :
    ev Φ (k + 1) w = incl k (ev Φ k w) := by
  rw [ev_of_valid Φ h, ev_of_valid Φ (h.add_right 1), ← Φ.map_addStrand]
  rfl

/-- Isotopic lists of slices have the same image. -/
theorem ev_isotopic {k : ℕ} {w w' : List (Slice L)} (h : IsotopicB false k k w w') :
    ev Φ k w = ev Φ k w' := by
  by_cases hw : Valid false k w k
  · have hw' := (IsotopicB.valid_iff h).1 hw
    rw [ev_of_valid Φ hw, ev_of_valid Φ hw', h.ofWord_eq hw hw']
  · have hw' : ¬ Valid false k w' k := fun h' => hw ((IsotopicB.valid_iff h).2 h')
    rw [ev_of_not_valid Φ hw, ev_of_not_valid Φ hw']

/-- The image is multiplicative on combinations of tangles on `k` strings. -/
theorem evL_mul {k : ℕ} {a b : V L} (ha : a ∈ Hom k k) (hb : b ∈ Hom k k) :
    evL Φ k (a * b) = evL Φ k a * evL Φ k b := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl⟩ := hy
      rw [← WordCalc.wd_append, evL_wd, evL_wd, evL_wd, ev_append Φ hu hv]
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add y z _ _ hy hz => rw [mul_add, map_add, map_add, mul_add, hy, hz]
    | smul c y _ hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add x z _ _ hx hz => rw [add_mul, map_add, map_add, add_mul, hx, hz]
  | smul c x _ hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]

/-- The images of the combinations of tangles on `k` strings fill the `k`-th level. -/
theorem exists_mem_hom_evL_eq (k : ℕ) (y : P k) : ∃ a ∈ Hom (L := L) k k, evL Φ k a = y := by
  obtain ⟨x, rfl⟩ := Φ.surjective k y
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨0, zero_mem _, by rw [map_zero, map_zero]⟩
  | add f g hf hg =>
    obtain ⟨a, ha, ea⟩ := hf
    obtain ⟨b, hb, eb⟩ := hg
    exact ⟨a + b, add_mem ha hb, by rw [map_add, map_add, ea, eb]⟩
  | single T c =>
    obtain ⟨t, ht, rfl⟩ := T.exists_ofWord
    refine ⟨c • WordCalc.wd t, Submodule.smul_mem _ c (wd_mem_hom ht), ?_⟩
    have e : MonoidAlgebra.single (TangleB.ofWord t ht) c =
        c • MonoidAlgebra.of ℂ (TangleB L false k k) (TangleB.ofWord t ht) := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [map_smul, evL_wd, ev_of_valid Φ ht, e, map_smul]

/-- The image of a combination of tangles on `k` strings, read on `k + 1` strings, is its
image under the inclusion. -/
theorem evL_succ {k : ℕ} {a : V L} (ha : a ∈ Hom k k) :
    evL Φ (k + 1) a = incl k (evL Φ k a) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [evL_wd, evL_wd, ev_succ Φ hw]
  | zero => rw [map_zero, map_zero, map_zero]
  | add x z _ _ hx hz => rw [map_add, map_add, map_add, hx, hz]
  | smul c x _ hx => rw [map_smul, map_smul, map_smul, hx]

/-- A list of slices above a place for a tangle on `j` strings and a list of slices below it,
the place having `i` strings on its left and an unshaded region there, make an annular tangle:
it moves the class of a list of slices `i` strings to the right and puts it between the two. -/
theorem exists_annular_context {i j k c : ℕ} {U W : List (Slice L)} (hU : Valid false k U c)
    (hi : i + j ≤ c) (hs : shade false i = false) (hW : Valid false c W k) :
    ∃ A : AnnularTangle L j k, ∀ (t : List (Slice L)) (ht : Valid false j t j),
      ∃ h : Valid false k (U ++ t.map (Slice.shift i) ++ W) k,
        A.act (TangleB.ofWord t ht) = TangleB.ofWord _ h := by
  have hv : Valid (L := Holed L) false k
      (U.map Slice.unholed ++ (i, Sum.inr ⟨j, none⟩) :: W.map Slice.unholed) k ∧
      holes (U.map Slice.unholed ++ (i, Sum.inr ⟨j, none⟩) :: W.map Slice.unholed) = [j] := by
    constructor
    · refine hU.map_unholed.append ⟨⟨hi, hs⟩, ?_⟩
      have e : c - j + j = c := by omega
      show Valid false (c - j + j) (W.map Slice.unholed) k
      rw [e]
      exact hW.map_unholed
    · rw [holes_append, holes_cons, holes_map_unholed, holes_map_unholed]
      rfl
  refine ⟨AnnularTangle.ofWord _ hv, fun t ht => ?_⟩
  have hfill : fill t (U.map Slice.unholed ++ (i, Sum.inr ⟨j, none⟩) :: W.map Slice.unholed) =
      U ++ t.map (Slice.shift i) ++ W := by
    rw [fill_append, fill_cons, fill_map_unholed, fill_map_unholed, List.append_assoc]
    rfl
  have hUW : Valid false k (U ++ t.map (Slice.shift i) ++ W) k := by
    rw [← hfill]
    exact Valid.fill ht hv.1 fun _ hn => List.mem_singleton.1 (hv.2 ▸ hn)
  exact ⟨hUW, (AnnularTangle.act_ofWord _ hv t ht).trans (TangleB.ofWord_congr hfill _ _)⟩

/-- A combination of tangles on `j` strings with image zero keeps image zero when it is moved
`i` strings to the right, the region on its left being unshaded, and put between two lists of
slices. -/
theorem evL_context {i j k c : ℕ} {U W : List (Slice L)} (hU : Valid false k U c)
    (hi : i + j ≤ c) (hs : shade false i = false) (hW : Valid false c W k) {z : V L}
    (hz : z ∈ Hom j j) (h0 : evL Φ j z = 0) :
    evL Φ k (WordCalc.wd U * shiftL i z * WordCalc.wd W) = 0 := by
  obtain ⟨A, hA⟩ := exists_annular_context hU hi hs hW
  have key : ∀ z' ∈ Hom (L := L) j j, ∃ x : MonoidAlgebra ℂ (TangleB L false j j),
      Φ.toFun j x = evL Φ j z' ∧ Φ.toFun k (MonoidAlgebra.mapDomain A.act x) =
        evL Φ k (WordCalc.wd U * shiftL i z' * WordCalc.wd W) := by
    intro z' hz'
    induction hz' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t, ht, rfl⟩ := hy
      obtain ⟨h, e⟩ := hA t ht
      refine ⟨MonoidAlgebra.of ℂ _ (TangleB.ofWord t ht), ?_, ?_⟩
      · rw [evL_wd, ev_of_valid Φ ht]
      · rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, e, shiftL_wd,
          ← WordCalc.wd_append, ← WordCalc.wd_append, evL_wd, ev_of_valid Φ h,
          MonoidAlgebra.of_apply]
    | zero =>
      exact ⟨0, by rw [map_zero, map_zero], by
        rw [MonoidAlgebra.mapDomain_zero, map_zero, map_zero, mul_zero, zero_mul, map_zero]⟩
    | add y y' _ _ hy hy' =>
      obtain ⟨x, e₁, e₂⟩ := hy
      obtain ⟨x', e₁', e₂'⟩ := hy'
      exact ⟨x + x', by rw [map_add, map_add, e₁, e₁'], by
        rw [MonoidAlgebra.mapDomain_add, map_add, e₂, e₂', map_add, mul_add, add_mul, map_add]⟩
    | smul r y _ hy =>
      obtain ⟨x, e₁, e₂⟩ := hy
      exact ⟨r • x, by rw [map_smul, map_smul, e₁], by
        rw [MonoidAlgebra.mapDomain_smul, map_smul, e₂, map_smul, mul_smul_comm, smul_mul_assoc,
          map_smul]⟩
  obtain ⟨x, e₁, e₂⟩ := key z hz
  rw [← e₂]
  exact Φ.annular j k A x (e₁.trans h0)

variable [∀ k, InvolutiveStar (L k)] [∀ k, StarRing (P k)] [∀ k, StarModule ℂ (P k)] {δ : ℝ}

/-- The image of the reflected list of slices is the adjoint of the image. -/
theorem ev_starWord (h : Std Φ δ) (k : ℕ) (w : List (Slice L)) :
    ev Φ k (starWord w) = star (ev Φ k w) := by
  by_cases hw : Valid false k w k
  · have e : MonoidAlgebra.of ℂ (TangleB L false k k) (TangleB.ofWord (starWord w) hw.star) =
        TangleB.starCombination (MonoidAlgebra.of ℂ (TangleB L false k k) (TangleB.ofWord w hw)) := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, TangleB.starCombination_single, map_one]
      rfl
    rw [ev_of_valid Φ hw.star, ev_of_valid Φ hw, e, h.cstar.2.2.2.1 k]
  · have hw' : ¬ Valid false k (starWord w) k := fun h' => hw (by
      have := h'.star
      rwa [starWord_starWord_eq] at this)
    rw [ev_of_not_valid Φ hw, ev_of_not_valid Φ hw', star_zero]

/-- The image of the adjoint of a combination is the adjoint of the image. -/
theorem evL_starL (h : Std Φ δ) (k : ℕ) (a : V L) : evL Φ k (starL a) = star (evL Φ k a) := by
  induction a using WordCalc.induction_wd with
  | zero => rw [starL_zero, map_zero, star_zero]
  | add f g hf hg => rw [starL_add, map_add, map_add, star_add, hf, hg]
  | smul_wd c w =>
    rw [starL_smul_wd, map_smul, map_smul, evL_wd, evL_wd, ev_starWord Φ h, star_smul]
    rfl

/-- A closed loop may be removed from a tangle at the price of the loop parameter. -/
theorem ev_loop (h : Std Φ δ) {k i : ℕ} {u w : List (Slice L)}
    (hv : Valid false k (u ++ [Slice.cap i, Slice.cup i] ++ w) k) :
    ev Φ k (u ++ [Slice.cap i, Slice.cup i] ++ w) = (δ : ℂ) • ev Φ k (u ++ w) := by
  obtain ⟨h', e⟩ := Presentation.IsPlanar.exists_toFun_ofWord_loop h.cstar.1 hv
  rw [ev_of_valid Φ hv, ev_of_valid Φ h', e,
    Presentation.IsSpherical.loopParameter_eq_false h.spherical, h.loop]

end PlanarAlgebraB.GJS
