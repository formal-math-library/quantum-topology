import Canon.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.Submanifold

/-!
# Changing the sign of a box coordinate

The space `ℝ^r × ℝ^d × |Δ^l|_e` that contains the families of embedded bordisms has an
automorphism that changes the sign of one of the `d` box coordinates.  It preserves the conditions
on families of embedded bordisms.

## Main definitions

* `Published2.BordismFamily.reverseCoordinate i`: the automorphism that changes the sign of the
  `i`-th box coordinate.
* `Published2.BordismFamily.reverseIntervals I`: the negatives of ordered closed intervals, in order
  again.

## Main results

* `Published2.BordismFamily.mem_boxFamily_reverse`: the automorphism exchanges the boxes spanned by
  intervals and by their negatives.
* `Published2.BordismFamily.isSubmersiveOnAt_simplexProj_reverse` and
  `Published2.BordismFamily.isSubmersiveOnAt_cutProj_reverse`: preimages under it stay submersive
  over the extended simplex and over the later box coordinates.
-/

open HigherBord

namespace Published2.BordismFamily

variable {r d l : ℕ}

/-- The automorphism of `ℝ^r × ℝ^d × |Δ^l|_e` that changes the sign of the `i`-th of the `d` box
coordinates. -/
def reverseCoordinate (i : Fin d) (x : Total r d l) : Total r d l :=
  (x.1, Function.update x.2.1 i (-x.2.1 i), x.2.2)

/-- Changing the sign twice changes nothing. -/
@[simp]
theorem reverseCoordinate_reverseCoordinate (i : Fin d) (x : Total r d l) :
    reverseCoordinate i (reverseCoordinate i x) = x := by
  simp [reverseCoordinate]

/-- Changing the sign of a coordinate is continuous. -/
theorem continuous_reverseCoordinate (i : Fin d) :
    Continuous (reverseCoordinate i : Total r d l → Total r d l) := by
  unfold reverseCoordinate
  fun_prop

/-- The closed intervals `-I_k ≤ ⋯ ≤ -I_0`, for ordered closed intervals `I_0 ≤ ⋯ ≤ I_k`. -/
def reverseIntervals {k : ℕ} (I : IntSimplex k l) : IntSimplex k l where
  a j s := -I.b j.rev s
  b j s := -I.a j.rev s
  smooth_a j :=
    let ⟨G, hG, h⟩ := I.smooth_b j.rev
    ⟨fun s => -G s, hG.neg, fun s => congrArg Neg.neg (h s)⟩
  smooth_b j :=
    let ⟨G, hG, h⟩ := I.smooth_a j.rev
    ⟨fun s => -G s, hG.neg, fun s => congrArg Neg.neg (h s)⟩
  lt j s := neg_lt_neg (I.lt j.rev s)
  a_mono i j h s := neg_le_neg (I.b_mono j.rev i.rev (Fin.rev_le_rev.2 h) s)
  b_mono i j h s := neg_le_neg (I.a_mono j.rev i.rev (Fin.rev_le_rev.2 h) s)

/-- A point is in the boxes spanned by the negative intervals in one direction when its reflection
is in the boxes. -/
theorem mem_boxFamily_reverse {k : Fin d → ℕ} (i : Fin d) (I : ∀ j, IntSimplex (k j) l)
    (q : (Fin d → ℝ) × ExtSimplex l) :
    q ∈ boxFamily (Function.update I i (reverseIntervals (I i))) ↔
      (Function.update q.1 i (-q.1 i), q.2) ∈ boxFamily I := by
  refine forall_congr' fun j => ?_
  by_cases h : j = i
  · subst h
    simp only [Function.update_self, reverseIntervals, Fin.rev_zero, Fin.rev_last]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  · simp only [Function.update_of_ne h]

/-- The linear automorphism of `ℝ^d` that changes the sign of the `i`-th coordinate. -/
private def negCoordinate (i : Fin d) : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearEquiv.piCongrRight fun j =>
    if j = i then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ

private theorem negCoordinate_apply (i : Fin d) (t : Fin d → ℝ) (j : Fin d) :
    negCoordinate i t j = if j = i then -t j else t j := by
  by_cases h : j = i <;> simp [negCoordinate, h]

private theorem negCoordinate_eq (i : Fin d) (t : Fin d → ℝ) :
    negCoordinate i t = Function.update t i (-t i) := by
  funext j
  rw [negCoordinate_apply, Function.update_apply]
  exact ite_congr rfl (fun h => by rw [h]) fun _ => rfl

/-- The automorphism of `ℝ^r × ℝ^d × ℝ^(l+1)` that changes the sign of the `i`-th box
coordinate. -/
private def reverseAmbient (r l : ℕ) (i : Fin d) : Ambient r d l ≃L[ℝ] Ambient r d l :=
  (ContinuousLinearEquiv.refl ℝ (Fin r → ℝ)).prodCongr
    ((negCoordinate i).prodCongr (ContinuousLinearEquiv.refl ℝ (Fin (l + 1) → ℝ)))

private theorem reverseAmbient_toAmbient (i : Fin d) (x : Total r d l) :
    reverseAmbient r l i x.toAmbient = (reverseCoordinate i x).toAmbient :=
  Prod.ext rfl (Prod.ext (negCoordinate_eq i x.2.1) rfl)

/-- The points of a preimage, in the ambient vector space. -/
private theorem image_toAmbient_preimage (i : Fin d) (M : Set (Total r d l)) :
    Total.toAmbient '' (reverseCoordinate i ⁻¹' M) =
      (reverseAmbient r l i : Ambient r d l →L[ℝ] Ambient r d l) ⁻¹' (Total.toAmbient '' M) := by
  ext e
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, (reverseAmbient_toAmbient i x).symm⟩
  · rintro ⟨x, hx, he⟩
    refine ⟨reverseCoordinate i x, by simpa using hx, ?_⟩
    rw [← reverseAmbient_toAmbient, he]
    refine Prod.ext rfl (Prod.ext (funext fun j => ?_) rfl)
    change negCoordinate i (negCoordinate i e.2.1) j = e.2.1 j
    by_cases h : j = i <;> simp [negCoordinate_apply, h]

/-- A preimage is submersive where the set is, for projections that correspond to each other. -/
private theorem isSubmersiveOnAt_reverse {n : ℕ} {M : Set (Total r d l)} (i : Fin d)
    {x : Total r d l} {G : Type*} [AddCommGroup G] [Module ℝ G]
    {p : Ambient r d l →ₗ[ℝ] G} {T : Submodule ℝ G} (q : G → G)
    (hq : ∀ e, q (p (reverseAmbient r l i e)) = p e) (hqT : ∀ w ∈ T, q w ∈ T)
    (hqq : ∀ w, q (q w) = w)
    (h : IsSubmersiveOnAt n (Total.toAmbient '' M) p T (reverseCoordinate i x).toAmbient) :
    IsSubmersiveOnAt n (Total.toAmbient '' (reverseCoordinate i ⁻¹' M)) p T x.toAmbient := by
  rw [← reverseAmbient_toAmbient] at h
  rw [image_toAmbient_preimage]
  refine IsSubmersiveOnAt.preimage_linear _ rfl h
    (fun K _ y => ⟨(reverseAmbient r l i).symm y, 0, K.zero_mem, by simp⟩)
    (fun K hK w hw => ?_) fun e he => hq e ▸ hqT _ he
  obtain ⟨v, hv, hvw⟩ := hK (q w) (hqT w hw)
  refine ⟨(reverseAmbient r l i).symm v, by simpa using hv, ?_⟩
  rw [← hq, ContinuousLinearEquiv.apply_symm_apply, hvw, hqq]

/-- The preimage of a family submersed onto the extended simplex is submersed onto it. -/
theorem isSubmersiveOnAt_simplexProj_reverse {n : ℕ} {M : Set (Total r d l)} (i : Fin d)
    {x : Total r d l} {T : Submodule ℝ (Fin (l + 1) → ℝ)}
    (h : IsSubmersiveOnAt n (Total.toAmbient '' M) (simplexProj r d l) T
      (reverseCoordinate i x).toAmbient) :
    IsSubmersiveOnAt n (Total.toAmbient '' (reverseCoordinate i ⁻¹' M)) (simplexProj r d l) T
      x.toAmbient :=
  isSubmersiveOnAt_reverse i id (fun _ => rfl) (fun _ => id) (fun _ => rfl) h

/-- The preimage of a family submersed onto the box coordinates from the `j`-th on and the extended
simplex is submersed onto them. -/
theorem isSubmersiveOnAt_cutProj_reverse {n : ℕ} {M : Set (Total r d l)} (i j : Fin d)
    {x : Total r d l}
    (h : IsSubmersiveOnAt n (Total.toAmbient '' M) (cutProj r d l j)
      (Submodule.prod ⊤ (simplexDirection l)) (reverseCoordinate i x).toAmbient) :
    IsSubmersiveOnAt n (Total.toAmbient '' (reverseCoordinate i ⁻¹' M)) (cutProj r d l j)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient := by
  refine isSubmersiveOnAt_reverse i (fun w => (fun a => if a.1 = i then -w.1 a else w.1 a, w.2))
    (fun e => Prod.ext (funext fun a => ?_) rfl) (fun w hw => ⟨trivial, hw.2⟩)
    (fun w => Prod.ext (funext fun a => ?_) rfl) h
  · change (if a.1 = i then -(negCoordinate i e.2.1 a.1) else negCoordinate i e.2.1 a.1) = e.2.1 a.1
    by_cases ha : a.1 = i <;> simp [negCoordinate_apply, ha]
  · by_cases ha : a.1 = i <;> simp [ha]

end Published2.BordismFamily
