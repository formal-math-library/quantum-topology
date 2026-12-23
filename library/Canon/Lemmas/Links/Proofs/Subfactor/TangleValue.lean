/-
The value of a tangle in a Jones tower, in the Temperley–Lieb algebra and in the planar algebra of
the tower.
-/
import Canon.Lemmas.Links.TemperleyLieb.FlatTangles
import Canon.Lemmas.PlanarAlgebra.RelabelOperations
import Canon.Lemmas.Subfactor.TowerExtremal
import Canon.Lemmas.Subfactor.TowerLeftExpectation
import Canon.Lemmas.Subfactor.TowerPresentationUnique
import Canon.Lemmas.Subfactor.TraceExpectationChoice
import Canon.Published.Subfactor.TemperleyLiebHom
import Canon.Subfactor.TowerPlanarAlgebra

/-!
# The value of a tangle in a Jones tower

A planar tangle whose boxes are labelled by elements of the relative commutants `(T 0)' ∩ T k` of a
Jones tower has a value in the tower, `Subfactor.Tower.tangleValue`, which is computed from a list
of slices with the Jones projections.

* If the tangle has no boxes, it consists of strings and closed loops. Its value is the image of its
  class in the Temperley–Lieb algebra under `Published.Subfactor.temperleyLiebHom`, a closed loop
  being worth the square root `δ` of the index. This holds in every Jones tower.
* If the tangle has boxes and the subfactor is extremal, its value is the value of the tangle in the
  planar algebra of the subfactor, `Subfactor.IsTowerPlanarAlgebra`.

## Main results

* `Published.Links.TangleValue.tangleValue_ofFlat`: the values of the tangles without boxes.
* `Published.Links.TangleValue.toFun_eq_tangleValue`: the values of all tangles, for an extremal
  subfactor.
-/

namespace Published.Links.TangleValue

open PlanarAlgebraB _root_.Subfactor _root_.Subfactor.Tower Published.Subfactor TemperleyLiebB
  FlatTangles

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {δ : ℝ}


/-- The element of a closed loop in a row of `c` strings is `δ` times the element of the row. -/
theorem eval_loop (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {N c i : ℕ} (hi : i ≤ c) (hN : c + 2 ≤ N) :
    eval T e tr δ N c [Slice.cap i, Slice.cup i] = (δ : ℂ) • padTo e c N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hδ0 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  have e1 : eval T e tr δ N (i + m) [(Slice.cap i : Slice (Label T)), Slice.cup i] =
      (δ : ℂ) ^ (m + 1) • (down e (i + 1) (m + 1) * padTo e (i + m + 2) N) *
        ((δ : ℂ) ^ m • (up e (i + 1) (m + 1) * padTo e (i + m + 2) N) * padTo e (i + m) N) := by
    show (δ : ℂ) ^ (i + m + 1 - i) • (down e (i + 1) (i + m + 1 - i) * padTo e (i + m + 2) N) *
      ((δ : ℂ) ^ (i + m - 0 + 2 - 2 - i) •
        (up e (i + 1) (i + m - 0 + 2 - 1 - i) * padTo e (i + m - 0 + 2) N) *
          padTo e (i + m - 0 + 2 - 2 + 0) N) = _
    have a1 : i + m + 1 - i = m + 1 := by omega
    have a2 : i + m - 0 + 2 - 2 - i = m := by omega
    have a3 : i + m - 0 + 2 - 1 - i = m + 1 := by omega
    have a4 : i + m - 0 + 2 - 2 + 0 = i + m := by omega
    rw [a1, a2, a3, a4, Nat.sub_zero]
  have hU : up e (i + 1) (m + 1) ∈ T (i + m + 2) := by
    have := up_mem h (i := i + 1) (by omega) (m + 1)
    rwa [show i + 1 + (m + 1) = i + m + 2 by omega] at this
  have hpU := padTo_mul_comm_of_mem h (i + m + 2) N hU
  have hDU := down_mul_up h (i := i + 1) (by omega) m
  have hscal : (δ : ℂ) ^ (m + 1) * (δ : ℂ) ^ m * tr (e 1) ^ m = δ := by
    rw [hτ, inv_pow, ← pow_mul, pow_succ', mul_assoc (δ : ℂ), ← pow_add, ← two_mul, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hδ0), mul_one]
  have hpad := padTo_eq_e_mul e hN
  calc eval T e tr δ N (i + m) [(Slice.cap i : Slice (Label T)), Slice.cup i]
      = ((δ : ℂ) ^ (m + 1) * (δ : ℂ) ^ m) • (down e (i + 1) (m + 1) *
          (padTo e (i + m + 2) N * up e (i + 1) (m + 1)) * padTo e (i + m + 2) N *
            padTo e (i + m) N) := by
        rw [e1]
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
        rw [mul_comm ((δ : ℂ) ^ m)]
    _ = ((δ : ℂ) ^ (m + 1) * (δ : ℂ) ^ m) • (down e (i + 1) (m + 1) * up e (i + 1) (m + 1) *
          padTo e (i + m + 2) N * padTo e (i + m) N) := by
        rw [hpU]
        simp only [mul_assoc]
        rw [← mul_assoc (padTo e (i + m + 2) N) (padTo e (i + m + 2) N), padTo_mul_self h]
    _ = (δ : ℂ) • padTo e (i + m) N := by
        rw [hDU, show i + 1 + m = i + m + 1 by omega, smul_mul_assoc, ← hpad, smul_mul_assoc,
          padTo_mul_self h, smul_smul, hscal]

/-- A closed loop, put anywhere in a list of slices, multiplies the value by `δ`. -/
theorem value_insert_loop (h : IsAlgebraicJonesTower T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) {k c i : ℕ} {u v : List (Slice (Label T))}
    (hu : Valid false k u c) (hv : Valid false c v k) (hi : i ≤ c) :
    value T e tr δ k (u ++ [Slice.cap i, Slice.cup i] ++ v) =
      (δ : ℂ) • value T e tr δ k (u ++ v) := by
  have hl : Valid false c ([Slice.cap i, Slice.cup i] : List (Slice (Label T))) c := by
    refine ⟨hi, ?_, ?_⟩
    · show i + 2 ≤ c - 0 + 2
      omega
    · show c - 0 + 2 - 2 + 0 = c
      omega
  have hlen₀ : (u ++ [Slice.cap i, Slice.cup i]).length = u.length + 2 := by simp
  have hlen : (u ++ [Slice.cap i, Slice.cup i] ++ v).length = u.length + 2 + v.length := by
    rw [List.length_append, hlen₀]
  have hlen' : (u ++ v).length = u.length + v.length := List.length_append
  obtain ⟨N, hN⟩ : ∃ N, N = k + 2 * (u.length + 2 + v.length) := ⟨_, rfl⟩
  have hNk : Even (N + k) := ⟨k + (u.length + 2 + v.length), by rw [hN]; ring⟩
  have hc := valid_le_add_length hu
  refine value_eq h ((hu.append hl).append hv) hNk (by omega)
    ((T k).smul_mem (mem_of_mem_relativeCommutant (value_mem T e tr δ k _)) _) ?_
  rw [smul_mul_assoc, value_mul_padTo h (hu.append hv) hNk (by omega),
    eval_append h (hu.append hl) hv hNk (by omega),
    eval_append h hu hl hNk (by omega), eval_append h hu hv hNk (by omega),
    eval_loop h hδ hτ hi (by omega), mul_smul_comm, smul_mul_assoc, mul_assoc,
    padTo_mul_eval h hv (by omega)]

section flat

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- The positive number `δ` with `tr (e 1) = δ⁻²` is the square root of the index. -/
theorem eq_jonesDelta (h : IsJonesTower N M T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) : δ = jonesDelta N M := by
  have h1 := h.toReal_jonesIndex_mul_tr_e
  have hδ0 : (δ : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hδ.ne')
  rw [hτ, mul_inv_eq_one₀ hδ0] at h1
  have h2 : (VonNeumannAlgebra.jonesIndex N M).toReal = δ ^ 2 := by exact_mod_cast h1
  rw [jonesDelta, h2, Real.sqrt_sq hδ.le]

/-- A tangle without boxes, seen as a tangle with labels. -/
abbrev ofFlat {k : ℕ} (S : TangleB NoLabel false k k) : TangleB (Label T) false k k :=
  TangleB.relabel (fun _ x => x.elim) S

/-- **The value of a tangle without boxes.** In every Jones tower, with `δ` the square root of the
index, the value `Subfactor.Tower.tangleValue` of a tangle without boxes is the image under
`Published.Subfactor.temperleyLiebHom` of the class of the tangle in the Temperley–Lieb algebra: the
diagram that is left when the closed loops are removed, times `δ` to the number of these loops. -/
theorem tangleValue_ofFlat (h : IsJonesTower N M T e tr) (hδ : 0 < δ)
    (hτ : tr (e 1) = ((δ : ℂ) ^ 2)⁻¹) (k : ℕ) (S : TangleB NoLabel false k k) :
    tangleValue h.isAlgebraic hδ hτ k (ofFlat S) =
      temperleyLiebHom h k (FlatTangles.ofFlat (jonesDelta N M : ℂ) S) := by
  obtain rfl := eq_jonesDelta h hδ hτ
  refine IsFlatFamily.mem (C := fun k S => tangleValue h.isAlgebraic hδ hτ k (ofFlat S) =
    temperleyLiebHom h k (FlatTangles.ofFlat (jonesDelta N M : ℂ) S)) ⟨?_, ?_, ?_, ?_⟩ k S
  · intro k
    rw [FlatTangles.ofFlat_one, map_one, ofFlat, TangleB.relabel_one, map_one]
  · intro k S S' hS hS'
    rw [FlatTangles.ofFlat_mul, map_mul, ofFlat, TangleB.relabel_mul, map_mul, ← hS, ← hS']
  · intro k i hi hik
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    refine Subtype.ext ?_
    rw [FlatTangles.ofFlat_jonesE _ hik, ofFlat, TangleB.relabel_jonesE]
    have e1 : (TangleB.jonesE k (j + 1) : TangleB (Label T) false k k) =
        TangleB.ofWord [Slice.cup (j + 1 - 1), Slice.cap (j + 1 - 1)]
          (valid_cup_cap false (by omega)) := by
      unfold TangleB.jonesE
      rw [dif_pos ⟨hi, hik⟩]
    rw [e1]
    exact (value_cup_cap h.isAlgebraic hδ hτ hi hik).trans
      ((exists_algHom_gen h k).choose_spec j hik).symm
  · intro k c i u v hu hv hi h1 h2
    have e1 : tangleValue h.isAlgebraic hδ hτ k (ofFlat (TangleB.ofWord _ h2)) =
        (jonesDelta N M : ℂ) •
          tangleValue h.isAlgebraic hδ hτ k (ofFlat (TangleB.ofWord _ h1)) := by
      refine Subtype.ext ?_
      have h3 := value_insert_loop h.isAlgebraic hδ hτ
        ((valid_map_relabel (fun _ x => (x.elim : Label T _))).2 hu)
        ((valid_map_relabel (fun _ x => (x.elim : Label T _))).2 hv) hi
      show value T e tr _ k ((u ++ [Slice.cap i, Slice.cup i] ++ v).map (Slice.relabel _)) =
        (jonesDelta N M : ℂ) • value T e tr _ k ((u ++ v).map (Slice.relabel _))
      rw [List.map_append, List.map_append, List.map_append]
      exact h3
    rw [e1, FlatTangles.ofFlat_insert_loop _ hu hv hi h1 h2, map_smul]
    exact smul_right_inj (by exact_mod_cast hδ.ne')

/-- **The value of a tangle with boxes.** In the planar algebra `Subfactor.IsTowerPlanarAlgebra` of
an extremal subfactor of index `δ ^ 2`, on the relative commutants of its Jones tower, every
labelled tangle has the value `Subfactor.Tower.tangleValue`. -/
theorem toFun_eq_tangleValue
    {incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
    {Ψ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
      (fun k => relativeCommutant (T 0) (T k)) incl}
    (h : IsTowerPlanarAlgebra N M δ T e tr Ψ) (k : ℕ)
    (S : TangleB (fun k => relativeCommutant (T 0) (T k)) false k k) :
    Ψ.toFun k (MonoidAlgebra.of ℂ _ S) =
      tangleValue h.1.1.isAlgebraic h.1.2.2.1
        (tr_e_one_eq_of_jonesIndex_eq h.1.1 h.1.2.2.1 h.1.2.2.2) k S := by
  obtain ⟨⟨hJ, hext, hδ, hidx⟩, -, hbox, hjones, E', E, hE', hE, hclose⟩ := h
  have hA := hJ.isAlgebraic
  have hτ := tr_e_one_eq_of_jonesIndex_eq hJ hδ hidx
  have hδ0 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  obtain ⟨Φ, hΦ⟩ := exists_isTowerPresentation hA hδ hτ
  obtain ⟨n, a, b, hab, hex⟩ := exists_isBasisPair_of_isExtremal hJ hext
  have hcap' := isTraceExpectation_sum_mul_mul hA hab hex
    (exists_eq_smul_one_of_mem_relativeCommutant_zero hJ)
  have key := hA.presentation_unique hδ0 hE Φ Ψ (fun k x => hΦ.toFun_box hA x)
    (fun k x => (hbox k x).1) (fun k i hi hik => hΦ.toFun_jonesE hA hδ hτ hi hik) hjones
    (E' := E') (fun k x => ?_) (fun k x => (hclose k x).1) (fun k x => ?_)
    (fun k x => (hclose k x).2) k (MonoidAlgebra.of ℂ _ S)
  · rw [key]
    obtain ⟨w, hw⟩ := S
    exact Subtype.ext (hΦ k w hw)
  · rw [hΦ.toFun_capLeft hA hδ hτ hab, hΦ.toFun_box hA]
    exact congrArg ((δ : ℂ) • ·) (((hcap' (k + 1)).traceExpectationOnto_apply x.2).symm.trans
      ((hE' (k + 1)).traceExpectationOnto_apply x.2))
  · have hx : (x : B) ∈ T (k + 1) := mem_of_mem_relativeCommutant x.2
    rw [hΦ.toFun_closeRight hA hδ hτ, hΦ.toFun_box hA]
    exact congrArg ((δ : ℂ) • ·) (((isTraceExpectation_cexp hA k).traceExpectationOnto_apply
      hx).symm.trans ((hE k).traceExpectationOnto_apply hx))

end flat

end Published.Links.TangleValue
