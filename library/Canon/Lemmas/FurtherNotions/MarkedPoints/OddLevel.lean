/-
The Chebyshev polynomial of a simple closed curve at a root of unity of twice odd order.
-/
import Canon.Lemmas.QuantumRep.FiniteImage.Transparent
import Canon.Lemmas.Skein.Punctured.ChebyshevCommute

/-!
# The threading of `T_r + 2` lies in the radical

Let `A` be a primitive `2r`-th root of unity with `r` odd, the parameter of an SO(3) theory.  The
Chebyshev polynomial `T_r` with `T_r (x + x⁻¹) = x ^ r + x⁻¹ ^ r` is transparent: a band with this
polynomial on it can be moved through every other band of `ℝ³`.  On a single band it has the value
`-2`.  So for a simple closed curve `γ` of an oriented surface the element `T_r (γ) + 2` of the
skein algebra vanishes in every embedding of the thickened surface into `ℝ³`.

## Main results

* `FurtherNotions.MarkedPoints.thread_chebyshev_add_two_knot`: the threading along a single band.
* `FurtherNotions.MarkedPoints.thread_update_chebyshev_add_two`: the vanishing in `ℝ³`.
* `FurtherNotions.MarkedPoints.aeval_chebyshev_add_two_mem_radical`: `T_r (γ) + 2` lies in the radical.
-/

open scoped Manifold ContDiff
open Polynomial Set Function Skein Skein.KauffmanSphere

noncomputable section

namespace FurtherNotions.MarkedPoints

/-- For a primitive `2r`-th root of unity `A` with `r` odd, `A ^ 4` is a primitive `r`-th root of
unity. -/
theorem isPrimitiveRoot_pow_four {A : ℂ} {r : ℕ} (hr : Odd r) (hA : IsPrimitiveRoot A (2 * r)) :
    IsPrimitiveRoot (A ^ 4) r := by
  have h2 : IsPrimitiveRoot (A ^ 2) r := hA.pow (by have := hr.pos; omega) rfl
  rw [show A ^ 4 = (A ^ 2) ^ 2 by ring]
  exact h2.pow_of_coprime 2 ((Nat.coprime_two_left).2 hr)

/-- For a primitive `2r`-th root of unity `A` with `r` odd, `A ^ r ^ 2` is `-1`. -/
theorem pow_sq_eq_neg_one {A : ℂˣ} {r : ℕ} (hr : Odd r) (hA : IsPrimitiveRoot (A : ℂ) (2 * r)) :
    A ^ r ^ 2 = -1 := by
  have hAr : (A : ℂ) ^ r = -1 :=
    (hA.pow (by have := hr.pos; omega) (mul_comm 2 r)).eq_neg_one_of_two_right
  refine Units.ext ?_
  rw [Units.val_pow_eq_pow_val, sq, pow_mul, hAr, hr.neg_one_pow, Units.val_neg, Units.val_one]

/-- Let `A` be a primitive `2r`-th root of unity with `r` odd.  Threading the polynomial `T_r + 2`
along a single band of `ℝ³` gives zero. -/
theorem thread_chebyshev_add_two_knot {A : ℂˣ} {r : ℕ} (hr : Odd r)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * r)) {a : ℝ × ℝ → E3}
    (ha : IsBandFamily 𝓘(ℝ, E3) fun _ : Fin 1 => a) :
    threadFamily (Manifold.Orientation.euclidean 3) A (fun _ : Fin 1 => Chebyshev.C ℂ r + 2)
      (fun _ => a) = 0 := by
  obtain ⟨Ch, hCh⟩ := KCF.exists_isChebyshevFrobenius (finrank_euclideanSpace_fin (𝕜 := ℝ))
    (Manifold.Orientation.euclidean 3) A hr.pos (isPrimitiveRoot_pow_four hr hA)
  have hε := pow_sq_eq_neg_one hr hA
  have hε12 : (A ^ r ^ 2) ^ 12 = 1 := by
    rw [hε]
    norm_num
  let L : FramedLink 𝓘(ℝ, E3) E3 := ⟨bandSet fun _ : Fin 1 => a, _, _, ha, rfl⟩
  have hL : (L : Set E3) = bandSet fun _ : Fin 1 => a := rfl
  have hval : linkingValue ℂ (A ^ r ^ 2) 1 L = -2 := by
    rw [linkingValue, FramedLink.numComponents_eq ha hL, hε, linkingUnit]
    norm_num
  have h1 : Ch (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (A ^ r ^ 2) L) =
      threadFamily (Manifold.Orientation.euclidean 3) A (fun _ : Fin 1 => Chebyshev.C ℂ r)
        (fun _ => a) := hCh 1 (fun _ => a) L ha hL
  have h0 : Ch (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ (A ^ r ^ 2) ∅) =
      SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A ∅ := by
    rw [hCh.map_mk, threadLink_empty]
  rw [SkeinModule.mk_eq_linkingValue_smul hε12, hval, map_smul, h0] at h1
  rw [thread_knot_add, ← h1, show (2 : ℂ[X]) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm,
    thread_knot_C, neg_smul, neg_add_cancel]

/-- **Threading `T_r + 2` along a band of a link of `ℝ³` gives zero.**  Let `A` be a primitive
`2r`-th root of unity with `r` odd.  For a family of bands of `ℝ³`, the threading of the polynomial
`T_r + 2` along one of the bands and of arbitrary polynomials along the others vanishes in the skein
module of `ℝ³` at `A`. -/
theorem thread_update_chebyshev_add_two {n : ℕ} {b : Fin n → ℝ × ℝ → E3}
    (hb : IsBandFamily 𝓘(ℝ, E3) b) (i₀ : Fin n) {A : ℂˣ} {r : ℕ} (hr : Odd r)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * r)) (Q : Fin n → ℂ[X]) :
    threadFamily (Manifold.Orientation.euclidean 3) A (update Q i₀ (Chebyshev.C ℂ r + 2)) b =
      0 := by
  have hcomm : Commute (aeval (Punctured.slopeClass KCF.torusOr ℂ A (1, 0))
      (Chebyshev.C ℂ r + 2)) (Punctured.slopeClass KCF.torusOr ℂ A (0, 1)) := by
    rw [map_add, map_ofNat]
    exact (Punctured.commute_chebyshev_slopeClass (Manifold.Orientation.restrictOpens_preserves
      Surface.torusOrientation Surface.puncturedTorus) A hr.pos (isPrimitiveRoot_pow_four hr hA)
      hA.pow_eq_one (u := (1, 0)) (v := (0, 1)) (by norm_num)).1.add_left (Commute.ofNat_left 2 _)
  obtain ⟨bm, hbm, D, hD, hun, e⟩ := exists_isDiagramOf_under_of_crossingChange i₀
    (fun b => threadFamily (Manifold.Orientation.euclidean 3) A
      (update Q i₀ (Chebyshev.C ℂ r + 2)) b)
    (fun _ hb _ _ hD _ _ _ hne hx hov hc' hov' =>
      exists_thread_eq_of_crossingChange hb hD hne hx hov hc' hov' A hcomm Q) hb
  obtain ⟨b', c, hb', hlo, hhi, e'⟩ := exists_thread_eq_of_under (R := ℂ) hbm hD i₀ hun
  rw [e, e' A]
  exact thread_update_eq_zero_of_lt hb' i₀ hlo hhi A
    (fun a ha => thread_chebyshev_add_two_knot hr hA ha) Q

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- **`T_r (γ) + 2` lies in the radical.**  Let `A` be a primitive `2r`-th root of unity with `r`
odd and `γ` a simple closed curve of an oriented surface.  The value of the polynomial `T_r + 2` at
the class of `γ`, framed vertically, in the skein algebra of the surface at `A` lies in the
radical. -/
theorem aeval_chebyshev_add_two_mem_radical (o : Manifold.Orientation I S) {A : ℂˣ} {r : ℕ}
    (hr : Odd r) (hA : IsPrimitiveRoot (A : ℂ) (2 * r)) {γ : ℝ → S} (hγ : KCF.IsLoop I γ) :
    aeval (curveClass o ℂ A (range γ)) (Chebyshev.C ℂ r + 2) ∈
      QuantumRep.radical (thickenedOrientation o) A := by
  rw [QuantumRep.mem_radical_iff]
  intro j L' hj hinj ho hdisj
  obtain ⟨m, c, hc, hL'c⟩ := L'.exists_bands
  have hL'c : (L' : Set (EuclideanSpace ℝ (Fin 3))) = bandSet c := hL'c
  have ha : IsBandFamily (I.prod 𝓘(ℝ, ℝ))
      fun _ : Fin 1 => verticalBand γ (fun _ => (0 : ℝ)) 1 :=
    isBandFamily_verticalBand_const (γ := fun _ : Fin 1 => γ) (m := fun _ => 0)
      (r := fun _ => 1) (fun _ => one_pos) (fun _ => hγ.contMDiff) (fun _ => hγ.periodic)
      (fun _ => hγ.mfderiv_ne_zero) (fun _ => hγ.eq_add_int)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) fun _ => hγ.isInteriorPoint
  have hdisj' : Disjoint (range j) (bandSet c) := hL'c ▸ hdisj
  have hB := (ha.comp_append hj hinj ho hc hdisj').1
  rw [← thread_verticalBand_const o A hγ.contMDiff hγ.periodic hγ.mfderiv_ne_zero
      hγ.eq_add_int hγ.isInteriorPoint 0 one_pos,
    SkeinModule.unionRight_thread hj hinj ho hc hdisj' L' hL'c ha]
  have hupd : Fin.append (fun _ : Fin 1 => Chebyshev.C ℂ r + 2) (fun _ : Fin m => (X : ℂ[X])) =
      update (Fin.append (fun _ : Fin 1 => Chebyshev.C ℂ r + 2) fun _ : Fin m => (X : ℂ[X]))
        (Fin.castAdd m 0) (Chebyshev.C ℂ r + 2) :=
    (update_eq_self_iff.2 (by rw [Fin.append_left])).symm
  rw [hupd]
  exact thread_update_chebyshev_add_two hB _ hr hA _

end FurtherNotions.MarkedPoints
