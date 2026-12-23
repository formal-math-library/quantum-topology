/-
The order of the graded components of the final Kontsevich integral.
-/
import Canon.Kontsevich.Normalized
import Canon.Knot.FiniteType
import Canon.Lemmas.ChordDiagram.Completion
import Canon.Lemmas.Kontsevich.MorseLinks
import Canon.Lemmas.Kontsevich.MorseExtension
import Canon.Lemmas.Kontsevich.SlabCancellation
import Canon.Lemmas.Vassiliev.HorizontalPushoff
import Canon.Lemmas.Vassiliev.ResolutionSum

/-!
# The order of the graded components of the final Kontsevich integral

The component of degree `n` of the final Kontsevich integral of knots is a Vassiliev invariant
of order at most `n`, once the final integral is known to be an isotopy invariant of Morse knots
and the Kontsevich integral of a Morse knot is known to converge. Both are hypotheses of the
result of this file.

## Main results

* `ChordDiagram.Completed.connectedSum_apply_eq_zero`: a connected sum with a series without
  terms of low degree has no terms of low degree.
* `Kontsevich.exists_isVassilievOfOrderLE_finalIntegral_of`: the graded components of the final
  integral are Vassiliev invariants, given invariance and convergence.
-/

open scoped Manifold

noncomputable section

namespace ChordDiagram

variable {k : ℕ} {R : Type*} [CommRing R]

/-- The connected sum with a series whose terms below degree `d` vanish has vanishing terms
below degree `d`. -/
theorem Completed.connectedSum_apply_eq_zero (i : Fin k) (a : Completed R 1) (x : Completed R k)
    {d n : ℕ} (hx : ∀ m < d, x m = 0) (hn : n < d) : Completed.connectedSum i a x n = 0 := by
  apply Subtype.ext
  rw [Completed.connectedSum_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp' : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [hx p.2 (by omega)]
  simp

end ChordDiagram

namespace Kontsevich

open ChordDiagram MeasureTheory Knot

/-- **The graded components of the final Kontsevich integral are Vassiliev invariants, given its
invariance and convergence.**  Suppose that the final Kontsevich integral takes the same value on
isotopic Morse knots and that the Kontsevich integral of every Morse knot converges. Then there
is a function `I` of all knots whose value on every Morse knot is its final Kontsevich integral
and whose component of degree `n` is, for every `n`, a Vassiliev invariant of order at most `n`.

The function is the final integral of any Morse knot isotopic to the given knot. For a singular
knot with `k > n` double points, a positive resolution by horizontal push-offs
(`Vassiliev.exists_horizontal_pushoff`) consists of Morse knots with one height function that
differ in `k` slabs, so the alternating sum of their Kontsevich integrals has no term of degree
less than `k` (`Kontsevich.sum_term_eq_zero_of_slabs`); the final integrals are these integrals
divided by one and the same power of the integral of the hump. -/
theorem exists_isVassilievOfOrderLE_finalIntegral_of
    (hinv : ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsMorse → K'.IsMorse → K.IsotopicB K' → finalIntegral K = finalIntegral K')
    (hconv : ∀ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsMorse → integral.IsConvergent K) :
    ∃ I : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 →
        ChordDiagram.Completed ℂ 1,
      (∀ K, K.IsMorse → I K = finalIntegral K) ∧
        ∀ n : ℕ, Knot.Link.IsVassilievOfOrderLE n
          fun K => (I K n : ChordDiagram.ReducedSpace.degree ℂ 1 n) := by
  classical
  set I : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 →
      ChordDiagram.Completed ℂ 1 := fun K =>
    if h : ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K'.IsMorse ∧ K.IsotopicB K' then finalIntegral h.choose else 0 with hIdef
  have hI : ∀ K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K'.IsMorse → K.IsotopicB K' → I K = finalIntegral K' := by
    intro K K' hK' hiso
    have h : ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K'.IsMorse ∧ K.IsotopicB K' := ⟨K', hK', hiso⟩
    simp only [hIdef, dif_pos h]
    exact hinv _ _ h.choose_spec.1 hK' (h.choose_spec.2.symm.trans hiso)
  have hIinv : ∀ L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsotopicB L' → I L = I L' := by
    intro L L' hLL'
    by_cases h : ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        K'.IsMorse ∧ L.IsotopicB K'
    · obtain ⟨K', hK', hiso⟩ := h
      rw [hI L K' hK' hiso, hI L' K' hK' (hLL'.symm.trans hiso)]
    · have h' : ¬ ∃ K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
          K'.IsMorse ∧ L'.IsotopicB K' := fun ⟨K', hK', hiso⟩ => h ⟨K', hK', hLL'.trans hiso⟩
      simp only [hIdef, dif_neg h, dif_neg h']
  refine ⟨I, fun K hK => hI K K hK (Knot.Link.IsotopicB.refl K), fun n =>
    ⟨fun L L' h => congrArg (fun x : ChordDiagram.Completed ℂ 1 => x n) (hIinv L L' h), ?_⟩⟩
  intro k K T hk hT
  obtain ⟨κ, e, up, hsing, hper, he1, he2, hmorse, -, -, hδ⟩ :=
    Vassiliev.exists_horizontal_pushoff K
  obtain ⟨T0, ζ, hT0, z1, z2, z3, z4, z5, zs1, zs2, z6⟩ := hδ 1 one_pos
  choose L hiso hL using z6
  have hres : K.IsUnsignedResolution T0 := by
    obtain ⟨F, hF, -, hc⟩ := hT0
    exact ⟨F, hF, hc⟩
  refine Vassiliev.sum_resolution_eq_zero_of_sum_resolution_eq_zero K hres hT
    (fun K => (I K n : ChordDiagram.ReducedSpace.degree ℂ 1 n))
    (fun L L' h => congrArg (fun x : ChordDiagram.Completed ℂ 1 => x n) (hIinv L L' h)) ?_
  -- the heights of the corners
  have hheight : ∀ ε, (L ε).height = fun _ t => κ t 2 := by
    intro ε
    funext i t
    rw [Subsingleton.elim i 0]
    show L ε 0 t 2 = κ t 2
    rw [hL ε t]
    simp [he2]
  have hMorse : ∀ ε, (L ε).IsMorse := by
    intro ε i t h
    rw [hheight ε] at h ⊢
    exact hmorse t h
  have hval : ∀ ε, I (T0 ε) = finalIntegral (L ε) := fun ε => hI _ _ (hMorse ε) (hiso ε)
  have hc : ∀ ε, finalIntegral.numMaxima (L ε) 0 = finalIntegral.numMaxima (L fun _ => true) 0 := by
    intro ε
    unfold finalIntegral.numMaxima numCritical
    rw [hheight ε, hheight]
  -- the cancellation in low degrees
  set σ : (Fin k → Bool) → Fin k → ℝ := fun ε l => if ε l = up l then 1 else -1 with hσ
  set c : (Fin k → Bool) → ℝ → ℝ := fun ε t => ∑ l, σ ε l * ζ l t with hcdef
  have hLc : ∀ ε t, L ε 0 t = κ t + c ε t • e := fun ε t => hL ε t
  have hcflip : ∀ (l : Fin k) (ε : Fin k → Bool) (t : ℝ), c (Vassiliev.Cube.flip l ε) t =
      c ε t + (σ (Vassiliev.Cube.flip l ε) l - σ ε l) * ζ l t := by
    intro l ε t
    rw [← sub_eq_iff_eq_add', hcdef]
    simp only
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single l]
    · ring
    · intro l' _ hne
      have : Vassiliev.Cube.flip l ε l' = ε l' := Function.update_of_ne hne _ _
      simp only [hσ, this, sub_self]
    · intro h
      exact absurd (Finset.mem_univ l) h
  have hζd : ∀ l, Differentiable ℝ (ζ l) := fun l => (z1 l).differentiable (by simp)
  have hcd : ∀ ε, Differentiable ℝ (c ε) := fun ε =>
    Differentiable.fun_sum fun l _ => (hζd l).const_mul _
  have hκd : ∀ i : Fin 3, Differentiable ℝ fun t => κ t i := fun i =>
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      hsing.1).differentiable (by simp)
  have hplanar : ∀ ε, integral.planar (L ε) 0 =
      fun t => (⟨κ t 0 + c ε t * e 0, κ t 1 + c ε t * e 1⟩ : ℂ) := by
    intro ε
    funext t
    unfold integral.planar
    rw [hLc ε t]
    simp
  set slab : Fin k → Set ℝ := fun l => (fun t => κ t 2) '' {t | ζ l t ≠ 0} with hslab
  have hX : ∀ m, m < k → ∑ ε : Fin k → Bool,
      (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • integral.term (L ε) m = 0 := by
    intro m hm
    refine sum_term_eq_zero_of_slabs L slab (fun ε ε' => by rw [hheight ε, hheight ε']) ?_ ?_
      (fun ε => hconv _ (hMorse ε)) hm
    · intro l l' hne
      rw [Set.disjoint_left]
      rintro x ⟨t, ht, rfl⟩ ⟨t', ht', h⟩
      exact zs2 l l' t t' hne ht ht' h.symm
    · intro l ε s hs
      have hζ : ζ l s = 0 := by
        by_contra h
        refine hs ⟨s, h, ?_⟩
        rw [hheight ε]
      have hζ' : HasDerivAt (ζ l) 0 s := by
        have hmin : IsLocalMin (ζ l) s := Filter.Eventually.of_forall fun t => by
          rw [hζ]
          exact (z4 l t).1
        have h := (hζd l s).hasDerivAt
        rwa [hmin.deriv_eq_zero] at h
      rw [hplanar, hplanar]
      refine ⟨?_, ?_⟩
      · simp only [hcflip, hζ, mul_zero, add_zero]
      · have key : ∀ i : Fin 3, HasDerivAt (fun t => κ t i + c (Vassiliev.Cube.flip l ε) t * e i)
            (deriv (fun t => κ t i + c ε t * e i) s) s := by
          intro i
          have h1 : HasDerivAt (fun t => κ t i + c ε t * e i)
              (deriv (fun t => κ t i + c ε t * e i) s) s :=
            ((hκd i s).add ((hcd ε s).mul_const _)).hasDerivAt
          have h2 : HasDerivAt (fun t => κ t i + c ε t * e i +
              (σ (Vassiliev.Cube.flip l ε) l - σ ε l) * ζ l t * e i)
              (deriv (fun t => κ t i + c ε t * e i) s +
                (σ (Vassiliev.Cube.flip l ε) l - σ ε l) * 0 * e i) s :=
            h1.fun_add ((hζ'.const_mul (σ (Vassiliev.Cube.flip l ε) l - σ ε l)).mul_const (e i))
          rw [mul_zero, zero_mul, add_zero] at h2
          have e1 : (fun t => κ t i + c (Vassiliev.Cube.flip l ε) t * e i) =
              fun t => κ t i + c ε t * e i +
                (σ (Vassiliev.Cube.flip l ε) l - σ ε l) * ζ l t * e i := by
            funext t
            rw [hcflip]
            ring
          rw [e1]
          exact h2
        have key' : ∀ i : Fin 3, HasDerivAt (fun t => κ t i + c ε t * e i)
            (deriv (fun t => κ t i + c ε t * e i) s) s := fun i =>
          ((hκd i s).add ((hcd ε s).mul_const _)).hasDerivAt
        rw [(hasDerivAt_complex_mk (key 0) (key 1)).deriv,
          (hasDerivAt_complex_mk (key' 0) (key' 1)).deriv]
  -- the alternating sum of the integrals
  set X : ChordDiagram.Completed ℂ 1 := ∑ ε : Fin k → Bool,
    (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • integral (L ε) with hXdef
  have hXm : ∀ m, m < k → X m = 0 := by
    intro m hm
    apply Subtype.ext
    have h := hX m hm
    have e1 : ((X m : ChordDiagram.ReducedSpace.degree ℂ 1 m) : ChordDiagram.ReducedSpace ℂ 1) =
        ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
          integral.term (L ε) m := by
      rw [hXdef]
      exact map_sum ((Submodule.subtype _).comp
        (LinearMap.proj m :
          ChordDiagram.Completed ℂ 1 →ₗ[ℂ] ChordDiagram.ReducedSpace.degree ℂ 1 m))
        _ _ |>.trans (Finset.sum_congr rfl fun ε _ => map_zsmul _ _ _)
    rw [e1, h]
    rfl
  set A : ChordDiagram.Completed ℂ 1 :=
    Ring.inverse (integral hump) ^ finalIntegral.numMaxima (L fun _ => true) 0 with hA
  have hfin : ∀ ε, I (T0 ε) = Completed.connectedSum 0 A (integral (L ε)) := by
    intro ε
    have h1 : finalIntegral (L ε) = Completed.connectedSum 0
        (Ring.inverse (integral hump) ^ finalIntegral.numMaxima (L ε) 0) (integral (L ε)) := by
      rw [finalIntegral_of_isMorse (hMorse ε)]
      unfold finalIntegral.ofMorse
      simp [List.finRange_succ]
    rw [hval ε, h1, hc ε]
  simp only [hfin]
  have e2 : ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
      (Completed.connectedSum 0 A (integral (L ε)) n : ChordDiagram.ReducedSpace.degree ℂ 1 n) =
      Completed.connectedSum 0 A X n := by
    rw [hXdef]
    exact (map_sum ((LinearMap.proj n : ChordDiagram.Completed ℂ 1 →ₗ[ℂ]
      ChordDiagram.ReducedSpace.degree ℂ 1 n).comp (Completed.connectedSum 0 A)) _ _ |>.trans
        (Finset.sum_congr rfl fun ε _ => map_zsmul _ _ _)).symm
  rw [e2]
  exact Completed.connectedSum_apply_eq_zero 0 A X hXm hk

end Kontsevich
