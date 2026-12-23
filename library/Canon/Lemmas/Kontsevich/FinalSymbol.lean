/-
The symbol of the part of degree `n` of the final Kontsevich integral.
-/
import Canon.Lemmas.Kontsevich.Invariance.SlabTerm
import Canon.Lemmas.Kontsevich.Invariance.Bridge
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts
import Canon.Lemmas.Kontsevich.GradedOrder
import Canon.Lemmas.Kontsevich.Integral
import Canon.Lemmas.Vassiliev.ResolutionSum
import Canon.Vassiliev.Symbol
import Canon.ChordDiagram.DiagramClass

/-!
# The symbol of the final Kontsevich integral

Let `J` be a function of all knots whose value on every Morse knot is its final Kontsevich
integral and whose part of degree `n` is, for every `n`, a Vassiliev invariant of order at most
`n`. Then the symbol of the part of degree `n` sends every chord diagram with `n` chords to its
class.

For a singular knot with `k` double points the positive resolution by horizontal push-offs has
corners with one height function, presented by the pictures of an admissible frame of `k` slabs.
The alternating sum of their Kontsevich integrals has no term of degree less than `k`, because
the alternating sum of the final integrals has none; so its term of degree `k` is that of the
final integrals, and it is the class of the chord diagram of the word of the crossings
(`Kontsevich.Invariance.SlabFrame.IsAdmissible.sum_integral_term`).

## Main results

* `ChordDiagram.Completed.mul_apply_of_forall_lt`: the lowest term of a product with a series
  that begins with one.
* `Kontsevich.isSymbol_finalIntegral_of`: the symbol of the final Kontsevich integral.
-/

open scoped Manifold

noncomputable section

namespace ChordDiagram

variable {R : Type*} [CommRing R]

/-- If a series of chord diagrams on a circle has no terms below the degree `n`, its product
with a series that begins with one has the same term of degree `n`. -/
theorem Completed.mul_apply_of_forall_lt {x y : Completed R 1} {n : ℕ} (hx : ∀ m < n, x m = 0)
    (hy : (y 0 : ReducedSpace R 1) = 1) : ((x * y) n : ReducedSpace R 1) = x n := by
  rw [Completed.mul_apply, Finset.sum_eq_single (n, 0)]
  · dsimp only
    rw [hy, mul_one]
  · rintro ⟨i, j⟩ hij hne
    have hsum : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
    have hi : i < n := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact absurd (by rw [← hsum]; rfl) hne
      · omega
    dsimp only
    rw [hx i hi]
    simp
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_zero n)) h

end ChordDiagram

namespace Kontsevich

open ChordDiagram Knot Vassiliev Invariance MeasureTheory Set

/-- The term of degree `m` of an alternating sum of series of chord diagrams. -/
theorem sum_zsmul_apply {k : ℕ} (Z : (Fin k → Bool) → Completed ℂ 1) (m : ℕ) :
    (((∑ ε : Fin k → Bool, (-1 : ℤ) ^ Cube.numFalse ε • Z ε : Completed ℂ 1) m :
      ReducedSpace.degree ℂ 1 m) : ReducedSpace ℂ 1) =
      ∑ ε : Fin k → Bool, (-1 : ℤ) ^ Cube.numFalse ε • (Z ε m : ReducedSpace ℂ 1) :=
  map_sum ((Submodule.subtype _).comp
    (LinearMap.proj m : Completed ℂ 1 →ₗ[ℂ] ReducedSpace.degree ℂ 1 m)) _ _ |>.trans
      (Finset.sum_congr rfl fun _ _ => map_zsmul _ _ _)

/-- **The symbol of the final Kontsevich integral.**  Let `J` be a function of all knots whose
value on every Morse knot is its final Kontsevich integral and whose part of degree `n` is, for
every `n`, a Vassiliev invariant of order at most `n`. Suppose that the Kontsevich integral of
every Morse knot converges and that every singular knot has a positive resolution whose corners
are isotopic to Morse knots with one height function, presented by the pictures of an admissible
frame of slabs whose box consists of regular levels and whose word of crossings has the chord
diagram of the singular knot. Then the symbol of the part of degree `n` of `J` sends every chord
diagram with `n` chords to its class. -/
theorem isSymbol_finalIntegral_of
    {J : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → Completed ℂ 1}
    (hM : ∀ K, K.IsMorse → J K = finalIntegral K)
    (hV : ∀ n, Link.IsVassilievOfOrderLE n fun K => J K n)
    (hconv : ∀ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      K.IsMorse → integral.IsConvergent K)
    (hgeo : ∀ (k : ℕ)
      (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k),
      ∃ (T L : (Fin k → Bool) →
          Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (F : SlabFrame k) (s : Fin (F.c + 1) → ℝ),
        K.IsPositiveResolution T ∧ (∀ ε, (T ε).IsotopicB (L ε)) ∧ (∀ ε, (L ε).IsMorse) ∧
        (∀ ε ε', (L ε).height = (L ε').height) ∧ F.IsAdmissible ∧
        (∀ ε, (F.pic ε).PresentsBy (L ε) s) ∧
        (∀ τ : Fin k → ℝ, (∀ j, τ j ∈ Icc (F.bot (F.ord j)) (F.top (F.ord j))) →
          ∀ j, integral.IsRegularLevel (L fun _ => true) (τ j)) ∧
        wordDiagram F.up F.word = K.chordDiagram)
    (n : ℕ) : IsSymbol n (fun K => J K n) (unframedClass ℂ n) := by
  intro D
  refine ⟨D.2.symm ▸ hV n, fun k K T hKD hT => ?_⟩
  have hk : k = n := by rw [← D.2, ← hKD, MarkedSingularLink.order_chordDiagram]
  subst hk
  obtain ⟨T0, L, F, s, hT0, hiso, hMorse, hh, hF, hP, hbox, hdiag⟩ := hgeo k K
  rw [sum_eq_of_isPositiveResolution K hT hT0 (fun K => J K k) (hV k).1]
  have hres : K.IsUnsignedResolution T0 := by
    obtain ⟨Fu, hFu, -, hcu⟩ := hT0
    exact ⟨Fu, hFu, hcu⟩
  have hval : ∀ ε, J (T0 ε) = finalIntegral (L ε) := by
    intro ε
    rw [← hM _ (hMorse ε)]
    exact funext fun m => (hV m).1 _ _ (hiso ε)
  -- the final integrals are the integrals times one series
  set A : Completed ℂ 1 :=
    Ring.inverse (integral hump) ^ (numCritical (L fun _ => true) 0 / 2) with hA
  set B : Completed ℂ 1 := integral hump ^ (numCritical (L fun _ => true) 0 / 2) with hB
  have hAB : A * B = 1 := by
    rw [hA, hB, ← mul_pow, Ring.inverse_mul_cancel _ (isUnit_integral hump), one_pow]
  have hA0 : (A 0 : ReducedSpace ℂ 1) = 1 := by
    obtain ⟨u, hu⟩ := isUnit_integral hump
    have h0 : ((Ring.inverse (integral hump) : Completed ℂ 1) 0 : ReducedSpace ℂ 1) = 1 := by
      rw [← hu, Ring.inverse_unit]
      exact inv_apply_zero (by rw [hu]; exact integral_knot_apply_zero hump)
    exact (pow_apply_of_low (n := 1) h0 (fun j hj hj1 => absurd hj1 (by omega)) _).1
  have hfin : ∀ ε, finalIntegral (L ε) = integral (L ε) * A := by
    intro ε
    have hc : numCritical (L ε) 0 = numCritical (L fun _ => true) 0 := by
      unfold numCritical
      rw [hh ε fun _ => true]
    rw [finalIntegral_knot (hMorse ε), hc]
  set X : Completed ℂ 1 := ∑ ε : Fin k → Bool, (-1 : ℤ) ^ Cube.numFalse ε • integral (L ε)
    with hX
  set Y : Completed ℂ 1 := ∑ ε : Fin k → Bool, (-1 : ℤ) ^ Cube.numFalse ε • J (T0 ε)
    with hY
  have hYX : Y = X * A := by
    rw [hY, hX, Finset.sum_mul]
    exact Finset.sum_congr rfl fun ε _ => by rw [hval ε, hfin ε, smul_mul_assoc]
  -- the alternating sum of the final integrals has no term below the degree `k`
  have hYm : ∀ m < k, Y m = 0 := by
    intro m hm
    apply Subtype.ext
    rw [hY, sum_zsmul_apply]
    have h := (hV m).2 k K T0 hm hres
    have h' := congrArg (Subtype.val : ReducedSpace.degree ℂ 1 m → ReducedSpace ℂ 1) h
    rw [← h']
    exact (map_sum (Submodule.subtype (ReducedSpace.degree ℂ 1 m)) _ _ |>.trans
      (Finset.sum_congr rfl fun ε _ => map_zsmul _ _ _)).symm
  -- neither has the alternating sum of the integrals
  have hXm : ∀ m < k, X m = 0 := by
    intro m hm
    have hXY : X = B * Y := by
      rw [hYX, mul_comm B, mul_assoc, hAB, mul_one]
    rw [hXY]
    exact Completed.connectedSum_apply_eq_zero 0 B Y hYm hm
  -- the terms of degree `k`
  have hYk : (Y k : ReducedSpace ℂ 1) = X k := by
    rw [hYX]
    exact Completed.mul_apply_of_forall_lt hXm hA0
  have hlev : ∀ ε, integral.levels (L ε) k = integral.levels (L fun _ => true) k :=
    fun ε => integral.levels_congr (hh ε _) k
  have hXk : (X k : ReducedSpace ℂ 1) = ReducedSpace.of ℂ (wordDiagram F.up F.word) := by
    rw [hX, sum_zsmul_apply]
    refine hF.sum_integral_term ((hP fun _ => true).measurableSet_regular k)
      (fun τ hτ => hτ.1) (fun τ hτ => ⟨fun i j hij => lt_of_le_of_lt (hτ j).2
        (lt_of_lt_of_le (hF.ord_anti i j hij) (hτ i).1), hbox τ hτ⟩) hlev
      (fun ε => hconv _ (hMorse ε)) fun ε D τ hτ => ?_
    have hτ' : τ ∈ integral.levels (L ε) k := by rwa [hlev ε]
    exact (hP ε).integrand_eq_sum hτ'.1 hτ'.2 D
  apply Subtype.ext
  have e1 : ((∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card •
      (fun K => J K k) (T0 ε) : ReducedSpace.degree ℂ 1 k) : ReducedSpace ℂ 1) = Y k := by
    rw [hY, sum_zsmul_apply]
    exact map_sum (Submodule.subtype (ReducedSpace.degree ℂ 1 k)) _ _ |>.trans
      (Finset.sum_congr rfl fun ε _ => map_zsmul _ _ _)
  rw [e1, hYk, hXk, hdiag, hKD]
  rfl

end Kontsevich

end
