/-
The framed Kontsevich integral of a closed braid.
-/
import Canon.Kontsevich.FramedLink
import Canon.Lemmas.Kontsevich.ClosedBraid.BraidSeries
import Canon.Lemmas.Kontsevich.ClosedBraid.Cycle
import Canon.Lemmas.Kontsevich.ClosedBraid.PlatIntegral
import Canon.Lemmas.Kontsevich.FramedLinkInvariant
import Canon.Lemmas.Kontsevich.FramedSplitting
import Canon.Lemmas.StrandChord.ClosuresBeads
import Canon.Lemmas.StrandChord.PlatHump

/-!
# The framed Kontsevich integral of a closed braid

For an associator `Φ` with coproduct equal to its square and without term of degree one, the
framed integral of the hump is the closure of the zigzag, and the framed Kontsevich integral of
the closed braid of a word, framed by the writhes of its components, is the series of the
closures of the terms of the image of the word times the inverse of the zigzag placed on all
strands, provided the plat closure of the word is the closure of that product times a zigzag on
every strand.

## Main results

* `Kontsevich.framedIntegral_hump`: the framed integral of the hump.
* `Kontsevich.framedLinkIntegral_eq_closures_of_comb_eq`: the framed integral of a closed braid.
-/

open scoped Manifold
open StrandChord ChordDiagram Braid
open GradedCompletion (component)

noncomputable section

namespace Kontsevich

variable {Φ : CompletedChordAlgebra ℂ (Fin 3)}

/-- **The framed integral of the hump is the closure of the zigzag** of any associator with
coproduct equal to its square and without term of degree one. -/
theorem framedIntegral_hump (hKZ : IsAssociator ℂ kzAssociator) (h : IsAssociator ℂ Φ)
    (hΦ : CompletedChordAlgebra.IsComulSquare ℂ Φ)
    (h1 : component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 Φ = 0) :
    framedIntegral hump 0 = circleClosure ℂ (zigzag ℂ Φ) := by
  have ho : ∀ s i : Fin 1, s ∈ (fun _ : Fin 1 => [(0 : Fin 1)]) i ↔ (fun _ => 0) s = i :=
    fun s i => by simp [Subsingleton.elim s 0, Subsingleton.elim i 0]
  have hc : ∀ d, (circleClosure ℂ (zigzag ℂ Φ) d : Space ℂ 1) =
      ChordAlgebra.closures ℂ (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => [0])
        (component (ChordAlgebra.degreePart ℂ (Fin 1)) d (zigzag ℂ Φ)) := by
    intro d
    rw [circleClosure_apply, ← ChordAlgebra.closures_eq_closure ℂ
      (comp := fun _ : Fin 1 => (0 : Fin 1)) (o := fun _ : Fin 1 => [(0 : Fin 1)])
      (fun s => List.mem_singleton.2 (Subsingleton.elim s 0))]
  refine (eq_framedIntegral_of_comul hump 0 (circleClosure ℂ (zigzag ℂ Φ)) ?_ ?_ ?_ ?_).symm
  · rw [hc, component_zero_zigzag h]
    exact ChordAlgebra.closures_one ℂ ho fun _ => List.nodup_singleton 0
  · intro d
    simp only [hc]
    exact (isComulSquare_zigzag hΦ).comul_closures _ _ d
  · intro c
    rw [hc, component_one_zigzag h1, map_zero, map_zero, Pi.zero_apply, Int.cast_zero, zero_div]
  · have e : Plat.platWord [((0 : Fin (2 - 1)), true)] = StrandChord.Plat.humpWord := by decide
    rw [integral_hump_eq_comb hKZ, e,
      StrandChord.Plat.comb_eq h, StrandChord.Plat.comb_humpWord h]

variable {n k : ℕ}

/-- **The framed Kontsevich integral of a closed braid.** Let `L` be a framed link in `ℝ³`
isotopic to the closed braid of a word `w` from the base slots `f`, framed by the writhes of the
components, and `o c` the cycle of the base slot `f c`.  If the plat closure of the plat word of
the reversed word is the closure of the image of `w` times the inverse of the zigzag on all
strands and a zigzag on every strand, the framed integral of `L` is, degree by degree, the closure
of the image of `w` times the inverse of the zigzag on all strands. -/
theorem framedLinkIntegral_eq_closures_of_comb_eq (hKZ : IsAssociator ℂ kzAssociator)
    (h : IsAssociator ℂ Φ)
    (hΦ : CompletedChordAlgebra.IsComulSquare ℂ Φ)
    (h1 : component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 Φ = 0)
    {w : List (Fin (n - 1) × Bool)} {f : Fin k → Fin n} {C : Link3 k}
    (hC : Braid.IsClosedBraidFrom w f C)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (hL : L.toLink.IsotopicB C)
    (hw : ∀ c, L.framing c = ReshetikhinTuraev.linkingMatrix w
      (ReshetikhinTuraev.Component.mk w (f c)) (ReshetikhinTuraev.Component.mk w (f c)))
    {comp : Fin n → Fin k} {o : Fin k → List (Fin n)} (ho : ∀ s i, s ∈ o i ↔ comp s = i)
    (hnd : ∀ i, (o i).Nodup) (hf : ∀ i, f i ∈ o i)
    (hcyc : ∀ i, (o i).map (strandPerm w) = (o i).rotate 1)
    (hplat : ∀ d, (StrandChord.Plat.comb h (Plat.platWord w.reverse) f d : ReducedSpace ℂ k) =
      Space.toReduced ℂ k (ChordAlgebra.closures ℂ comp o
        (component (ChordAlgebra.degreePart ℂ (Fin n)) d
          ((StrandChord.braidRep h n (BraidGroup.mk n (FreeGroup.mk w))).left.val *
            (CompletedChordAlgebra.pull ℂ (fun _ => some 0) (Ring.inverse (zigzag ℂ Φ)) *
              (List.ofFn fun s : Fin n => CompletedChordAlgebra.pull ℂ
                (fun a => if a = s then some 0 else none) (zigzag ℂ Φ)).prod)))))
    (d : ℕ) :
    (framedLinkIntegral L d : Space ℂ k) = ChordAlgebra.closures ℂ comp o
      (component (ChordAlgebra.degreePart ℂ (Fin n)) d
        ((StrandChord.braidRep h n (BraidGroup.mk n (FreeGroup.mk w))).left.val *
          CompletedChordAlgebra.pull ℂ (fun _ => some 0) (Ring.inverse (zigzag ℂ Φ)))) := by
  obtain ⟨X, hX⟩ : ∃ X,
      X = (StrandChord.braidRep h n (BraidGroup.mk n (FreeGroup.mk w))).left.val *
      CompletedChordAlgebra.pull ℂ (fun _ : Fin n => some 0) (Ring.inverse (zigzag ℂ Φ)) :=
    ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ((List.finRange n).map fun s : Fin n =>
      CompletedChordAlgebra.pull ℂ (beadOn s) (zigzag ℂ Φ)).prod := ⟨_, rfl⟩
  rw [← hX]
  have hofFn : (List.ofFn fun s : Fin n => CompletedChordAlgebra.pull ℂ
      (fun a => if a = s then some 0 else none) (zigzag ℂ Φ)).prod = B := by
    rw [hB, List.ofFn_eq_map]
    rfl
  simp only [← mul_assoc, ← hX, hofFn] at hplat
  obtain ⟨G, hG⟩ := ChordAlgebra.exists_series_closures ℂ comp o X
  obtain ⟨G', hG'⟩ := ChordAlgebra.exists_series_closures ℂ comp o (X * B)
  -- the terms of degree zero and one
  have hX0 : component (ChordAlgebra.degreePart ℂ (Fin n)) 0 X = 1 := by
    rw [hX, GradedCompletion.component_zero_mul, BraidRep.component_zero_val_left_braidRep,
      CompletedChordAlgebra.component_zero_pull_eq_one ℂ _ (component_zero_inverse_zigzag h),
      one_mul]
  have hbead : ∀ Y ∈ (List.finRange n).map fun s : Fin n =>
      CompletedChordAlgebra.pull ℂ (beadOn s) (zigzag ℂ Φ),
      component (ChordAlgebra.degreePart ℂ (Fin n)) 0 Y = 1 := by
    intro Y hY
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hY
    exact CompletedChordAlgebra.component_zero_pull_eq_one ℂ _ (component_zero_zigzag h)
  have hB0 : component (ChordAlgebra.degreePart ℂ (Fin n)) 0 B = 1 := by
    rw [hB]
    exact GradedCompletion.component_zero_list_prod hbead
  have hB1 : component (ChordAlgebra.degreePart ℂ (Fin n)) 1 B = 0 := by
    rw [hB, GradedCompletion.component_one_list_prod hbead]
    refine List.sum_eq_zero fun y hy => ?_
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hy
    obtain ⟨s, -, rfl⟩ := hy
    rw [CompletedChordAlgebra.component_pull, component_one_zigzag h1, map_zero]
  -- the cycles
  have hlen : ∀ i, Function.minimalPeriod (strandPerm w) (f i) = (o i).length :=
    fun i => List.minimalPeriod_of_map_eq_rotate (hcyc i) (hnd i) (hf i)
  have hcomp : ∀ a c, comp a = c ↔
      ReshetikhinTuraev.Component.mk w a = ReshetikhinTuraev.Component.mk w (f c) := by
    intro a c
    rw [← ho a c, List.mem_iff_sameCycle_of_map_eq_rotate (hcyc c) (hf c),
      ReshetikhinTuraev.Component.mk_eq_mk_iff]
    exact ⟨Equiv.Perm.SameCycle.symm, Equiv.Perm.SameCycle.symm⟩
  -- the Morse link and its integral
  obtain ⟨L', hCL', hM', hnum, hint⟩ :=
    exists_isotopicB_integral_eq_comb hKZ h hC
  -- `G'` is the framed integral
  have hframed : G' = framedIntegral L' L.framing := by
    refine eq_framedIntegral_of_comul L' L.framing G' ?_ ?_ ?_ ?_
    · rw [hG', GradedCompletion.component_zero_mul, hX0, hB0, one_mul]
      exact ChordAlgebra.closures_one ℂ ho hnd
    · intro d
      simp only [hG']
      refine CompletedChordAlgebra.IsComulSquare.comul_closures ?_ comp o d
      rw [hX, hB]
      refine ((BraidRep.isComulSquare_left_braidRep h hΦ w).mul
        ((isComulSquare_inverse_zigzag h hΦ).pull _)).mul
        (CompletedChordAlgebra.IsComulSquare.list_prod fun Y hY => ?_)
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp hY
      exact (isComulSquare_zigzag hΦ).pull _
    · intro c
      rw [hG', GradedCompletion.component_one_mul_eq_add hX0 hB0, hB1, add_zero, hX,
        GradedCompletion.component_one_mul_eq_add (BraidRep.component_zero_val_left_braidRep h n _)
          (CompletedChordAlgebra.component_zero_pull_eq_one ℂ _ (component_zero_inverse_zigzag h)),
        CompletedChordAlgebra.component_pull, component_one_inverse_zigzag h h1, map_zero,
        add_zero, BraidRep.onlyOn_closures_component_one_left_braidRep h h1 ho hnd, hw c]
      simp only [hcomp]
      rw [← ReshetikhinTuraev.two_mul_linkingMatrix, eq_ratCast]
      push_cast
      ring
    · funext d
      apply Subtype.ext
      rw [Space.Completed.toReduced_apply, hG', hint, hplat]
  -- remove the beads
  have hG'G : G' = (List.finRange k).foldr (fun i y => Space.Completed.connectedSum i
      (circleClosure ℂ (zigzag ℂ Φ) ^ finalIntegral.numMaxima L' i) y) G := by
    have hnum' : ∀ i, finalIntegral.numMaxima L' i =
        (List.finRange n).countP fun s => decide (comp s = i) := by
      intro i
      rw [finalIntegral.numMaxima, hnum i, hlen i, Nat.mul_div_cancel_left _ two_pos,
        List.countP_eq_length_filter]
      refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup (hnd i)
        ((List.nodup_finRange n).filter _)).mpr fun s => ?_)
      simp [ho]
    simp only [hnum']
    rw [← Space.Completed.foldr_connectedSum_eq_pow]
    funext d
    apply Subtype.ext
    rw [hG', hB, closures_component_mul_prod_beadOn ℂ ho hnd (zigzag ℂ Φ) _ X G hG d]
  have hH0 : (circleClosure ℂ (zigzag ℂ Φ) 0 : Space ℂ 1) = 1 := by
    rw [circleClosure_apply, component_zero_zigzag h, ChordAlgebra.closure_single_one]
  -- divide by the powers of the hump
  obtain ⟨hD, hDM⟩ := (framedLinkIntegral.morsePosition L).2
  show (finalFramedIntegral (framedLinkIntegral.morsePosition L).1 L.framing d : Space ℂ k) = _
  rw [finalFramedIntegral_eq_of_isotopic_of_isMorse hDM hM'
      ((hD.symm.trans hL).trans hCL') L.framing, finalFramedIntegral, ← hframed, hG'G,
    framedIntegral_hump hKZ h hΦ h1, ← Space.Completed.foldr_connectedSum_mul, ← hG]
  simp only [← mul_pow, Ring.inverse_mul_cancel _ (Space.Completed.isUnit_of_apply_zero _ hH0),
    one_pow]
  suffices e : ∀ l : List (Fin k),
      l.foldr (fun i y => Space.Completed.connectedSum i 1 y) G = G by rw [e]
  intro l
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons, ih, Space.Completed.connectedSum_one]

end Kontsevich

end
