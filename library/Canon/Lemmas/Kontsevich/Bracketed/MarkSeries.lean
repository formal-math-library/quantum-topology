import Canon.Lemmas.Kontsevich.Bracketed.GapLabelling
import Canon.Lemmas.Kontsevich.Bracketed.GapTerms
import Canon.Lemmas.Kontsevich.Bracketed.MarkEnds

/-!
# The series of marks at the bottom of a string link

Let `g` label the regions of the diagram of a string link by elements of a group, and let `ρ` be a
homomorphism to series in letters, one for each string, whose values on the labels of the top line
are inverse to the series of the gaps.  The lasso of a string on the bottom line is the quotient of
the series of the gaps on its two sides.  Put below the value of the diagram, it agrees, modulo
diagrams with a cycle or with a component with two legs on `*`, with the value of `ρ` at the
meridian of the string, put above it.

## Main results

* `FiniteTypeFoundations.QTangleDecomposition.sum_stack_lasso_sub_mem_starPart`
-/

open StrandChord Jacobi Jacobi.Forest Kontsevich Kontsevich.Bracketed

noncomputable section

namespace FiniteTypeFoundations.QTangleDecomposition

variable {K : Type*} [CommRing K] [Algebra ℚ K] {m : ℕ} (D : QTangleDecomposition (Fin m))

/-- The series `θ x` of the string `x`, at the place `r x` of the string. -/
def placed {A : Type*} [Zero A] (r : Equiv.Perm (Fin m)) (θ : Fin m → A) (q : ℕ) : A :=
  if h : q < m then θ (r.symm ⟨q, h⟩) else 0

theorem mem_points_iff_lt_length_cutWord {j : ℕ} (hj : j ≤ D.levels.length) {p : ℕ} :
    (j, p) ∈ QTangle.points D.top D.levels ↔ p < (D.cutWord j).length := by
  have h : j < (D.top :: D.levels.map Level.bottom).length := by simp; omega
  rw [QTangle.mem_points, cutWord, QTangle.dirs, List.getD_eq_getElem _ _ (by simpa using h),
    List.getElem_map, length_signList, List.getD_eq_getElem _ _ h]
  exact and_iff_right hj

/-- The outer cuts have one point for each string. -/
theorem snd_lt_of_outer {r : Fin m → Fin m} (htop : ∀ x, (D.walk x).head? = some (0, (r x : ℕ)))
    (hbot : ∀ x, (D.walk x).getLast? = some (D.levels.length, (r x : ℕ))) {s : ℕ × ℕ}
    (hs : s ∈ QTangle.points D.top D.levels) (h : s.1 = 0 ∨ s.1 = D.levels.length) : s.2 < m := by
  by_cases he : QTangle.enters D.top D.levels s = true
  · obtain ⟨x, -, rfl⟩ := D.exists_arc_of_enters hs he
    have := htop x
    rw [List.head?_eq_some_head (D.walk_ne_nil x)] at this
    rw [Option.some.inj this]
    exact (r x).2
  · have hn : QTangle.next? D.top D.levels s = none := by
      unfold QTangle.next?
      unfold QTangle.enters at he
      rcases Bool.eq_false_or_eq_true (QTangle.isUp D.top D.levels s) with hu | hu <;>
        rcases h with h | h <;> simp_all
    obtain ⟨x, -, rfl⟩ := D.exists_arc_of_next?_eq_none hs hn
    have := hbot x
    rw [List.getLast?_eq_some_getLast (D.walk_ne_nil x)] at this
    rw [Option.some.inj this]
    exact (r x).2

/-- The series of the gaps of an outer cut, in the short strands there. -/
theorem map_gap_placed {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
    (r : Equiv.Perm (Fin m)) {j : ℕ} (hj : (D.cutWord j).length ≤ m) (i : ℕ) :
    PowerSeries.map (FreeAlgebra.lift K fun x : Fin m => D.letter K j (r x)).toRingHom
        (gap φ (placed r (FreeAlgebra.ι K)) (D.cutWord j) i) =
      gap φ (D.letter K j) (D.cutWord j) i := by
  rw [map_gap]
  refine gap_congr (fun p hp => ?_) i
  rw [placed, dif_pos (hp.trans_le hj), FreeAlgebra.lift_ι_apply, Equiv.apply_symm_apply]

/-- **Marks at the bottom of a string link.**  Let `g` label the regions of the diagram of a string
link by elements of a group, the string `x` running from the place `r x` of the top line to the
place `r x` of the bottom line, and let `ρ` be a homomorphism to series whose values on the labels
of the top line are inverse to the series of the gaps.  Then the lasso of the string `x` below the
value `Z` of the diagram is the value of `ρ` at the meridian of `x` on the bottom line, above `Z`,
modulo `starPart`. -/
theorem sum_stack_lasso_sub_mem_starPart
    {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
    (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)
    (hc : ∀ x, D.closed x = false) (r : Equiv.Perm (Fin m))
    (htop : ∀ x, (D.walk x).head? = some (0, (r x : ℕ)))
    (hbot : ∀ x, (D.walk x).getLast? = some (D.levels.length, (r x : ℕ)))
    (hut : ∀ x, D.isUp (0, r x) = false) (hub : ∀ x, D.isUp (D.levels.length, r x) = false)
    {G : Type*} [Group G] {g : ℕ → ℕ → G} (hg : D.IsRegionLabelling g)
    (ρ : G →* (PowerSeries (FreeAlgebra K (Fin m)))ˣ)
    (h1 : ∀ a, PowerSeries.constantCoeff (ρ a).val = 1)
    (hρ : ∀ i ≤ m, (ρ (g 0 i))⁻¹.val = gap φ (placed r (FreeAlgebra.ι K)) (D.cutWord 0) i)
    (x : Fin m) (d : ℕ) :
    let Z := (completedChordsToJacobi K (fun _ : Fin m => false)
      (D.compositeValue (associatorOfSeries K φ))).1
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
          TangleSpace.stack K (starKinds m) (starKinds_free m) (emb K m (Z p.2))
            (Jacobi.Forest.top K m (PowerSeries.coeff p.1
              (lasso φ (placed r (FreeAlgebra.ι K)) (D.cutWord D.levels.length) (r x)))) -
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
          TangleSpace.stack K (starKinds m) (starKinds_free m)
            (Jacobi.Forest.top K m (PowerSeries.coeff p.1
              (ρ (g D.levels.length (r x) * (g D.levels.length (r x + 1))⁻¹)).val))
            (emb K m (Z p.2)) ∈
      starPart K (starKinds m) := by
  intro Z
  obtain ⟨γ, hγ, hγ'⟩ := D.exists_isRegionLabelling_gap hφ hc
  have hl : ∀ j, j = 0 ∨ j = D.levels.length → (D.cutWord j).length ≤ m := fun j hj =>
    le_of_forall_lt fun p hp => D.snd_lt_of_outer htop hbot
      ((D.mem_points_iff_lt_length_cutWord (by omega)).2 hp) hj
  set F := PowerSeries.map (FreeAlgebra.lift K fun x : Fin m => D.letter K 0 (r x)).toRingHom
  set F' := PowerSeries.map
    (FreeAlgebra.lift K fun x : Fin m => D.letter K D.levels.length (r x)).toRingHom
  set σ := (Units.map ((D.mark (associatorOfSeries K φ)).comp F).toMonoidHom).comp ρ
  have ht : ∀ i ≤ m, γ 0 i = σ (g 0 i) := fun i hi => by
    rw [← inv_inj]
    refine Units.ext ?_
    rw [hγ', ← D.map_gap_placed r (hl 0 (.inl rfl)), ← hρ i hi]
    rfl
  have hone : ∀ {u : PowerSeries (FreeAlgebra K D.Strand)}, PowerSeries.constantCoeff u = 1 →
      ∃ a, D.mark (associatorOfSeries K φ) u = D.mark _ (1 + PowerSeries.X * a) := fun {u} hu =>
    ⟨.mk fun p => PowerSeries.coeff (p + 1) u, congrArg _ (sub_eq_iff_eq_add'.1
      (by rw [← PowerSeries.sub_const_eq_X_mul_shift, hu, map_one]))⟩
  have hE : ∀ i ≤ (D.cutWord D.levels.length).length,
      γ D.levels.length i = σ (g D.levels.length i) := fun i hi => by
    refine IsRegionLabelling.eq_of_top (fun x => ⟨r x, htop x⟩) hγ (hg.map σ) (fun j i => ?_)
      (fun j i => hone ?_) ht le_rfl hi
    · have hu := constantCoeff_gap hφ (D.letter K j) (D.cutWord j) i
      have hv := congrArg (D.mark (associatorOfSeries K φ)) (PowerSeries.mul_invOfUnit _ 1 hu)
      rw [map_mul, map_one, ← hγ', Units.inv_mul_eq_one] at hv
      rw [hv]
      exact hone (by simp)
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact (congrArg _ (h1 _)).trans (map_one _)
  have hx : (r x : ℕ) < (D.cutWord D.levels.length).length :=
    (D.mem_points_iff_lt_length_cutWord le_rfl).1
      ((D.walk_nodup x).2 _ (List.mem_of_getLast? (hbot x)))
  set v := ρ (g D.levels.length (r x) * (g D.levels.length (r x + 1))⁻¹)
  set u := lasso φ (placed r (FreeAlgebra.ι K)) (D.cutWord D.levels.length) (r x)
  have hm : F' u - F v ∈ D.markIdeal (associatorOfSeries K φ) := by
    have h2 := congrArg (fun f => D.mark (associatorOfSeries K φ) (F' f)) (gap_mul_lasso hφ
      (placed r (FreeAlgebra.ι K)) (D.cutWord D.levels.length) (r x))
    simp only [map_mul, F', D.map_gap_placed r (hl _ (.inr rfl)), ← hγ',
      Units.inv_mul_eq_iff_eq_mul] at h2
    rw [← mark_eq_zero_iff, map_sub, sub_eq_zero]
    refine h2.trans ?_
    rw [hE _ hx.le, hE _ hx, ← Units.val_mul, ← map_inv, ← map_mul]
    rfl
  simp only [markIdeal, TwoSidedIdeal.mem_mk', Set.mem_ofPred] at hm
  have h3 := hm 1 1 d
  rw [one_mul, mul_one, markValue, map_sub, sub_mul, map_sub, map_sub] at h3
  rw [← D.markValue_top (Φ := associatorOfSeries K φ) htop hut v d,
    ← D.markValue_bottom (Φ := associatorOfSeries K φ) hbot hub u d]
  exact h3

end FiniteTypeFoundations.QTangleDecomposition
