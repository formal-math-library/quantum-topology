/-
The strips over long chords of thin knots on one strand.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.DifferentialWords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Approximations
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.DirectRound
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FamilyDifferentials
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Rings
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.TameFamilies

/-!
# Strips of thin knots on one strand

On one strand the differential of a chord at a wide slice has two letters, the chords at the narrow
slices beside it.  The differentials of these are numbers.  The square of the differential vanishes,
so the two strips cancel if the half turns are counted with them.

## Main result

* `KnotContact.Thin.IsRing.eventually_strips`
-/

open Filter Topology

noncomputable section

namespace KnotContact.Thin

/-- **The two letters of a chord at a wide slice** cancel. -/
theorem IsTame.eventually_wordCoeff_add_eq_zero {m : ℕ} (hm : 0 < m) (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin 1)} {r z : Fin 1 → ℝ → ℝ}, IsTame m C ρ r z →
      ∀ {K : SpaceKnot}, IsKnot r z ε K → ∀ {σ : ZMod (2 * m) → Equiv.Perm (Fin 1)}
        {N : SlicedChord 1 m → ReebChord K}, IsNaming r z ε σ N →
          ∀ {R : ℝ} {J : ℕ → Phase → Phase →L[ℝ] Phase}, StructureTendsto R J modelStructure →
            ∀ {d : ℕ → ReebChord K → FreeAlgebra Coefficient (ReebChord K)},
              (∀ n, IsFramedDifferential K (J n) (d n)) → ∀ᶠ n in atTop, ∀ s,
                wordCoeff [N (.c s 0 0)] (d n (N (.e s 0 0))) * wordCoeff [] (d n (N (.c s 0 0))) +
                  wordCoeff [N (.c (s + 1) 0 0)] (d n (N (.e s 0 0))) *
                    wordCoeff [] (d n (N (.c (s + 1) 0 0))) = 0 := by
  filter_upwards [IsTame.eventually_words hm C] with ε hε ρ r z h K hK σ N hN R J hJ d hd
  filter_upwards [hJ.eventually_hasBuilding_of_wordCoeff isAdmissible_modelStructure hd] with n hn s
  refine wordCoeff_mul_add_eq_zero (fun h1 => ?_) (fun w hw => ?_)
    ((hd n).isSemifree.signedDer_eq_zero _) []
  · have : Fact (1 < 2 * m) := ⟨by omega⟩
    simpa using hN.bijective.1 h1
  · obtain ⟨w, rfl⟩ := List.map_surjective_iff.2 hN.bijective.2 w
    obtain ⟨h1, h2⟩ := hn _ _ hw
    rw [hN.degree] at h2
    rcases hε h K hK σ N hN _ w h1 with rfl | rfl | ⟨s', h3, h4⟩
    · simp [hN.degree] at h2
    · simp [SlicedChord.degree] at h2
    · obtain ⟨rfl, -, -⟩ := by simpa using h3
      rcases h4 with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl

/-- **The two strips of a long chord** have opposite signs, if the half turns are counted. -/
theorem IsRing.eventually_strips {C a : ℝ} (ha : 1 + 2 * C ≤ a) : ∀ᶠ m : ℕ in atTop,
    ∀ {f g : ℝ → ℝ}, IsRing C f g → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {K : SpaceKnot} {N : SlicedChord 1 m → ReebChord K}, IsRingKnot m a ε f g N →
        ∀ {J : ℕ → Phase → Phase →L[ℝ] Phase}, StructureTendsto 3 J modelStructure →
          ∀ {d : ℕ → ReebChord K → FreeAlgebra Coefficient (ReebChord K)},
            (∀ n, IsFramedDifferential K (J n) (d n)) → ∀ᶠ n in atTop, ∀ s : ZMod (2 * m),
              wordTotal [N (.c s 0 0)] (d n (N (.e s 0 0))) * wordTotal [] (d n (N (.c s 0 0))) +
                wordTotal [N (.c (s + 1) 0 0)] (d n (N (.e s 0 0))) *
                  wordTotal [] (d n (N (.c (s + 1) 0 0))) = 0 := by
  filter_upwards [eventually_isSliced_of_isRing ha, eventually_gt_atTop 0] with m hm hm0 f g h
  obtain ⟨C', -, hC'⟩ := (hm h).exists_isTame hm0
  filter_upwards [IsTame.eventually_wordCoeff_add_eq_zero hm0 C'] with ε hε K N hN J hJ d hd
  filter_upwards [hε hC' hN.isKnot hN.isNaming hJ hd] with n hn s
  simpa [wordTotal_eq_total] using congrArg total (hn s)

end KnotContact.Thin

end
