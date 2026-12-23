/-
Fields on the two sides of a birth of a family of functions on a four-manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Reverse
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Assemble
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Nearby
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Joined
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Reverse.Node

/-!
# Crossing a birth by steps between fields

Each inserted birth is one step from a given field of the function without it to a field of a
function joined by a path of Morse functions to the function with it; indices two and three are
turned into one and two by passing to the negative functions.  So, granted that the fields of one
Morse function are joined by steps, those of any two Morse functions are.

## Main results

* `HandleCalculus.Cerf.exists_isFieldStep_of_isBirth`: the step across an inserted birth;
* `HandleCalculus.Cerf.areFieldsJoined_of_isBirthPoint`: the two sides of a birth are joined;
* `HandleCalculus.Cerf.areFieldsJoined_of_refl`: any two Morse functions are joined.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]

/-- Across an inserted birth a field is one step from a field of a function joined by a path of
Morse functions to the function with the birth. -/
theorem exists_isFieldStep_of_isBirth {G G' : M → ℝ} {j : ℕ} {a c : ℝ}
    {ψ : OpenPartialHomeomorph M (BirthModel.Space 3)} (hb : IsBirth G G' j a c ψ)
    (hG : IsMorseFunction (𝓡 4) G) {X : M → EuclideanSpace ℝ (Fin 4)} (hX : IsFieldOf G X) :
    ∃ (G'' : M → ℝ) (Y : M → EuclideanSpace ℝ (Fin 4)), AreMorseHomotopic 4 G' G'' ∧
      IsFieldOf G'' Y ∧ IsFieldStep X Y := by
  by_cases hj : j = 2
  · subst hj
    have hneg := Trisect.isGenericField_neg hX.2
    obtain ⟨φ, N, hN⟩ := hneg.2
    obtain ⟨G'', Y, φ', N', hom, hY, -, -, hYg, hbirth⟩ :=
      hN.exists_move_step hX.1.neg_field hb.neg_two hG.neg
    have hYg' := Trisect.isGenericField_neg hYg
    refine ⟨fun x => -G'' x, fun x => -Y x, by simpa using hom.neg, ⟨hY.neg_field, hYg'⟩,
      hX.2, hYg', .inr (.inr (.inr ?_))⟩
    simpa using hbirth (by norm_num)
  · obtain ⟨φ, N, hN⟩ := hX.2.2
    obtain ⟨G'', Y, φ', N', hom, hY, -, -, hYg, hbirth⟩ := hN.exists_move_step hX.1 hb hG
    exact ⟨G'', Y, hom, ⟨hY, hYg⟩, hX.2, hYg, .inr (.inr (.inl (hbirth hj)))⟩

variable (hfix : ∀ g : M → ℝ, IsMorseFunction (𝓡 4) g → AreChainJoined IsFieldOf IsFieldStep g g)
include hfix

/-- If the fields of one Morse function are joined, then those of the ends of a path of Morse
functions are joined. -/
theorem areFieldsJoined_of_areMorseHomotopic {f g : M → ℝ} (h : AreMorseHomotopic 4 f g) :
    AreChainJoined IsFieldOf IsFieldStep f g := by
  obtain ⟨H, hH, hm, rfl, rfl⟩ := h
  exact .of_path isPreconnected_Icc (fun t ht => exists_isFieldOf (hm t ht))
    (fun t ht => eventually_areFieldsJoined hfix hH (hm t ht))
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)

/-- The two sides of a birth of a family are joined. -/
theorem areFieldsJoined_of_isBirthPoint {F : ℝ → M → ℝ}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (uncurry F)) {c : ℝ} {z : M}
    (hz : IsBirthPoint 4 F c z)
    (hnd : ∀ x, x ≠ z → IsCriticalPoint (𝓡 4) (F c) x →
      IsNondegenerateCriticalPoint (𝓡 4) (F c) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ s ∈ Ioo (c - ε) c, ∃ t ∈ Ioo c (c + ε),
      AreChainJoined IsFieldOf IsFieldStep (F s) (F t) := by
  refine exists_rel_of_isBirthPoint (n := 3) (R := AreChainJoined IsFieldOf IsFieldStep)
    (fun _ _ h => h.symm) (fun _ _ _ hg h h' => h.trans (exists_isFieldOf hg) h')
    (fun _ _ => areFieldsJoined_of_areMorseHomotopic hfix) ?_ hF hz hnd hε
  intro G G' j a b ψ hb hG _ X Y hX hY
  obtain ⟨G'', Y₀, hom, hY₀, hst⟩ := exists_isFieldStep_of_isBirth hb hG hX
  exact .trans _ _ _ (.rel _ _ hst)
    ((areFieldsJoined_of_areMorseHomotopic hfix hom).symm Y₀ Y hY₀ hY)

/-- If the fields of one Morse function are joined, then any two fields of any two Morse
functions are joined by steps. -/
theorem areFieldsJoined_of_refl {f g : M → ℝ}
    (hf : IsMorseFunction (𝓡 4) f) (hg : IsMorseFunction (𝓡 4) g) :
    AreChainJoined IsFieldOf IsFieldStep f g :=
  areChainJoined_of_local (fun _ h => exists_isFieldOf h)
    (fun _ hF _ h => eventually_areFieldsJoined hfix hF h)
    (fun _ hF _ _ hz hnd _ hε => areFieldsJoined_of_isBirthPoint hfix hF hz hnd hε) hf hg

end HandleCalculus.Cerf

end
