/-
The normalised combinatorial integral of parenthesised tangles and the choice of an associator.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.TangleNormalized
import Canon.Lemmas.StatementNotions.Kontsevich.AssociatorTwist

/-!
# The normalised combinatorial integral and the choice of an associator

Connected sums with the components of a tangle commute with stacking at the end points.  The
integrals for two associators are conjugate by elements of the outer words and the values at the
hump agree, so the normalised integrals are conjugate by the same elements.

## Main results

* `StandardForms.AssociatorIndependence.exists_normalizedIntegral_conjugate`
-/

open ChordDiagram FurtherTheory Kontsevich StrandChord
open StrandChord.CompletedChordAlgebra (pull glue)

namespace StandardForms.AssociatorIndependence

variable {R : Type*} [CommRing R] {a c : ℕ}

/-- **Connected sums come out of stacking** at end points. -/
theorem TangleSeries.stackAt_connectedSum {m : ℕ} (q : Fin m → (Fin a ⊕ Fin c) × ℕ)
    (hq : ∀ p j, (q p).1 ≠ .inr j) (r : Fin m → Bool) (x : CompletedChordAlgebra R (Fin m))
    (l : Fin a ⊕ Fin c) (y : Space.Completed R 1) (z : TangleSeries R a c) :
    TangleDiagram.stackAt q hq r x (TangleSeries.connectedSum l y z) =
      TangleSeries.connectedSum l y (TangleDiagram.stackAt q hq r x z) := by
  obtain ⟨z, rfl⟩ := TangleSeries.exists_mk_eq z
  rw [TangleSeries.connectedSum_mk, TangleDiagram.stackAt_mk, TangleDiagram.stackAt_mk,
    TangleSeries.connectedSum_mk]
  generalize (closeStrand R).symm y = y
  refine congrArg _ ?_
  by_cases hp : Function.Injective (Sum.elim q fun l : Fin a ⊕ Fin c => (l, 1))
  · have e : pull R Sum.getRight? (pull R (beadOn l) y) =
        pull R (beadOn (.inr l : Fin m ⊕ (Fin a ⊕ Fin c))) y := by
      rw [CompletedChordAlgebra.pull_pull]
      refine congrArg (fun f => pull R f y) (funext fun s => ?_)
      rcases s with s | s
      · rfl
      · simp [beadOn]
    refine Eq.trans (congrArg _ ?_) (glue_pull_beadOn_mul hp (r := Sum.elim r fun _ => false)
      (s := .inr l) rfl y (pull R Sum.getLeft? x * pull R Sum.getRight? z))
    rw [map_mul, e, ← mul_assoc, ← mul_assoc,
      (CompletedChordAlgebra.commute_pull_beadOn _ y (pull R Sum.getLeft? x)).eq]
  · have h0 : ∀ w, glue R (Sum.elim q fun l : Fin a ⊕ Fin c => (l, 1))
        (Sum.elim r fun _ => false) w = 0 := fun w => GradedCompletion.ext fun d => by
      rw [CompletedChordAlgebra.component_glue, ChordAlgebra.glue, dif_neg hp,
        LinearMap.zero_apply, map_zero]
    rw [h0, h0, mul_zero]

/-- **The normalised integrals for two associators are conjugate** by elements of the outer words,
the same for all tangles. -/
theorem exists_normalizedIntegral_conjugate [Algebra ℚ R] {Φ Φ' : CompletedChordAlgebra R (Fin 3)}
    (hΦ : IsAssociator R Φ) (hΦ' : IsAssociator R Φ') :
    ∃ F : (w : NonAssocWord Bool) → (CompletedChordAlgebra R (Fin (NonAssocWord.length w)))ˣ,
      F 1 = 1 ∧ ∀ (u v : NonAssocWord Bool) (a c : ℕ) (T : TangleDiagram u v a c),
        T.normalizedIntegral Φ' =
          T.stackTop (F u).val (T.stackBottom (F v)⁻¹.val (T.normalizedIntegral Φ)) := by
  have hH : ParenthesizedDiagram.humpValue Φ' = ParenthesizedDiagram.humpValue Φ :=
    StatementNotions.CombinatorialKontsevich.combinatorialIntegral_eq hΦ' hΦ _
  obtain ⟨P, φ, rfl, rfl⟩ : ∃ (P : Bundle R) (φ : (CompletedChordAlgebra R (Fin 3))ˣ),
      φ.val = Φ ∧ (P.twisted φ).val = Φ' := by
    obtain ⟨F, hsym, h₀, h₁, hF⟩ := exists_symmetric_twist R hΦ hΦ'
    obtain ⟨g, -, hg₁, hg₂⟩ := exists_bead F hsym h₀
    refine ⟨⟨F, g, hsym, h₀, h₁, hg₁, hg₂⟩, ⟨Φ, _, hΦ.mul_permute, hΦ.permute_mul⟩, rfl, ?_⟩
    rw [Bundle.val_twisted, hF]
  refine ⟨P.wordUnit, P.wordUnit_one, fun u v a c T => ?_⟩
  have h := T.integral_twisted P φ fun w hw =>
    (mk_glue_eq_of_isRotated Subtype.val_injective T.nodup_walk T.mem_walk_componentAt hw.arc
      hw.circle T.turnAt).symm
  rw [TangleDiagram.normalizedIntegral, TangleDiagram.normalizedIntegral, hH, h]
  induction (List.finRange a).map Sum.inl ++ (List.finRange c).map Sum.inr with
  | nil => rfl
  | cons l L ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    exact ((congrArg _ (TangleSeries.stackAt_connectedSum _ _ _ _ l _ _)).trans
      (TangleSeries.stackAt_connectedSum _ _ _ _ l _ _)).symm

end StandardForms.AssociatorIndependence
