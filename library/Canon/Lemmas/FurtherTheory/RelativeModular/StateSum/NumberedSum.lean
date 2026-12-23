/-
The scalar state sum of numbered H-triangulations along chains of H-moves.
-/
import Canon.Lemmas.SpineCalculus.QuasiRegular.Numberings
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ChainInvariance
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.RankedLocality
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ToTetComplex

/-!
# The scalar state sum along chains of H-moves

With an orientation every H-triangulation has positive numberings and so complexes of tetrahedra.
A scalar state sum that does not depend on the colouring in its class, and that agrees across
every step for some colourings and ranks, is the same at both ends of a chain, for any numberings
and ranks there.

## Main results

* `SpineCalculus.isHStep_refl`: standing still is a step.
* `SpineCalculus.rankedSum_eq_of_isHMoveConnected`: the sum along a chain.
-/

open TuraevViro
open scoped Manifold

universe w₁ w v

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M]

/-- The identity is a step from an H-triangulation to itself. -/
theorem isHStep_refl {L : Set M} {L' : Set M} (h : Knot.AmbientIsotopic L L')
    (H : HTriangulation M L') : IsHStep L ⟨L', H⟩ ⟨L', H⟩ := by
  refine ⟨⟨h, h⟩, Or.inl ⟨fun _ => Homeomorph.refl M, Equiv.refl _, 1, continuous_snd, rfl,
    fun t p p' hp => ?_, fun t s s' hs => ?_⟩⟩
  · rw [Subtype.ext (funext hp) (a1 := p') (a2 := p)]
    rfl
  · rw [Subtype.ext (hs.trans (Finset.image_id)) (a1 := s') (a2 := s)]
    rfl

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  (o : Manifold.Orientation (𝓡 3) M) {G : Type w₁} [AddCommGroup G] {X : Set G} {k : Type w}
  [Field k] {Λ : Type v} [DecidableEq Λ] (S : SymbolSystem G X k Λ)

/-- **The state sum along a chain of H-moves.** If the scalar sum of a rank free system depends
only on the class of an admissible colouring and agrees across each step for some colourings and
ranks, then it has one value at both ends of a chain, for all numberings and ranks. -/
theorem rankedSum_eq_of_isHMoveConnected (hS : S.IsRankFree) (φ : FirstCohomologyClass M G)
    {L : Set M}
    (hgauge : ∀ {L' : Set M} (H : HTriangulation M L') (π : H.tri.Tet → Equiv.Perm (Fin 4))
      (hπ : H.tri.IsPositiveNumbering o π) (rk : (toTetComplex H hπ).Vertex ↪ ℕ)
      (Φ Φ' : H.Colouring G), Φ.IsAdmissible X → Φ'.IsAdmissible X →
        Φ.Represents φ → Φ'.Represents φ →
          (toTetComplex H hπ).rankedSum rk S (toColouring H Φ hπ) =
            (toTetComplex H hπ).rankedSum rk S (toColouring H Φ' hπ))
    (hstep : ∀ Y Z : Σ L' : Set M, HTriangulation M L', IsHStep L Y Z →
      ∀ (π : Y.2.tri.Tet → Equiv.Perm (Fin 4)) (hπ : Y.2.tri.IsPositiveNumbering o π)
        (π' : Z.2.tri.Tet → Equiv.Perm (Fin 4)) (hπ' : Z.2.tri.IsPositiveNumbering o π'),
        ∃ (Φ : Y.2.Colouring G) (Φ' : Z.2.Colouring G) (rk : (toTetComplex Y.2 hπ).Vertex ↪ ℕ)
          (rk' : (toTetComplex Z.2 hπ').Vertex ↪ ℕ), Φ.IsAdmissible X ∧ Φ'.IsAdmissible X ∧
          Φ.Represents φ ∧ Φ'.Represents φ ∧
          (toTetComplex Y.2 hπ).rankedSum rk S (toColouring Y.2 Φ hπ) =
            (toTetComplex Z.2 hπ').rankedSum rk' S (toColouring Z.2 Φ' hπ'))
    {L₁ L₂ : Set M} {H₁ : HTriangulation M L₁} {H₂ : HTriangulation M L₂}
    (h : IsHMoveConnected L H₁ H₂) {Φ₁ : H₁.Colouring G} {Φ₂ : H₂.Colouring G}
    (h₁ : Φ₁.IsAdmissible X) (h₂ : Φ₂.IsAdmissible X) (r₁ : Φ₁.Represents φ)
    (r₂ : Φ₂.Represents φ) {π₁ : H₁.tri.Tet → Equiv.Perm (Fin 4)}
    (hπ₁ : H₁.tri.IsPositiveNumbering o π₁) {π₂ : H₂.tri.Tet → Equiv.Perm (Fin 4)}
    (hπ₂ : H₂.tri.IsPositiveNumbering o π₂) (rk₁ : (toTetComplex H₁ hπ₁).Vertex ↪ ℕ)
    (rk₂ : (toTetComplex H₂ hπ₂).Vertex ↪ ℕ) :
    (toTetComplex H₁ hπ₁).rankedSum rk₁ S (toColouring H₁ Φ₁ hπ₁) =
      (toTetComplex H₂ hπ₂).rankedSum rk₂ S (toColouring H₂ Φ₂ hπ₂) := by
  classical
  have hpos : ∀ {L' : Set M} (H : HTriangulation M L'), ∃ π, H.tri.IsPositiveNumbering o π :=
    fun H => exists_isPositiveNumbering H.quasiRegular
  choose π hπ using @hpos
  let rk : ∀ (L' : Set M) (H : HTriangulation M L'), (toTetComplex H (hπ H)).Vertex ↪ ℕ :=
    fun _ _ => (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  -- the step lemma across no move changes numbering and rank
  have hself : ∀ {L' : Set M} (_ : Knot.AmbientIsotopic L L') (H : HTriangulation M L')
      (Φ : H.Colouring G), Φ.IsAdmissible X → Φ.Represents φ →
      ∀ {π' : H.tri.Tet → Equiv.Perm (Fin 4)} (hπ' : H.tri.IsPositiveNumbering o π')
        (rk' : (toTetComplex H hπ').Vertex ↪ ℕ),
      (toTetComplex H hπ').rankedSum rk' S (toColouring H Φ hπ') =
        (toTetComplex H (hπ H)).rankedSum (rk _ H) S (toColouring H Φ (hπ H)) := by
    intro L' hL H Φ ha hr π' hπ' rk'
    obtain ⟨Ψ, Ψ', r, r', hb, hb', hs, hs', heq⟩ :=
      hstep _ _ (isHStep_refl hL H) π' hπ' (π H) (hπ H)
    rw [hgauge H π' hπ' rk' Φ Ψ ha hb hr hs, hgauge H (π H) (hπ H) _ Φ Ψ' ha hb' hr hs',
      hS _ _ (toColouring_isAdmissible H Ψ hπ' hb) rk' r,
      hS _ _ (toColouring_isAdmissible H Ψ' (hπ H) hb') _ r', heq]
  rw [hself h.1.1 H₁ Φ₁ h₁ r₁ hπ₁ rk₁, hself h.1.2 H₂ Φ₂ h₂ r₂ hπ₂ rk₂]
  refine eq_of_isHMoveConnected
    (fun H Φ => (toTetComplex H (hπ H)).rankedSum (rk _ H) S (toColouring H Φ (hπ H))) φ
    (fun H Φ Φ' _ ha ha' hr hr' => hgauge H _ _ _ Φ Φ' ha ha' hr hr')
    (fun Y Z hYZ => ?_) h h₁ h₂ r₁ r₂
  obtain ⟨Φ, Φ', r, r', ha, ha', hr, hr', heq⟩ := hstep Y Z hYZ _ (hπ Y.2) _ (hπ Z.2)
  exact ⟨Φ, Φ', ha, ha', hr, hr', by
    rw [hS _ _ (toColouring_isAdmissible Y.2 Φ (hπ Y.2) ha) _ r,
      hS _ _ (toColouring_isAdmissible Z.2 Φ' (hπ Z.2) ha') _ r', heq]⟩

end SpineCalculus
