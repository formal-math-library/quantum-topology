/-
Subdivisions of tetrahedra move glued systems.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Chain
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Subdivision.Unstar
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.Balls
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.Star

/-!
# Subdivisions of tetrahedra move glued systems

A tetrahedron of a glued system can be subdivided at its centre, and four tetrahedra around a vertex
can give way to one. With the balls of three patterns these are all moves that subdivide a system
relative to its free faces.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.hasMove_star`,
  `FurtherTheorems.GeneralisedOrbifolds.hasMove_centre`: the subdivision and its inverse.
* `FurtherTheorems.GeneralisedOrbifolds.hasMove_hasPairs`: the moves that keep the pairs.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.MoveBall FieldTheoryResults.Orbifold
open DefectTQFT.SpecialOrbifoldDatum
open DefectTQFT.ModelBall (point toCentre)
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Systems

variable {W : Type} [TopologicalSpace W] {B : Set W} {T T' : TetraSystem W B}

/-- The subdivision of a tetrahedron of a glued system is glued. -/
theorem IsCentreExchange.isGlued {old : Fin 5 → Fin T.card} {new : Fin 5 → Fin T'.card}
    {outside : Fin T.card → Fin T'.card} (h : IsCentreExchange T T' old new outside)
    (hglue : T.IsGlued) : T'.IsGlued := by
  refine h.replacement.isGlued ⟨?_, fun p hp q hq hne => ?_⟩ hglue
  · rw [Finset.coe_singleton]
    exact injOn_singleton _ _
  · exact absurd ((Finset.mem_singleton.1 hp).trans (Finset.mem_singleton.1 hq).symm) hne

/-- **The subdivision is an exchange.** -/
theorem IsStar.exists_isCentreExchange {old : Fin 5 → Fin T.card} {star : Fin 4 ↪ Fin T'.card}
    {other : {t : Fin T.card // t ≠ old 4} ↪ Fin T'.card} (h : IsStar T T' (old 4) star other) :
    ∃ (new : Fin 5 → Fin T'.card) (outside : Fin T.card → Fin T'.card),
      IsCentreExchange T T' old new outside := by
  classical
  obtain ⟨hcov, hne, hcs, hps, hco, hpo⟩ := h
  let new : Fin 5 → Fin T'.card := fun q => star (Fin.lastCases (0 : Fin 4) id q)
  have hnew : ∀ i : Fin 4, new i.castSucc = star i := fun i => by simp [new]
  let outside : Fin T.card → Fin T'.card := fun t =>
    if h : t = old 4 then star 0 else other ⟨t, h⟩
  have hout : ∀ t (h : t ≠ old 4), outside t = other ⟨t, h⟩ := fun t h => by simp [outside, h]
  have himg : old '' ↑({4} : Finset (Fin 5)) = {old 4} := by simp
  have hcast : ∀ q : Fin 5, q ≠ 4 → ∃ i : Fin 4, i.castSucc = q := by decide
  have himg' : new '' ↑({4} : Finset (Fin 5))ᶜ = range star := by
    ext t
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨i, rfl⟩ := hcast q (by simpa using hq)
      exact ⟨i, (hnew i).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i.castSucc, by simpa using Fin.castSucc_ne_last i, hnew i⟩
  have hnewcell : ∀ q ∉ ({4} : Finset (Fin 5)), ∀ y,
      T'.cell (new q) y = T.cell (old 4) (centredCoord q y) := fun q hq y => by
    obtain ⟨i, rfl⟩ := hcast q (by simpa using hq)
    rw [hnew, hcs]
  have hside' : IsPlainSide centredCoord (T.cell (old 4)) openTetra T' {4}ᶜ new :=
    isPlainSide_centred (old 4) (fun q hq => hnewcell q (Finset.mem_compl.1 hq)) fun t ht => by
      obtain ⟨s, rfl⟩ := (hcov t).resolve_left (himg' ▸ ht)
      exact ⟨s.1, s.2, hco s⟩
  refine ⟨new, outside, ⟨⟨(isPlainSide_tetra old).cell_eq, hnewcell,
    fun p q y y' e => congrArg toCentre e,
    fun p hp q hq => hside'.point_eq p (Finset.mem_compl.2 hp) q (Finset.mem_compl.2 hq),
    fun p hp y => ?_, fun q hq y => ?_, fun t ht => ?_, ?_, ?_⟩,
    fun i => by rw [hnew]; exact hps i, fun t ht => by rw [hout t ht]; exact hpo _⟩⟩
  · obtain rfl := Finset.mem_singleton.1 hp
    obtain ⟨j, z, hz⟩ := ModelBall.exists_point_toCentre y
    exact ⟨j.castSucc, by simpa using Fin.castSucc_ne_last j, z,
      hz.trans (ModelBall.toCentre_point_last y).symm⟩
  · exact ⟨4, Finset.mem_singleton_self 4, centredCoord q y, ModelBall.toCentre_point_last _⟩
  · rw [himg, Set.mem_singleton_iff] at ht
    rw [hout t ht, hco]
  · intro q hq q' hq' e
    obtain ⟨i, rfl⟩ := hcast q (by simpa using hq)
    obtain ⟨j, rfl⟩ := hcast q' (by simpa using hq')
    rw [hnew, hnew] at e
    rw [star.injective e]
  · rw [himg, himg']
    refine ⟨fun t ht ⟨i, hi⟩ => ?_, fun t ht t' ht' e => ?_, fun t ht => ?_⟩
    · rw [hout t ht] at hi
      exact hne i _ hi
    · rw [hout t ht, hout t' ht'] at e
      exact congrArg Subtype.val (other.injective e)
    · obtain ⟨s, rfl⟩ := (hcov t).resolve_left ht
      exact ⟨s.1, s.2, hout s.1 s.2⟩

end Systems

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

variable (hθ : IsModular k θ) (hr : r ^ 2 = premodularDim k θ)
  (hθ' : IsModular k (orbifoldTwist D)) (hr' : r' ^ 2 = premodularDim k (orbifoldTwist D))
  (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) r')
  {S S' : DecoratedSurface D.CrossingObject} {V : BordismB S.surface S'.surface} (n : ℤ)
  (G : Set ((Z.obj (strandSurface D S) ⟶ Z.obj (strandSurface D S')) × (Z'.obj S ⟶ Z'.obj S')))
  (F : Set (stdSimplex ℝ (Fin 3) → V.carrier))
  (hball : ∀ σ, HasStrandBall D hθ.1.2 hθ'.1.2 σ {1, 4})
  (hpillow : ∀ σ, HasStrandPillow D σ)

include hr hr' hball hpillow in
/-- **The subdivision of a tetrahedron moves glued systems** and keeps their pairs. -/
theorem hasMove_star : HasMove (HasPairs (V := V) Z Z' n G F) {4} := by
  rintro T old hpat ⟨hor, hglue, hG, hF⟩
  obtain ⟨T', star, other, hstar, hor'⟩ := exists_isStar hor (old 4)
  obtain ⟨new, outside, h⟩ := hstar.exists_isCentreExchange
  exact ⟨T', new, outside, h.replacement.exchange, hor', h.isGlued hglue,
    (strandPairs_star hθ hr hθ' hr' Z Z' (hball _) (hpillow _) hor hor' h hglue
      (h.isGlued hglue)).trans hG,
    (freeFaces_replacement h.replacement hpat).trans hF⟩

include hr hr' hball hpillow in
/-- **Four tetrahedra around a centre give way to one**, with the same pairs. -/
theorem hasMove_centre : HasMove (HasPairs (V := V) Z Z' n G F) {4}ᶜ := by
  rintro T old hpat ⟨hor, hglue, hG, hF⟩
  obtain ⟨T', new, outside, hrep, hpos, hsign⟩ := exists_unstarSystem hpat hglue
    fun u hu y hy => notMem_boundary_of_injOn_simplex u hu hy
  have hglue' : T'.IsGlued := hrep.isGlued hpat hglue
  have hor' : T'.IsOriented V.orientation := hrep.isOriented_unstar hpat hpos hsign hor
  have hside : IsPlainSide centredCoord (T'.cell (new 4)) openTetra T {4}ᶜ old :=
    isPlainSide_centred (new 4) hrep.cell_old fun t ht =>
      ⟨outside t, fun e => hrep.bijOn_outside.mapsTo ht ⟨4, by simp, e.symm⟩,
        (hrep.cell_outside t ht).symm⟩
  obtain ⟨back, hback, hb⟩ := exists_isReplacement_symm hrep hpat.injOn hside.point_eq
  rw [compl_compl] at hback
  have h : IsCentreExchange T' T new old back := ⟨hback, hsign, fun t ht => by
    obtain ⟨s, hs, rfl⟩ := hrep.bijOn_outside.surjOn
      (show t ∈ (new '' ↑({4} : Finset (Fin 5))ᶜᶜ)ᶜ by simpa using ht)
    rw [hb s hs, hpos s hs]⟩
  exact ⟨T', new, outside, hrep.exchange, hor', hglue', (strandPairs_star hθ hr hθ' hr' Z Z'
      (hball _) (hpillow _) hor' hor h hglue' hglue).symm.trans hG,
    (freeFaces_replacement hrep hpat).trans hF⟩

include hr hr' hball hpillow in
/-- **The moves of the subdivisions** keep pairs and free faces. -/
theorem hasMove_hasPairs (hball₀₁ : ∀ σ, HasStrandBall D hθ.1.2 hθ'.1.2 σ {0, 1})
    (hball₃₄ : ∀ σ, HasStrandBall D hθ.1.2 hθ'.1.2 σ {3, 4}) {P : Finset (Fin 5)}
    (hlast : Fin.last 4 ∈ P) (hP : P ⊆ ({2, 3, 4} : Finset (Fin 5))) :
    HasMove (HasPairs (V := V) Z Z' n G F) P := by
  have back : ∀ {P : Finset (Fin 5)}, 2 ≤ P.card → 2 ≤ Pᶜ.card →
      (∀ σ, HasStrandBall D hθ.1.2 hθ'.1.2 σ P) →
        HasMove (HasPairs (V := V) Z Z' n G F) P ∧ HasMove (HasPairs (V := V) Z Z' n G F) Pᶜ :=
    fun {P} hP hPc hball =>
      ⟨hasMove_of_isStrandBall hθ hr hθ' hr' Z Z' n G F hP hPc (i₀ := false) hball,
        hasMove_of_isStrandBall hθ hr hθ' hr' Z Z' n G F hPc (by rwa [compl_compl]) (i₀ := true)
          fun σ => by
            obtain ⟨τ, rfl⟩ : ∃ τ, (!τ) = σ := ⟨!σ, Bool.not_not σ⟩
            obtain ⟨Q, hQ⟩ := hball τ
            refine ⟨Q.swap, ?_⟩
            rw [show sideSet Pᶜ true = P from compl_compl P]
            exact hQ.swap⟩
  have h₄ := hasMove_star hθ hr hθ' hr' Z Z' n G F hball hpillow
  have h₄' := hasMove_centre hθ hr hθ' hr' Z Z' n G F hball hpillow
  obtain ⟨h₀₁, h₂₃₄⟩ := back (P := {0, 1}) (by decide) (by decide) hball₀₁
  obtain ⟨h₁₄, h₀₂₃⟩ := back (P := {1, 4}) (by decide) (by decide) hball
  obtain ⟨h₃₄, h₀₁₂⟩ := back (P := {3, 4}) (by decide) (by decide) hball₃₄
  rw [show ({4}ᶜ : Finset (Fin 5)) = {0, 1, 2, 3} by decide] at h₄'
  rw [show ({0, 1}ᶜ : Finset (Fin 5)) = {2, 3, 4} by decide] at h₂₃₄
  rw [show ({1, 4}ᶜ : Finset (Fin 5)) = {0, 2, 3} by decide] at h₀₂₃
  rw [show ({3, 4}ᶜ : Finset (Fin 5)) = {0, 1, 2} by decide] at h₀₁₂
  have key : ∀ P : Finset (Fin 5), Fin.last 4 ∈ P → P ⊆ ({2, 3, 4} : Finset (Fin 5)) →
      P = {4} ∨ P = {2, 4} ∨ P = {3, 4} ∨ P = {2, 3, 4} := by decide
  rcases key P hlast hP with rfl | rfl | rfl | rfl
  · exact h₄
  · exact HasMove.two_four h₄ h₄' h₀₁ h₁₄ h₃₄ h₀₁₂ h₀₂₃
  · exact h₃₄
  · exact h₂₃₄

end FurtherTheorems.GeneralisedOrbifolds

end
