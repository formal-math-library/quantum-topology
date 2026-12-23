/-
The pairs of triangulations are kept by all changes.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.FillingGlued
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.PatternInvariance
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.StarMove
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.Transport
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Moves.Triangulation
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.GluedValue
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.MoveStar
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Relative.Uniqueness
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.RelativeEnds
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.ValueCongr

/-!
# The pairs of a triangulation

The pairs of triangulations are kept by the moves of four patterns and so by all changes of
triangulation and order. Every glued system whose free faces triangulate the ends becomes a
triangulation by moves that keep its pairs. So these depend only on the triangulations of the ends.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.triangulationPairs`: the pairs of a triangulation with signs.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.isChangeInvariant_triangulationPairs`: the invariance.
* `FurtherTheorems.GeneralisedOrbifolds.strandPairs_eq_of_freeFaces`: the pairs of glued systems.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR Function Set
open DefectTQFT DefectTQFT.TetraSystem DefectTQFT.MoveBall FieldTheoryResults.Orbifold
open DefectTQFT.SpecialOrbifoldDatum
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Pairs

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RightRigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory

variable (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) r')
  {S S' : DecoratedSurface D.CrossingObject} (V : BordismB S.surface S'.surface) (n : ℤ)

/-- **The pairs of a triangulation** whose signs make up the orientation. -/
def triangulationPairs (T : TriangulationB V.carrier) (ε : T.Simplex 3 → ℤˣ) :
    Set ((Z.obj (strandSurface D S) ⟶ Z.obj (strandSurface D S')) × (Z'.obj S ⟶ Z'.obj S')) :=
  {p | ∃ hε : Manifold.IsFundamentalCycle V.orientation (T.signedChain ε),
    p ∈ strandPairs Z Z' n (ofTriangulation T ε hε.2.1)}

variable {V}

theorem triangulationPairs_eq {T : TriangulationB V.carrier} {ε : T.Simplex 3 → ℤˣ}
    (hε : Manifold.IsFundamentalCycle V.orientation (T.signedChain ε)) :
    triangulationPairs Z Z' V n T ε = strandPairs Z Z' n (ofTriangulation T ε hε.2.1) :=
  Set.ext fun _ => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hε, h⟩⟩

/-- **The pairs depend on the order only on the edges** and are kept by homeomorphisms that fix the
boundary. -/
theorem isRenumberingInvariant_triangulationPairs :
    IsRenumberingInvariant V.orientation
      fun T ε (_ : Fin T.numVertices → Fin T.numVertices → PUnit.{1}) =>
        triangulationPairs Z Z' V n T ε where
  congr p q ε η _ _ hf hco hord hε hη hpush _ _ := by
    obtain ⟨f, hfn, hfs⟩ := exists_simplexEquiv hf hco hord
    rw [triangulationPairs_eq Z Z' n hε, triangulationPairs_eq Z Z' n hη]
    exact strandPairs_of_isReindex Z Z' n (isReindex_countEquiv (hfn 3) (hfs 3) hpush)
  homeo T e ε _ hfix hε hε' := by
    rw [triangulationPairs_eq Z Z' n hε, triangulationPairs_eq Z Z' n hε']
    exact strandPairs_map Z Z' n (T := ofTriangulation T ε hε.2.1) e
      ((image_congr hfix).trans (image_id' _)) hfix

end Pairs

section Moves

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

include hr hr' in
/-- **A pattern of two or three tetrahedra whose balls have strands keeps the pairs.** -/
theorem keepsPattern_triangulationPairs {P : Finset (Fin 5)} (hP : 2 ≤ P.card) (hPc : 2 ≤ Pᶜ.card)
    (hball : ∀ σ, HasStrandBall D hθ.1.2 hθ'.1.2 σ P) :
    KeepsPattern V.orientation (fun T ε (_ : Fin T.numVertices → Fin T.numVertices → PUnit.{1}) =>
      triangulationPairs Z Z' V n T ε) P := by
  intro p q A Q v ε ε' _ _ hex hadm hAQ hPQ hp hq _ hbd hε hε' hag _ _ _
  obtain ⟨σ, hσp, hσq⟩ := hex.exists_star_signs hadm hbd hε hε' hAQ
  obtain ⟨B, hB⟩ := hball σ
  obtain ⟨DA⟩ := hB.nonempty_picture
  obtain ⟨e, he, m, R, hfix, hR, hor⟩ := exists_copies_move hex hadm hbd hε hε' hag hAQ hPQ hp hq
    (fun s l _ hs => hσp s l hs) (fun s l _ hs => hσq s l hs) B DA
  have hglue : ∀ i, (R.system i).IsGlued := fun i => by
    rw [hR]
    cases i
    · exact FieldTheoryResults.RimSystem.isGlued_ofTriangulation ε hε.2.1
    · exact fun x x' h => FieldTheoryResults.RimSystem.isGlued_ofTriangulation ε' hε'.2.1 x x' (e.injective h)
  have key := strandPairs_copies hθ hr hθ' hr' Z Z' (n := n) hP hPc (i₀ := false) hB R
    (fun i => by rw [hR]; cases i; exacts [SurgeryHQFT.isOriented_ofTriangulation hε, hor]) hglue
  rw [hR, hR] at key
  exact (triangulationPairs_eq Z Z' n hε').trans ((strandPairs_map Z Z' n e he hfix).symm.trans
    (key.trans (triangulationPairs_eq Z Z' n hε).symm))

include hr hr' in
/-- **A new last vertex keeps the pairs.** -/
theorem keepsPattern_triangulationPairs_new
    (hball : ∀ σ, HasStrandBall D hθ.1.2 hθ'.1.2 σ {1, 4})
    (hpillow : ∀ σ, HasStrandPillow D σ) :
    KeepsPattern V.orientation (fun T ε (_ : Fin T.numVertices → Fin T.numVertices → PUnit.{1}) =>
      triangulationPairs Z Z' V n T ε) {4} := by
  intro p q A Q v ε ε' _ _ hex hadm hAQ hPQ hop hoq _ hbd hε hε' hag _ _ _
  have hQ : Q = {v 4} := by rw [← hPQ, Finset.map_singleton]
  obtain ⟨hA, sp, sq, σ₀, hsp, hsq, hσp, hσq⟩ :=
    exists_new_simplices hex hadm hAQ hQ hop hoq hbd hε hε'
  let num := Fintype.equivFin (p.T.Simplex 3)
  let numq := Fintype.equivFin (q.T.Simplex 3)
  have hor := SurgeryHQFT.isOriented_ofTriangulation hε
  obtain ⟨T', star, other, hstar, hor'⟩ := exists_isStar hor (num sp)
  obtain ⟨σ, hre, -⟩ := exists_reindex_new hex hadm hAQ hA hQ
    (T := ofTriangulation p.T ε hε.2.1) (Tq := ofTriangulation q.T ε' hε'.2.1) (T' := T') num numq
    (fun s y => DFunLike.congr_fun
      (congrArg TriangulationB.Simplex.toSingular (num.symm_apply_apply s)) y)
    (fun s y => DFunLike.congr_fun
      (congrArg TriangulationB.Simplex.toSingular (numq.symm_apply_apply s)) y)
    (fun s => congrArg (fun s => ε s == -1) (num.symm_apply_apply s))
    (fun s => congrArg (fun s => ε' s == -1) (numq.symm_apply_apply s)) hag hsp hsq hσp hσq
    hstar.mem_or_mem hstar.star_ne_other hstar.cell_star hstar.positive_star hstar.cell_other
    hstar.positive_other
  obtain ⟨new, outside, h⟩ := IsStar.exists_isCentreExchange
    (T := ofTriangulation p.T ε hε.2.1) (old := fun _ => num sp) hstar
  have hglue := FieldTheoryResults.RimSystem.isGlued_ofTriangulation ε hε.2.1
  refine (triangulationPairs_eq Z Z' n hε').trans
    (Eq.trans ?_ (triangulationPairs_eq Z Z' n hε).symm)
  rw [strandPairs_of_isReindex Z Z' n hre]
  exact strandPairs_star hθ hr hθ' hr' Z Z' (hball _) (hpillow _) hor hor' h hglue
    (h.isGlued hglue)

variable (hball₁₄ : ∀ σ, HasStrandBall D hθ.1.2 hθ'.1.2 σ {1, 4})
  (hball₀₁ : ∀ σ, HasStrandBall D hθ.1.2 hθ'.1.2 σ {0, 1})
  (hball₃₄ : ∀ σ, HasStrandBall D hθ.1.2 hθ'.1.2 σ {3, 4})
  (hpillow : ∀ σ, HasStrandPillow D σ)

include hr hr' hball₁₄ hball₀₁ hball₃₄ hpillow in
/-- **All changes of triangulation and order keep the pairs.** -/
theorem isChangeInvariant_triangulationPairs :
    IsChangeInvariant (d := 2) V.orientation
      fun T ε (_ : Fin T.numVertices → Fin T.numVertices → PUnit.{1}) =>
        triangulationPairs Z Z' V n T ε :=
  (isRenumberingInvariant_triangulationPairs Z Z' n).isChangeInvariant
    (keepsPattern_triangulationPairs_new hθ hr hθ' hr' Z Z' n hball₁₄ hpillow)
    (keepsPattern_triangulationPairs hθ hr hθ' hr' Z Z' n (by decide) (by decide) hball₀₁)
    (keepsPattern_triangulationPairs hθ hr hθ' hr' Z Z' n (by decide) (by decide) hball₁₄)
    (keepsPattern_triangulationPairs hθ hr hθ' hr' Z Z' n (by decide) (by decide) hball₃₄)

include hr hr' hball₁₄ hball₀₁ hball₃₄ hpillow in
/-- **The pairs of a glued system whose free faces triangulate the ends depend only on these.** -/
theorem strandPairs_eq_of_freeFaces {τ : OrderedTriangulation S.surface}
    {τ' : OrderedTriangulation S'.surface}
    {T T' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    (hor : T.IsOriented V.orientation) (hor' : T'.IsOriented V.orientation) (hglue : T.IsGlued)
    (hglue' : T'.IsGlued) (hF : freeFaces T = endFaces V τ τ')
    (hF' : freeFaces T' = endFaces V τ τ') : strandPairs Z Z' n T = strandPairs Z Z' n T' := by
  obtain ⟨t, -⟩ := exists_bordismTriangulation V τ τ'
  suffices key : ∀ T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier),
      T.IsOriented V.orientation → T.IsGlued → freeFaces T = endFaces V τ τ' →
        strandPairs Z Z' n T = triangulationPairs Z Z' V n t.toTriangulation t.sign from
    (key T hor hglue hF).trans (key T' hor' hglue' hF').symm
  intro T hor hglue hF
  obtain ⟨T', R, σ, ⟨hor', -, hG, hF'⟩, hσ, hcover, hfull, hord⟩ := exists_triangulation_rel
    (Φ := HasPairs Z Z' n (strandPairs Z Z' n T) (freeFaces T)) (T := T) (o := endOrder V τ τ')
    (hF ▸ isSimplicialRim_endFaces V τ τ') (fun _ h => h.2.2.2) (fun _ h => h.2.1)
    (fun _ h₁ h₂ => hasMove_hasPairs hθ hr hθ' hr' Z Z' n _ _ hball₁₄ hpillow hball₀₁ hball₃₄ h₁ h₂)
    ⟨hor, hglue, rfl, rfl⟩
  obtain ⟨ι₀, ι₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -⟩ :=
    exists_fullEnds hσ hcover (hF'.trans hF) hfull hord
  obtain ⟨hε, hre⟩ := isReindex_ofTriangulation hor' hσ
  rw [← hG, ← strandPairs_of_isReindex Z Z' n hre, ← triangulationPairs_eq Z Z' n hε]
  exact eq_of_isChangeInvariant_topological
    (isChangeInvariant_triangulationPairs hθ hr hθ' hr' Z Z' n hball₁₄ hball₀₁ hball₃₄ hpillow)
    t (fun _ _ => PUnit.unit) hε h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ fun _ _ => PUnit.unit

end Moves

end FurtherTheorems.GeneralisedOrbifolds

end
