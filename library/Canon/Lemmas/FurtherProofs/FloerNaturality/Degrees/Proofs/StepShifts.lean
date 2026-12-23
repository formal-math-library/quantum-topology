/-
A surgery there and back shifts the absolute degrees alike.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Degrees.Proofs.SurgeryShifts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.CrossedCuts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.ExchangedCircle

/-!
# The degrees of a surgery there and back

Diffeomorphisms keep the absolute degrees of torsion generators.  When one circle of a handlebody is
exchanged for a dual one, a diffeomorphism of the surface interchanges the two handlebodies, so the
surgery there and the surgery back shift the absolute degrees by the same number.

## Main results

* `FurtherProofs.FloerNaturality.hasShift_moveIso`: diffeomorphisms.
* `FurtherProofs.FloerNaturality.IsCircleExchange.exists_diffeo`: the two handlebodies.
* `FurtherProofs.FloerNaturality.exists_hasShift_forth_back`: the surgeries.
-/

open Set Canon HeegaardFloer FloerAnalysis
open FloerTheory.AbsoluteGrading
open FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open FloerAnalysis.SymFamily (symmetricMap_mk symmetricHomeomorph)
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

section Levels

variable {G G' : Type} {L : Set ℤ} {δ : G → ℚ} {a : G → G → ℤ → ZMod 2} {δ' : G' → ℚ}
  {b : G' → G' → ℤ → ZMod 2}

/-- Relabelled generators of the same degrees. -/
theorem shifts_relabel {e : G ≃ G'} (h : ∀ x, δ' (e x) = δ x) :
    (levelDegrees δ a L).Shifts (levelDegrees δ' b L) 0 (relabel (ZMod 2) L e) := by
  have key : ∀ (p : G × L) (q : G' × L), relabel (ZMod 2) L e (Finsupp.single p 1) q ≠ 0 →
      δ' q.1 + 2 * ((q.2 : ℤ) : ℚ) = δ p.1 + 2 * ((p.2 : ℤ) : ℚ) + 0 := fun p q hq => by
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single] at hq
    rw [(Finsupp.single_apply_ne_zero.1 hq).1, add_zero]
    exact congrArg (· + _) (h p.1)
  exact key

end Levels

section Motions

variable {Ms : GradingModels} (h : IsGradingFamily Ms) {E : PointedDiagram} {X : SurfaceMotion E}
  {m : Fin E.k} {f : Flavour} {S S' : TupleSystem E}
  {Q Q' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ a₀' b₀' : CircleFamily E} [Fact (1 ≤ (3 : ℝ≥0∞))] (hk : E.k = 1)
  (hS : ∀ (v : CircleVertex m f S Q a₀ b₀)
    (x : (withCircles v.isLower v.isUpper v.crosses).Generator), x.1 ∈ S v.lower v.upper →
      IsTorsionAt (withCircles v.isLower v.isUpper v.crosses) x)
  (hS' : ∀ (v : CircleVertex m f S' Q' a₀' b₀')
    (x : (withCircles v.isLower v.isUpper v.crosses).Generator), x.1 ∈ S' v.lower v.upper →
      IsTorsionAt (withCircles v.isLower v.isUpper v.crosses) x)
include h hk hS hS'

/-- **The isomorphism of a diffeomorphism** keeps the absolute degrees. -/
theorem hasShift_moveIso (hX : X.Carries m S Q a₀ b₀ S' Q' a₀' b₀') (hQ : IsSidedClass m S Q)
    (hR : HasReferences m Q a₀ b₀) (hQ' : IsSidedClass m S' Q') (hR' : HasReferences m Q' a₀' b₀')
    (v : CircleVertex m f S Q a₀ b₀) (v' : CircleVertex m f S' Q' a₀' b₀') :
    (v.degrees Ms).HasShift (v'.degrees Ms) 0 (moveIso hX hQ hR hQ' hR' v v').hom := by
  obtain ⟨M, -⟩ := MovedPath.exists_surface_eq hX (v := v) v.surface
  rw [moveIso_eq hX hQ hR hQ' hR' v v' M]
  refine (hasShift_vertexIso h hk hS hQ hR v M.source).conj ⟨_, _, shifts_relabel fun x => ?_, rfl⟩
    (hasShift_vertexIso h hk hS' hQ' hR' (M.target hX) v')
  obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective x.1.1
  exact (isMoveDegree_modelDegree h).diffeomorphism (withCircles v.isLower v.isUpper v.crosses)
    (withCircles (X.isDiagramFamily v.isLower) (X.isDiagramFamily v.isUpper)
      (X.crosses v.isLower v.isUpper v.crosses)) X.map hk ⟨X.isOrientationPreservingOn, rfl, rfl,
        (range_comp ..).symm.trans (congrArg range X.comp_w)⟩ rfl x.1 _ q hq.symm
    ((congrArg (symmetricHomeomorph X.map) hq.symm).trans (symmetricMap_mk X.map q)) (hS v x.1 x.2)

end Motions

open BasedSurface

variable {F : BasedSurface}

/-- **A diffeomorphism interchanges the two handlebodies** of an exchange of one circle. -/
theorem IsCircleExchange.exists_diffeo {X X' : Body F} {γ : SimpleClosedCurve (𝓡 2) F}
    (h : IsCircleExchange X X' γ) {g : ℕ} (hF : Surface.IsOfType F g 0 0) (hg : 1 < g) :
    ∃ k : Diffeo F F, X.map k.loops = X' ∧ X'.map k.loops = X := by
  obtain ⟨K, e, X₀, n, x, -, rfl, rfl⟩ := h.exists_cut hF hg
  obtain ⟨L, c, hL, -⟩ := e.exists_cut
  obtain ⟨θ, hθ⟩ := Cut.exists_isCrossed K L (hL ▸ e.isTransverse) (hL ▸ e.crossing)
  obtain ⟨k, l, hl, hk, he⟩ := Cut.exists_induces_loops e hθ.symm.dual θ
  have h₁ : K.addDual hθ.dual X₀ = K.addDual e X₀ := by
    obtain ⟨_, _, _, _⟩ := e
    obtain rfl : L.curve = _ := hL
    rfl
  refine ⟨k, ?_, ?_⟩
  · rw [Cut.map_addCut hk, hl, hθ.addCut_map, h₁]
  · rw [Cut.map_addDual hk he, hl, ← hθ.symm.addCut_map]
    rw [Subgroup.map_map, θ.loops_symm_comp, Subgroup.map_id]

variable {Ms : GradingModels} (h : IsGradingFamily Ms) {E : PointedDiagram}
  {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {m : Fin E.k} {P Q : BodyPair F} (hk : E.k = 1)
  (hd : F.IsReadOn (E.w m) d) [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour}
include h hk hd

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The complexes of a pair with a torsion class are graded by the absolute degrees. -/
theorem isGraded_pairDegrees (hP : P.IsTorsion) (v : PairVertex d m f P) :
    (v.degrees Ms).IsGraded :=
  isGraded_pathDegrees (D := withCircles v.isLower v.isUpper v.crosses) h hk
    (hP.isTorsionAt hk hd v.isLower v.isUpper v.crosses v.related_lower v.related_upper) _

/-- The isomorphism of a diffeomorphism of the based surface keeps the absolute degrees. -/
theorem hasShift_pairMap (hP : P.IsTorsion) (hQ : Q.IsTorsion) {k : Diffeo F F}
    (hk' : BodyPair.move k P = Q) (v : PairVertex d m f P) (w : PairVertex d m f Q) :
    (v.degrees Ms).HasShift (w.degrees Ms) 0 (pairMap hk hd hk' v w).hom :=
  hasShift_moveIso h hk
    (fun v => hP.isTorsionAt hk hd v.isLower v.isUpper v.crosses v.related_lower v.related_upper)
    (fun v => hQ.isTorsionAt hk hd v.isLower v.isUpper v.crosses v.related_lower v.related_upper)
    _ _ _ _ _ v w

/-- **A surgery there and back** shifts the absolute degrees alike. -/
theorem exists_hasShift_forth_back (h₁ : P.IsUpperSurgery Q) (h₂ : Q.IsUpperSurgery P)
    {γ : SimpleClosedCurve (𝓡 2) F} (hγ : IsCircleExchange P.upper Q.upper γ) {g : ℕ}
    (hF : Surface.IsOfType F g 0 0) (hg : 1 < g) : ∃ r,
      (∀ (v : PairVertex d m f P) (w : PairVertex d m f Q),
        (v.degrees Ms).HasShift (w.degrees Ms) r (upperSurgeryHom hk hd h₁ v w)) ∧
      ∀ (w : PairVertex d m f Q) (v : PairVertex d m f P),
        (w.degrees Ms).HasShift (v.degrees Ms) r (upperSurgeryHom hk hd h₂ w v) := by
  obtain ⟨k, hP, hQ⟩ := hγ.exists_diffeo hF hg
  obtain ⟨r, h₃, h₄⟩ := exists_hasShift_upperSurgeryHom (f := f) h hk hd h₂ (h₁.move k) hP hQ
  refine ⟨r, fun v w => ?_, h₃⟩
  obtain ⟨v', -⟩ := nonempty_pairVertex (P := BodyPair.move k P) hk hd f v.surface
  obtain ⟨w', -⟩ := nonempty_pairVertex (P := BodyPair.move k Q) hk hd f v.surface
  refine .of_mono (isGraded_pairDegrees h hk hd h₁.left v) (isGraded_pairDegrees h hk hd h₁.right w)
    (isGraded_pairDegrees h hk hd (h₁.move k).right w')
    (hasShift_pairMap h hk hd h₁.right (h₁.move k).right rfl w w') ?_
  rw [upperSurgeryHom_comp_pairMap hk hd h₁ (h₁.move k) rfl rfl v w v' w', add_comm]
  exact (hasShift_pairMap h hk hd h₁.left (h₁.move k).left rfl v v').comp (h₄ v' w')

end FurtherProofs.FloerNaturality
