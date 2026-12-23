/-
Continuation maps keep the absolute degrees of torsion generators.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Degrees.Shifts
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.MovedTransport
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.TorsionProducts

/-!
# The degrees of continuation maps

The complex of torsion generators of a diagram with one path is graded by their absolute degrees,
and the identifications of the complexes of two paths keep these.

## Main definitions

* `FurtherProofs.FloerNaturality.levelDegrees`: the degrees of generators at all levels.
* `FurtherProofs.FloerNaturality.pathDegrees`: the absolute degrees.

## Main results

* `FurtherProofs.FloerNaturality.isGraded_pathDegrees`: the complexes are graded.
* `FurtherProofs.FloerNaturality.hasShift_pathIso`,
  `FurtherProofs.FloerNaturality.hasShift_transport`: the identifications.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.VariableComplex (ofCoefficients)
open FloerTheory.AbsoluteGrading
open FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
open FloerAnalysis.FlavourLevels (IsClassClosed restrictCoeff)
open FloerAnalysis.SymFamily (symmetricMap)
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

section Levels

variable {G G' : Type} {L : Set ℤ} (δ : G → ℚ) (a : G → G → ℤ → ZMod 2) (L)

/-- The degrees of generators at all levels. -/
def levelDegrees : Degrees (ofCoefficients a L) where
  Index := G × L
  basis := .ofRepr (.refl _ _)
  degree p := δ p.1 + 2 * ((p.2 : ℤ) : ℚ)

variable {δ a L} {δ' : G' → ℚ} {b : G' → G' → ℤ → ZMod 2} {r : ℚ}

/-- Coefficients that shift the degrees. -/
theorem shifts_levelMap {c : G → G' → ℤ → ZMod 2}
    (h : ShiftsDegrees (fun x => δ x + r) δ' c) :
    (levelDegrees δ a L).Shifts (levelDegrees δ' b L) r (levelMap c L) := by
  intro p q hq
  obtain ⟨p', hp, hc⟩ := exists_mem_support_of_levelMap_ne_zero (v := Finsupp.single p 1) hq
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hp)
  have := h _ _ _ hc
  push_cast at this
  show δ' q.1 + _ = δ p'.1 + _ + r
  linarith

/-- The degrees of generators at all levels make the complex a graded one. -/
theorem isGraded_levelDegrees (h : ShiftsDegrees (fun x => δ x + -1) δ a) :
    (levelDegrees δ a L).IsGraded where
  variableMap := by
    have key : ∀ p q : G × L, lowerLevel (ZMod 2) G L (Finsupp.single p 1) q ≠ 0 →
        δ q.1 + 2 * ((q.2 : ℤ) : ℚ) = δ p.1 + 2 * ((p.2 : ℤ) : ℚ) + -2 := fun p q hq => by
      rw [lowerLevel, Finsupp.linearCombination_single, one_smul] at hq
      split_ifs at hq with h0
      · obtain rfl := (Finsupp.single_apply_ne_zero.1 hq).1
        push_cast
        ring
      · exact absurd rfl hq
    exact key
  differential := shifts_levelMap (b := a) h

end Levels

section Paths

variable {Ms : GradingModels} {D : PointedDiagram} {m : Fin D.k} {f : Flavour}
  {S : Set D.Generator} {X : MarkedSurface D.Surface}

/-- A class on a marked surface determines the difference of the absolute degrees. -/
theorem modelDegree_sub_of_class (h : IsGradingFamily Ms) (hk : D.k = 1) {x y : D.Generator}
    (hx : IsTorsionAt D x) (φ : Degeneration.Cls (markedDiagram D X).lower (markedDiagram D X).upper
      (markedGenerator D X x) (markedGenerator D X y)) {μ n : ℤ}
    (hμ : IsMaslovIndex (range ∘ (markedDiagram D X).lower) (range ∘ (markedDiagram D X).upper) φ μ)
    (hn : IsClassMultiplicity (range ∘ (markedDiagram D X).lower)
      (range ∘ (markedDiagram D X).upper) ((markedDiagram D X).w m) φ n) :
    modelDegree Ms D x - modelDegree Ms D y = ((μ - 2 * n : ℤ) : ℚ) := by
  obtain ⟨φ, rfl⟩ := (D.pushClass X.map X.isOrientationPreservingOn x.1 y.1).surjective φ
  exact (isMoveDegree_modelDegree h).classes D hk x y _ hx (hasDegreeDifference_of_class hk m φ
    ((D.isMaslovIndex_pushClass_iff X.map X.isOrientationPreservingOn x y φ μ).1 hμ)
    ((D.isClassMultiplicity_pushClass_iff X.map X.isOrientationPreservingOn x.1 y.1 φ _ n).1 hn))

variable (Ms m f S X) in
/-- The absolute degrees of the generators of a path. -/
abbrev pathDegrees (P : (markedDiagram D X).target.Path D.d) : Degrees (lowComplex m f S X P) :=
  levelDegrees (fun x : S => modelDegree Ms D x.1) (markedCount m S X P) f.levels

variable (h : IsGradingFamily Ms) (hk : D.k = 1) (hS : ∀ x ∈ S, IsTorsionAt D x)
include h hk hS

/-- The complex of a path is graded by the absolute degrees. -/
theorem isGraded_pathDegrees (P : (markedDiagram D X).target.Path D.d) :
    (pathDegrees Ms m f S X P).IsGraded :=
  isGraded_levelDegrees fun x y n hn => by
    simp only [markedCount, levelCount] at hn
    split_ifs at hn with h0
    · exact absurd rfl hn
    obtain ⟨φ, hμ, ⟨-, hφ⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hn
    have := modelDegree_sub_of_class h hk (hS x.1 x.2) φ hμ ((hφ n).2 rfl)
    push_cast at this
    linarith

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Continuation maps** keep the absolute degrees. -/
theorem hasShift_pathIso (hd : IsDiscSetting D f S) (r q : PathDatum S X) :
    (pathDegrees Ms m f S X r.2.1).HasShift (pathDegrees Ms m f S X q.2.1) 0
      (pathIso m f hk hd r q).hom := by
  have key : ∀ {r q : PathDatum S X} (A : AnalyticData D), (markedData X A).IsPath r.2.1 →
      (markedData X A).IsPath q.2.1 → (pathDegrees Ms m f S X r.2.1).HasShift
        (pathDegrees Ms m f S X q.2.1) 0 (pathIso m f hk hd r q).hom := by
    intro r q A hr hq
    obtain ⟨K, hK⟩ := LowPath.exists_joining ⟨r.2.1, hr, r.2.2.2⟩ ⟨q.2.1, hq, q.2.2.2⟩
    refine ⟨_, _, shifts_levelMap fun x y n hn => ?_, pathIso_hom_eq hK⟩
    obtain ⟨u, φ, hμ, hn, -⟩ := nonempty_of_ncard_ne_zero fun h0 => hn (by
      show ((ncard _ : ℕ) : ZMod 2) = 0
      rw [h0, Nat.cast_zero])
    have := modelDegree_sub_of_class h hk (hS x.1 x.2) φ ((hμ 0).2 rfl) ((hn n).2 rfl)
    push_cast at this
    linarith
  obtain ⟨K, hK, h₁, h₂, -⟩ := exists_common S X r.1 q.1 q.1
  let p : PathDatum S X := ⟨r.1, K, h₁, hK⟩
  rw [← pathIso_trans m f hk hd r p q, ← add_zero (0 : ℚ)]
  exact (key (r := r) (q := p) r.1 r.2.2.1 h₁).comp (key (r := p) (q := q) q.1 h₂ q.2.2.1)

/-- **The identifications of all paths** keep the absolute degrees. -/
theorem hasShift_transport (hc : IsClassClosed D S) (hord : HasDomainOrder D S)
    {Y : MarkedSurface D.Surface} (r : PathDatum S X) (q : PathDatum S Y) :
    (pathDegrees Ms m f S X r.2.1).HasShift (pathDegrees Ms m f S Y q.2.1) 0
      (transport m f hk hc hord r q).hom := by
  have hg := fun {X : MarkedSurface D.Surface} P =>
    isGraded_pathDegrees (m := m) (f := f) (X := X) h hk hS P
  refine pathDatum_induction hk hc hord (R := fun {X Y} r q => (pathDegrees Ms m f S X
    r.2.1).HasShift (pathDegrees Ms m f S Y q.2.1) 0 (transport m f hk hc hord r q).hom)
    (fun {X Y r q} e => ?_) (fun {X Y Z r q p} e e' => ?_) (fun {X} r q => ?_) (fun {c r} hr => ?_)
    r q
  · rw [← transport_symm m f hk hc hord r q]
    refine .of_epi (φ := (transport m f hk hc hord r q).hom) (hg _) (hg _) (hg _) e ?_
    rw [Iso.symm_hom, Iso.hom_inv_id, add_zero]
    exact Degrees.hasShift_id _
  · rw [← transport_trans m f hk hc hord r q p, ← add_zero (0 : ℚ)]
    exact e.comp e'
  · rw [transport_eq_pathIso]
    exact hasShift_pathIso h hk hS _ r q
  · obtain ⟨h₀, e⟩ := transport_eq_homMk_id m f hk hc hord hr 0 1
    refine ⟨_, h₀, fun p q hq => ?_, e⟩
    have : Finsupp.single p (1 : ZMod 2) q ≠ 0 := hq
    rw [(Finsupp.single_apply_ne_zero.1 this).1, add_zero]
    rfl

end Paths

end FurtherProofs.FloerNaturality
