/-
Changes of circles keep the absolute degrees of torsion generators.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Degrees.Proofs.PathShifts
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.CircleSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.TorsionPairs.Proofs.TorsionExchanges

/-!
# The degrees of changes of circles

Triangles with a homogeneous top generator shift the absolute degrees of torsion generators by a
constant.  For changes of circles it is zero.  So the identifications of the complexes of related
families keep the absolute degrees.

## Main results

* `FurtherProofs.FloerNaturality.exists_isTurnRule_shifts`,
  `FurtherProofs.FloerNaturality.exists_isLowTurnRule_shifts`: triangles.
* `FurtherProofs.FloerNaturality.hasShift_vertexIso`: the identifications.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (leftProduct rightProduct)
open FloerTheory.AbsoluteGrading FurtherProofs.InvolutiveCobordism
open FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
open FloerAnalysis.FlavourLevels (restrictCoeff toBlock_apply)
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open FloerAnalysis.SymFamily (symmetricMap_mk symmetricHomeomorph)
open scoped ENNReal Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {Ms : GradingModels} (h : IsGradingFamily Ms)

section Multi

variable {N : ℕ} {M : MultiDiagram N} (hk : M.k = 1) {m : Fin M.k} {f : Flavour}
  {Z : MarkedSurface M.Surface}

section Read

variable {a b a' b' : Fin N} (hab : a ≠ b) (hab' : a' ≠ b') {S : Set (M.Generator a b)}
  {S' : Set (M.Generator a' b')} {r : ℚ} (hS : ∀ x ∈ S, IsTorsionAt (M.pair a b hab) x)
  (hS' : ∀ x ∈ S', IsTorsionAt (M.pair a' b' hab') x)
include hk

/-- The images of torsion generators on a marked surface. -/
theorem image_markedPoint_subset (hS : ∀ x ∈ S, IsTorsionAt (M.pair a b hab) x) :
    markedPoint M Z a b '' S ⊆ torsionGenerators (markedMulti M Z) m a b :=
  (image_mono fun x hx => (isTorsionAt_iff_isTorsionGenerator (E := M.pair a b hab) hk m x).1
    (hS x hx)).trans (image_markedPoint_torsionGenerators m hab Z).le

include h

/-- The absolute degree does not depend on the complex structure. -/
theorem modelDegree_markedPoint {x : M.Generator a b} (hx : IsTorsionAt (M.pair a b hab) x) :
    modelDegree Ms ((markedMulti M Z).pair a b hab) (markedPoint M Z a b x) =
      modelDegree Ms (M.pair a b hab) x := by
  obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective x.1
  exact (isMoveDegree_modelDegree h).diffeomorphism (M.pair a b hab)
    ((markedMulti M Z).pair a b hab) Z.map hk
    ⟨Z.isOrientationPreservingOn, rfl, rfl, (range_comp ..).symm⟩ rfl x _ q hq.symm
    ((congrArg (symmetricHomeomorph Z.map) hq.symm).trans (symmetricMap_mk Z.map q)) hx

include hS hS'

/-- Read on the surface, coefficients on a marked surface shift the degrees. -/
theorem IsReadOn.shifts {φ : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S' × f.levels →₀ ZMod 2)}
    {c : markedPoint M Z a b '' S → markedPoint M Z a' b' '' S' → ℤ → ZMod 2}
    (hφ : IsReadOn Z φ (levelMap c f.levels)) (hc : ShiftsDegrees
      (fun x : markedPoint M Z a b '' S => modelDegree Ms ((markedMulti M Z).pair a b hab) x.1 + r)
      (fun v : markedPoint M Z a' b' '' S' =>
        modelDegree Ms ((markedMulti M Z).pair a' b' hab') v.1 + 0) c) (P R : MarkedPath Z) :
    (pathDegrees (D := M.pair a b hab) Ms m f S Z P).Shifts
      (pathDegrees (D := M.pair a' b' hab') Ms m f S' Z R) r φ := by
  have e : φ = levelMap (fun x v n => c ((markedPoint M Z a b).image S x)
      ((markedPoint M Z a' b').image S' v) n) f.levels :=
    LinearMap.ext fun x => (bijective_relabel (R := ZMod 2) (L := f.levels)
      ((markedPoint M Z a' b').image S')).1 (LinearMap.congr_fun (hφ.symm.trans
        (isReadOn_levelMap fun _ _ _ => rfl)) x)
  rw [e]
  refine shifts_levelMap fun x v n hn => ?_
  exact ((modelDegree_markedPoint h hk hab' (hS' v.1 v.2)).symm.trans ((add_zero _).symm.trans
    (hc _ _ _ hn))).trans (congrArg (· + r + _) (modelDegree_markedPoint h hk hab (hS x.1 x.2)))

end Read

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {i j l : Fin N} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
include h hk

section Triangles

variable {Δ : MultiAnalyticData M} {P Q R : MarkedPath Z} {g : ℚ}
  (hP : (markedMultiData Z Δ).IsRegularPath 3 i j hij P)
  (hQ : (markedMultiData Z Δ).IsRegularPath 3 j l hjl Q)
  (hR : (markedMultiData Z Δ).IsRegularPath 3 i l hil R)
  (hrel : HaveFamilyRelations (D := markedMulti M Z) hk m i j l) {S₁ : Set (M.Generator i j)}
  {S₂ : Set (M.Generator j l)} {S₃ : Set (M.Generator i l)}
  (hS₃ : ∀ x ∈ S₃, IsTorsionAt (M.pair i l hil) x)
include hP hQ hR hrel hS₃

/-- Triangles with a homogeneous top generator at the second vertex. -/
theorem exists_isTurnRule_shifts (hS₁ : ∀ x ∈ S₁, IsTorsionAt (M.pair i j hij) x)
    {θ : (markedMulti M Z).Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ (markedMulti M Z).curve j) (range ∘ (markedMulti M Z).curve l)
      ((markedMulti M Z).w m) Q θ)
    (hg : HasTorsionDegree Ms ((markedMulti M Z).pair j l hjl) g θ) :
    ∃ φ, IsTurnRule hjl m f S₁ S₃ Z Δ P R φ ∧
      (pathDegrees (D := M.pair i j hij) Ms m f S₁ Z P).Shifts
        (pathDegrees (D := M.pair i l hil) Ms m f S₃ Z R) (g - M.d / 2) φ := by
  obtain ⟨L, K, rfl, rfl, rfl, hK⟩ :=
    exists_isRegularFamily_of_isPath hij hjl hil hP.path hQ.path hR.path
  obtain ⟨φ, hφ⟩ := exists_isReadOn (f := f) (S := S₁) (S' := S₃) (levelMap (restrictCoeff
    (rightProduct (D := markedMulti M Z) m K θ) (markedPoint M Z i j '' S₁)
      (markedPoint M Z i l '' S₃)) f.levels)
  exact ⟨φ, ⟨_, isUpperMap_rightProduct hij hjl hK hθ hQ, hφ⟩, hφ.shifts h hk hij hil hS₁ hS₃
    (shiftsDegrees_rightProduct (D := markedMulti M Z) h hk hij hjl hil hrel hg
      (image_markedPoint_subset hk hij hS₁) (image_markedPoint_subset hk hil hS₃) K
      (zero_add _).symm) _ _⟩

/-- Triangles with a homogeneous top generator at the first vertex. -/
theorem exists_isLowTurnRule_shifts (hS₂ : ∀ x ∈ S₂, IsTorsionAt (M.pair j l hjl) x)
    {θ : (markedMulti M Z).Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ (markedMulti M Z).curve i) (range ∘ (markedMulti M Z).curve j)
      ((markedMulti M Z).w m) P θ)
    (hg : HasTorsionDegree Ms ((markedMulti M Z).pair i j hij) g θ) :
    ∃ φ, IsLowTurnRule hij m f S₂ S₃ Z Δ Q R φ ∧
      (pathDegrees (D := M.pair j l hjl) Ms m f S₂ Z Q).Shifts
        (pathDegrees (D := M.pair i l hil) Ms m f S₃ Z R) (g - M.d / 2) φ := by
  obtain ⟨L, K, rfl, rfl, rfl, hK⟩ :=
    exists_isRegularFamily_of_isPath hij hjl hil hP.path hQ.path hR.path
  obtain ⟨φ, hφ⟩ := exists_isReadOn (f := f) (S := S₂) (S' := S₃) (levelMap (restrictCoeff
    (leftProduct (D := markedMulti M Z) m K θ) (markedPoint M Z j l '' S₂)
      (markedPoint M Z i l '' S₃)) f.levels)
  exact ⟨φ, ⟨_, isLowerMap_leftProduct hij hjl hK hθ hP, hφ⟩, hφ.shifts h hk hjl hil hS₂ hS₃
    (shiftsDegrees_leftProduct (D := markedMulti M Z) h hk hij hjl hil hrel hg
      (image_markedPoint_subset hk hjl hS₂) (image_markedPoint_subset hk hil hS₃) K
      (zero_add _).symm) _ _⟩

end Triangles

/-- The degree of a top generator of related families. -/
theorem IsSide.hasTorsionDegree {T : Set (Fin N)} (H : IsSide M m T) (hi : i ∈ T) (hj : j ∈ T)
    {Δ : MultiAnalyticData M} {P : M.PathOn} (hP : Δ.IsRegularPath 3 i j hij P)
    {θ : M.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ M.curve i) (range ∘ M.curve j) (M.w m) P θ) :
    HasTorsionDegree Ms (M.pair i j hij) (M.d / 2) θ := fun q hq => by
  obtain ⟨g, hg⟩ := exists_hasTorsionDegree h hk hij hθ
  have ht := (isTorsionAt_iff_isTorsionGenerator (E := M.pair i j hij) hk m q.1).1 (hg q hq).1
  refine ⟨(hg q hq).1, degree_of_isTopGenerator (isMoveDegree_modelDegree h) H hk hij hi hj hP hθ
    (⟨q.1, ht⟩, q.2) (Finsupp.mem_support_iff.2 ?_)⟩
  rw [toBlock_apply]
  exact Finsupp.mem_support_iff.1 hq

variable {hij hjl hil} {T T' : Set (Fin N)} {S : ∀ a b : Fin N, Set (M.Generator a b)}
  (H : IsSideSetting M m f T T' S) (hi : i ∈ T) (hl : l ∈ T')
  (hS' : ∀ x ∈ S i l, IsTorsionAt (M.pair i l hil) x)
include H hS'

/-- **Changes of the upper circles** keep the absolute degrees. -/
theorem IsSideSetting.hasShift_upper (hj : j ∈ T') {g : PathMaps hij hil m f (S i j) (S i l)}
    (hg : IsRuleHom m (IsUpperRule hjl m f S) hk (H.isDiscSetting hi hj hij)
      (H.isDiscSetting hi hl hil) g) (hS : ∀ x ∈ S i j, IsTorsionAt (M.pair i j hij) x)
    (r : PathDatum (D := M.pair i j hij) (S i j) Z)
    (q : PathDatum (D := M.pair i l hil) (S i l) Z) :
    (pathDegrees (D := M.pair i j hij) Ms m f (S i j) Z r.2.1).HasShift
      (pathDegrees (D := M.pair i l hil) Ms m f (S i l) Z q.2.1) 0 (g Z r q) := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData M
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hij
  obtain ⟨Q, hQ⟩ := exists_regularPath (markedMultiData Z Δ) hjl
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hil
  have hu := (H.marked Z).upper
  obtain ⟨θ, hθ⟩ := hu.exists_isTopGenerator hk hjl hj hl hQ
  obtain ⟨φ, hφ, hs⟩ := exists_isTurnRule_shifts (f := f) h hk hij hjl hil hP hQ hR
    (.of_middle (le_sup_of_le_right (le_inf le_rfl (familySpan_le_of_areEquivalentFamilies
      (D := markedMulti M Z) hk (hu.joined j hj l hl))))) hS' hS hθ
    (hu.hasTorsionDegree (M := markedMulti M Z) h hk hjl hj hl hQ hθ)
  obtain ⟨h', e⟩ := hg.eq_homMk (r := ⟨_, lowPathOf _ hP⟩) (q := ⟨_, lowPathOf _ hR⟩)
    (lowPathOf _ hP).2.1 (lowPathOf _ hR).2.1 hφ
  rw [← hg.conj_eq r ⟨_, lowPathOf _ hP⟩ q ⟨_, lowPathOf _ hR⟩, e]
  exact (hasShift_pathIso h hk hS _ _ _).conj ⟨φ, h', sub_self (M.d / 2 : ℚ) ▸ hs, rfl⟩
    (hasShift_pathIso h hk hS' _ _ _)

/-- **Changes of the lower circles** keep the absolute degrees. -/
theorem IsSideSetting.hasShift_lower (hj : j ∈ T) {g : PathMaps hjl hil m f (S j l) (S i l)}
    (hg : IsRuleHom m (IsLowerRule hij m f S) hk (H.isDiscSetting hj hl hjl)
      (H.isDiscSetting hi hl hil) g) (hS : ∀ x ∈ S j l, IsTorsionAt (M.pair j l hjl) x)
    (r : PathDatum (D := M.pair j l hjl) (S j l) Z)
    (q : PathDatum (D := M.pair i l hil) (S i l) Z) :
    (pathDegrees (D := M.pair j l hjl) Ms m f (S j l) Z r.2.1).HasShift
      (pathDegrees (D := M.pair i l hil) Ms m f (S i l) Z q.2.1) 0 (g Z r q) := by
  obtain ⟨Δ⟩ := nonempty_multiAnalyticData M
  obtain ⟨P, hP⟩ := exists_regularPath (markedMultiData Z Δ) hij
  obtain ⟨Q, hQ⟩ := exists_regularPath (markedMultiData Z Δ) hjl
  obtain ⟨R, hR⟩ := exists_regularPath (markedMultiData Z Δ) hil
  have hu := (H.marked Z).lower
  obtain ⟨θ, hθ⟩ := hu.exists_isTopGenerator hk hij hi hj hP
  obtain ⟨φ, hφ, hs⟩ := exists_isLowTurnRule_shifts (f := f) h hk hij hjl hil hP hQ hR
    (.of_middle (le_sup_of_le_left (le_inf (familySpan_le_of_areEquivalentFamilies
      (D := markedMulti M Z) hk (hu.joined j hj i hi)) le_rfl))) hS' hS hθ
    (hu.hasTorsionDegree (M := markedMulti M Z) h hk hij hi hj hP hθ)
  obtain ⟨h', e⟩ := hg.eq_homMk (r := ⟨_, lowPathOf _ hQ⟩) (q := ⟨_, lowPathOf _ hR⟩)
    (lowPathOf _ hQ).2.1 (lowPathOf _ hR).2.1 hφ
  rw [← hg.conj_eq r ⟨_, lowPathOf _ hQ⟩ q ⟨_, lowPathOf _ hR⟩, e]
  exact (hasShift_pathIso h hk hS _ _ _).conj ⟨φ, h', sub_self (M.d / 2 : ℚ) ▸ hs, rfl⟩
    (hasShift_pathIso h hk hS' _ _ _)

end Multi

section Vertices

variable {E : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin E.k} {f : Flavour}
  {S : TupleSystem E}
  {Q : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ : CircleFamily E}

variable (Ms) in
/-- The absolute degrees of the generators of a vertex. -/
abbrev CircleVertex.degrees (v : CircleVertex m f S Q a₀ b₀) : Degrees v.complex :=
  pathDegrees (D := withCircles v.isLower v.isUpper v.crosses) Ms m f {x | x.1 ∈ S v.lower v.upper}
    v.surface v.path.2.1

variable (hk : E.k = 1) (hS : ∀ (v : CircleVertex m f S Q a₀ b₀)
  (x : (withCircles v.isLower v.isUpper v.crosses).Generator), x.1 ∈ S v.lower v.upper →
    IsTorsionAt (withCircles v.isLower v.isUpper v.crosses) x)
include h hk hS

/-- **The identifications of the complexes of two vertices** keep the absolute degrees. -/
theorem hasShift_vertexIso (hQ : IsSidedClass m S Q) (hR : HasReferences m Q a₀ b₀)
    (v v' : CircleVertex m f S Q a₀ b₀) :
    (v.degrees Ms).HasShift (v'.degrees Ms) 0 (vertexIso hQ hR v v').hom := by
  have hg := fun v : CircleVertex m f S Q a₀ b₀ => isGraded_pathDegrees (m := m) (f := f)
    (X := v.surface) (D := withCircles v.isLower v.isUpper v.crosses) h hk (hS v) v.path.2.1
  refine IsEdgeRelation.vertexIso hQ hR (P := fun v v' g =>
    (v.degrees Ms).HasShift (v'.degrees Ms) 0 g) ⟨fun v c hc hx hc₀ hs q H _ => ?_,
      fun v c hc hx hc₀ hs q H _ => ?_, fun v Z q hk hS' hord _ => ?_, fun e e' => ?_,
      fun {v v' g} e => ?_⟩ v v'
  · exact H.choose_spec.hasShift_upper h hk (i := 0) (j := 1) (l := 2) (hij := by decide)
      (hil := by decide) (by simp) (by simp) (hS ⟨v.lower, c, v.isLower, hc, hx, v.related_lower,
        hc₀, hs, v.surface, q⟩) (by simp) (isRuleHom_upperMaps H.choose (hjl := by decide) H) (hS v)
      v.path q
  · exact H.choose_spec.hasShift_lower h hk (i := 0) (j := 1) (l := 2) (hjl := by decide)
      (hil := by decide) (by simp) (by simp) (hS ⟨c, v.upper, hc, v.isUpper, hx, hc₀,
        v.related_upper, hs, v.surface, q⟩) (by simp) (isRuleHom_lowerMaps H.choose
          (hij := by decide) H) (hS v) v.path q
  · exact hasShift_transport (D := withCircles v.isLower v.isUpper v.crosses) h hk (hS v) hS' hord
      v.path q
  · exact add_zero (0 : ℚ) ▸ e.comp e'
  · refine .of_epi (φ := g.hom) (hg _) (hg _) (hg _) e ?_
    rw [Iso.hom_inv_id, add_zero]
    exact Degrees.hasShift_id _

end Vertices

end FurtherProofs.FloerNaturality
