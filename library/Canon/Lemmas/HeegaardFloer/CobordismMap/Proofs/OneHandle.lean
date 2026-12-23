/-
The degrees of the maps of a one-handle and of a three-handle.
-/
import Canon.Lemmas.FloerTheory.TorsionGrading.Proofs.Indeterminacy
import Canon.Lemmas.FloerAnalysis.Naturality.CountedMaps
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.HeegaardFloer.CobordismMap.Proofs.Number
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.LevelMapDegree

/-!
# The degrees of the maps of a one-handle and of a three-handle

In a structure with torsion first Chern class the absolute degree of `x × θ⁺` is that of `x` and one
half, and the degree of `x × θ⁻` is one less.  So the maps of a one-handle and of a three-handle
raise the degrees by one half, the number of their cobordisms.

## Main results

* `FloerAnalysis.OneHandleSum.deg_pair`: the degrees of `x × θ⁺` and `x × θ⁻`.
* `FloerAnalysis.IsCobordismMap.IsOneHandleMap.exists_shiftsDegree`,
  `FloerAnalysis.IsCobordismMap.IsThreeHandleMap.exists_shiftsDegree`: the degrees of the maps.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerAnalysis

open SymmetricProductSpace in
/-- In a point of two tori a common point of two curves can be replaced by another one. -/
theorem exists_replacePoint {S : Type*} [TopologicalSpace S] {d : ℕ} {α β : Fin d → Set S}
    (hα : Pairwise (Function.onFun Disjoint α)) (hβ : Pairwise (Function.onFun Disjoint β))
    {a b : Fin d} {θ θ' : S} (hθ : θ ∈ α a ∩ β b) (hθ' : θ' ∈ α a ∩ β b)
    (x : ↥(torus α ∩ torus β)) {m : Multiset S} (hx : points x.1 = θ ::ₘ m) :
    ∃ x' : ↥(torus α ∩ torus β), points x'.1 = θ' ::ₘ m := by
  have key : ∀ {γ : Fin d → Set S} {c : Fin d}, Pairwise (Function.onFun Disjoint γ) → θ ∈ γ c →
      θ' ∈ γ c → x.1 ∈ torus γ → ∃ x' ∈ torus γ, points x' = θ' ::ₘ m := by
    intro γ c hγ hc hc' ⟨p, hp, hpx⟩
    obtain ⟨k, hk⟩ := mem_points_mk.1 (show θ ∈ points (mk p) by
      rw [hpx, hx]; exact Multiset.mem_cons_self θ m)
    obtain rfl : k = c := by
      by_contra hne
      exact disjoint_left.1 (hγ hne) (hk ▸ hp k) hc
    have hcons : ∀ q : Fin d → S, points (mk q) =
        q k ::ₘ ((Finset.univ.erase k).val.map q) := fun q => by
      rw [points_mk, ← Fin.univ_val_map, ← Multiset.map_cons q k, Finset.erase_val,
        Multiset.cons_erase (Finset.mem_univ_val k)]
    refine ⟨mk (Function.update p k θ'), ⟨_, fun i => ?_, rfl⟩, ?_⟩
    · obtain rfl | hi := eq_or_ne i k
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hi]
        exact hp i
    · have h := hcons p
      rw [hpx, hx, hk, Multiset.cons_inj_right] at h
      rw [hcons, Function.update_self, h]
      refine congrArg _ (Multiset.map_congr rfl fun i hi => Function.update_of_ne ?_ _ _)
      exact Finset.ne_of_mem_erase (show i ∈ Finset.univ.erase k from hi)
  obtain ⟨y, hy, hym⟩ := key hα hθ.1 hθ'.1 x.2.1
  obtain ⟨y', hy', hym'⟩ := key hβ hθ.2 hθ'.2 x.2.2
  exact ⟨⟨y, hy, SymmetricProductSpace.ext (hym.trans hym'.symm) ▸ hy'⟩, hym⟩

/-- The map of a matching has coefficients for matched generators only, at level difference zero. -/
theorem of_pointCoefficient_ne_zero {G G' : Type*} {r : G → G' → Prop} {x : G} {y : G'} {n : ℤ}
    (h : pointCoefficient r x y n ≠ 0) : n = 0 ∧ r x y := by
  by_contra hn
  exact h (if_neg hn)

variable {X X' : BasedThreeManifold} {R : X.carrier → X'.carrier → Prop} {t : X.SpinClass}
  {t' : X'.SpinClass} {D : AnalyticDiagram X.orientation} {J : D.StructurePath}
  {D' : AnalyticDiagram X'.orientation} {J' : D'.StructurePath}

/-- The basepoint is on no circle. -/
theorem basepoint_notMem_circlePoints (D : AnalyticDiagram X.orientation) :
    D.basepoint ∉ circlePoints D := by
  have hw := SpinClass.basepoint_notMem_circles D
  rintro (h | h) <;> obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
  · exact (hw i).1 ⟨u, congrArg D.inclusion hu⟩
  · exact (hw i).2 ⟨u, congrArg D.inclusion hu⟩

namespace OneHandleSum

variable (G : OneHandleSum R t D J D' J')

/-- The generators of a sum come in pairs: with `x × θ⁺` there is `x × θ⁻`, and conversely. -/
theorem exists_addsPoint_iff (x : D.Generator) :
    (∃ x₁ : D'.Generator, AddsPoint G.oldMap G.top x.1 x₁.1) ↔
      ∃ x₂ : D'.Generator, AddsPoint G.oldMap G.bottom x.1 x₂.1 := by
  obtain ⟨hl, hu, -⟩ := DiagramClasses.isCurveFamily_and_crosses D'.isDiagram
    (a := D'.lower) (b := D'.upper) fun _ _ => ⟨rfl, rfl⟩
  have h₁ := G.inter_eq.2.le (mem_insert G.top _)
  have h₂ := G.inter_eq.2.le (mem_insert_of_mem G.top (mem_singleton G.bottom))
  exact ⟨fun ⟨x₁, h⟩ => exists_replacePoint hl.disjoint hu.disjoint h₁ h₂ x₁ h,
    fun ⟨x₂, h⟩ => exists_replacePoint hl.disjoint hu.disjoint h₂ h₁ x₂ h⟩

/-- The class of discs between the two generators of a pair has index one and multiplicity zero at
the basepoint. -/
theorem exists_class_basepoint {x : D.Generator} {x₁ x₂ : D'.Generator}
    (h₁ : AddsPoint G.oldMap G.top x.1 x₁.1) (h₂ : AddsPoint G.oldMap G.bottom x.1 x₂.1) :
    ∃ φ : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) x₁.1 x₂.1,
      IsMaslovIndex (range ∘ D'.lower) (range ∘ D'.upper) φ 1 ∧
        IsClassMultiplicity (range ∘ D'.lower) (range ∘ D'.upper) D'.basepoint φ 0 := by
  obtain ⟨φ, hμ, hn⟩ := G.exists_class x x₁ x₂ h₁ h₂
  obtain ⟨-, -, -, -, hs, hb, -⟩ := G.isSum
  exact ⟨φ, hμ, hb ▸ hn D.basepoint ⟨hs, basepoint_notMem_circlePoints D⟩⟩

variable {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
  (ht : HasTorsionChernClass X.orientation t) (ht' : HasTorsionChernClass X'.orientation t')
  (hg : 0 < D.genus)
include hdeg ht ht' hg

/-- **The degrees in a sum.**  The degrees of `x × θ⁺` and `x × θ⁻` are that of `x` plus and minus
one half. -/
theorem deg_pair {x : D.Generator} (hx : x ∈ D.spinGenerators t) {x₁ x₂ : D'.Generator}
    (hx₁ : x₁ ∈ D'.spinGenerators t' ∨ x₂ ∈ D'.spinGenerators t')
    (h₁ : AddsPoint G.oldMap G.top x.1 x₁.1) (h₂ : AddsPoint G.oldMap G.bottom x.1 x₂.1) :
    deg D' x₁ = deg D x + 1 / 2 ∧ deg D' x₂ = deg D x - 1 / 2 := by
  obtain ⟨φ, hμ, hn⟩ := G.exists_class_basepoint h₁ h₂
  obtain ⟨s, hs, -⟩ := SpinClass.existsUnique_mem_spinGenerators D' x₁
  obtain rfl : s = t' := hx₁.elim
    (fun h => (SpinClass.existsUnique_mem_spinGenerators D' x₁).unique hs h)
    fun h => SpinClass.eq_of_mem_spinGenerators_of_whitneyClass D' hs h φ
  have hx₂ := (SpinClass.mem_spinGenerators_iff_joined D' hs).2 ⟨φ⟩
  obtain ⟨M, a, hM⟩ := hdeg.lifts D' s (by have := G.isSum.1; omega) ht'
  have hsub : deg D' x₁ - deg D' x₂ = 1 := by
    have h := hM.isRelativeGrading x₁ hs x₂ hx₂ φ 1 0 hμ hn
    rw [show gradingIndeterminacyModel SymmetricProductSpace.mk (range ∘ D'.lower)
      (range ∘ D'.upper) D'.basepoint (D'.spinGenerators s) = 0 from
        FloerTheory.TorsionGrading.gradingIndeterminacy_eq_zero ht' D' subset_rfl, Nat.cast_zero,
      Int.modEq_zero_iff] at h
    rw [hM.degree_eq x₁ hs, hM.degree_eq x₂ hx₂, add_sub_add_right_eq_sub]
    exact_mod_cast h
  have hpair := hdeg.cobordisms.2 D D' t s G.oldMap G.lowerIndex G.upperIndex x x₁ x₂ G.top
    G.bottom ht ht' hg G.isSum hx hs hx₂ G.inter_eq.1 G.inter_eq.2 h₁ h₂
  rw [oneHandleDegrees, Set.pair_eq_pair_iff] at hpair
  obtain h | ⟨h, h'⟩ := hpair
  · exact h
  · linarith

end OneHandleSum

/-- **A continuation map keeps the degrees** of the classes that do not go to zero. -/
theorem HasPlusDegree.continuationMap {deg : DegreeFamily} (hdeg : IsRationalGrading deg)
    (ht : HasTorsionChernClass X.orientation t) (hg : 0 < D.genus)
    {J J' : D.StructurePath}
    {m : D.homology J .plus (D.spinGenerators t) →ₗ[(ZMod 2)[X]]
      D.homology J' .plus (D.spinGenerators t)}
    (hm : IsNeckContinuationMap D .plus t J J' m) {q : ℚ}
    {h : D.homology J .plus (D.spinGenerators t)} (hq : HasPlusDegree deg D t J q h)
    (hne : m h ≠ 0) : HasPlusDegree deg D t J' q (m h) := by
  obtain ⟨-, -, K, -, -, -, hm⟩ := hm
  have h0 := FloerTheory.TorsionGrading.gradingIndeterminacy_eq_zero ht D (G := D.spinGenerators t)
    subset_rfl
  have hl := hdeg.lifts D t hg ht
  rw [← add_zero q]
  refine hq.map_of_inducesOnHomology (continuationChainMap_eq_levelMap D .plus t K ▸ hm)
    (fun x y n hn => ?_) h0 hl hne
  obtain ⟨M, a, hM⟩ := hl
  obtain ⟨u, φ, hμ, hk, -⟩ :=
    Set.nonempty_of_ncard_ne_zero fun h => hn (by rw [continuationCount, h, Nat.cast_zero])
  have e := hM.1 x.1 x.2 y.1 y.2 φ 0 n ((hμ 0).2 rfl) ((hk n).2 rfl)
  rw [show gradingIndeterminacyModel SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
    D.basepoint (D.spinGenerators t) = 0 from h0, Nat.cast_zero, Int.modEq_zero_iff] at e
  rw [hM.2 _ x.2, hM.2 _ y.2, add_sub_add_right_eq_sub]
  exact_mod_cast (by omega : M y.1 - M x.1 = 0 + 2 * n)

variable {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
  (ht : HasTorsionChernClass X.orientation t) (ht' : HasTorsionChernClass X'.orientation t')
  {W : BordismB X.toClosedOrientedManifold X'.toClosedOrientedManifold}
  {n : FloerVertex X .plus t} {n' : FloerVertex X' .plus t'}
  {F : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
include hdeg ht ht'

/-- **The map of a one-handle raises the degrees by one half.** -/
theorem IsOneHandleMap.shiftsDegree (hF : IsOneHandleMap W n n' F) (hg : 0 < n.diagram.genus) :
    IsCobordismMap.ShiftsDegree deg F (1 / 2) := by
  intro q h hq hne
  obtain ⟨_, _, _, J, G, σ, m, -, hσ, hm, rfl⟩ := hF
  have hg' : 0 < n'.diagram.genus := by have := G.isSum.1; omega
  have hσh : σ h ≠ 0 := fun h0 => hne (by rw [LinearMap.comp_apply, h0, map_zero])
  refine HasPlusDegree.continuationMap hdeg.toIsRationalGrading ht' hg' hm
    (hq.map_of_inducesOnHomology hσ (fun x y k hk => ?_)
      (FloerTheory.TorsionGrading.gradingIndeterminacy_eq_zero ht _ subset_rfl)
      (hdeg.lifts _ t' hg' ht') hσh) hne
  obtain ⟨rfl, hxy⟩ := of_pointCoefficient_ne_zero hk
  obtain ⟨x₂, hx₂⟩ := (G.exists_addsPoint_iff x.1).1 ⟨y.1, hxy⟩
  rw [(G.deg_pair hdeg ht ht' hg x.2 (Or.inl y.2) hxy hx₂).1]
  norm_num

/-- **The map of a three-handle raises the degrees by one half.** -/
theorem IsThreeHandleMap.shiftsDegree (hF : IsThreeHandleMap W n n' F)
    (hg : 0 < n'.diagram.genus) : IsCobordismMap.ShiftsDegree deg F (1 / 2) := by
  intro q h hq hne
  obtain ⟨_, _, _, J, G, m, σ, -, hm, hσ, rfl⟩ := hF
  have hmh : m h ≠ 0 := fun h0 => hne (by rw [LinearMap.comp_apply, h0, map_zero])
  refine (HasPlusDegree.continuationMap hdeg.toIsRationalGrading ht (by have := G.isSum.1; omega) hm
    hq hmh).map_of_inducesOnHomology hσ (fun x y k hk => ?_)
      (FloerTheory.TorsionGrading.gradingIndeterminacy_eq_zero ht _ subset_rfl)
      (hdeg.lifts _ t' hg ht') hne
  obtain ⟨rfl, hxy⟩ := of_pointCoefficient_ne_zero hk
  obtain ⟨x₁, hx₁⟩ := (G.exists_addsPoint_iff y.1).2 ⟨x.1, hxy⟩
  rw [(G.deg_pair hdeg ht' ht hg y.2 (Or.inr x.2) hx₁ hxy).2]
  norm_num

namespace IsCobordismMap

variable {s : SpinCStructure W.orientation}

/-- **The degree of the map of a one-handle** is the number of the cobordism. -/
theorem IsOneHandleMap.exists_shiftsDegree (hn : 0 < n.diagram.genus) (hs : HasEnds s t t')
    (h : IsOneHandleMap W n n' F) : ∃ r, HasNumber W s r ∧ ShiftsDegree deg F r := by
  obtain ⟨S, c, k, -, -, -, -, hS, -⟩ := id h
  exact ⟨1 / 2, hasNumber_of_isTraceWith ht hS hs, h.shiftsDegree hdeg ht ht' hn⟩

/-- **The degree of the map of a three-handle** is the number of the cobordism. -/
theorem IsThreeHandleMap.exists_shiftsDegree (hn : 0 < n'.diagram.genus) (hs : HasEnds s t t')
    (h : IsThreeHandleMap W n n' F) : ∃ r, HasNumber W s r ∧ ShiftsDegree deg F r := by
  obtain ⟨S, c, k, -, -, -, -, hS, -⟩ := id h
  exact ⟨1 / 2, hasNumber_of_isTraceWith_reverse ht' hS hs, h.shiftsDegree hdeg ht ht' hn⟩

end IsCobordismMap

end FloerAnalysis

end
