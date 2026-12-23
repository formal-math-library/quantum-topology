/-
Regular families over the strip in terms of Sobolev spaces.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.Proofs.TransverseStrip
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Regular
import Canon.Lemmas.FloerTheory.Naturality.ContinuationGenusZero
import Canon.Lemmas.FloerTheory.Naturality.ContinuationRegular
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.FamilyPoints
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.JoiningInputs
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Framing

/-!
# Regular families over the strip and Sobolev spaces

The moduli spaces of a family of almost complex structures over the strip are cut out transversally
when the linearised equation at each of its strips is onto.  For a regular family this is asked of
smooth sections that decay exponentially with all derivatives.  It says the same for the sections of
class `W^{1,p}` and the right-hand sides in `L^p`, for every `2 < p < ∞`.  Between two generic paths
the moduli spaces of index zero are then finite.

## Main results

* `FloerAnalysis.isTransverseStripFamily_iff_sobolev`: transversality in terms of Sobolev spaces.
* `FloerAnalysis.isRegularStripFamily_iff_sobolev`: the regular families between generic paths.
-/

open scoped Manifold ContDiff ENNReal
open HeegaardFloer Set MeasureTheory
open FloerAnalysis.AnalyticBridge (pointed data)

noncomputable section

namespace FloerAnalysis

namespace Orientation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {r : StripRep d X} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A section of class `W^{1,p}` has the value `g` under the operator of a tamed joining exactly
when it solves the linearised equation for `g` almost everywhere. -/
theorem IsTamedJoining.linOperator_eq_iff (hK : IsTamedJoining Tα Tβ K T) (hr : r.IsOver φ)
    (ξ : TR.StripSections d p) (g : Lp (Fin d → ℂ) p (volume.restrict strip)) :
    TR.linOperator (familyLead r K) r.potential ξ = g ↔ ∀ᵐ q ∂volume.restrict strip,
      (ξ.1 q).2.1 + r.coframe q (K q.2 q.1 (r.map q) (r.frame q (ξ.1 q).2.2)) +
        r.potential q (ξ.1 q).1 = g q := by
  have hA := (hK.hasBoundedDeriv_lead hr).uniform
  have hB := (hasUniformDerivBounds_coefficients hr (hK.tamed T).1).2
  obtain ⟨CA, -, hCA⟩ := hA.exists_norm_le
  obtain ⟨CB, -, hCB⟩ := hB.exists_norm_le
  have key := TR.linOperator_ae_eq (hA.1 ()).continuousOn (hB.1 ()).continuousOn ⟨max CA CB,
    fun q hq => ⟨(hCA () q hq).trans (le_max_left _ _), (hCB () q hq).trans (le_max_right _ _)⟩⟩ ξ
  exact ⟨fun h => key.symm.trans (h ▸ .rfl), fun h => Lp.ext (key.trans h)⟩

/-- Let `K` be a family over the strip that agrees there with a tamed joining `N`.  Its operator is
onto between decaying sections exactly when it is onto `L^p` from the sections of class
`W^{1,p}`. -/
theorem surjOn_familyOperator_iff_sobolev [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (hp : 2 < p)
    (hp' : p ≠ ⊤) {F : FramedTori (d := d) Tα Tβ} (hF : F.ExtendsLocally)
    {N : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hN : IsTamedJoining Tα Tβ N T)
    {K : StripFamily 𝓘(ℝ, Fin d → ℂ) X} (hNK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, N t s = K s t)
    (hr : r.IsOver φ) :
    SurjOn (familyOperator r K) (stripSections d) (stripTargets d) ↔
      ∀ g : Lp (Fin d → ℂ) p (volume.restrict strip),
        ∃ ξ ∈ stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p,
          ∀ᵐ q ∂volume.restrict strip,
            (ξ q).2.1 + r.coframe q (K q.1 q.2 (r.map q) (r.frame q (ξ q).2.2)) +
              r.potential q (ξ q).1 = g q := by
  have hop : familyOperator r K = fieldOperator (familyLead r N) r.potential := by
    rw [← familyOperator_eq_fieldOperator]
    funext ξ q
    simp only [familyOperator, StripRep.operator]
    split_ifs with hq
    · rw [hNK _ hq.1]
    · rfl
  have hc := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  have hae : ∀ (ξ : TR.StripSections d p) (g : Lp (Fin d → ℂ) p (volume.restrict strip)),
      TR.linOperator (familyLead r N) r.potential ξ = g ↔ ∀ᵐ q ∂volume.restrict strip,
        (ξ.1 q).2.1 + r.coframe q (K q.1 q.2 (r.map q) (r.frame q (ξ.1 q).2.2)) +
          r.potential q (ξ.1 q).1 = g q := fun ξ g => by
    rw [hN.linOperator_eq_iff hr]
    refine Filter.eventually_congr ?_
    filter_upwards [CR.ae_mem_strip] with q hq
    rw [hNK _ hq.1]
  rw [hop]
  refine (SeidelSmith.StripIndex.surjective_iff _ (hN.realises hp hp' hF hr)
    (hN.isFredholm hp hp' hF hr)).symm.trans (forall_congr' fun g => ?_)
  exact ⟨fun ⟨ξ, hξ⟩ => ⟨ξ, ξ.2, (hae ξ g).1 hξ⟩,
    fun ⟨ξ, hξ, h⟩ => ⟨⟨ξ, hξ⟩, (hae ⟨ξ, hξ⟩ g).2 h⟩⟩

end Orientation

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)
  {U : Set (EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct)}
  {J J' : D.StructurePath} {T : ℝ}
  {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}

/-- **Transversality in terms of Sobolev spaces.**  Let `2 < p < ∞`.  The moduli spaces of a family
of nearly symmetric structures over the strip are cut out transversally exactly when at each of its
strips `u` the linearised equation `∂ξ/∂s + K ∂ξ/∂t + (D_ξ K) ∂u/∂t = g` has, for every `g` of class
`L^p`, a solution `ξ` of class `W^{1,p}` that is tangent to the two tori on the edges.  The equation
is written in a frame of the tangent spaces along `u`, in which the tangent spaces of the tori are
`ℝ^g`. -/
theorem isTransverseStripFamily_iff_sobolev {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U J J' T
      K) :
    IsTransverseStripFamily K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) ↔
      ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : D.SymProduct) y),
        ∀ u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x y φ, ∃ r : StripRep (D.genus + 1 - 1) D.SymProduct,
          r.IsOver φ ∧ (∀ q ∈ strip, r.map q = diskExtension u (stripPoint q)) ∧
          IsFamilyLinearization r K ∧
          ∀ g : Lp (Fin (D.genus + 1 - 1) → ℂ) p (volume.restrict strip),
            ∃ ξ ∈ stripBoundarySpace (fun _ => CR.realSubspace (D.genus + 1 - 1))
              (fun _ => CR.realSubspace (D.genus + 1 - 1)) p, ∀ᵐ q ∂volume.restrict strip,
                (ξ q).2.1 + r.coframe q (K q.1 q.2 (r.map q) (r.frame q (ξ q).2.2)) +
                  r.potential q (ξ q).1 = g q := by
  have key : ∀ (x y : D.SymProduct) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x y) (r : StripRep (D.genus + 1 - 1) D.SymProduct), r.IsOver φ →
      (SurjOn (familyOperator r K) (stripSections _) (stripTargets _) ↔
        ∀ g : Lp (Fin (D.genus + 1 - 1) → ℂ) p (volume.restrict strip),
          ∃ ξ ∈ stripBoundarySpace (fun _ => CR.realSubspace (D.genus + 1 - 1))
            (fun _ => CR.realSubspace (D.genus + 1 - 1)) p, ∀ᵐ q ∂volume.restrict strip,
              (ξ q).2.1 + r.coframe q (K q.1 q.2 (r.map q) (r.frame q (ξ q).2.2)) +
                r.potential q (ξ q).1 = g q) := by
    intro x y φ r hr
    rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
    · have : Subsingleton (Fin (D.genus + 1 - 1) → ℂ) :=
        ⟨fun a b => funext fun k => (Fin.cast hd k).elim0⟩
      have h0 : ∀ v : Fin (D.genus + 1 - 1) → ℂ, v ∈ realVectors (D.genus + 1 - 1) :=
        fun v k => (Fin.cast hd k).elim0
      exact iff_of_true (fun g hg => ⟨g, ⟨hg, fun t => ⟨h0 _, h0 _⟩⟩, Subsingleton.elim _ _⟩)
        fun g => ⟨0, zero_mem _, .of_forall fun q => Subsingleton.elim _ _⟩
    · obtain ⟨N, R, hjoin, hN, hNK⟩ :=
        FurtherTheory.FloerNaturality.exists_isPathJoining_of_isStripFamily (data D hd) h
      obtain ⟨F, hF⟩ := Orientation.exists_framedTori_of_analyticDiagram D
      exact Orientation.surjOn_familyOperator_iff_sobolev hp hp' hF
        (D.isStraightJoining hd hjoin hN).toIsTamedJoining hNK hr
  exact ⟨fun H x y φ u hu => (H x x.2 y y.2 φ u hu).imp fun r hr =>
      ⟨hr.1, hr.2.1, hr.2.2.1, (key x y φ r hr.1).1 hr.2.2.2⟩,
    fun H x hx y hy φ u hu => (H ⟨x, hx⟩ ⟨y, hy⟩ φ u hu).imp fun r hr =>
      ⟨hr.1, hr.2.1, hr.2.2.1, (key x y φ r hr.1).2 hr.2.2.2⟩⟩

/-- **Finitely many strips of index zero.**  A transverse family that joins two generic paths has
finitely many solutions of index zero with given multiplicities at the marked points. -/
theorem finite_familyPoints_of_isTransverseStripFamily (hd : 0 < D.genus + 1 - 1)
    (hJ : J ∈ GenericPaths D) (hJ' : J' ∈ GenericPaths D)
    {N : ℝ → D.StructurePath} (hjoin : Continuation.IsPathJoining N J J' T)
    (hN : ∀ t, (data D hd).IsPath (N t))
    (htr : IsTransverseStripFamily (fun s t => N t s) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)))
    {l : ℕ} {w : Fin l → D.Surface} (hw : range w = (data D hd).marked)
    (x y : (pointed D hd).Generator) (k : Fin l →₀ ℕ) :
    Finite {t : Degeneration.Point (Degeneration.familyPoints (D := pointed D hd) N) x y //
      Degeneration.exponent (pointed D hd).lower (pointed D hd).upper w t.1.1 = k} := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hreg := FloerTheory.ContinuationEdge.isRegularMember_of_isTransverseStripFamily (data D hd)
    hp hp' hjoin hN (D.isStraightJoining hd hjoin hN) htr
  have hr := FloerTheory.GenericPaths.isRegular_of_mem hd hJ
  have hr' := FloerTheory.GenericPaths.isRegular_of_mem hd hJ'
  exact Continuation.finite_points_of_exponent (data D hd) rfl
    ((data D hd).one_le_index_of_isMinusRegular hp hp' hr.1 hr.2)
    ((data D hd).one_le_index_of_isMinusRegular hp hp' hr'.1 hr'.2) (fun x y φ u hu μ hμ => by
      obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, -⟩ := id (hreg x y hu)
      have hs := Continuation.surjective_fderiv_equation_of_isRegularMember hjoin hN hp hp' hu
        (hreg x y hu) hc hξ
      exact (Continuation.finrank_ker_of_surjective hjoin hN hp hp' hu hc hξ hs hμ).2 ▸
        Int.natCast_nonneg _)
    hjoin hN hw x y (fun χ hχ u => Continuation.exists_chart_of_isRegularMember hjoin
      hN hp hp' u (hreg _ _ u.2) fun _ _ _ _ _ _ hc _ hξ hs =>
        (Continuation.finrank_ker_of_surjective hjoin hN hp hp' u.2 hc hξ hs hχ).imp_right
          Nat.cast_inj.1) k

/-- Between two generic paths a family over the strip is regular as soon as its moduli spaces are
cut out transversally: those of index zero are then finite. -/
theorem isRegularStripFamily_iff_isTransverseStripFamily (hJ : J ∈ GenericPaths D)
    (hJ' : J' ∈ GenericPaths D)
    (h : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U J J' T
      K) :
    IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) K ↔
      IsTransverseStripFamily K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) := by
  refine ⟨And.left, fun htr => ?_⟩
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · exact FloerTheory.ContinuationEdge.isRegularStripFamily_of_eq_zero hd _ _ _
  obtain ⟨N, R, hjoin, hN, hNK⟩ :=
    FurtherTheory.FloerNaturality.exists_isPathJoining_of_isStripFamily (data D hd) h
  have hKN : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, K s t = (fun s t => N t s) s t := fun s hs t =>
    (hNK s hs t).symm
  refine ⟨htr, fun x hx y hy φ hφ => ?_⟩
  obtain ⟨l, w, hw⟩ := (data D hd).exists_range_eq_marked
  have hfin := finite_familyPoints_of_isTransverseStripFamily D hd hJ hJ' hjoin hN
    (fun x hx y hy φ u hu => FurtherTheory.FloerNaturality.IsTransverseStrip.congr
      (htr x hx y hy φ u
        ((FurtherTheory.FloerNaturality.continuationModuli_congr hKN φ).symm ▸ hu)) hKN)
    hw ⟨x, hx⟩ ⟨y, hy⟩ (Degeneration.exponent (pointed D hd).lower (pointed D hd).upper w
      (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) φ)
  rw [FurtherTheory.FloerNaturality.continuationModuli_congr hKN φ]
  exact Set.finite_coe_iff.1 (@Finite.of_injective _ _ hfin (fun u => ⟨⟨⟨φ, hφ⟩, u⟩, rfl⟩)
    fun u v huv => eq_of_heq (Sigma.mk.inj_iff.1 (congrArg Subtype.val huv)).2)

/-- **Regular families in terms of Sobolev spaces.**  Let `2 < p < ∞`.  A family over the strip
between two generic paths is regular exactly when at each of its strips `u` the linearised equation
`∂ξ/∂s + K ∂ξ/∂t + (D_ξ K) ∂u/∂t = g` has, for every `g` of class `L^p`, a solution `ξ` of class
`W^{1,p}` that is tangent to the two tori on the edges; the moduli spaces of index zero are then
finite.  The equation is written in a frame of the tangent spaces along `u`, in which the tangent
spaces of the tori are `ℝ^g`. -/
theorem isRegularStripFamily_iff_sobolev {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : J ∈ GenericPaths D) (hJ' : J' ∈ GenericPaths D)
    (h : IsStripFamily (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric U J J' T
      K) :
    IsRegularStripFamily (range ∘ D.lower) (range ∘ D.upper) K ↔
      ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : D.SymProduct) y),
        ∀ u ∈ continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x y φ, ∃ r : StripRep (D.genus + 1 - 1) D.SymProduct,
          r.IsOver φ ∧ (∀ q ∈ strip, r.map q = diskExtension u (stripPoint q)) ∧
          IsFamilyLinearization r K ∧
          ∀ g : Lp (Fin (D.genus + 1 - 1) → ℂ) p (volume.restrict strip),
            ∃ ξ ∈ stripBoundarySpace (fun _ => CR.realSubspace (D.genus + 1 - 1))
              (fun _ => CR.realSubspace (D.genus + 1 - 1)) p, ∀ᵐ q ∂volume.restrict strip,
                (ξ q).2.1 + r.coframe q (K q.1 q.2 (r.map q) (r.frame q (ξ q).2.2)) +
                  r.potential q (ξ q).1 = g q :=
  (isRegularStripFamily_iff_isTransverseStripFamily D hJ hJ' h).trans
    (isTransverseStripFamily_iff_sobolev D hp hp' h)

end FloerAnalysis
