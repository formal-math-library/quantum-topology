/-
Generic regularity of discs in a stock of tamed paths.
-/
import Canon.Lemmas.FloerAnalysis.TR.NullSingular
import Canon.Lemmas.FloerAnalysis.TR.RegularOpen
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Convergence
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Pieces

/-!
# Generic regularity in a stock of paths

Let a set of tamed paths contain, through each of its members, families with the velocities of any
finitely many directions.  If the linearised equations of the discs are Fredholm and at every
non-constant disc finitely many directions complete the range of the linearised equation, then
for a generic path of the set all non-constant discs are regular.

## Main definitions and results

* `SeidelSmith.IsPathStock Tα Tβ 𝒥 vel`: the set `𝒥` with the velocities `vel`.
* `SeidelSmith.HasSpanningDirections`: finitely many directions complete the range at a disc.
* `SeidelSmith.IsPathStock.exists_isGδ_dense`: generic regularity.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.GLUB (flatPath)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf stripMap chartLead chartZero
  linearisation IsRegularDisc stripDomain IsNullSingularAt)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- A set of tamed paths with velocities for the directions in `Y`: through every member there are
families that move with the velocities of any finitely many directions. -/
structure IsPathStock (Tα Tβ : Set X) (𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)) {Y : Type*}
    (vel : Y → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) :
    Prop where
  isTamedPath : ∀ J ∈ 𝒥, IsTamedPath Tα Tβ J
  exists_family : ∀ (J : 𝒥) {m : ℕ} (y : Fin m → Y),
    ∃ U F, IsFamilyThrough J (fun i => vel (y i) J.1) U F

/-- In some chart family finitely many directions complete the range of the linearised equation
at the disc `u` of the path `J`. -/
def HasSpanningDirections (p : ℝ≥0∞) [Fact (1 ≤ p)] (Tα Tβ : Set X) {Y : Type*}
    (vel : Y → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (x y : X) (u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∃ Φ Ψ V W ρ R, IsDiscChart Tα Tβ x y Φ Ψ V W ρ R ∧ ∃ ξ : StripSections d p, IsSectionOf Φ ρ ξ u ∧
    ∃ (n : ℕ) (y : Fin n → Y) (hm : ∀ i, MemLp
        (velocityTerm Φ (vel (y i) J) (stripForm u) (CR.rep ξ)) p (volume.restrict strip)),
      ∀ η, ∃ ξ' : StripSections d p, ∃ c : Fin n → ℝ,
        linearisation Φ J ξ ξ' + ∑ i, c i • (hm i).toLp _ = η

/-- The disc `u` of the path `J` is regular between its end points. -/
def IsRegularBetween (p : ℝ≥0∞) [Fact (1 ≤ p)] (Tα Tβ : Set X)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (u : C(closedBall (0 : ℂ) 1, X)) : Prop :=
  ∃ x y, IsDiscBetween Tα Tβ J x y u ∧ IsRegularDisc p J Tα Tβ x y u

variable {Tα Tβ : Set X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Y : Type*}
  {vel : Y → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A disc has one pair of end points. -/
theorem IsDiscBetween.ends_eq {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y x' y' : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (h : IsDiscBetween Tα Tβ J x y u)
    (h' : IsDiscBetween Tα Tβ J' x' y' u) : x = x' ∧ y = y' :=
  ⟨(h.isWhitneyDisk.1 ⟨-Complex.I, by simp⟩ rfl).symm.trans (h'.isWhitneyDisk.1 _ rfl),
    (h.isWhitneyDisk.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans (h'.isWhitneyDisk.2.1 _ rfl)⟩

section Piece

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e : X → E} {K : ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {u : C(closedBall (0 : ℂ) 1, X)}

/-- A member of a piece is a disc between common points. -/
theorem exists_isDiscBetween_of_mem_pieceSet (hu : u ∈ pieceSet Tα Tβ e K J) :
    ∃ x y, IsDiscBetween Tα Tβ J x y u := by
  obtain ⟨x, hx, y, hy, hW, hhol, -, -⟩ := hu
  exact ⟨x, y, hx, hy, hW, hhol⟩

/-- A member of a piece is not constant. -/
theorem exists_ne_of_mem_pieceSet (hK : 0 < K) (hu : u ∈ pieceSet Tα Tβ e K J) :
    ∃ z z', u z ≠ u z' := by
  obtain ⟨x, -, y, -, hW, -, -, hp⟩ := hu
  obtain ⟨w, hw⟩ := hp.exists_far
  refine ⟨w, ⟨-Complex.I, by simp⟩, fun h => ?_⟩
  rw [h, hW.1 _ rfl, dist_self] at hw
  exact (one_div_pos.2 hK).not_ge hw

end Piece

/-- The family through `J` in given directions, chosen once. -/
def IsPathStock.family (S : IsPathStock Tα Tβ 𝒥 vel) (J : 𝒥) {m : ℕ} (y : Fin m → Y) :
    EuclideanSpace ℝ (Fin m) → 𝒥 :=
  (S.exists_family J y).choose_spec.choose

/-- The chosen family moves with the velocities of its directions. -/
theorem IsPathStock.exists_isFamilyThrough (S : IsPathStock Tα Tβ 𝒥 vel) (J : 𝒥) {m : ℕ}
    (y : Fin m → Y) : ∃ U, IsFamilyThrough J (fun i => vel (y i) J.1) U (S.family J y) :=
  ⟨_, (S.exists_family J y).choose_spec.choose_spec⟩

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

namespace IsPathStock

variable (S : IsPathStock Tα Tβ 𝒥 vel) (hT : IsStraightPair (d := d) Tα Tβ)

include S hT

/-- A family whose directions contain those of another has an onto derivative where that one
has. -/
theorem surjective_fderiv_of_subset (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (J : 𝒥) {m₀ : ℕ} {Y₀ : Fin m₀ → Y} {m : ℕ}
    {Y' : Fin m → Y} (hcov : ∀ i, ∃ j, Y' j = Y₀ i) {ξ : StripSections d p}
    (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r)
    (hsurj : Function.Surjective (fderiv ℝ
      (stripMap (chartLead Φ fun c => (S.family J Y₀ c).1)
        (chartZero Φ fun c => (S.family J Y₀ c).1)) (0, ξ))) :
    Function.Surjective (fderiv ℝ (stripMap (chartLead Φ fun c => (S.family J Y' c).1)
      (chartZero Φ fun c => (S.family J Y' c).1)) (0, ξ)) := by
  classical
  obtain ⟨U₀, h₀⟩ := S.exists_isFamilyThrough J Y₀
  obtain ⟨U, h₁⟩ := S.exists_isFamilyThrough J Y'
  choose σ hσ using hcov
  refine TR.surjective_fderiv_stripMap_of_covering hp hp'
    (hT.isStripCoeff h h₀.isOpen _ (fun c _ => S.isTamedPath _ (S.family J Y₀ c).2) h₀.contDiffOn)
    (hT.isStripCoeff h h₁.isOpen _ (fun c _ => S.isTamedPath _ (S.family J Y' c).2) h₁.contDiffOn)
    h₀.zero_mem h₁.zero_mem (by rw [h₀.apply_zero, h₁.apply_zero])
    (fun a => WithLp.toLp 2 fun j => ∑ i ∈ Finset.univ.filter (σ · = j), a i)
    (fun a s hs z => ⟨_, h₀.hasDerivAt s hs z a, (h₁.hasDerivAt s hs z _).congr_deriv ?_⟩)
    ⟨h₀.zero_mem, hξ⟩ hsurj
  set T : Y → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun Z => flatPath (vel Z J.1) s z
  show (∑ j, (∑ i ∈ Finset.univ.filter (σ · = j), a i) • T (Y' j)) = ∑ i, a i • T (Y₀ i)
  rw [← Finset.sum_fiberwise Finset.univ σ fun i => a i • T (Y₀ i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (Finset.sum_smul (f := fun i => a i) (x := T (Y' j))).trans ?_
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← hσ i, (Finset.mem_filter.1 hi).2]

variable (hfred : ∀ J ∈ 𝒥, HasFredholmDiscs p Tα Tβ J)

include hfred

/-- At a section of a disc the derivative of a family in the section is Fredholm, so its kernel
is finite-dimensional. -/
theorem finiteDimensional_ker_slice (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {J : 𝒥} {v : C(closedBall (0 : ℂ) 1, X)}
    (hv : IsDiscBetween Tα Tβ J.1 x y v) {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ v) {m : ℕ}
    (Y' : Fin m → Y) :
    FiniteDimensional ℝ ((fderiv ℝ (stripMap (chartLead Φ fun c => (S.family J Y' c).1)
      (chartZero Φ fun c => (S.family J Y' c).1)) (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) (StripSections d p))).ker := by
  obtain ⟨U, h₁⟩ := S.exists_isFamilyThrough J Y'
  have hsc := hT.isStripCoeff h h₁.isOpen (fun c => (S.family J Y' c).1)
    (fun c _ => S.isTamedPath _ (S.family J Y' c).2) h₁.contDiffOn
  have hd := ((TR.contDiffOn_stripMap (p := p) hp hp' hsc).contDiffAt
    ((TR.isOpen_stripDomain hp hp' hsc.isOpen ρ).mem_nhds (x := (0, ξ))
      ⟨h₁.zero_mem, hξ.1⟩)).differentiableAt (by simp)
  have hd' := ((TR.contDiffOn_stripMap (p := p) hp hp' (hT.isStripCoeff_const
    (S.isTamedPath _ (S.family J Y' 0).2) h (EuclideanSpace ℝ (Fin 0)))).contDiffAt
      ((TR.isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds
        (x := ((0 : EuclideanSpace ℝ (Fin 0)), ξ)) ⟨mem_univ _, hξ.1⟩)).differentiableAt (by simp)
  rw [TR.fderiv_slice Φ (fun c => (S.family J Y' c).1) 0 ξ hd hd', h₁.apply_zero]
  exact (hfred J.1 J.2 x y v hv Φ Ψ V W ρ R h ξ hξ).finite_ker

/-- Where a family in given directions has an onto derivative at the section of a disc, its small
singular parameters near this disc are null. -/
theorem isNullSingularAt [T2Space X] (hfin : (Tα ∩ Tβ).Finite) (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (J : 𝒥) {v : C(closedBall (0 : ℂ) 1, X)}
    (hv : IsDiscBetween Tα Tβ J.1 x y v) {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ v) {m : ℕ}
    (Y' : Fin m → Y)
    (hsurj : Function.Surjective (fderiv ℝ
      (stripMap (chartLead Φ fun c => (S.family J Y' c).1)
        (chartZero Φ fun c => (S.family J Y' c).1)) (0, ξ)))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : X → E) (K : ℝ) :
    IsNullSingularAt (fun J : 𝒥 => pieceSet Tα Tβ e K J.1)
      (fun J : 𝒥 => IsRegularBetween p Tα Tβ J.1) (S.family J Y') v := by
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  obtain ⟨U, h₁⟩ := S.exists_isFamilyThrough J Y'
  have := S.finiteDimensional_ker_slice hT hfred hp hp' h hv hξ Y'
  set F := S.family J Y'
  have hFt : ∀ c, IsTamedPath Tα Tβ (F c).1 := fun c => S.isTamedPath _ (F c).2
  have hsc := hT.isStripCoeff h h₁.isOpen (fun c => (F c).1) (fun c _ => hFt c) h₁.contDiffOn
  have hconst : ∀ (c : EuclideanSpace ℝ (Fin m)) (η : StripSections d p),
      (c, η) ∈ stripDomain (d := d) (p := p) U ρ → DifferentiableAt ℝ
      (stripMap (chartLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => (F c).1)
        (chartZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => (F c).1))
      ((0 : EuclideanSpace ℝ (Fin 0)), η) := by
    intro c η hcη
    have hmem : ((0 : EuclideanSpace ℝ (Fin 0)), η) ∈
        stripDomain (d := d) (p := p) univ ρ := ⟨mem_univ _, hcη.2⟩
    exact ((TR.contDiffOn_stripMap (p := p) hp hp' (hT.isStripCoeff_const (hFt c) h
      (EuclideanSpace ℝ (Fin 0)))).contDiffAt ((TR.isOpen_stripDomain hp hp' isOpen_univ
        ρ).mem_nhds hmem)).differentiableAt (by simp)
  have hsec : ∀ O ∈ 𝓝 ξ, ∃ N ∈ 𝓝 v, ∃ δ > 0, ∀ c, ‖c‖ < δ → ∀ w ∈ N,
      IsDiscBetween Tα Tβ (F c).1 x y w → ∃ η ∈ O, IsSectionOf Φ ρ η w ∧
        stripMap (chartLead Φ fun c => (F c).1) (chartZero Φ fun c => (F c).1) (c, η) = 0 := by
    intro O hO
    have ht : Tendsto (fun q : EuclideanSpace ℝ (Fin m) × C(closedBall (0 : ℂ) 1, X) =>
        ((F q.1).1, q.2)) (𝓝 0 ×ˢ 𝓝 v) (𝓝 (J.1, v)) := by
      have hc : Tendsto (fun c => (F c).1) (𝓝 0) (𝓝 J.1) := by
        have hc := (continuous_subtype_val.tendsto (F 0)).comp h₁.continuousAt.tendsto
        rwa [h₁.apply_zero] at hc
      rw [nhds_prod_eq]
      exact hc.prodMap tendsto_id
    obtain ⟨s, hs, N, hN, hsub⟩ := mem_prod_iff.1 (ht.eventually
      (hT.eventually_exists_section_mem (S.isTamedPath _ J.2) (hfred _ J.2) h hp hp' hv hξ hO))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hs
    refine ⟨N, hN, δ, hδ, fun c hc w hw hQ => ?_⟩
    obtain ⟨⟨η, hη⟩, hin⟩ := hsub (mk_mem_prod (hball (mem_ball_zero_iff.2 hc)) hw) (hFt c) hQ
    exact ⟨η, hin η hη, hη,
      IsDiscBetween.stripMap_eq_zero (F := fun c => (F c).1) h (hFt c).1 hQ hη⟩
  have hξD : ((0 : EuclideanSpace ℝ (Fin m)), ξ) ∈ stripDomain (d := d) (p := p) U ρ :=
    ⟨h₁.zero_mem, hξ.1⟩
  obtain ⟨N, hN, δ, hδ, hnull⟩ := TR.exists_nhds_null_singular h (J := fun c => (F c).1)
    (TR.isOpen_stripDomain hp hp' hsc.isOpen ρ) (TR.contDiffOn_stripMap hp hp' hsc) hconst hξD hsurj
    (u := v) (fun c w => IsDiscBetween Tα Tβ (F c).1 x y w) hsec
  refine ⟨_, inter_mem hN (eventually_ends_eq (d := d) hfin hv.isWhitneyDisk), δ, hδ,
    measure_mono_null ?_ hnull⟩
  rintro c ⟨hc, w, ⟨hwp, hwN, hwends⟩, hnot⟩
  obtain ⟨x', y', hdw⟩ := exists_isDiscBetween_of_mem_pieceSet hwp
  obtain ⟨rfl, rfl⟩ := hwends _ x' y' hdw
  exact ⟨hc, w, hwN, hdw, fun hw' => hnot ⟨_, _, hdw, hw'⟩⟩

/-- Near a disc where the terms of finitely many directions span with the linearised equation,
these directions give, at the sections of the discs of the same path, an onto derivative in every
family in directions containing them. -/
theorem exists_finset_surjective (hp : 2 < p) (hp' : p ≠ ⊤)
    (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (J : 𝒥) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsDiscBetween Tα Tβ J.1 x y u) {ξ₀ : StripSections d p} (hξ₀ : IsSectionOf Φ ρ ξ₀ u)
    {m₀ : ℕ} {Y₀ : Fin m₀ → Y} (hm : ∀ i, MemLp
      (velocityTerm Φ (vel (Y₀ i) J.1) (stripForm u) (CR.rep ξ₀)) p (volume.restrict strip))
    (hdir : ∀ η, ∃ ξ' : StripSections d p, ∃ c : Fin m₀ → ℝ,
      linearisation Φ J.1 ξ₀ ξ' + ∑ i, c i • (hm i).toLp _ = η) :
    ∃ Ys : Finset Y, ∀ᶠ v in 𝓝 u, IsDiscBetween Tα Tβ J.1 x y v →
      ∃ ξ : StripSections d p, IsSectionOf Φ ρ ξ v ∧ ∀ {m : ℕ} (Y' : Fin m → Y),
        ↑Ys ⊆ range Y' → Function.Surjective (fderiv ℝ
          (stripMap (chartLead Φ fun c => (S.family J Y' c).1)
            (chartZero Φ fun c => (S.family J Y' c).1)) (0, ξ)) := by
  classical
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  obtain ⟨U, h₁⟩ := S.exists_isFamilyThrough J Y₀
  have hsurj := hT.surjective_fderiv_family hp hp' S.isTamedPath hu h hξ₀ (fun i => ⟨i, rfl⟩) hm
    hdir h₁
  have hsc := hT.isStripCoeff h h₁.isOpen (fun c => (S.family J Y₀ c).1)
    (fun c _ => S.isTamedPath _ (S.family J Y₀ c).2) h₁.contDiffOn
  set f₀ := stripMap (p := p) (chartLead Φ fun c => (S.family J Y₀ c).1)
    (chartZero Φ fun c => (S.family J Y₀ c).1)
  have hopen := TR.isOpen_stripDomain (d := d) (p := p) hp hp' hsc.isOpen ρ
  have hmem : ((0 : EuclideanSpace ℝ (Fin m₀)), ξ₀) ∈ stripDomain (d := d) (p := p) U ρ :=
    ⟨h₁.zero_mem, hξ₀.1⟩
  have hfd : ContinuousAt (fun ξ : StripSections d p => fderiv ℝ f₀ (0, ξ)) ξ₀ :=
    (((TR.contDiffOn_stripMap hp hp' hsc).continuousOn_fderiv_of_isOpen hopen
      (by simp)).continuousAt (hopen.mem_nhds hmem)).comp_of_eq
        (continuous_const.prodMk continuous_id).continuousAt rfl
  have := S.finiteDimensional_ker_slice hT hfred hp hp' h hu hξ₀ Y₀
  have := finiteDimensional_ker_of_comp_inr (fderiv ℝ f₀ (0, ξ₀))
  have hO : ∀ᶠ ξ in 𝓝 ξ₀, Function.Surjective (fderiv ℝ f₀ (0, ξ)) :=
    hfd.eventually (eventually_surjective_of_closedComplemented hsurj
      (Submodule.ClosedComplemented.of_finiteDimensional _))
  have hsec := hT.eventually_exists_section_mem (S.isTamedPath _ J.2) (hfred _ J.2) h hp hp' hu hξ₀
    hO
  rw [nhds_prod_eq] at hsec
  refine ⟨Finset.univ.image Y₀, hsec.curry.self_of_nhds.mono fun v hv hd => ?_⟩
  obtain ⟨⟨ξ, hξ⟩, hall⟩ := hv (S.isTamedPath _ J.2) hd
  exact ⟨ξ, hξ, fun {m} Y' hY => S.surjective_fderiv_of_subset hT hp hp' h J
    (fun i => hY (Finset.mem_image_of_mem Y₀ (Finset.mem_univ i))) hξ.1 (hall ξ hξ)⟩

/-- **Generic regularity.**  For a generic path of the stock every non-constant disc is
regular, when every such disc of every path has spanning directions. -/
theorem exists_isGδ_dense [BaireSpace 𝒥] [FirstCountableTopology 𝒥] (hp : 2 < p) (hp' : p ≠ ⊤)
    {N : ℕ} {e : X → EuclideanSpace ℝ (Fin N)} (T : IsStripTarget (E := Fin d → ℂ) Tβ Tα e)
    (hspan : ∀ J ∈ 𝒥, ∀ x y u, IsDiscBetween Tα Tβ J x y u → (∃ z z', u z ≠ u z') →
      HasSpanningDirections p Tα Tβ vel J x y u) :
    ∃ G : Set 𝒥, IsGδ G ∧ Dense G ∧ ∀ J ∈ G, ∀ x y u, IsDiscBetween Tα Tβ J.1 x y u →
      (∃ z z', u z ≠ u z') → IsRegularDisc p J.1 Tα Tβ x y u := by
  have hemb := T.isClosedEmbedding.isEmbedding
  have : T2Space X := hemb.t2Space
  have : RegularSpace X := hemb.isInducing.regularSpace
  have : SecondCountableTopology X := hemb.secondCountableTopology
  have hfin : (Tα ∩ Tβ).Finite := inter_comm Tβ Tα ▸ T.finite_inter
  have hk : ∀ k : ℕ, (0 : ℝ) < k + 1 := fun k => by positivity
  have hreg : ∀ k : ℕ, TR.IsRegularityOpen (fun J : 𝒥 => pieceSet Tα Tβ e (k + 1) J.1)
      fun J : 𝒥 => IsRegularBetween p Tα Tβ J.1 := by
    rintro k J J₀ hJ u u₀ hu - hlim ⟨x, y, h₀, hreg⟩
    have hd : ∀ᶠ n in atTop, IsDiscBetween Tα Tβ (J n).1 x y (u n) := by
      filter_upwards [hlim.eventually (eventually_ends_eq (d := d) hfin h₀.isWhitneyDisk)] with n hn
      obtain ⟨x', y', hd⟩ := exists_isDiscBetween_of_mem_pieceSet (hu n)
      obtain ⟨rfl, rfl⟩ := hn _ x' y' hd
      exact hd
    filter_upwards [hd, hT.eventually_isRegularDisc (S.isTamedPath _ J₀.2) (hfred _ J₀.2) hp hp'
      (fun n => S.isTamedPath _ (J n).2) ((continuous_subtype_val.tendsto J₀).comp hJ) hd h₀ hlim
      hreg] with n h₁ h₂
    exact ⟨x, y, h₁, h₂⟩
  have hpert : ∀ (k : ℕ) (J : 𝒥), ∀ u ∈ pieceSet Tα Tβ e (k + 1) J.1, ∃ Ys : Finset Y, ∃ N ∈ 𝓝 u,
      ∀ {m : ℕ} (Y' : Fin m → Y), ↑Ys ⊆ range Y' → ∀ v ∈ pieceSet Tα Tβ e (k + 1) J.1 ∩ N,
        IsNullSingularAt (fun J : 𝒥 => pieceSet Tα Tβ e (k + 1) J.1)
          (fun J : 𝒥 => IsRegularBetween p Tα Tβ J.1) (S.family J Y') v := by
    intro k J u hu
    obtain ⟨x, y, hd⟩ := exists_isDiscBetween_of_mem_pieceSet hu
    obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ₀, hξ₀, m₀, Y₀, hm, hdir⟩ :=
      hspan _ J.2 x y u hd (exists_ne_of_mem_pieceSet (hk k) hu)
    obtain ⟨Ys, hev⟩ := S.exists_finset_surjective hT hfred hp hp' h J hd hξ₀ hm hdir
    refine ⟨Ys, _, hev.and (eventually_ends_eq (d := d) hfin hd.isWhitneyDisk),
      fun {m} Y' hY v hv => ?_⟩
    obtain ⟨hvp, hsurj, hends⟩ := hv
    obtain ⟨x', y', hdv⟩ := exists_isDiscBetween_of_mem_pieceSet hvp
    obtain ⟨rfl, rfl⟩ := hends _ x' y' hdv
    obtain ⟨ξ, hξ, hs⟩ := hsurj hdv
    exact S.isNullSingularAt hT hfred hfin hp hp' h J hdv hξ Y' (hs Y' hY) e (k + 1)
  obtain ⟨G, hGδ, hGd, hG⟩ := TR.exists_isGδ_dense_regular
    (fun J {_} y => S.family J y)
    (fun J {_} y => (S.exists_isFamilyThrough J y).choose_spec.apply_zero)
    (fun J {_} y => (S.exists_isFamilyThrough J y).choose_spec.continuousAt)
    (fun k => hT.isSeqCompactFamily_pieceSet T S.isTamedPath (hk k)) hreg hpert
  refine ⟨G, hGδ, hGd, fun J hJ x y u hu hne => ?_⟩
  have hJt := S.isTamedPath _ J.2
  obtain ⟨hsm, hends⟩ :=
    hT.smooth_disc hJt hu.left_mem hu.right_mem hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨k, hk⟩ := exists_mem_pieceSet T.contMDiff hemb.injective hu.left_mem hu.right_mem hJt.1
    hu.isWhitneyDisk hu.isHolomorphicDisk hsm hends hne
  obtain ⟨x', y', hu', hr⟩ := hG J hJ k u hk
  obtain ⟨rfl, rfl⟩ := hu.ends_eq hu'
  exact hr

end IsPathStock

end SeidelSmith
