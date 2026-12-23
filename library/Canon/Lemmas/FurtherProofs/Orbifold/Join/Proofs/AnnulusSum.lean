/-
The join of two orbifolds as a composite of bordisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.LocalGroups
import Canon.Lemmas.FurtherProofs.Orbifold.Join.CollaredForms
import Canon.Lemmas.FurtherProofs.Orbifold.Join.FixedEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Given
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.AnnulusCut
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.TubeSymmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.UnfoldForms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerBordisms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.PartCounts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ClosedParts

/-!
# The join without an annulus

Two circles cut an annulus from the ring of a join.  There is one solution on the annulus, and the
rest of the join is the cylinder over the divided orbifold without two tubes.  So the numbers of
solutions on the join are those on this cylinder, up to a boundary.

## Main result

* `FurtherProofs.Orbifold.Join.IsJoin.sub_mem_range_boundary`
-/

open scoped Manifold Quaternion
open Set Real

noncomputable section

namespace FurtherProofs.Orbifold.Join

open InstantonKnot.Join (far fold)
open OrbifoldSpace

/-- Polar coordinates on the imaginary axis. -/
private theorem re_toPlane_halfPolar_eq_zero {S X : Type*} {o : Bool} {k : X → S × Circle}
    {p : ℝ × X} : (toPlane (halfPolar o k p)).re = 0 ↔ ((k p.2).2 : ℂ).re = 0 := by
  have h1 := exp_pos (2 * π * ((p.1 - 1) / 2))
  cases o
  · have h2 : toPlane (halfPolar false k p) =
      -((exp (2 * π * ((p.1 - 1) / 2)) : ℝ) * (k p.2).2 : ℂ)⁻¹ := rfl
    rw [h2]
    simp [-Complex.ofReal_exp, h1.ne']
  · have h2 : toPlane (halfPolar true k p) =
      (exp (2 * π * ((p.1 - 1) / 2)) : ℝ) * (k p.2).2 := rfl
    rw [h2]
    simp [-Complex.ofReal_exp, h1.ne']

variable {S Y Z : Type*} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace Z]
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {i : OpenPartialHomeomorph (ℝ × Y) Z}
  {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z} {t : Z → ℝ} in
/-- Off the imaginary axis and the unit circle the ring does not meet the copies of `S`. -/
private theorem IsJoin.apply_mem_image (h : IsJoin u i r t) (hu : IsPair u) {p : ℝ × ℝ × S}
    (hp : (toPlane p).re ≠ 0) (h1 : ‖toPlane p‖ ≠ 1) :
    r p ∈ i '' (univ ×ˢ {x | ∀ o s, u o (0, s) ≠ x}) := by
  refine ⟨cross u p, ⟨trivial, fun o s hs => ?_⟩,
    (h.apply_right p (fun h0 => hp (congrArg Complex.re h0)) h1).symm⟩
  have h2 : 0 = (fold (toPlane p)).re := (Prod.ext_iff.1 (hu.apply_eq_iff.1 hs).2).1
  have h3 : (fold (toPlane p)).re = (toPlane p).re * (1 - (Complex.normSq (toPlane p))⁻¹) / 2 := by
    simp [fold, Complex.inv_re]
    ring
  have h4 := (mul_eq_zero.1 (div_eq_zero_iff.1 (h3.symm.trans h2.symm) |>.resolve_right
    two_ne_zero)).resolve_left hp
  have h5 : Complex.normSq (toPlane p) = 1 := inv_eq_one.1 (sub_eq_zero.1 h4).symm
  rw [Complex.normSq_eq_norm_sq, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h5
  exact h1 h5

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [J.Boundaryless] {S Y Z : Type}
  [TopologicalSpace S] [CompactSpace S] [ConnectedSpace S] [OrbifoldSpace J S] [TopologicalSpace Y]
  [T2Space Y] [OrbifoldSpace (𝓡 3) Y] [TopologicalSpace Z] [T2Space Z]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) Z] {T : MetricFrame (𝓡 3) Y 3} {TS : MetricFrame J S 2}
  {T₀ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) Z 4} {G : QuaternionBundle TS} {F : QuaternionBundle T}
  {F₀ : QuaternionBundle T₀} {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}
  {i : OpenPartialHomeomorph (ℝ × Y) Z} {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z} {t : Z → ℝ}
  {ι η : Type} [Fintype ι] [Fintype η] [DecidableEq ι] [DecidableEq η] {N : ι → FloerSlice}
  {K : η → FloerSlice} {SN : ∀ j, (N j).Symmetry} {SK : ∀ j, (K j).Symmetry}
  {y : ∀ j, (N j).Space → Y} {m : ∀ j, (N j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {k : ∀ j, (K j).Space → S × Circle} {n : ∀ j, (K j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {α : ℝ × Y → Matrix (Fin 4) (Fin 4) ℝ} {α₀ : Z → Matrix (Fin 4) (Fin 4) ℝ} {ξ : S → ℍ[ℝ]}
  {b : ℝ} {ρ : ι → ℕ} {σ : η ⊕ η → ℕ}

omit [J.Boundaryless] [CompactSpace S] [ConnectedSpace S] [T2Space Z] in
/-- Two-forms near the circles of the ring. -/
private theorem IsRingSymmetry.isFormNear_halfPolar (hK : IsRingSymmetry G SK k n)
    (hS : ∀ s : S, lift s ∈ (regular : Set (Cover J S))) (hs : r.source = {p | toPlane p ≠ 0})
    (hr : TS.cylinder.cylinder.IsPositive T₀ r)
    (hα : ∀ p ∈ r.source, IsPulledBackAt TS.cylinder.cylinder T₀ r α₀ p areaForm) (o : Bool) (j : η)
    {p : ℝ × (K j).Space} (hp : 0 < p.1) :
    (SK j).IsFormNear T₀ (fun p => r (halfPolar o (k j) (-(1 + p.1)⁻¹, p.2))) α₀ p := by
  have h1 : halfPolar o (k j) (-(1 + p.1)⁻¹, p.2) ∈ r.source := hs.ge
    (norm_pos_iff.1 ((exp_pos _).trans_eq norm_toPlane_halfPolar.symm))
  refine (hK.isFormNear_of_eq hS (f := fun p => halfPolar o (k j) (-(1 + p.1)⁻¹, p.2))
    (.of_forall fun _ => rfl)).comp ?_ h1 hr (hα _ h1)
  refine ContinuousAt.comp' (g := polar o (k j)) (hK.isRing.isCoveredAt_polar o j _).continuousAt
    (.prodMk (.div_const (.sub (.neg (.inv₀ ?_ ?_)) continuousAt_const) 2) continuousAt_snd)
  · exact continuousAt_const.add continuousAt_fst
  · positivity

/-- **The join is cut along two circles of the ring**: the numbers of solutions on the join are
those on the complement of two tubes in the cylinder over `Y`, up to a boundary. -/
theorem IsJoin.sub_mem_range_boundary (h : IsJoin u i r t) (hu : IsCollared G F u SN y m α)
    (hK : IsRingSymmetry G SK k n) (hS : ∀ s : S, lift s ∈ (regular : Set (Cover J S)))
    (hξ : G.IsSmooth ξ) (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0)
    (hi : F.cylinder.AgreesAlong F₀.toMetricBundle i)
    (hr : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle r) (hα : T₀.IsOrientingForm α₀)
    (hαi : ∀ p ∈ i.source, IsPulledBackAt T.cylinder T₀ i α₀ p (α p))
    (hαr : ∀ p ∈ r.source, IsPulledBackAt TS.cylinder.cylinder T₀ r α₀ p areaForm)
    (hb : far ≤ b) {X : Bordism N N} {a V}
    (hX : X.IsPart F₀ univ (fun j p => i (p.1 - b, y j p.2)) (fun j p => i (p.1 + b, y j p.2))
      (fun j p => m j p.2) (fun j p => m j p.2) a V)
    {L : Bordism (Sum.elim N noSlice) (Sum.elim N (Sum.elim K K))} {a' V'}
    (hL : L.IsPart F.cylinder {x | ∀ o p, tube (u o) p = x → exp π < ‖toPlane p‖}
      (Sum.rec (fun j p => (p.1 - b, y j p.2)) fun i => i.elim)
      (Sum.rec (fun j p => (p.1 + b, y j p.2))
        (Sum.rec (fun j p => tube (u false) (halfPolar false (k j) (-(1 + p.1)⁻¹, p.2)))
          fun j p => tube (u true) (halfPolar false (k j) (-(1 + p.1)⁻¹, p.2))))
      (Sum.rec (fun j p => m j p.2) fun i => i.elim)
      (Sum.rec (fun j p => m j p.2) (Sum.rec (fun j p => n j p.2) fun j p => n j p.2)) a' V')
    {w : X.OrientingForm SN SN} (hw : w.IsFrom T₀ a α₀)
    {w' : L.OrientingForm (Sum.rec SN noSymmetry) (Sum.rec SN (Sum.rec SK SK))}
    (hw' : w'.IsFrom T.cylinder a' α) (hσ : ∀ j e, ρ j < σ e) {c c'}
    (hc : X.IsOrbitCount ρ ρ w c)
    (hc' : L.IsOrbitCount (Sum.elim ρ isEmptyElim) (Sum.elim ρ σ) w' c') (κ : ∀ j, (SK j).Orbit) :
    c - (fun s t => c' (Sum.rec s isEmptyElim) (Sum.rec t (Sum.rec κ κ)) : OrbitEntries SN SN) ∈
      (OrbitEntries.boundary ρ ρ).range := by
  have (j : ι) : Nonempty (SliceType.datum (N j)).Slice := inferInstanceAs (Nonempty (N j).Space)
  have (j : η) : Nonempty (SliceType.datum (K j)).Slice := inferInstanceAs (Nonempty (K j).Space)
  obtain ⟨⟨j₀, x₀⟩, -⟩ := hu.isDivision.bijective.2 (u true (0, Classical.arbitrary S))
  have : Nonempty ι := ⟨j₀⟩
  have : Nonempty Y := ⟨y j₀ x₀⟩
  obtain ⟨X₁, L₁, A, left, right, d, d', a₀, a₁, a₂, V₀, V₁, V₂, hX₁, hl, hr', hXp, hLp, hAp⟩ :=
    h.exists_annulusCut hu.isPair hu.agreesAlong hi hr hu.isDivision.hasIndexStep hu.isDivision
      hK.isRing hb
  obtain ⟨e, he, heF⟩ := h.exists_isUnfolding hu.isPair hu.agreesAlong hi
  have hLp' := he.isPart_annulusCut heF h hb hLp
  -- two-forms on the parts
  have hrα := hK.isFormNear_halfPolar hS h.source_right hr.isPositive hαr
  obtain ⟨w₀, hw₀⟩ := hXp.exists_orientingForm (S := Sum.rec SN noSymmetry)
    (S' := Sum.rec SN noSymmetry) hα (Sum.rec (hw.isFormNear_incoming hX) fun e => e.elim)
    (Sum.rec (hw.isFormNear_outgoing hX) fun e => e.elim)
  obtain ⟨w₁, hw₁⟩ := hLp.exists_orientingForm (S := Sum.rec SN noSymmetry)
    (S' := Sum.rec SN (Sum.rec SK SK)) hα (Sum.rec (hw.isFormNear_incoming hX) fun e => e.elim)
    (Sum.rec (hw.isFormNear_outgoing hX)
      (Sum.rec (fun j => ⟨0, fun _ => hrα true j⟩) fun j => ⟨0, fun _ => hrα false j⟩))
  obtain ⟨w₂, hw₂⟩ := hAp.exists_orientingForm (S := Sum.rec noSymmetry (Sum.rec SK SK))
    (S' := Sum.rec noSymmetry noSymmetry) isOrientingForm_areaForm (Sum.rec (fun e => e.elim)
      (Sum.rec (fun j => ⟨0, fun p hp => hK.isFormNear_of_eq hS (.of_forall fun _ => rfl)⟩)
        fun j => ⟨0, fun p hp => hK.isFormNear_of_eq hS (.of_forall fun _ => rfl)⟩))
    (Sum.rec (fun e => e.elim) fun e => e.elim)
  have hAr {x} (hx : x ∈ a₂.target) : x ∈ r.source :=
    h.source_right.ge (norm_pos_iff.1 ((exp_pos _).trans (hAp.target_eq.le hx).1))
  have hp₁ : w₁.IsPullback w₀ left := hw₁.isPullback hw₀ hα hX₁.agreesAlong_left.isPositive
    hXp.isPositive fun x _ => ⟨hLp.source_eq.ge trivial, hXp.source_eq.ge trivial, hl x⟩
  have hp₂ : w₂.IsPullback w₀ right :=
    Bordism.OrientingForm.IsFrom.isPullback (j := a₂.trans r)
      (fun x hx => (hw₂ x hx.1).trans (hαr _ hx.2)) hw₀ hα hX₁.agreesAlong_right.isPositive
      hXp.isPositive fun x _ => ⟨⟨hAp.source_eq.ge trivial,
        hAr (a₂.map_source (hAp.source_eq.ge trivial))⟩, hXp.source_eq.ge trivial, hr' x⟩
  -- their numbers
  obtain ⟨c₁, hc₁⟩ := Bordism.exists_isOrbitCount w₁ hc'.1 hc'.2.1
  obtain ⟨c₂, hc₂⟩ := Bordism.exists_isOrbitCount w₂ (r := Sum.elim isEmptyElim σ)
    (r' := isEmptyElim) ((Function.injective_of_subsingleton _).sumElim
      (fun i j hij => Sum.inr_injective (hc'.2.1 hij)) fun k => k.elim)
    (Function.injective_of_subsingleton _)
  have : Nonempty L₁.Space := ⟨L₁.incoming (.inl j₀) (0, x₀)⟩
  have : Nonempty A.Space := by
    obtain ⟨⟨j, x⟩, -⟩ := hK.isRing.bijective.2 (Classical.arbitrary S, 1)
    exact ⟨A.incoming (.inr (.inl j)) (0, x)⟩
  have (e : η ⊕ η) : Subsingleton ((Sum.rec SK SK : ∀ e, (Sum.elim K K e).Symmetry) e).Orbit :=
    Sum.rec hK.subsingleton hK.subsingleton e
  -- the automorphisms of the join keep the lines which avoid the copies of `S`
  have hneck {U} (hU : U ∈ X₁.symmetries (Sum.rec SN noSymmetry) (Sum.rec SN noSymmetry)) (o : Bool)
      {j : η} {c e e'} (hc : X₁.IsNeck (K := K j) left right e e' c)
      (he : ∀ p, 1 < p.1 → a₁ (e p) = r (halfPolar o (k j) (-(1 + p.1)⁻¹, p.2)))
      {t : ℝ} (ht : |t| < 1) : (fun x => U (c (t, x))) ∈ (SK j).group := by
    refine (hK.group_eq j).ge (hXp.slice_mem_innerOver hi hu.isDivision
      hu.isPair.isOpen_compl_middles (fun q hq => h.source_left.ge fun ⟨_, o, s, h2⟩ =>
        hq.2 o s h2) (fun j => (hu.group_eq j).le) hU hc.source_eq hc.agreesAlong (s := -(1 / 4))
      (by norm_num [abs_div]) (fun x hx => ?_) ht)
    rw [hc.apply_neg (1 / 4) x (by norm_num) (by norm_num), hl, he _ (by norm_num)]
    refine h.apply_mem_image hu.isPair (re_toPlane_halfPolar_eq_zero.not.2 hx) ?_
    rw [norm_toPlane_halfPolar, Ne, exp_eq_one_iff, mul_eq_zero, not_or]
    exact ⟨pi_ne_zero, by cases o <;> norm_num⟩
  have h2 := hX₁.isOrbitCount_of_subsingleton (SK := Sum.rec SK SK) hp₁ hp₂
    (fun U hU => Sum.rec
      (fun j => ⟨1, one_pos, fun t => hneck hU true (hX₁.isNeck (.inl j))
        (hLp.outgoing (.inr (.inl j)))⟩)
      fun j => ⟨1, one_pos, fun t => hneck hU false (hX₁.isNeck (.inr j))
        (hLp.outgoing (.inr (.inr j)))⟩)
    (fun g hg => exists_symmetry_tubes hu.isPair hu.agreesAlong hu.isDivision hK.isRing hξ h1 hLp'
      hu.group_eq hu.group_eq hK.group_eq hK.group_eq hg)
    (Sum.rec hK.degree_eq hK.degree_eq) (r := Sum.elim ρ isEmptyElim)
    (r' := Sum.elim ρ isEmptyElim) (r₁' := Sum.elim ρ σ) (r₂ := Sum.elim isEmptyElim σ)
    (r₂' := isEmptyElim) hc'.1 hc'.1 (fun _ _ => .rfl) (fun _ _ => .rfl) hσ (n := c₁) (n' := c₂)
  have h3 := hXp.comp_sub_mem_range_boundary (e := (Equiv.sumEmpty ι Empty).symm)
    (e' := (Equiv.sumEmpty ι Empty).symm) (r := Sum.elim ρ isEmptyElim)
    (r' := Sum.elim ρ isEmptyElim) hX hα hw₀ hw hc (h2 hc₁ hc₂ (Sum.rec κ κ))
    (p := fun s => Sum.rec s isEmptyElim) (fun _ _ => rfl) (q := fun t => Sum.rec t isEmptyElim)
    fun _ _ => rfl
  have h4 := OrbitEntries.rec_mem_range_boundary (c := c' - c₁)
    (Sum.rec hK.degree_eq hK.degree_eq)
    (hLp'.sub_mem_range_boundary hL hu.isOrientingForm (w := w₁) (fun x hx => (hw₁ x hx.1).trans
      (he.isPulledBackAt heF.isPositive hi.isPositive hu.isPair
        (fun o => (agreesAlong_tube (hu.agreesAlong o)).isPositive) hS hu.isOrientingForm
        hu.isPulledBackAt hα hαi hx.2)) hw' hc₁ hc') (Sum.rec κ κ)
  have h5 := hK.annulus hAp hw₂ hc₂ κ
  refine (congrArg (· ∈ (OrbitEntries.boundary ρ ρ).range) (funext₂ fun s t => ?_)).mp
    (neg_mem (add_mem h3 h4))
  have h6 (p q r z : ℤ) (hz : z = 1) : -((p * z - q) + (r - p)) = q - r := by
    rw [hz]
    ring
  exact h6 _ _ _ _ h5

end FurtherProofs.Orbifold.Join
