/-
Bundles which are isomorphic to a crossing of bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.GivenFibres
import Canon.Lemmas.FurtherProofs.Orbifold.Join.ExistsCrossing
import Canon.Lemmas.FurtherProofs.Orbifold.Join.InverseCrossing

/-!
# Crossings up to isomorphisms of the bundles

An orbifold is cut along two copies of `S` and glued again crosswise.  If a bundle over it is
isomorphic to one over `S` on the collars, then there is such a bundle over the new orbifold which
agrees with it elsewhere.

## Main definition

* `FurtherProofs.Orbifold.Join.IsCoveredCrossing`: the bundles with the isomorphisms.

## Main results

* `FurtherProofs.Orbifold.Join.IsCoveredCrossing.symm`: the inverse.
* `FurtherProofs.Orbifold.Join.IsPair.exists_isCoveredCrossing`
-/

open scoped Manifold ContDiff Quaternion Topology MeasureTheory
open Set

noncomputable section

namespace OpenPartialHomeomorph

/-- Functions which are carried by a partial homeomorphism are measurable. -/
theorem measurable_ite_symm {X Z V : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [MeasurableSpace V] [Nonempty X] (e : OpenPartialHomeomorph X Z) {f : X → V} {g : Z → V}
    [DecidablePred (· ∈ e.target)] (hf : Measurable[borel X] f) (hg : Measurable[borel Z] g) :
    Measurable[borel Z] fun z => if z ∈ e.target then f (e.symm z) else g z := by
  classical
  borelize X Z
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have h1 : Measurable (e.target.piecewise e.symm fun _ => x₀) :=
    e.continuousOn_symm.measurable_piecewise continuousOn_const e.open_target.measurableSet
  have h2 : (fun z => if z ∈ e.target then f (e.symm z) else g z) = fun z =>
      if z ∈ e.target then (f ∘ e.target.piecewise e.symm fun _ => x₀) z else g z := by
    ext z
    split_ifs with hz
    · rw [Function.comp_apply, piecewise_eq_of_mem _ _ _ hz]
    · rfl
  rw [h2]
  exact Measurable.ite e.open_target.measurableSet (hf.comp h1) hg

end OpenPartialHomeomorph

namespace FurtherProofs.Orbifold.Join

open MetricBundle (exists_agreesAlong_of_agreesAt)
open OrbifoldSpace (proj)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y Y' : Type} [TopologicalSpace Y]
  [OrbifoldSpace I Y] [TopologicalSpace Y'] [OrbifoldSpace I Y']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S : Type}
  [TopologicalSpace S] [OrbifoldSpace I' S] {n : ℕ} {T : MetricFrame I Y (n + 1)}
  {T' : MetricFrame I Y' (n + 1)} {TS : MetricFrame I' S n}

/-- A crossing of bundles is one of the frames. -/
theorem IsCrossing.isFrameCrossing {G : QuaternionBundle TS} {F : QuaternionBundle T}
    {F' : QuaternionBundle T'} {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}
    {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'} {Ψ : Y ≃ Y'} (h : IsCrossing G F F' u v Ψ) :
    IsFrameCrossing TS T T' u v Ψ where
  isPair := h.isPair
  isPair' := h.isPair'
  apply_of_nonpos := h.apply_of_nonpos
  apply_of_pos := h.apply_of_pos
  isPositive b := (h.agreesAlong b).isPositive
  isPositive' b := (h.agreesAlong' b).isPositive
  exists_isPositive y hy := (h.agreesAt y hy).imp fun _ h1 => ⟨h1.1, h1.2.1, h1.2.2.isPositive⟩

/-- The orbifold `Y'` is `Y`, cut along the middles of the collars `u` of two copies of `S` and
glued again crosswise, by the bijection `Ψ`.  There are bundles which are the same on the collars as
over `S` and agree elsewhere.  They are isomorphic to `F` and `F'`, by the isometries `r` and `r'`,
which agree off the middles. -/
structure IsCoveredCrossing (G : QuaternionBundle TS) (F : QuaternionBundle T)
    (F' : QuaternionBundle T') (u : Bool → OpenPartialHomeomorph (ℝ × S) Y)
    (v : Bool → OpenPartialHomeomorph (ℝ × S) Y') (Ψ : Y ≃ Y') (r : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (r' : Y' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) : Prop where
  exists_isCrossing : ∃ (F₁ : QuaternionBundle T) (F₁' : QuaternionBundle T'),
    F₁.IsCovered F.toMetricBundle (.refl Y) r ∧ F₁'.IsCovered F'.toMetricBundle (.refl Y') r' ∧
      IsCrossing G F₁ F₁' u v Ψ
  measurable (p : ℍ[ℝ]) : @Measurable Y ℍ[ℝ] (borel Y) (borel ℍ[ℝ]) fun y => r y p
  measurable' (p : ℍ[ℝ]) : @Measurable Y' ℍ[ℝ] (borel Y') (borel ℍ[ℝ]) fun y => r' y p
  map_mul (y : Y) (p q : ℍ[ℝ]) : r y (p * q) = r y p * r y q
  map_mul' (y : Y') (p q : ℍ[ℝ]) : r' y (p * q) = r' y p * r' y q
  apply_eq (y : Y) : (∀ b s, u b (0, s) ≠ y) → r' (Ψ y) = r y

namespace IsCoveredCrossing

variable {G : QuaternionBundle TS} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'}
  {Ψ : Y ≃ Y'} {r : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {r' : Y' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  (h : IsCoveredCrossing G F F' u v Ψ r r')
include h

theorem isFrameCrossing : IsFrameCrossing TS T T' u v Ψ := by
  obtain ⟨F₁, F₁', -, -, h1⟩ := h.exists_isCrossing
  exact h1.isFrameCrossing

theorem symm : IsCoveredCrossing G F' F v u Ψ.symm r' r where
  exists_isCrossing := by
    obtain ⟨F₁, F₁', h1, h2, h3⟩ := h.exists_isCrossing
    exact ⟨F₁', F₁, h2, h1, h3.symm⟩
  measurable := h.measurable'
  measurable' := h.measurable
  map_mul := h.map_mul'
  map_mul' := h.map_mul
  apply_eq y hy := by
    rw [← h.apply_eq (Ψ.symm y) fun b s h1 => hy b s
      ((h.isFrameCrossing.apply_of_nonpos b 0 s le_rfl).symm.trans (Ψ.eq_symm_apply.1 h1)),
      Ψ.apply_symm_apply]

/-- The isomorphisms on the collars of the crossing are those on the given ones. -/
theorem apply_collar (b : Bool) {x : ℝ} (hx : x ≠ 0) (s : S) :
    r' (v b (x, s)) = r (u (if x < 0 then b else !b) (x, s)) := by
  have h1 := h.isFrameCrossing
  have h2 (b' : Bool) : r' (Ψ (u b' (x, s))) = r (u b' (x, s)) :=
    h.apply_eq _ fun b₁ s₁ h2 => hx (congrArg Prod.fst (h1.isPair.apply_eq_iff.1 h2).2).symm
  split_ifs with h3
  · rw [← h1.apply_of_nonpos b x s h3.le, h2]
  · rw [← h2, h1.apply_of_pos _ x s (lt_of_le_of_ne (not_lt.1 h3) hx.symm), Bool.not_not]

/-- On the collars the bundle is that over `S`. -/
theorem isCovered (b : Bool) : G.cylinder.IsCovered F.toMetricBundle (u b) fun p => r (u b p) := by
  obtain ⟨F₁, F₁', h1, -, h3⟩ := h.exists_isCrossing
  have h4 := (h3.agreesAlong b).isCovered.trans h1
  rwa [OpenPartialHomeomorph.trans_refl] at h4

/-- Off the middles of the collars the bundles agree. -/
theorem agreesAt [CompactSpace S] [T2Space Y] [Nonempty Y] {y : Y} (hy : ∀ b s, u b (0, s) ≠ y) :
    F.AgreesAt F'.toMetricBundle Ψ y := by
  obtain ⟨F₁, F₁', h1, h2, h3⟩ := h.exists_isCrossing
  obtain ⟨i, hi, hiΨ, h4⟩ := exists_agreesAlong_of_agreesAt h3.isPair.isOpen_compl_middles
    Ψ.injective.injOn h3.agreesAt
  refine ((h4.of_isCovered (R := fun y => (r' y).symm) (R' := fun y => (r y).symm) h2.symm h1.symm
    fun y hy => ?_).agreesAt (hi.ge hy)).congr (.of_forall fun y => (hiΨ y).symm)
  rw [hiΨ, h.apply_eq y (hi.le hy)]

end IsCoveredCrossing

/-- **Crossings exist** for bundles which on the collars are isomorphic to one over `S`. -/
theorem IsPair.exists_isCoveredCrossing [I.Boundaryless] [I'.Boundaryless] [CompactSpace Y]
    [T2Space Y] [CompactSpace S] [T2Space S] [Nonempty S] {G : QuaternionBundle TS}
    {F : QuaternionBundle T} {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} (hu : IsPair u)
    (hp : ∀ b, TS.cylinder.IsPositive T (u b)) {m : Bool → ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hm : ∀ b x p q, m b x (p * q) = m b x p * m b x q)
    (hG : ∀ b, G.cylinder.IsCovered F.toMetricBundle (u b) (m b)) :
    ∃ (Y' : Type) (_ : TopologicalSpace Y') (_ : OrbifoldSpace I Y') (T' : MetricFrame I Y' (n + 1))
      (F' : QuaternionBundle T') (v : Bool → OpenPartialHomeomorph (ℝ × S) Y') (Ψ : Y ≃ Y')
      (r : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (r' : Y' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), CompactSpace Y' ∧ T2Space Y' ∧
        IsCoveredCrossing G F F' u v Ψ r r' ∧
          ∀ b, EqOnRegular (𝓘(ℝ, ℝ).prod I') (fun p => r (u b p)) (m b) univ := by
  classical
  obtain ⟨F₁, R, hR, hFR, hGF⟩ := F.exists_withFibres (fun _ : Bool => G.cylinder) hp hm hG
    fun b b' hb => by
      cases b <;> cases b'
      exacts [absurd rfl hb, hu.disjoint, hu.disjoint.symm, absurd rfl hb]
  obtain ⟨Y', _, _, T', F₁', v, Ψ, _, _, hΨ⟩ := hu.exists_isCrossing fun b => (hGF b).1
  obtain ⟨r, hrm, hr, hrF, hrR⟩ := QuaternionBundle.exists_measurable_of_isCovered hFR hR
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have : Nonempty Y := ⟨u true (0, s₀)⟩
  obtain ⟨i, hi, hiΨ, -⟩ := exists_agreesAlong_of_agreesAt hu.isOpen_compl_middles
    Ψ.injective.injOn hΨ.agreesAt
  let r' (y : Y') : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if y ∈ i.target then r (i.symm y) else .refl ℝ ℍ[ℝ]
  have hr' (y : Y') (p q : ℍ[ℝ]) : r' y (p * q) = r' y p * r' y q := by
    simp only [r']
    split_ifs
    · exact hr _ p q
    · rfl
  have hrm' (p : ℍ[ℝ]) : @Measurable Y' ℍ[ℝ] (borel Y') (borel ℍ[ℝ]) fun y => r' y p := by
    borelize ℍ[ℝ]
    have h1 : (fun y => r' y p) = fun y => if y ∈ i.target then r (i.symm y) p else p :=
      funext fun y => by
        simp only [r']
        split_ifs <;> rfl
    rw [h1]
    exact i.measurable_ite_symm (hrm p) measurable_const
  obtain ⟨F', hF'⟩ := F₁'.exists_isCovered_refl (R := fun y => (r' y).symm)
    (measurable_symm_apply hrm') fun y p q => (r' y).injective (by simp [hr'])
  refine ⟨Y', _, _, T', F', v, Ψ, r, r', ‹_›, ‹_›, ⟨⟨F₁, F₁', hrF, by simpa using hF'.symm, hΨ⟩,
    hrm, hrm', hr, hr', fun y hy => ?_⟩, fun b z hz _ => ?_⟩
  · have h1 : y ∈ i.source := hi.ge hy
    simp only [r', ← hiΨ, if_pos (i.map_source h1), i.left_inv h1]
  · obtain ⟨e, he, -⟩ := hp b (proj z) (hu.mem_source b _)
    have h1 := hrR (OrbifoldSpace.lift (u b (proj z))) (by
      rw [← he.apply_lift]
      exact (he.mem_regular_iff he.lift_mem_source).2 (OrbifoldSpace.lift_mem_regular_iff.2 hz))
    rw [OrbifoldSpace.proj_lift] at h1
    exact h1.trans ((hGF b).2 z hz (hu.mem_source b _))

end FurtherProofs.Orbifold.Join
