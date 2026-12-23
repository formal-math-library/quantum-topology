/-
Bundles with lifts to the unit quaternions which are cut open and glued crosswise.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Frame
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CarriedLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Conjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Given

/-!
# Crossings of bundles with lifts

An orbifold is cut along two copies of `S` and glued again crosswise.  A bundle which comes from `S`
near both copies, together with its lift to the unit quaternions, is glued as well, and so is the
lift.

## Main definition

* `FurtherProofs.Orbifold.Join.IsMarkedCrossing`: crossings of bundles with lifts.

## Main result

* `FurtherProofs.Orbifold.Join.IsFrameCrossing.exists_isMarkedCrossing`
-/

open scoped Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.Join

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y Y' : Type*} [TopologicalSpace Y] [OrbifoldSpace I Y] [TopologicalSpace Y'] [OrbifoldSpace I Y']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [OrbifoldSpace I' S] {n : ℕ} {TS : MetricFrame I' S n}
  {T : MetricFrame I Y (n + 1)} {T' : MetricFrame I Y' (n + 1)}

/-- A crossing of bundles with lifts `p` and `p'` to the unit quaternions over `V` and the
corresponding set, which turn round the points of `w`.  On the collars the lifts are the constant
one of `S` off the points of `P`, and elsewhere they agree. -/
structure IsMarkedCrossing (G : QuaternionBundle TS) (F : QuaternionBundle T)
    (F' : QuaternionBundle T') (u : Bool → OpenPartialHomeomorph (ℝ × S) Y)
    (v : Bool → OpenPartialHomeomorph (ℝ × S) Y') (Ψ : Y ≃ Y') (P : Set S) (V w : Set Y)
    {κ κ' : Type*} (O : κ → Set Y) (p : κ → Y → ℍ[ℝ]) (O' : κ' → Set Y') (p' : κ' → Y' → ℍ[ℝ]) :
    Prop extends IsCrossing G F F' u v Ψ where
  isUnitLift : F.IsUnitLift V O p
  isUnitLift' : F'.IsUnitLift (Ψ '' V) O' p'
  isOddAt : ∀ y ∈ w, F.IsOddAt O p y
  isOddAt' : ∀ y ∈ w, F'.IsOddAt O' p' (Ψ y)
  continuousOn_collar (b k) : ContinuousOn (fun q => p k (u b q)) {q | q.2 ∉ P ∧ u b q ∈ O k}
  continuousOn_collar' (b k) : ContinuousOn (fun q => p' k (v b q)) {q | q.2 ∉ P ∧ v b q ∈ O' k}
  continuousOn_ratio (k l) : ContinuousOn (fun y => (p k y)⁻¹ * p' l (Ψ y))
    {y | (∀ b s, u b (0, s) ≠ y) ∧ y ∈ O k ∧ Ψ y ∈ O' l}

variable {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'}
  {Ψ : Y ≃ Y'}

/-- The constant lift of `S` off the points of `P`, on the collars. -/
private theorem isUnitLift_collars [I.Boundaryless] [I'.Boundaryless] {G : QuaternionBundle TS}
    {F : QuaternionBundle T} (hu : IsPair u)
    (h : ∀ b, G.cylinder.AgreesAlong F.toMetricBundle (u b)) {P : Set S} (hP : IsClosed P)
    (hG : ∀ s ∉ P, ∀ q, G.IsSmoothAt (fun _ => q) s) :
    F.IsUnitLift (⋃ b, u b '' {q | q.2 ∉ P}) (fun b => u b '' {q | q.2 ∉ P}) fun _ _ => 1 where
  isOpen b := (u b).isOpen_image_of_subset_source (hP.isOpen_compl.preimage continuous_snd)
    fun q _ => hu.mem_source b q
  iUnion_eq := rfl
  isUnitFrame b := ⟨fun _ => norm_one, by
    rintro _ ⟨q, hq, rfl⟩ r
    refine ((h b).isCovered.isSmoothAt_comp_iff (hu.mem_source b q)).1 ?_
    simp only [one_mul, inv_one, mul_one]
    exact MetricBundle.IsSmoothAt.comp_snd (hG q.2 hq r)⟩
  continuousOn _ _ := continuousOn_const

/-- A lift is continuous on a collar where it contains the constant one. -/
private theorem continuousOn_collar {F : QuaternionBundle T} {κ : Type*} {V : Set Y} {A : κ → Set Y}
    {r : κ → Y → ℍ[ℝ]} (h : F.IsUnitLift V A r) {a : OpenPartialHomeomorph (ℝ × S) Y}
    (ha : a.source = univ) {P : Set S} {i : κ} (hi : a '' {q | q.2 ∉ P} ⊆ A i)
    (hr : r i = fun _ => 1) (k : κ) :
    ContinuousOn (fun q => r k (a q)) {q | q.2 ∉ P ∧ a q ∈ A k} :=
  ((h.continuousOn i k).comp (a.continuousOn.mono fun q _ => ha ▸ mem_univ q)
    fun q hq => ⟨hi ⟨q, hq.1, rfl⟩, hq.2⟩).congr fun q _ => by simp [hr]

/-- **A bundle with a lift is cut and glued crosswise**, if both come from `S` on the collars.
Before this the bundle is replaced by an isomorphic one. -/
theorem IsFrameCrossing.exists_isMarkedCrossing [I.Boundaryless] [I'.Boundaryless] [CompactSpace S]
    [Nonempty S] [T2Space Y] [T4Space Y'] (h : IsFrameCrossing TS T T' u v Ψ)
    (hS : ∀ x : OrbifoldSpace.Cover I' S, x ∈ OrbifoldSpace.regular)
    {G : QuaternionBundle TS} {F : QuaternionBundle T} {P : Set S} (hP : IsClosed P)
    (hG : ∀ s ∉ P, ∀ q, G.IsSmoothAt (fun _ => q) s)
    (ho : ∀ s ∈ P, G.IsOddAt (fun _ : Unit => Pᶜ) (fun _ _ => 1) s) {V w : Set Y} {κ : Type}
    {O : κ → Set Y} {p : κ → Y → ℍ[ℝ]} (hF : F.IsUnitLift V O p)
    (hFo : ∀ y ∈ w, F.IsOddAt O p y) (hV : ∀ b q, u b q ∈ V ↔ q.2 ∉ P)
    (hw : ∀ b q, u b q ∈ w → q.2 ∈ P) {f : Bool → ℝ × S → ℍ[ℝ]}
    (hf : ∀ b, G.cylinder.IsConjugation F (u b) {q | q.2 ∉ P} (f b))
    (hfp : ∀ b k, ContinuousOn (fun q => (p k (u b q))⁻¹ * f b q) {q | q.2 ∉ P ∧ u b q ∈ O k}) :
    ∃ (F₁ : QuaternionBundle T) (T₁ : MetricFrame I Y' (n + 1)) (F' : QuaternionBundle T₁)
      (μ μ' : Type) (O₁ : μ → Set Y) (p₁ : μ → Y → ℍ[ℝ]) (O' : μ' → Set Y') (p' : μ' → Y' → ℍ[ℝ]),
      T₁.IsIdentification T' (.refl Y') ∧ (∃ R, F₁.IsCovered F.toMetricBundle (.refl Y) R) ∧
        IsMarkedCrossing G F₁ F' u v Ψ P V w O₁ p₁ O' p' := by
  choose m hm hmul hmf using fun b => (hf b).exists_isCovered
  obtain ⟨F₁, R, T₁, F', hR, hFR, hRm, hT₁, hc⟩ := h.exists_isCrossing G F hmul hm
  have hRu (b : Bool) (q : ℝ × S) : R (u b q) = m b q := by
    have h1 := hRm b (OrbifoldSpace.lift q) ⟨mem_univ _, hS _⟩ (by
      rw [OrbifoldSpace.proj_lift]
      exact hc.isPair.mem_source b q)
    rwa [OrbifoldSpace.proj_lift] at h1
  have hρ (y : Y) : ∃ r : ℍ[ℝ], ‖r‖ = 1 ∧ (∀ q, R y q = r * q * r⁻¹) ∧
      ∀ b q, q.2 ∉ P → u b q = y → r = f b q := by
    by_cases hy : ∃ b q, q.2 ∉ P ∧ u b q = y
    · obtain ⟨b, q, hq, rfl⟩ := hy
      refine ⟨f b q, (hf b).norm_eq_one q, fun r => by
        rw [hRu, hmf b q ⟨hc.isPair.mem_source b q, hq⟩], fun b' q' _ h' => ?_⟩
      obtain ⟨rfl, rfl⟩ := hc.isPair.apply_eq_iff.1 h'
      rfl
    · obtain ⟨g, -, hg⟩ := InstantonKnot.exists_conj_of_map_mul (P := ℝ) isOpen_univ convex_univ
        (τ := fun _ => R y) (fun _ => hR y) fun _ => contDiffOn_const
      exact ⟨g 0, (hg 0 (mem_univ 0)).1, (hg 0 (mem_univ 0)).2, fun b q hq h' =>
        absurd ⟨b, q, hq, h'⟩ hy⟩
  choose ρ hρ1 hρR hρf using hρ
  -- the lift over `Y`
  have h1 : (V ∪ ⋃ b, u b '' {q | q.2 ∉ P}) = V := union_eq_left.2 (iUnion_subset fun b => by
    rintro _ ⟨q, hq, rfl⟩
    exact (hV b q).2 hq)
  have hL := (hF.conj hFR hρ1 hρR).sum (isUnitLift_collars hc.isPair hc.agreesAlong hP hG)
    fun k b => by
      refine ((hfp b k).comp ((u b).continuousOn_symm.mono ?_) ?_).congr ?_
      · rintro _ ⟨-, q, -, rfl⟩
        exact (u b).map_source (hc.isPair.mem_source b q)
      · rintro _ ⟨hy, q, hq, rfl⟩
        rw [(u b).left_inv (hc.isPair.mem_source b q)]
        exact ⟨hq, hy⟩
      · rintro _ ⟨-, q, hq, rfl⟩
        simp [(u b).left_inv (hc.isPair.mem_source b q), hρf _ b q hq rfl]
  rw [h1] at hL
  -- the map off the middles
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have : Nonempty Y := ⟨u false (0, s₀)⟩
  obtain ⟨j, hj, hjΨ, hjF⟩ := MetricBundle.exists_agreesAlong_of_agreesAt
    hc.isPair.isOpen_compl_middles Ψ.injective.injOn hc.agreesAt
  have h2 (b : Bool) (q : ℝ × S) : ∃ b', Ψ (u b' q) = v b q := by
    rcases le_or_gt q.1 0 with hq | hq
    · exact ⟨b, hc.apply_of_nonpos b q.1 q.2 hq⟩
    · exact ⟨!b, (hc.apply_of_pos (!b) q.1 q.2 hq).trans (by rw [Bool.not_not])⟩
  have hL' := (hL.image hjF).sum (isUnitLift_collars hc.isPair' hc.agreesAlong' hP hG)
    fun k b => by
      rintro _ ⟨⟨y, hy, rfl⟩, q, hq, h3⟩
      obtain ⟨b', h4⟩ := h2 b q
      obtain rfl : u b' q = y := Ψ.injective (h4.trans (h3.trans (hjΨ y)))
      have h5 := (hL.image hjF).continuousOn k (.inr b')
      exact (h5.continuousAt ((((hL.image hjF).isOpen k).inter ((hL.image hjF).isOpen
        (.inr b'))).mem_nhds ⟨⟨_, hy, rfl⟩, _, ⟨⟨q, hq, rfl⟩, hy.2⟩, rfl⟩)).continuousWithinAt
  have h3 : (j '' (V ∩ j.source) ∪ ⋃ b, v b '' {q | q.2 ∉ P}) = Ψ '' V := by
    ext z
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨b, q, hq, rfl⟩)
      · exact ⟨y, hy.1, (hjΨ y).symm⟩
      · obtain ⟨b', h4⟩ := h2 b q
        exact ⟨_, (hV b' q).2 hq, h4⟩
    · rintro ⟨y, hy, rfl⟩
      by_cases hyU : y ∈ j.source
      · exact .inl ⟨y, ⟨hy, hyU⟩, hjΨ y⟩
      · obtain ⟨b, s, rfl⟩ : ∃ b s, u b (0, s) = y := by
          by_contra! h4
          exact hyU (hj.ge h4)
        exact .inr ⟨b, (0, s), (hV b _).1 hy, (hc.apply_of_nonpos b 0 s le_rfl).symm⟩
  rw [h3] at hL'
  have hodd (y) (hy : y ∈ w) : F₁.IsOddAt (Sum.elim O fun b => u b '' {q | q.2 ∉ P})
      (Sum.elim (fun k x => (ρ x)⁻¹ * p k x) fun _ _ => 1) y :=
    QuaternionBundle.IsOddAt.of_comp (e := Sum.inl) ((hFo y hy).conj hFR hρ1 hρR)
  refine ⟨F₁, T₁, F', _, _, _, _, _, _, hT₁, ⟨R, hFR⟩, hc, hL, hL', hodd, fun y hy => ?_,
    fun b k => ?_, fun b k => ?_, fun k l => ?_⟩
  · by_cases hyU : y ∈ j.source
    · rw [← hjΨ]
      exact QuaternionBundle.IsOddAt.of_comp (e := Sum.inl) ((hodd y hy).image hjF hyU)
    · obtain ⟨b, s, rfl⟩ : ∃ b s, u b (0, s) = y := by
        by_contra! h4
        exact hyU (hj.ge h4)
      have h4 := ((ho s (hw b _ hy)).cylinder 0).image (hc.agreesAlong' b)
        (hc.isPair'.mem_source b (0, s))
      have h5 : univ ×ˢ Pᶜ ∩ (v b).source = {q | q.2 ∉ P} := by
        ext q
        simp [hc.isPair'.mem_source b q]
      rw [h5] at h4
      rw [hc.apply_of_nonpos b 0 s le_rfl]
      exact QuaternionBundle.IsOddAt.of_comp (e := fun _ : Unit => Sum.inr b) h4
  · exact continuousOn_collar hL (hc.isPair.source_eq b) (i := .inr b) subset_rfl rfl k
  · exact continuousOn_collar hL' (hc.isPair'.source_eq b) (i := .inr b) subset_rfl rfl k
  · rintro y ⟨-, hyk, hyl⟩
    have h4 {l} (hyl : y ∈ Sum.elim O (fun b => u b '' {q | q.2 ∉ P}) l) :=
      (hL.continuousOn k l).continuousAt (((hL.isOpen k).inter (hL.isOpen l)).mem_nhds ⟨hyk, hyl⟩)
    refine ContinuousAt.continuousWithinAt ?_
    rcases l with l | b
    · obtain ⟨y', hy', h5⟩ := hyl
      obtain rfl : y' = y := Ψ.injective ((hjΨ y').symm.trans h5)
      refine (h4 hy'.1).congr_of_eventuallyEq ?_
      filter_upwards [j.open_source.mem_nhds hy'.2] with z hz
      simp only [Sum.elim_inl, ← hjΨ z, j.left_inv hz]
    · obtain ⟨q, hq, h5⟩ := hyl
      obtain ⟨b', h6⟩ := h2 b q
      obtain rfl : u b' q = y := Ψ.injective (h6.trans h5)
      exact h4 (l := .inr b') ⟨q, hq, rfl⟩

end FurtherProofs.Orbifold.Join
