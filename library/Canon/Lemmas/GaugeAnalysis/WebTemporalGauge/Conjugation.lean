/-
The linearised equation on a product cylinder in other frames.
-/
import Canon.Lemmas.GaugeAnalysis.WebNondegenerateClasses
import Canon.Lemmas.GaugeAnalysis.WebTemporalGauge.Limit

/-!
# The linearised equation on a product cylinder in other frames

Rotations of the frames that carry one connection on the product cylinder to another conjugate
forms of the first bundle to forms of the second, and the linearised equation at the first
connection to that at the second.  If they are bounded at both ends, with all derivatives, they
keep the decay of the forms.

## Main definitions

* `GaugeAnalysis.conjTwoForm`: conjugation of 2-forms.
* `GaugeAnalysis.WebTemporalGauge.IsBoundedAtEnds`: bounded rotations.
* `GaugeAnalysis.WebTemporalGauge.conjIso`: conjugation as an isomorphism of relations.

## Main results

* `GaugeAnalysis.WebTemporalGauge.solvesUnperturbed_conj`: conjugation of the equation.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel InstantonWeb.CylinderModel
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation isBundleIso_star)

noncomputable section

namespace GaugeAnalysis

section General

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A}
  {τ : FrameZeroForm A}

/-- A 2-form conjugated by rotations of the frames. -/
def conjTwoForm (τ : FrameZeroForm A) (v : FrameTwoForm A) : FrameTwoForm A :=
  fun i x μ ν => τ i x * v i x μ ν * star (τ i x)

/-- An isomorphism of bundles conjugates 2-forms of the first to 2-forms of the second. -/
theorem isTwoForm_conjTwoForm (hτ : P.IsBundleIso Q τ) {v : FrameTwoForm A}
    (hv : P.IsTwoForm v) : Q.IsTwoForm (conjTwoForm τ v) := by
  refine ⟨fun i μ ν => ((hτ.1 i).clm_comp (hv.1 i μ ν)).clm_comp
      (BifoldConnection.contDiff_star.comp_contDiffOn (hτ.1 i)),
    fun i x hx => funext fun μ => funext fun ν => ?_, fun i x μ ν => ?_, fun i x μ ν => ?_,
    fun i j V ψ hψ r hr hf μ ν => ?_⟩
  · simp [conjTwoForm, hv.2.1 i x hx]
  · simp only [conjTwoForm, star_mul, star_star, hv.2.2.1 i x, mul_assoc, GaugeAnalysis.neg_mul_end3,
      GaugeAnalysis.mul_neg_end3]
  · simp only [conjTwoForm, hv.2.2.2.1 i x μ ν, GaugeAnalysis.neg_mul_end3, GaugeAnalysis.mul_neg_end3]
  · have hi := hψ.2.1 hr
    have hc := (hψ.2.2.2.2 r hr).symm
    have hj : A.IsRegularPoint j (ψ r) := ⟨hψ.2.2.1 hr, not_not.1 fun h =>
      ((A.chart_mem_iff i r hi).1 (hc ▸ (A.chart_mem_iff j _ (hψ.2.2.1 hr)).2 h)) hf⟩
    have hQ : Q.transition i j r (ψ r) =
        τ j (ψ r) * P.transition i j r (ψ r) * star (τ i r) := by
      rw [← hτ.2.2 i j r (ψ r) ⟨hi, hf⟩ hj hc, mul_assoc,
        mul_star_of_isRotation (hτ.2.1 i r hi), mul_one]
    have hsum : ∑ α, ∑ β, (jacobian ψ r α μ * jacobian ψ r β ν) • conjTwoForm τ v j (ψ r) α β =
        τ j (ψ r) * (∑ α, ∑ β, (jacobian ψ r α μ * jacobian ψ r β ν) • v j (ψ r) α β) *
          star (τ j (ψ r)) := by
      simp only [conjTwoForm, Finset.mul_sum, Finset.sum_mul, GaugeAnalysis.mul_smul_end3,
        GaugeAnalysis.smul_mul_end3]
    rw [hsum, hQ, conjTwoForm]
    simp only [mul_assoc]
    rw [← mul_assoc (star (τ j (ψ r))), (hτ.2.1 j _ hj.1).1, one_mul,
      ← mul_assoc (∑ α, ∑ β, (jacobian ψ r α μ * jacobian ψ r β ν) • v j (ψ r) α β),
      hv.2.2.2.2 i j V ψ hψ r hr hf μ ν, ← mul_assoc (star (τ i r)), (hτ.2.1 i r hi).1, one_mul]
    simp only [mul_assoc]

/-- Conjugation by the inverse rotations undoes conjugation on a section. -/
theorem conjSection_conjSection (hτ : ∀ i, ∀ x ∈ A.domain i, IsRotation (τ i x))
    {a : FrameZeroForm A} (ha : ∀ i, ∀ x ∉ A.domain i, a i x = 0) :
    conjSection τ (conjSection (fun i x => star (τ i x)) a) = a := by
  funext i x
  by_cases hx : x ∈ A.domain i
  · have h := mul_star_of_isRotation (hτ i x hx)
    simp only [conjSection, star_star, ← mul_assoc, h, one_mul]
    rw [mul_assoc, h, mul_one]
  · simp [conjSection, ha i x hx]

/-- Conjugation by the inverse rotations undoes conjugation on a 2-form. -/
theorem conjTwoForm_conjTwoForm (hτ : ∀ i, ∀ x ∈ A.domain i, IsRotation (τ i x))
    {v : FrameTwoForm A} (hv : ∀ i, ∀ x ∉ A.domain i, v i x = 0) :
    conjTwoForm τ (conjTwoForm (fun i x => star (τ i x)) v) = v := by
  funext i x μ ν
  by_cases hx : x ∈ A.domain i
  · have h := mul_star_of_isRotation (hτ i x hx)
    simp only [conjTwoForm, star_star, ← mul_assoc, h, one_mul]
    rw [mul_assoc, h, mul_one]
  · simp [conjTwoForm, hv i x hx]

end General

namespace WebTemporalGauge

open WebProductCylinder SmoothDecay

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : Set M} {A : BifoldAtlas 3 I M S} {g : BifoldMetric A} {Q Q' : BifoldBundle (atlas A)}
  {τ : FrameZeroForm (atlas A)} {C C' u : FrameOneForm (atlas A)}

/-- The self-dual part of a conjugate 2-form. -/
theorem selfDualPart_conj {β β' : FrameTwoForm (atlas A)} {q : (atlas A).Index} {z : Coord 4}
    {t : End3} (h : ∀ μ ν, β' q z μ ν = t * β q z μ ν * star t) (μ ν : Fin 4) :
    selfDualPart (metric g) β' q z μ ν = t * selfDualPart (metric g) β q z μ ν * star t := by
  simp only [selfDualPart, starFour, h, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul,
    GaugeAnalysis.mul_smul_end3, GaugeAnalysis.smul_mul_end3]

/-- **Conjugation of the linearised equation.** -/
theorem solvesUnperturbed_conj (hτ : Q.IsBundleIso Q' τ) (hc : Carries τ C C')
    (hu : Q.IsOneForm u) (v : FrameZeroForm (atlas A) × FrameTwoForm (atlas A)) :
    SolvesUnperturbed g C' (conjForm τ u) (conjSection τ v.1, conjTwoForm τ v.2) ↔
      SolvesUnperturbed g C u v := by
  have cancel : ∀ q, ∀ z ∈ (atlas A).domain q, ∀ a b : End3,
      τ q z * a * star (τ q z) = τ q z * b * star (τ q z) ↔ a = b := fun q z hz a b => by
    refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
    have hs := (hτ.2.1 q z hz).1
    have := congrArg (fun c => star (τ q z) * c * τ q z) h
    simpa only [mul_assoc, hs, mul_one, ← mul_assoc (star (τ q z)) (τ q z), one_mul] using this
  have hsd : ∀ q, ∀ z ∈ (atlas A).domain q, ∀ μ ν,
      selfDualPart (metric g) (covCurl C' (conjForm τ u)) q z μ ν =
          conjTwoForm τ v.2 q z μ ν ↔
        selfDualPart (metric g) (covCurl C u) q z μ ν = v.2 q z μ ν := fun q z hz μ ν => by
    rw [selfDualPart_conj (fun κ η => covCurl_conj hτ hc hu hz κ η), conjTwoForm, cancel q z hz]
  refine and_congr (forall_congr' fun q => forall₂_congr fun z hz => ?_) (and_congr
    (forall_congr' fun q => forall₂_congr fun z hz => forall_congr' fun _ =>
      forall₂_congr fun μ ν => hsd q z hz μ ν)
    (forall₂_congr fun e i => forall₂_congr fun t ht => forall₂_congr fun x hx =>
      forall_congr' fun k => hsd _ _ ⟨ht, (spaceProj_joinTime t x).symm ▸ hx⟩ _ _))
  rw [covAdjoint_conj (metric g) hτ hc hu hz]
  exact cancel q z hz _ _

/-! ### Decay -/

/-- The rotations `τ` are bounded at both ends, with all derivatives. -/
def IsBoundedAtEnds (τ : FrameZeroForm (atlas A)) : Prop :=
  ∀ (e : Bool) i, SmoothDecays (window (some e)) (farTimes e) (A.domain i) 0
    fun p => τ (some e, i) (joinTime p.1 p.2)

/-- Conjugation by bounded rotations keeps paths exponentially small. -/
theorem isExpSmall_conj {O T : Set ℝ} {k : A.Index → ℝ × Coord 3 → End3}
    (hk : ∀ i, SmoothDecays O T (A.domain i) 0 (k i)) {u u' : ℝ → FramePair A}
    (hs : IsSmoothPath O u) (h : IsExpSmall T u)
    (h₁ : ∀ t i x, (u' t).1 i x = k i (t, x) * (u t).1 i x * star (k i (t, x)))
    (h₂ : ∀ t i x μ, (u' t).2 i x μ = k i (t, x) * (u t).2 i x μ * star (k i (t, x))) :
    IsExpSmall T u' := by
  obtain ⟨δ, hδ, h⟩ := isExpSmall_iff.1 h
  refine isExpSmall_iff.2 ⟨δ, hδ, fun i => ?_⟩
  have key : ∀ {f : ℝ × Coord 3 → End3}, ContDiffOn ℝ ∞ f (O ×ˢ A.domain i) →
      DecaysOver (A.domain i) T δ f →
        DecaysOver (A.domain i) T δ fun p => k i p * f p * star (k i p) := fun hf hd => by
    have := ((hk i).mul ⟨(hk i).1, (hk i).2.1, (hk i).2.2.1, hf, hd⟩).mul (hk i).star
    simpa only [zero_add, add_zero] using this.2.2.2.2
  simp only [h₁, h₂]
  exact ⟨key (hs i).1 (h i).1, fun μ => key ((hs i).2 μ) ((h i).2 μ)⟩

/-- A smooth map on a chart of an end is smooth by time and space. -/
theorem contDiffOn_end {e : Bool} {i : A.Index} {f : Coord 4 → End3}
    (hf : ContDiffOn ℝ ∞ f ((atlas A).domain (some e, i))) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => f (joinTime p.1 p.2)) (window (some e) ×ˢ A.domain i) :=
  hf.comp contDiff_joinTime.contDiffOn (mapsTo_end e i)

/-- The inverse rotations are bounded as well. -/
theorem IsBoundedAtEnds.star (h : IsBoundedAtEnds τ) :
    IsBoundedAtEnds fun q z => Star.star (τ q z) :=
  fun e i => (h e i).star

/-- Conjugation by bounded rotations keeps decaying 1-forms. -/
theorem conjForm_mem (hτ : Q.IsBundleIso Q' τ) (hb : IsBoundedAtEnds τ) (hu : u ∈ variations g Q) :
    conjForm τ u ∈ variations g Q' := by
  have h : ∀ e : Bool, IsExpSmall (farTimes e) ((productEnd g (some e)).oneFormPath u) →
      IsExpSmall (farTimes e) ((productEnd g (some e)).oneFormPath (conjForm τ u)) := fun e h => by
    have hs : IsSmoothPath (window (some e)) ((productEnd g (some e)).oneFormPath u) := fun i =>
      ⟨contDiffOn_end (f := fun z => u (some e, i) z 0) (hu.1.1 _ 0),
        fun μ => contDiffOn_end (f := fun z => u (some e, i) z μ.succ) (hu.1.1 _ μ.succ)⟩
    exact isExpSmall_conj (k := fun i p => τ (some e, i) (joinTime p.1 p.2)) (hb e) hs h
      (fun _ _ _ => rfl) fun _ _ _ _ => rfl
  exact ⟨isOneForm_conjForm hτ hu.1, h false hu.2.1, h true hu.2.2⟩

/-- Conjugation by bounded rotations keeps decaying functions and self-dual 2-forms. -/
theorem conjPair_mem (hτ : Q.IsBundleIso Q' τ) (hb : IsBoundedAtEnds τ)
    {v : FrameZeroForm (atlas A) × FrameTwoForm (atlas A)} (hv : v ∈ obstructions g Q) :
    (conjSection τ v.1, conjTwoForm τ v.2) ∈ obstructions g Q' := by
  have h : ∀ e : Bool, IsExpSmall (farTimes e) ((productEnd g (some e)).formPath v) →
      IsExpSmall (farTimes e)
        ((productEnd g (some e)).formPath (conjSection τ v.1, conjTwoForm τ v.2)) := fun e h => by
    have hs : IsSmoothPath (window (some e)) ((productEnd g (some e)).formPath v) := fun i =>
      ⟨contDiffOn_end (f := v.1 (some e, i)) (hv.1.1 _),
        fun μ => contDiffOn_end (f := fun z => v.2 (some e, i) z 0 μ.succ) (hv.2.1.1 _ 0 μ.succ)⟩
    exact isExpSmall_conj (k := fun i p => τ (some e, i) (joinTime p.1 p.2)) (hb e) hs h
      (fun _ _ _ => rfl) fun _ _ _ _ => rfl
  refine ⟨isZeroForm_conjSection hτ hv.1, isTwoForm_conjTwoForm hτ hv.2.1, fun q z hz μ ν => ?_,
    h false hv.2.2.2.1, h true hv.2.2.2.2⟩
  rw [selfDualPart_conj (t := τ q z) (β := v.2) fun _ _ => rfl, hv.2.2.1 q z hz]
  rfl

/-- Conjugation of 1-forms as a linear map. -/
def conjOneL (τ : FrameZeroForm (atlas A)) :
    FrameOneForm (atlas A) →ₗ[ℝ] FrameOneForm (atlas A) where
  toFun := conjForm τ
  map_add' u v := by
    funext q z μ
    simp only [conjForm, Pi.add_apply, mul_add, add_mul]
  map_smul' r u := by
    funext q z μ
    simp only [conjForm, Pi.smul_apply, GaugeAnalysis.mul_smul_end3, GaugeAnalysis.smul_mul_end3,
      RingHom.id_apply]

/-- Conjugation of functions and 2-forms as a linear map. -/
def conjPairL (τ : FrameZeroForm (atlas A)) :
    FrameZeroForm (atlas A) × FrameTwoForm (atlas A) →ₗ[ℝ]
      FrameZeroForm (atlas A) × FrameTwoForm (atlas A) where
  toFun v := (conjSection τ v.1, conjTwoForm τ v.2)
  map_add' u v := by
    refine Prod.ext (funext₂ fun q z => ?_) (funext fun q => funext fun z => funext₂ fun μ ν => ?_)
    · simp only [conjSection, Prod.fst_add, Pi.add_apply, mul_add, add_mul]
    · simp only [conjTwoForm, Prod.snd_add, Pi.add_apply, mul_add, add_mul]
  map_smul' r u := by
    refine Prod.ext (funext₂ fun q z => ?_) (funext fun q => funext fun z => funext₂ fun μ ν => ?_)
    · simp only [conjSection, Prod.smul_fst, Pi.smul_apply, GaugeAnalysis.mul_smul_end3,
        GaugeAnalysis.smul_mul_end3, RingHom.id_apply]
    · simp only [conjTwoForm, Prod.smul_snd, Pi.smul_apply, GaugeAnalysis.mul_smul_end3,
        GaugeAnalysis.smul_mul_end3, RingHom.id_apply]

/-- **The equation in other frames:** bounded rotations that carry one connection to another
conjugate the decaying sections and the linearised equation. -/
def conjIso (hτ : Q.IsBundleIso Q' τ) (hc : Carries τ C C') (hb : IsBoundedAtEnds τ) :
    RelationIso (variations g Q) (obstructions g Q) (SolvesUnperturbed g C)
      (variations g Q') (obstructions g Q') (SolvesUnperturbed g C') where
  source := conjOneL τ
  sourceInv := conjOneL fun q z => star (τ q z)
  target := conjPairL τ
  targetInv := conjPairL fun q z => star (τ q z)
  source_mem := ⟨fun _ => conjForm_mem hτ hb, fun _ => conjForm_mem (isBundleIso_star hτ) hb.star⟩
  target_mem := ⟨fun _ => conjPair_mem hτ hb, fun _ => conjPair_mem (isBundleIso_star hτ) hb.star⟩
  source_inv := by
    refine ⟨fun u hu => ?_, fun u hu => conjForm_conjForm hτ.2.1 hu.1.2.1⟩
    have h := conjForm_conjForm (isBundleIso_star hτ).2.1 hu.1.2.1
    simp only [star_star] at h
    exact h
  target_inv := by
    refine ⟨fun v hv => ?_, fun v hv => Prod.ext (conjSection_conjSection hτ.2.1 hv.1.2.1)
      (conjTwoForm_conjTwoForm hτ.2.1 hv.2.1.2.1)⟩
    have h₁ := conjSection_conjSection (isBundleIso_star hτ).2.1 hv.1.2.1
    have h₂ := conjTwoForm_conjTwoForm (isBundleIso_star hτ).2.1 hv.2.1.2.1
    simp only [star_star] at h₁ h₂
    exact Prod.ext h₁ h₂
  rel u hu v _ := (solvesUnperturbed_conj hτ hc hu.1 v).symm

end WebTemporalGauge

end GaugeAnalysis

end
