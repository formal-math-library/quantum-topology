/-
Dots commute with the signed differential.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberEnds
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.SquareZero
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Compactness
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.EndSign
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Orientation

/-!
# Dots commute with the differential

Between points whose degree falls by three the discs with a condition on the centre are a
one-manifold.  Its ends are the pairs of a rigid disc and a disc with the condition, in either
order, and the two orders have opposite directions.  So the dot of a regular value of the
condition commutes with the signed differential of the confined pair.

## Main definitions

* `SeidelSmith.PointCondition.DottedDiscs`: the discs with the condition, with their classes.

## Main results

* `SeidelSmith.IsConfinedPair.finsum_diskSign_mul_dotSign_eq`: the pairs over one class.
* `SeidelSmith.IsConfinedPair.dot_comp_signedDifferential`: the dot commutes with the differential.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis FarFloer.Signs
open FloerAnalysis.Orientation (IsTamedPath FramedTori HasSignRatio)

noncomputable section

namespace SeidelSmith

/-- A direction is not zero. -/
theorem ne_zero_of_isDirectedAt {M : Type*} [TopologicalSpace M] {C : Set (Set M × (M → ℝ))}
    (hC : GLUB.IsOrientingFamily C) {γ : ℝ → M} {ε : ℤ} {r : ℝ}
    (h : GLUB.IsDirectedAt C γ ε r) : ε ≠ 0 := by
  rintro rfl
  obtain ⟨c, hc, hr⟩ := hC.exists_mem (γ r)
  obtain ⟨δ, hδ, hm⟩ := h c hc hr
  have := hm (show r - δ / 2 ∈ Ioo (r - δ) (r + δ) from ⟨by linarith, by linarith⟩)
    (show r + δ / 2 ∈ Ioo (r - δ) (r + δ) from ⟨by linarith, by linarith⟩) (by linarith)
  simp at this

/-- A product of two signs that is not zero is a unit. -/
theorem mul_eq_one_or_of_ne_zero {a b : ℤ} (ha : a = 1 ∨ a = -1 ∨ a = 0)
    (hb : b = 1 ∨ b = -1 ∨ b = 0) (h : a * b ≠ 0) : a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp at h ⊢

/-- Sums of products over pairs agree when they agree over each class. -/
theorem sum_finsum_mul_finsum_eq {ι χ : Type*} [Fintype ι] {A B A' B' : ι → Type*}
    [∀ i, Finite (A i)] [∀ i, Finite (B i)] [∀ i, Finite (A' i)] [∀ i, Finite (B' i)]
    (f : ∀ i, A i → ℤ) (g : ∀ i, B i → ℤ) (f' : ∀ i, A' i → ℤ) (g' : ∀ i, B' i → ℤ)
    (j : ∀ i, A i → B i → χ) (j' : ∀ i, A' i → B' i → χ)
    (h : ∀ c, ∑ᶠ t : {t : Σ i, A i × B i // j t.1 t.2.1 t.2.2 = c},
        f t.1.1 t.1.2.1 * g t.1.1 t.1.2.2 =
      ∑ᶠ t : {t : Σ i, A' i × B' i // j' t.1 t.2.1 t.2.2 = c},
        f' t.1.1 t.1.2.1 * g' t.1.1 t.1.2.2) :
    ∑ i, (∑ᶠ a, f i a) * ∑ᶠ b, g i b = ∑ i, (∑ᶠ a, f' i a) * ∑ᶠ b, g' i b := by
  classical
  have := fun i => Fintype.ofFinite (A i)
  have := fun i => Fintype.ofFinite (B i)
  have := fun i => Fintype.ofFinite (A' i)
  have := fun i => Fintype.ofFinite (B' i)
  set U := (Finset.univ.image fun t : Σ i, A i × B i => j t.1 t.2.1 t.2.2) ∪
    Finset.univ.image fun t : Σ i, A' i × B' i => j' t.1 t.2.1 t.2.2
  simp only [finsum_eq_sum_of_fintype, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  rw [← Fintype.sum_sigma' fun (i : ι) (t : A i × B i) => f i t.1 * g i t.2,
    ← Fintype.sum_sigma' fun (i : ι) (t : A' i × B' i) => f' i t.1 * g' i t.2,
    ← Finset.sum_fiberwise_of_maps_to (t := U)
      (g := fun t : Σ i, A i × B i => j t.1 t.2.1 t.2.2)
      fun t ht => Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht),
    ← Finset.sum_fiberwise_of_maps_to (t := U)
      (g := fun t : Σ i, A' i × B' i => j' t.1 t.2.1 t.2.2)
      fun t ht => Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_subtype (p := fun t : Σ i, A i × B i => j t.1 t.2.1 t.2.2 = c) _ (by simp),
    Finset.sum_subtype (p := fun t : Σ i, A' i × B' i => j' t.1 t.2.1 t.2.2 = c) _ (by simp),
    ← finsum_eq_sum_of_fintype, ← finsum_eq_sum_of_fintype]
  exact h c

/-- A sum over sets is a sum over their disjoint union. -/
theorem finsum_finsum_mem_eq {ι α M : Type*} [AddCommMonoid M] (S : ι → Set α) (f : ι → α → M)
    [Finite (Σ i, S i)] : ∑ᶠ i, ∑ᶠ a ∈ S i, f i a = ∑ᶠ t : Σ i, S i, f t.1 t.2 := by
  classical
  let g : (Σ i, S i) → ι × α := fun t => (t.1, t.2.1)
  have hg : Function.Injective g := by
    rintro ⟨i, a, ha⟩ ⟨i', a', ha'⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    rfl
  let F : ι × α → M := fun q => (S q.1).indicator (f q.1) q.2
  have hF : Function.support F ⊆ range g := fun q hq =>
    ⟨⟨q.1, q.2, mem_of_indicator_ne_zero hq⟩, rfl⟩
  have key : ∑ᶠ t : Σ i, S i, f t.1 t.2 = ∑ᶠ q, F q := by
    rw [← finsum_mem_univ F, ← finsum_mem_inter_support, univ_inter,
      ← inter_eq_right.2 hF, finsum_mem_inter_support, finsum_mem_range hg]
    exact finsum_congr fun t => (indicator_of_mem t.2.2 _).symm
  rw [key, finsum_curry F ((finite_range g).subset hF)]
  exact finsum_congr fun i => finsum_mem_def _ _

/-- The entries of a composition. -/
theorem comp_single_apply {ι R : Type*} [Fintype ι] [CommRing R] (D E : (ι →₀ R) →ₗ[R] (ι →₀ R))
    (x z : ι) : (D ∘ₗ E) (Finsupp.single z 1) x =
      ∑ y, D (Finsupp.single y 1) x * E (Finsupp.single z 1) y := by
  rw [LinearMap.comp_apply, ← Finsupp.univ_sum_single (E (Finsupp.single z 1)), map_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finsupp.univ_sum_single, ← mul_one (E (Finsupp.single z 1) y), ← Finsupp.smul_single',
    map_smul, Finsupp.smul_apply, smul_eq_mul, mul_one, mul_comm]

/-- A function of the time on the closed disc that tends to `-1` and `1` at its ends. -/
theorem exists_timeFunction : ∃ (τ : C(closedBall (0 : ℂ) 1, ℝ)) (g : ℝ → ℝ),
    (∀ s t, τ (GLUB.stripPointIn s t) = g t) ∧ Continuous g ∧ StrictMono g ∧
      Tendsto g atBot (𝓝 (-1)) ∧ Tendsto g atTop (𝓝 1) := by
  set g : ℝ → ℝ := fun t => 2 / Real.pi * Real.arctan t
  have hgc : Continuous g := continuous_const.mul Real.continuous_arctan
  have htop : Tendsto g atTop (𝓝 1) := by
    have h := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul (2 / Real.pi)
    rwa [show 2 / Real.pi * (Real.pi / 2) = 1 by field_simp] at h
  have hbot : Tendsto g atBot (𝓝 (-1)) := by
    have h := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).const_mul (2 / Real.pi)
    rwa [show 2 / Real.pi * (-(Real.pi / 2)) = -1 by field_simp] at h
  let γ : C(ℝ, C(unitInterval, ℝ)) :=
    ⟨fun t => ContinuousMap.const _ (g t), ContinuousMap.continuous_const'.comp hgc⟩
  obtain ⟨τ, hτ, -⟩ := StripPath.exists_stripArc_eq γ
    ((ContinuousMap.continuous_const'.tendsto (-1 : ℝ)).comp hbot)
    ((ContinuousMap.continuous_const'.tendsto (1 : ℝ)).comp htop)
  exact ⟨τ, g, fun s t => DFunLike.congr_fun (DFunLike.congr_fun hτ t) s, hgc,
    fun a b h => mul_lt_mul_of_pos_left (Real.arctan_strictMono h) (by positivity), hbot, htop⟩

/-- A map close enough to the splice of translates of two pieces is close to the splice of the
pieces at the moved times. -/
theorem exists_isSplicedAt_of_shift {σ W : Type*} [MetricSpace W] {f₁ f₂ : σ → ℝ → W} {x y z : W}
    (h₁ : GLUB.HasLimits f₁ x y) (h₂ : GLUB.HasLimits f₂ y z) (r₁ r₂ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ε' > 0, ∀ u a b,
      GLUB.IsSplicedAt (fun s t => f₁ s (t + r₁)) (fun s t => f₂ s (t + r₂)) ε' a b u →
        GLUB.IsSplicedAt f₁ f₂ ε (a - r₁) (b - r₂) u := by
  obtain ⟨R₁, hR₁⟩ := h₁.atTop (ε / 4) (by positivity)
  obtain ⟨R₂, hR₂⟩ := h₂.atBot (ε / 4) (by positivity)
  set G : ℝ := ε⁻¹ + 4 * (|r₁| + |r₂|) + 2 * (|R₁| + |R₂|) with hG
  have hG0 : 0 < G := by positivity
  refine ⟨min (ε / 2) G⁻¹, by positivity, fun u a b ⟨hab, hd⟩ => ?_⟩
  have hGab : G < b - a := lt_of_le_of_lt
    ((le_inv_comm₀ hG0 (by positivity)).2 (min_le_right _ _)) hab
  have h1 := abs_le.1 (le_refl |r₁|)
  have h2 := abs_le.1 (le_refl |r₂|)
  have h3 := abs_le.1 (le_refl |R₁|)
  have h4 := abs_le.1 (le_refl |R₂|)
  have h5 := inv_pos.2 hε
  rw [hG] at hGab
  refine ⟨by linarith [abs_nonneg R₁, abs_nonneg R₂], fun s t => ?_⟩
  have key : ∀ p q : W, dist p y < ε / 4 → dist q y < ε / 4 → dist p q ≤ ε / 2 := fun p q hp hq =>
    (dist_triangle_right p q y).trans (by linarith)
  refine (dist_triangle _ _ _).trans (add_le_add ((hd s t).trans (min_le_left _ _)) ?_ |>.trans
    (add_halves ε).le)
  simp only [GLUB.splice]
  split_ifs with hl hl' hl'
  · rw [show t - a + r₁ = t - (a - r₁) by ring, dist_self]
    positivity
  · exact key _ _ (hR₁ s _ (by linarith [not_le.1 hl'])) (hR₂ s _ (by linarith))
  · rw [dist_comm]
    exact key _ _ (hR₁ s _ (by linarith [not_le.1 hl])) (hR₂ s _ (by linarith))
  · rw [show t - b + r₂ = t - (b - r₂) by ring, dist_self]
    positivity

namespace PointCondition

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}

/-- The discs from `x` to `y` with the condition, with their classes, where the degree falls by
two. -/
abbrev DottedDiscs (P : PointCondition d X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (c : ℂ)
    (deg : X → ℤ) (x y : ↥(Tα ∩ Tβ)) : Type _ :=
  Σ φ : {_φ : WhitneyClass Tα Tβ (x : X) y // deg x - deg y = 2}, ↥(P.members J c φ.1)

/-- A disc with the condition has one class. -/
theorem dottedDiscs_ext {P : PointCondition d X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {c : ℂ}
    {deg : X → ℤ} {x y : ↥(Tα ∩ Tβ)} {t t' : DottedDiscs P J c deg x y} (h : t.2.1 = t'.2.1) :
    t = t' := by
  obtain ⟨⟨φ, hφ⟩, u, hu, hc⟩ := t
  obtain ⟨⟨φ', hφ'⟩, u', hu', hc'⟩ := t'
  obtain rfl : u = u' := h
  obtain ⟨-, -, rfl, -⟩ := id hu
  obtain ⟨-, -, rfl, -⟩ := id hu'
  rfl

end PointCondition

open PointCondition (DottedDiscs)

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {deg : X → ℤ} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {K : Set X}
  {e : X → W} {θ : W → W →L[ℝ] ℝ} {gα gβ : W → ℝ} {P : PointCondition d X} {c : ℂ}

/-- Where a disc with the condition has a sign the degree falls by two. -/
theorem HasIndices.deg_sub_deg_of_dotSign_ne_zero (hind : HasIndices J Tα Tβ deg)
    {o : CoherentOrientation 𝒥 Tα Tβ} {x y : ↥(Tα ∩ Tβ)}
    {φ : WhitneyClass Tα Tβ (x : X) y} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ P.members J c φ) (hne : P.dotSign o J φ u ≠ 0) : deg x - deg y = 2 := by
  have key : ∀ ε, P.HasDotSign o J φ u ε → deg x - deg y = 2 := by
    rintro ε ⟨-, r, hr, hmap, hlin, hb, -⟩
    exact ((hind x x.2 y y.2 φ u hu.1).2 2 ⟨r, _, hr.1, fun q hq =>
      (hmap q hq).trans (Transverse.diskExtension_stripPoint u q).symm, hlin, rfl, rfl, hb⟩).symm
  unfold PointCondition.dotSign at hne
  split_ifs at hne with h₁ h₂
  exacts [key _ h₁, key _ h₂, absurd rfl hne]

namespace IsConfinedPair

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (h : IsConfinedPair Tα Tβ J e θ gα gβ K)
  (hind : HasIndices J Tα Tβ deg) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  (hc : IsClosed (P.fibre c)) (hr : P.IsRegularValue p Tα Tβ J c)
include h hind hp hp' hc hr

/-- The discs with the condition are finite in number. -/
theorem finite_dottedDiscs (x y : ↥(Tα ∩ Tβ)) : Finite (DottedDiscs P J c deg x y) := by
  by_cases hxy : deg x - deg y = 2
  swap
  · exact @Finite.of_subsingleton _ ⟨fun t => (hxy t.1.2).elim⟩
  have := (h.finite_members hp hp'
    (hind.hasRegularDiscs h.tamedPath.complex.1 h.straight h.tamedPath hp hp') P hc hr
    hxy).to_subtype
  refine Finite.of_injective (β := {u | IsDiscBetween Tα Tβ J x y u ∧
    stripForm u PointCondition.centre ∈ P.fibre c})
    (fun t => ⟨t.2.1, ((mem_moduliSpace_iff h.tamedPath.1 x.2 y.2).1 t.2.2.1).1, t.2.2.2⟩) ?_
  exact fun t t' ht => PointCondition.dottedDiscs_ext (congrArg Subtype.val ht)

variable {F : FramedTori (d := d) Tα Tβ} {x z : ↥(Tα ∩ Tβ)}

/-- **The pairs over one class balance**, for a system of orientations for all tamed paths. -/
theorem finsum_diskSign_mul_dotSign_eq_of_forall (hF : F.ExtendsLocally)
    (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥) (o : CoherentOrientation 𝒥 Tα Tβ)
    (χ : WhitneyClass Tα Tβ (x : X) z) :
    ∑ᶠ t : {t : Σ y : ↥(Tα ∩ Tβ), DegreeOrbits J deg x y × DottedDiscs P J c deg y z //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
      o.diskSign J t.1.2.1.1.1 t.1.2.1.2.1 * P.dotSign o J t.1.2.2.1.1 t.1.2.2.2.1 =
    ∑ᶠ t : {t : Σ y : ↥(Tα ∩ Tβ), DottedDiscs P J c deg x y × DegreeOrbits J deg y z //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
      P.dotSign o J t.1.2.1.1.1 t.1.2.1.2.1 * o.diskSign J t.1.2.2.1.1 t.1.2.2.2.1 := by
  by_cases hxz : deg x - deg z = 3
  swap
  · rw [@finsum_of_isEmpty _ _ _ ⟨fun t => hxz (by
      have := t.1.2.1.1.2
      have := t.1.2.2.1.2
      omega)⟩, @finsum_of_isEmpty _ _ _ ⟨fun t => hxz (by
      have := t.1.2.1.1.2
      have := t.1.2.2.1.2
      omega)⟩]
  have hemb := h.isClosedEmbedding.isEmbedding
  have : SecondCountableTopology X := hemb.secondCountableTopology
  have : T2Space X := hemb.t2Space
  have hreg := hind.hasRegularDiscs h.tamedPath.complex.1 h.straight h.tamedPath hp hp'
  have := h.finite_inter.to_subtype
  have := h.finite_degreeOrbits hind
  have := h.finite_dottedDiscs hind hp hp' hc hr
  set L := {t : Σ y : ↥(Tα ∩ Tβ), DegreeOrbits J deg x y × DottedDiscs P J c deg y z //
    juxtapose t.2.1.1.1 t.2.2.1.1 = χ}
  set R := {t : Σ y : ↥(Tα ∩ Tβ), DottedDiscs P J c deg x y × DegreeOrbits J deg y z //
    juxtapose t.2.1.1.1 t.2.2.1.1 = χ}
  -- the discs of the pairs
  choose u hu hφ hO using fun {a b : ↥(Tα ∩ Tβ)} =>
    exists_disc_of_degreeOrbits (J := J) (deg := deg) (x := a) (y := b) h.tamedPath.1
  have hdisc : ∀ {a b : ↥(Tα ∩ Tβ)} (t : DottedDiscs P J c deg a b),
      ∃ hu : IsDiscBetween Tα Tβ J a b t.2.1, Quot.mk _ ⟨t.2.1, hu.isWhitneyDisk⟩ = t.1.1 :=
    fun {a b} t => (mem_moduliSpace_iff h.tamedPath.1 a.2 b.2).1 t.2.2.1
  have hidx : ∀ {a b : X} {w : C(closedBall (0 : ℂ) 1, X)} {n : ℕ}, IsDiscBetween Tα Tβ J a b w →
      deg a - deg b = n → IsRegularOfIndex p Tα Tβ J a b w n := fun hw hab => by
    obtain ⟨m, hm, hd⟩ := hreg _ _ _ hw
    obtain rfl : m = _ := by exact_mod_cast hd.trans hab
    exact hm
  have hne : ∀ {a b : ↥(Tα ∩ Tβ)} (t : DegreeOrbits J deg a b), ∃ p q, u t p ≠ u t q :=
    fun t => (hu t).exists_ne fun he => by simpa [he] using t.1.2
  obtain ⟨hC, hM⟩ := P.isOrientingFamily_positiveCoordinates (o := o) (a := x) (a' := z) (c := c)
    hp hp' h.isClosed_fst h.isClosed_snd h.straight h.tamedPath hF h𝒥 (φ := χ) fun w hw => by
      obtain ⟨hd, -⟩ := (mem_moduliSpace_iff h.tamedPath.1 x.2 z.2).1 hw.1
      exact ⟨hidx hd hxz, hr _ _ _ hd hw.2⟩
  have hW : ∀ w : P.members J c χ, IsWhitneyDisk Tα Tβ (x : X) z w.1 := fun w => w.2.1.2.1
  have hcl : ∀ i : L, χ = juxtapose (Quot.mk _ ⟨_, (hu i.1.2.1).isWhitneyDisk⟩)
      (Quot.mk _ ⟨_, (hdisc i.1.2.2).1.isWhitneyDisk⟩) := fun i => by
    rw [hφ, (hdisc i.1.2.2).2, i.2]
  have hcr : ∀ i : R, χ = juxtapose (Quot.mk _ ⟨_, (hdisc i.1.2.1).1.isWhitneyDisk⟩)
      (Quot.mk _ ⟨_, (hu i.1.2.2).isWhitneyDisk⟩) := fun i => by
    rw [hφ, (hdisc i.1.2.1).2, i.2]
  -- gluing at every pair
  choose Φ₀ hΦ₀c hΦ₀ hex₀ hu₀ using fun i : L => P.exists_gluing_disc_member hemb hp hp' h.straight
    h.tamedPath (hu i.1.2.1) (hdisc i.1.2.2).1 (hcl i) (hne i.1.2.1)
    (hidx (hu i.1.2.1) i.1.2.1.1.2) (hidx (hdisc i.1.2.2).1 i.1.2.2.1.2) i.1.2.2.2.2.2
    (hr _ _ _ (hdisc i.1.2.2).1 i.1.2.2.2.2.2)
  choose Φ₁ hΦ₁c hΦ₁ hex₁ hu₁ using fun i : R => P.exists_gluing_member_disc hemb hp hp' h.straight
    h.tamedPath (hdisc i.1.2.1).1 (hu i.1.2.2) (hcr i) (hne i.1.2.2)
    (hidx (hdisc i.1.2.1).1 i.1.2.1.1.2) (hidx (hu i.1.2.2) i.1.2.2.1.2) i.1.2.1.2.2.2
    (hr _ _ _ (hdisc i.1.2.1).1 i.1.2.1.2.2.2)
  -- a pair is determined by its discs
  have hy : ∀ {a b a' b' : ↥(Tα ∩ Tβ)} {w : C(closedBall (0 : ℂ) 1, X)},
      IsWhitneyDisk Tα Tβ (a : X) b w → IsWhitneyDisk Tα Tβ (a' : X) b' w → a = a' ∧ b = b' :=
    fun h₁ h₂ => ⟨Subtype.ext ((h₁.1 StripPath.bottomPoint rfl).symm.trans (h₂.1 _ rfl)),
      Subtype.ext ((h₁.2.1 StripPath.topPoint rfl).symm.trans (h₂.2.1 _ rfl))⟩
  have hcurve : ∀ {w w' : C(closedBall (0 : ℂ) 1, X)}, GLUB.stripCurve e w = GLUB.stripCurve e w' →
      w = w' := fun hw => GLUB.eq_of_forall_stripPointIn fun s t =>
    hemb.injective (congrFun (congrFun hw s) t)
  have horbit : ∀ {a b a' b' : ↥(Tα ∩ Tβ)} {t : DegreeOrbits J deg a b}
      {t' : DegreeOrbits J deg a' b'}, IsTranslate (u t) (u t') → t.2.1 = t'.2.1 :=
    fun {_ _ _ _ t t'} ht => (hO t).symm.trans (ht.setOf_eq.symm.trans (hO t'))
  have hsh : ∀ {a b : ↥(Tα ∩ Tβ)} {w : C(closedBall (0 : ℂ) 1, X)}
      (hw : IsDiscBetween Tα Tβ J a b w), deg a - deg b = 1 → ∃ t : DegreeOrbits J deg a b,
        t.1.1 = Quot.mk _ ⟨w, hw.isWhitneyDisk⟩ ∧ ∃ r : ℝ,
          GLUB.stripCurve e w = fun s l => GLUB.stripCurve e (u t) s (l + r) :=
    fun {a b w} hw hab => by
      let t : DegreeOrbits J deg a b := ⟨⟨_, hab⟩, _, w,
        (mem_moduliSpace_iff h.tamedPath.1 a.2 b.2).2 ⟨hw, rfl⟩, rfl⟩
      obtain ⟨r, hr⟩ := GLUB.exists_translate_eq
        ((Set.ext_iff.1 (hO t) _).1 (IsTranslate.refl _) : IsTranslate w (u t))
      refine ⟨t, rfl, -r, funext fun s => funext fun l => congrArg e ?_⟩
      rw [← hr, GLUB.translate_stripPointIn, neg_add_cancel_right]
  obtain ⟨τ, g, hτ, hgc, hg, hbot, htop⟩ := exists_timeFunction
  obtain ⟨l, T₀, hl, hl₀, hl₁⟩ := Continuation.exists_isEndSystem_of_members
    (M := P.members J c χ) (ι₀ := L) (ι₁ := R) (π := GLUB.stripPointIn) (τ := τ) (g := g) hM
    (ev := fun w : P.members J c χ => (⟨e, hemb.continuous⟩ : C(_, W)).comp w.1)
    ((ContinuousMap.continuous_postcomp _).comp continuous_subtype_val)
    (fun w w' hw => Subtype.ext (GLUB.eq_of_forall_stripPointIn fun s t => hemb.injective (hw s t)))
    hτ hgc hg hbot htop (x := e x) (z := e z)
    (fun w => GLUB.hasLimits_stripCurve hemb.continuous (hW w))
    (y₀ := fun i => e i.1.1) (f₀ := fun i => GLUB.stripCurve e (u i.1.2.1))
    (h₀ := fun i => GLUB.stripCurve e i.1.2.2.2.1)
    (fun i => GLUB.hasLimits_stripCurve hemb.continuous (hu i.1.2.1).isWhitneyDisk)
    (fun i => GLUB.hasLimits_stripCurve hemb.continuous (hdisc i.1.2.2).1.isWhitneyDisk)
    (fun i => GLUB.continuous_stripCurve hemb.continuous _)
    (fun i => GLUB.continuous_stripCurve hemb.continuous _)
    (fun i => GLUB.exists_stripCurve_ne hemb.injective (hne i.1.2.1) x) (by
      rintro ⟨⟨y, a, b⟩, hab⟩ ⟨⟨y', a', b'⟩, hab'⟩ hij ⟨⟨r, hr⟩, hq⟩
      have hb : b.2.1 = b'.2.1 := hcurve hq
      obtain rfl := (hy (hdisc b).1.isWhitneyDisk (hb ▸ (hdisc b').1.isWhitneyDisk)).1
      obtain rfl := PointCondition.dottedDiscs_ext hb
      obtain rfl := degreeOrbits_ext h.tamedPath.1
        (horbit (GLUB.isTranslate_of_stripCurve_eq hemb.injective hr)).symm
      exact hij rfl)
    (Φ₀ := Φ₀) hΦ₀c hΦ₀ hex₀ hu₀
    (y₁ := fun i => e i.1.1) (h₁ := fun i => GLUB.stripCurve e i.1.2.1.2.1)
    (f₁ := fun i => GLUB.stripCurve e (u i.1.2.2))
    (fun i => GLUB.hasLimits_stripCurve hemb.continuous (hdisc i.1.2.1).1.isWhitneyDisk)
    (fun i => GLUB.hasLimits_stripCurve hemb.continuous (hu i.1.2.2).isWhitneyDisk)
    (fun i => GLUB.continuous_stripCurve hemb.continuous _)
    (fun i => GLUB.continuous_stripCurve hemb.continuous _)
    (fun i => GLUB.exists_stripCurve_ne hemb.injective (hne i.1.2.2) z) (by
      rintro ⟨⟨y, a, b⟩, hab⟩ ⟨⟨y', a', b'⟩, hab'⟩ hij ⟨hq, r, hr⟩
      have ha : a.2.1 = a'.2.1 := hcurve hq
      obtain rfl := (hy (hdisc a).1.isWhitneyDisk (ha ▸ (hdisc a').1.isWhitneyDisk)).2
      obtain rfl := PointCondition.dottedDiscs_ext ha
      obtain rfl := degreeOrbits_ext h.tamedPath.1
        (horbit (GLUB.isTranslate_of_stripCurve_eq hemb.injective hr)).symm
      exact hij rfl)
    (Φ₁ := Φ₁) hΦ₁c hΦ₁ hex₁ hu₁ (fun w => by
      refine (h.exists_tendsto_or_isSplicedAt hp hp' hreg P hc hr x.2 z.2 hxz w).imp_right ?_
      rintro ⟨y, u', v', hu', hv', hχ, k, hk, hs⟩
      set y' : ↥(Tα ∩ Tβ) := ⟨y, hu'.right_mem⟩
      refine hs.imp (fun ⟨h₁, h₂, hv, hsp⟩ => ?_) fun ⟨h₁, h₂, hv, hsp⟩ => ?_
      · obtain ⟨a, ha, r, hr⟩ := hsh (b := y') hu' h₁
        let b : DottedDiscs P J c deg y' z := ⟨⟨_, h₂⟩, v',
          (mem_moduliSpace_iff h.tamedPath.1 y'.2 z.2).2 ⟨hv', rfl⟩, hv⟩
        refine ⟨⟨⟨y', a, b⟩, by rw [hχ, ha]⟩, k, hk, fun ε hε => ?_⟩
        obtain ⟨ε', hε', hsub⟩ := exists_isSplicedAt_of_shift
          (GLUB.hasLimits_stripCurve hemb.continuous (hu a).isWhitneyDisk)
          (GLUB.hasLimits_stripCurve hemb.continuous hv'.isWhitneyDisk) r 0 hε
        filter_upwards [hsp ε' hε'] with n ⟨r', hn⟩
        have := hsub _ r' 0 (by simpa only [add_zero, ← hr] using hn)
        exact ⟨r' - r, by rwa [sub_zero] at this⟩
      · obtain ⟨b, hb, r, hr⟩ := hsh (a := y') hv' h₂
        let a : DottedDiscs P J c deg x y' := ⟨⟨_, h₁⟩, u',
          (mem_moduliSpace_iff h.tamedPath.1 x.2 y'.2).2 ⟨hu', rfl⟩, hv⟩
        refine ⟨⟨⟨y', a, b⟩, by rw [hχ, hb]⟩, k, hk, fun ε hε => ?_⟩
        obtain ⟨ε', hε', hsub⟩ := exists_isSplicedAt_of_shift
          (GLUB.hasLimits_stripCurve hemb.continuous hu'.isWhitneyDisk)
          (GLUB.hasLimits_stripCurve hemb.continuous (hu b).isWhitneyDisk) 0 r hε
        filter_upwards [hsp ε' hε'] with n ⟨r', hn⟩
        have := hsub _ 0 r' (by simpa only [add_zero, ← hr] using hn)
        exact ⟨r' - r, by rwa [sub_zero] at this⟩)
  -- the directions of the ends
  have hd₀ : ∀ i : L, ∀ᶠ t in atTop, GLUB.IsDirectedAt (P.positiveCoordinates o p J c χ)
      (l (Sum.inl i)) (o.diskSign J i.1.2.1.1.1 i.1.2.1.2.1 *
        P.dotSign o J i.1.2.2.1.1 i.1.2.2.2.1) t := fun i => by
    have := P.eventually_isDirectedAt_disc_member hp hp' h.isClosed_fst h.isClosed_snd h.straight
      h.tamedPath hF h𝒥 hemb hC (hu i.1.2.1) (hdisc i.1.2.2).1 (hcl i) (hl.continuousOn _)
      (fun s hs t ht hst => (hl.inj _ _ s t hs ht hst).2) (hne i.1.2.1)
      (hidx (hu i.1.2.1) i.1.2.1.1.2) (hidx (hdisc i.1.2.2).1 i.1.2.2.1.2) i.1.2.2.2.2.2
      (hr _ _ _ (hdisc i.1.2.2).1 i.1.2.2.2.2.2) (T₀ := T₀) fun ε hε =>
        (hl₀ i ε hε).mono fun _ ht => ht.1
    simpa only [hφ, hO, (hdisc i.1.2.2).2] using this
  have hd₁ : ∀ i : R, ∀ᶠ t in atTop, GLUB.IsDirectedAt (P.positiveCoordinates o p J c χ)
      (l (Sum.inr i)) (-(P.dotSign o J i.1.2.1.1.1 i.1.2.1.2.1 *
        o.diskSign J i.1.2.2.1.1 i.1.2.2.2.1)) t := fun i => by
    have := P.eventually_isDirectedAt_member_disc hp hp' h.isClosed_fst h.isClosed_snd h.straight
      h.tamedPath hF h𝒥 hemb hC (hdisc i.1.2.1).1 (hu i.1.2.2) (hcr i) (hl.continuousOn _)
      (fun s hs t ht hst => (hl.inj _ _ s t hs ht hst).2) (hne i.1.2.2)
      (hidx (hdisc i.1.2.1).1 i.1.2.1.1.2) (hidx (hu i.1.2.2) i.1.2.2.1.2) i.1.2.1.2.2.2
      (hr _ _ _ (hdisc i.1.2.1).1 i.1.2.1.2.2.2) (T₀ := T₀) fun ε hε =>
        (hl₁ i ε hε).mono fun _ ht => ht.1
    simpa only [hφ, hO, (hdisc i.1.2.1).2] using this
  have hs : ∀ {a b : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (a : X) b) O,
      o.diskSign J φ O = 1 ∨ o.diskSign J φ O = -1 ∨ o.diskSign J φ O = 0 := fun φ O => by
    unfold CoherentOrientation.diskSign
    split_ifs <;> simp
  have hs' : ∀ {a b : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (a : X) b) w,
      P.dotSign o J φ w = 1 ∨ P.dotSign o J φ w = -1 ∨ P.dotSign o J φ w = 0 := fun φ w => by
    unfold PointCondition.dotSign
    split_ifs <;> simp
  have hsum := hl.sum_sign_eq_zero hM hC (σ := Sum.elim (fun i : L => o.diskSign J i.1.2.1.1.1
    i.1.2.1.2.1 * P.dotSign o J i.1.2.2.1.1 i.1.2.2.2.1) fun i : R =>
      -(P.dotSign o J i.1.2.1.1.1 i.1.2.1.2.1 * o.diskSign J i.1.2.2.1.1 i.1.2.2.2.1)) ?_ ?_
  · have := Fintype.ofFinite L
    have := Fintype.ofFinite R
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type] at hsum
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib] at hsum
    exact sub_eq_zero.1 hsum
  · rintro (i | i)
    · obtain ⟨t, ht⟩ := (hd₀ i).exists
      exact mul_eq_one_or_of_ne_zero (hs _ _) (hs' _ _) (ne_zero_of_isDirectedAt hC ht)
    · obtain ⟨t, ht⟩ := (hd₁ i).exists
      exact Int.isUnit_iff.1 (Int.isUnit_iff.2 (mul_eq_one_or_of_ne_zero (hs' _ _) (hs _ _)
        (neg_ne_zero.1 (ne_zero_of_isDirectedAt hC ht)))).neg
  · rintro (i | i)
    exacts [hd₀ i, hd₁ i]

/-- **The pairs over one class balance.** -/
theorem finsum_diskSign_mul_dotSign_eq (hF : F.ExtendsLocally) (hJ : J ∈ 𝒥)
    (o : CoherentOrientation 𝒥 Tα Tβ) (χ : WhitneyClass Tα Tβ (x : X) z) :
    ∑ᶠ t : {t : Σ y : ↥(Tα ∩ Tβ), DegreeOrbits J deg x y × DottedDiscs P J c deg y z //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
      o.diskSign J t.1.2.1.1.1 t.1.2.1.2.1 * P.dotSign o J t.1.2.2.1.1 t.1.2.2.2.1 =
    ∑ᶠ t : {t : Σ y : ↥(Tα ∩ Tβ), DottedDiscs P J c deg x y × DegreeOrbits J deg y z //
        juxtapose t.2.1.1.1 t.2.2.1.1 = χ},
      P.dotSign o J t.1.2.1.1.1 t.1.2.1.2.1 * o.diskSign J t.1.2.2.1.1 t.1.2.2.2.1 := by
  have : T2Space X := h.isClosedEmbedding.isEmbedding.t2Space
  have hJc := h.tamedPath.1
  have hJt : J ∈ {K | IsTamedPath Tα Tβ K} := h.tamedPath
  have hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X) :=
    h.tamedPath.complex.1
  obtain ⟨q⟩ := Orientation.nonempty_coherentOrientation hF (P := {K | IsTamedPath Tα Tβ K})
    fun _ hK => hK
  have hq := fun {a b : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (a : X) b) =>
    diskSign_eq_of_sign_eq (o := restrictPaths q (singleton_subset_iff.2 hJt)) (o' := q)
      (mem_singleton J) hJt (φ := φ) fun _ _ _ _ => rfl
  have ho := fun {a b : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (a : X) b) =>
    diskSign_eq_of_sign_eq (o := restrictPaths o (singleton_subset_iff.2 hJ)) (o' := o)
      (mem_singleton J) hJ (φ := φ) fun _ _ _ _ => rfl
  have hq' := fun {a b : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (a : X) b) u =>
    PointCondition.dotSign_eq_of_sign_eq (h := P) (u := u)
      (o := restrictPaths q (singleton_subset_iff.2 hJt)) (o' := q)
      (mem_singleton J) hJt (φ := φ) fun _ _ _ _ => rfl
  have ho' := fun {a b : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (a : X) b) u =>
    PointCondition.dotSign_eq_of_sign_eq (h := P) (u := u)
      (o := restrictPaths o (singleton_subset_iff.2 hJ)) (o' := o)
      (mem_singleton J) hJ (φ := φ) fun _ _ _ _ => rfl
  choose ε hε using fun {a b : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (a : X) b) =>
    h.straight.exists_sign_ratio h.isClosed_fst h.isClosed_snd hI h.tamedPath
      (restrictPaths q (singleton_subset_iff.2 hJt)) (restrictPaths o (singleton_subset_iff.2 hJ)) φ
  obtain ⟨r, -, -, hrχ, -⟩ := h.straight.exists_isOver_still h.isClosed_fst h.isClosed_snd
    h.tamedPath x.2 z.2 χ
  obtain ⟨b, hb⟩ := h.straight.exists_framing hI h.tamedPath hrχ
  have hmul : ∀ {y : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (x : X) y)
      (ψ : WhitneyClass Tα Tβ (y : X) z), juxtapose φ ψ = χ → (ε φ * ε ψ : ℤˣ) = ε χ :=
    fun φ ψ ht => by
      have hχ := h.straight.hasSignRatio_juxtapose h.isClosed_fst h.isClosed_snd hI h.tamedPath
        (hε φ) (hε ψ)
      rw [ht] at hχ
      exact (hχ J r (mem_singleton J) hrχ).unique (hε χ J r (mem_singleton J) hrχ) (mem_singleton J)
        hrχ hb
  have key := congrArg (((ε χ : ℤˣ) : ℤ) • ·) (h.finsum_diskSign_mul_dotSign_eq_of_forall
    (𝒥 := {K | IsTamedPath Tα Tβ K}) hind hp hp' hc hr hF (fun _ hK => hK) q χ)
  simp only [smul_finsum] at key
  refine (finsum_congr fun t => ?_).trans (key.trans (finsum_congr fun t => ?_))
  · rw [ho, ho', diskSign_eq_mul_of_hasSignRatio (hε _),
      PointCondition.dotSign_eq_mul_of_hasSignRatio hJc (hε _), ← hmul _ _ t.2, ← hq, ← hq',
      Units.val_mul, smul_eq_mul]
    ring
  · rw [ho, ho', diskSign_eq_mul_of_hasSignRatio (hε _),
      PointCondition.dotSign_eq_mul_of_hasSignRatio hJc (hε _), ← hmul _ _ t.2, ← hq, ← hq',
      Units.val_mul, smul_eq_mul]
    ring

/-- The number of discs with the condition is the sum over them with their classes. -/
theorem dotCount_eq_finsum (o : CoherentOrientation 𝒥 Tα Tβ) (x y : ↥(Tα ∩ Tβ)) :
    P.dotCount o J c x y =
      ∑ᶠ t : DottedDiscs P J c deg x y, P.dotSign o J t.1.1 t.2.1 := by
  have := h.finite_dottedDiscs hind hp hp' hc hr x y
  by_cases hxy : deg x - deg y = 2
  · let E : DottedDiscs P J c deg x y ≃ Σ φ : WhitneyClass Tα Tβ (x : X) y, P.members J c φ :=
      ⟨fun t => ⟨t.1.1, t.2⟩, fun t => ⟨⟨t.1, hxy⟩, t.2⟩, fun _ => rfl, fun _ => rfl⟩
    have := Finite.of_equiv _ E
    rw [PointCondition.dotCount, finsum_finsum_mem_eq]
    exact (finsum_comp_equiv E).symm
  · rw [@finsum_of_isEmpty _ _ _ ⟨fun t => hxy t.1.2⟩]
    exact finsum_eq_zero_of_forall_eq_zero fun φ => finsum_mem_eq_zero_of_forall_eq_zero
      fun u hu => by_contra fun hne => hxy (hind.deg_sub_deg_of_dotSign_ne_zero hu hne)

/-- **The dot commutes with the differential.** -/
theorem dot_comp_signedDifferential (hF : F.ExtendsLocally) (hJ : J ∈ 𝒥)
    (o : CoherentOrientation 𝒥 Tα Tβ) (R : Type*) [CommRing R] :
    P.dot R o J c ∘ₗ signedDifferential R o J = signedDifferential R o J ∘ₗ P.dot R o J c := by
  have := h.finite_inter.to_subtype
  have := h.finite_degreeOrbits hind
  have := h.finite_dottedDiscs hind hp hp' hc hr
  have := Fintype.ofFinite ↥(Tα ∩ Tβ)
  have hn : ∀ x y : ↥(Tα ∩ Tβ), o.signedCount J x y (fun _ => True) =
      ∑ᶠ t : DegreeOrbits J deg x y, o.diskSign J t.1.1 t.2.1 := fun x y => by
    rw [← signedCount_eq_finsum o (h.finite_degreeOrbits hind x y)]
    refine finsum_congr fun φ => ?_
    by_cases hxy : deg x - deg y = 1
    · simp [hxy]
    · rw [if_pos trivial, if_neg hxy]
      refine finsum_mem_eq_zero_of_forall_eq_zero fun O _ => by_contra fun hO => hxy ?_
      have := mem_rigidStrips_of_diskSign_ne_zero hO
      rw [hind.rigidStrips_eq h.tamedPath.1 x.2 y.2] at this
      exact this.1
  have hcount : ∀ x z : ↥(Tα ∩ Tβ), ∑ y, o.signedCount J x y (fun _ => True) *
      P.dotCount o J c y z = ∑ y, P.dotCount o J c x y * o.signedCount J y z (fun _ => True) :=
    fun x z => by
    simp only [hn, h.dotCount_eq_finsum hind hp hp' hc hr o]
    exact sum_finsum_mul_finsum_eq (fun y (t : DegreeOrbits J deg x y) => o.diskSign J t.1.1 t.2.1)
      (fun y (t : DottedDiscs P J c deg y z) => P.dotSign o J t.1.1 t.2.1)
      (fun y (t : DottedDiscs P J c deg x y) => P.dotSign o J t.1.1 t.2.1)
      (fun y (t : DegreeOrbits J deg y z) => o.diskSign J t.1.1 t.2.1)
      (fun y s t => juxtapose s.1.1 t.1.1) (fun y s t => juxtapose s.1.1 t.1.1)
      (h.finsum_diskSign_mul_dotSign_eq hind hp hp' hc hr hF hJ o)
  have hd : ∀ x z : ↥(Tα ∩ Tβ), signedDifferential R o J (Finsupp.single z 1) x =
      o.signedCount J x z (fun _ => True) := fun x z => by
    classical
    simp [signedDifferential, finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply,
      Finsupp.single_apply]
  have hd' : ∀ x z : ↥(Tα ∩ Tβ), P.dot R o J c (Finsupp.single z 1) x = P.dotCount o J c x z :=
    fun x z => by
    classical
    simp [PointCondition.dot, finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply,
      Finsupp.single_apply]
  refine Finsupp.lhom_ext' fun z => LinearMap.ext_ring (Finsupp.ext fun x => ?_)
  refine (comp_single_apply (P.dot R o J c) (signedDifferential R o J) x z).trans
    (Eq.trans ?_ (comp_single_apply (signedDifferential R o J) (P.dot R o J c) x z).symm)
  simp only [hd, hd']
  exact_mod_cast congrArg (Int.cast (R := R)) (hcount x z).symm

end IsConfinedPair

end SeidelSmith
