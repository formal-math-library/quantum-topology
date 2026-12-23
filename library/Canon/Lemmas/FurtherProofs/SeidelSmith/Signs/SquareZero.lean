/-
The square of the signed differential of a framed confined pair is zero.
-/
import Canon.Lemmas.FloerApplications.Signs.RatioSign
import Canon.Lemmas.FloerApplications.Signs.SquareZero
import Canon.Lemmas.FloerApplications.Signs.Transport.Extension
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.SquareZero
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.BrokenPairs
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Complex
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Juxtaposition

/-!
# The square of the signed differential

When all discs of a framed confined pair are cut out transversally, with index the difference of
the degrees of their ends, the products of the signs of two consecutive rigid strips add up to zero
over every class.  This holds for a system of orientations for all tamed paths, and any other
system differs from it by signs of the classes that multiply under juxtaposition.  So the square of
the signed differential is zero.

## Main definitions

* `SeidelSmith.DegreeOrbits J deg x y`: the orbits of discs, with their classes.
* `SeidelSmith.DegreePairs J deg χ`: the pairs of consecutive orbits over one class.

## Main results

* `SeidelSmith.IsConfinedPair.finsum_diskSign_mul_eq_zero`: the pairs over one class.
* `SeidelSmith.IsConfinedPair.signedDifferential_comp_self`: the square of the differential.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis FarFloer.Signs
open EmbeddedKahler (rigidStrips)
open FloerAnalysis.Orientation (IsTamedPath FramedTori HasSignRatio)

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {deg : X → ℤ} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- An orbit of discs with a sign is a rigid strip. -/
theorem mem_rigidStrips_of_diskSign_ne_zero {o : CoherentOrientation 𝒥 Tα Tβ} {x y : ↥(Tα ∩ Tβ)}
    {φ : WhitneyClass Tα Tβ (x : X) y} {O : Set C(closedBall (0 : ℂ) 1, X)}
    (h : o.diskSign J φ O ≠ 0) : O ∈ rigidStrips J Tα Tβ (x : X) y := by
  have key : ∀ ε, o.HasDiskSign J φ O ε → O ∈ rigidStrips J Tα Tβ (x : X) y := by
    rintro ε ⟨-, hO, u, hu, r, b, hr, hmap, hlin, hm, hn, hb, -⟩
    exact ⟨φ, hO, u, hu, r, b, hr.1, hmap, hlin, hm, hn, hb⟩
  unfold CoherentOrientation.diskSign at h
  split_ifs at h with h₁ h₂
  exacts [key _ h₁, key _ h₂, absurd rfl h]

/-- The orbits of the discs from `x` to `y`, with their classes, where the degree falls by one. -/
abbrev DegreeOrbits (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (deg : X → ℤ) (x y : ↥(Tα ∩ Tβ)) :
    Type _ :=
  Σ φ : {_φ : WhitneyClass Tα Tβ (x : X) y // deg x - deg y = 1},
    ↥(unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ.1)

/-- The pairs of consecutive such orbits whose classes juxtapose to `χ`. -/
abbrev DegreePairs (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (deg : X → ℤ) {x z : ↥(Tα ∩ Tβ)}
    (χ : WhitneyClass Tα Tβ (x : X) z) : Type _ :=
  {t : Σ y : ↥(Tα ∩ Tβ), DegreeOrbits J deg x y × DegreeOrbits J deg y z //
    juxtapose t.2.1.1.1 t.2.2.1.1 = χ}

/-- An orbit of discs with its class is the orbit of a disc. -/
theorem exists_disc_of_degreeOrbits (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    {x y : ↥(Tα ∩ Tβ)} (t : DegreeOrbits J deg x y) :
    ∃ u, ∃ hu : IsDiscBetween Tα Tβ J (x : X) y u,
      (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩ : WhitneyClass Tα Tβ (x : X) y) = t.1.1 ∧
        {v | IsTranslate u v} = t.2.1 := by
  obtain ⟨u, hu, hO⟩ := t.2.2
  obtain ⟨h, hφ⟩ := (mem_moduliSpace_iff hJ x.2 y.2).1 hu
  exact ⟨u, h, hφ, hO.symm⟩

/-- An orbit of discs has one class. -/
theorem degreeOrbits_ext (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {x y : ↥(Tα ∩ Tβ)}
    {t t' : DegreeOrbits J deg x y} (h : t.2.1 = t'.2.1) : t = t' := by
  obtain ⟨⟨φ, hφ⟩, O, hO⟩ := t
  obtain ⟨⟨φ', hφ'⟩, O', hO'⟩ := t'
  obtain rfl : O = O' := h
  obtain ⟨u, hu⟩ : ∃ u, u ∈ O := by
    obtain ⟨u, -, rfl⟩ := hO
    exact ⟨u, IsTranslate.refl u⟩
  obtain ⟨-, rfl⟩ := (mem_moduliSpace_iff hJ x.2 y.2).1 (GLUB.eq_setOf_isTranslate hO hu).2
  obtain ⟨-, rfl⟩ := (mem_moduliSpace_iff hJ x.2 y.2).1 (GLUB.eq_setOf_isTranslate hO' hu).2
  rfl

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {K : Set X}
  {e : X → W} {θ : W → W →L[ℝ] ℝ} {gα gβ : W → ℝ}

namespace IsConfinedPair

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] (h : IsConfinedPair Tα Tβ J e θ gα gβ K)
  (hind : HasIndices J Tα Tβ deg)
include h hind

/-- These orbits are finite in number. -/
theorem finite_degreeOrbits (x y : ↥(Tα ∩ Tβ)) : Finite (DegreeOrbits J deg x y) := by
  have := (h.finite_rigidStrips_of_hasIndices hind h.tamedPath.complex.1 x.2 y.2).to_subtype
  refine Finite.of_injective (β := rigidStrips J Tα Tβ (x : X) y) (fun t => ⟨t.2.1, ?_⟩)
    fun t t' ht => degreeOrbits_ext h.tamedPath.1 (congrArg Subtype.val ht)
  obtain ⟨u, hu, -, hO⟩ := exists_disc_of_degreeOrbits h.tamedPath.1 t
  rw [hind.rigidStrips_eq h.tamedPath.1 x.2 y.2]
  exact ⟨t.1.2, u, hu, hO.symm⟩

variable {F : FramedTori (d := d) Tα Tβ} {x z : ↥(Tα ∩ Tβ)}

/-- **The signs of the pairs over one class add up to zero**, for a system of orientations for all
tamed paths. -/
theorem finsum_diskSign_mul_eq_zero_of_forall (hF : F.ExtendsLocally)
    (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥) (o : CoherentOrientation 𝒥 Tα Tβ)
    (χ : WhitneyClass Tα Tβ (x : X) z) :
    ∑ᶠ t : DegreePairs J deg χ, o.diskSign J t.1.2.1.1.1 t.1.2.1.2.1 *
      o.diskSign J t.1.2.2.1.1 t.1.2.2.2.1 = 0 := by
  by_cases hxz : deg x - deg z = 2
  swap
  · have : IsEmpty (DegreePairs J deg χ) := ⟨fun t => hxz (by
      have := t.1.2.1.1.2
      have := t.1.2.2.1.2
      omega)⟩
    exact finsum_of_isEmpty _
  have hemb := h.isClosedEmbedding.isEmbedding
  have : SecondCountableTopology X := hemb.secondCountableTopology
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hreg := hind.hasRegularDiscs h.tamedPath.complex.1 h.straight h.tamedPath hp hp'
  have := h.finite_inter.to_subtype
  have := h.finite_degreeOrbits hind
  choose u hu hφ hO using fun y =>
    exists_disc_of_degreeOrbits (J := J) (deg := deg) (x := x) (y := y) h.tamedPath.1
  choose v hv hψ hP using fun y =>
    exists_disc_of_degreeOrbits (J := J) (deg := deg) (x := y) (y := z) h.tamedPath.1
  have hone : ∀ {a b : X} {w : C(closedBall (0 : ℂ) 1, X)}, IsDiscBetween Tα Tβ J a b w →
      deg a - deg b = 1 → (∃ p q, w p ≠ w q) ∧ IsRegularOfIndex 3 Tα Tβ J a b w 1 :=
    fun hw hab => by
      obtain ⟨n, hn, hd⟩ := hreg _ _ _ hw
      obtain rfl : n = 1 := by omega
      exact ⟨hw.exists_ne fun he => by simp [he] at hab, hn⟩
  have key := h.straight.finsum_diskSign_mul_eq_zero_of_pairs h.isClosed_fst h.isClosed_snd
    h.tamedPath hF h𝒥 o hemb hp hp' (fun he => by simp [he] at hxz) (φ := χ) (fun w hw => ?_)
    (ι := DegreePairs J deg χ) (fun t => hu _ t.1.2.1) (fun t => hv _ t.1.2.2)
    (fun t => (hone (hu _ t.1.2.1) t.1.2.1.1.2).1)
    (fun t => (hone (hv _ t.1.2.2) t.1.2.2.1.2).1) (fun t => (hone (hu _ t.1.2.1) t.1.2.1.1.2).2)
    (fun t => (hone (hv _ t.1.2.2) t.1.2.2.1.2).2) (fun t => ?_) ?_ fun w => ?_
  · simpa only [hφ, hψ, hO, hP] using key
  · obtain ⟨n, hn, hd⟩ := hreg _ _ w ((mem_moduliSpace_iff h.tamedPath.1 x.2 z.2).1 hw).1
    obtain rfl : n = 2 := by omega
    exact hn
  · rw [hφ, hψ, t.2]
  · rintro ⟨⟨y, a, b⟩, hab⟩ ⟨⟨y', a', b'⟩, hab'⟩ hne ⟨hua, hvb⟩
    obtain ⟨hy, -⟩ := (hu y a).exists_of_isTranslate h.tamedPath.1 hua
    obtain rfl : y = y' := Subtype.ext ((hy.isWhitneyDisk.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans
      ((hu y' a').isWhitneyDisk.2.1 _ rfl))
    obtain rfl : a = a' := degreeOrbits_ext h.tamedPath.1
      ((hO y a).symm.trans (hua.setOf_eq.symm.trans (hO y a')))
    obtain rfl : b = b' := degreeOrbits_ext h.tamedPath.1
      ((hP y b).symm.trans (hvb.setOf_eq.symm.trans (hP y b')))
    exact hne rfl
  · refine (h.exists_tendsto_or_isNearBroken hp hp' hreg x.2 z.2 hxz w).imp_right ?_
    rintro ⟨y, u', v', hu', hv', h₁, h₂, hχ, k, hk, hnear⟩
    set y' : ↥(Tα ∩ Tβ) := ⟨y, hu'.right_mem⟩
    set a : DegreeOrbits J deg x y' := ⟨⟨_, h₁⟩, _, u',
      (mem_moduliSpace_iff h.tamedPath.1 x.2 y'.2).2 ⟨hu', rfl⟩, rfl⟩
    set b : DegreeOrbits J deg y' z := ⟨⟨_, h₂⟩, _, v',
      (mem_moduliSpace_iff h.tamedPath.1 y'.2 z.2).2 ⟨hv', rfl⟩, rfl⟩
    have hua : IsTranslate u' (u y' a) := (Set.ext_iff.1 (hO y' a) _).1 (IsTranslate.refl _)
    have hvb : IsTranslate v' (v y' b) := (Set.ext_iff.1 (hP y' b) _).1 (IsTranslate.refl _)
    refine ⟨⟨⟨y', a, b⟩, hχ.symm⟩, k, hk, fun ε hε => ?_⟩
    obtain ⟨r₁, hr₁⟩ := GLUB.exists_translate_eq hua
    obtain ⟨r₂, hr₂⟩ := GLUB.exists_translate_eq hvb
    have hsh : ∀ (w : C(closedBall (0 : ℂ) 1, X)) (r : ℝ),
        GLUB.stripCurve e w = fun s t => GLUB.stripCurve e (translate r w) s (t + -r) := fun w r =>
      funext fun s => funext fun t => congrArg e (by rw [GLUB.translate_stripPointIn,
        neg_add_cancel_right])
    obtain ⟨ε', hε', hsub⟩ := GLUB.exists_isNearBroken_of_shift
      (GLUB.hasLimits_stripCurve hemb.continuous (hu y' a).isWhitneyDisk)
      (GLUB.hasLimits_stripCurve hemb.continuous (hv y' b).isWhitneyDisk) (-r₁) (-r₂) hε
    filter_upwards [hnear ε' hε'] with n hn
    refine hsub _ ?_
    rw [← hr₁, ← hr₂, ← hsh, ← hsh]
    exact hn

/-- **The signs of the pairs over one class add up to zero.** -/
theorem finsum_diskSign_mul_eq_zero (hF : F.ExtendsLocally) (hJ : J ∈ 𝒥)
    (o : CoherentOrientation 𝒥 Tα Tβ) (χ : WhitneyClass Tα Tβ (x : X) z) :
    ∑ᶠ t : DegreePairs J deg χ, o.diskSign J t.1.2.1.1.1 t.1.2.1.2.1 *
      o.diskSign J t.1.2.2.1.1 t.1.2.2.2.1 = 0 := by
  have : T2Space X := h.isClosedEmbedding.isEmbedding.t2Space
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
  choose ε hε using fun {a b : ↥(Tα ∩ Tβ)} (φ : WhitneyClass Tα Tβ (a : X) b) =>
    h.straight.exists_sign_ratio h.isClosed_fst h.isClosed_snd hI h.tamedPath
      (restrictPaths q (singleton_subset_iff.2 hJt)) (restrictPaths o (singleton_subset_iff.2 hJ)) φ
  obtain ⟨r, -, -, hr, -⟩ := h.straight.exists_isOver_still h.isClosed_fst h.isClosed_snd
    h.tamedPath x.2 z.2 χ
  obtain ⟨b, hb⟩ := h.straight.exists_framing hI h.tamedPath hr
  have key := congrArg (((ε χ : ℤˣ) : ℤ) • ·)
    (h.finsum_diskSign_mul_eq_zero_of_forall (𝒥 := {K | IsTamedPath Tα Tβ K}) hind hF
      (fun _ hK => hK) q χ)
  simp only [smul_finsum, smul_zero] at key
  refine (finsum_congr fun t => ?_).trans key
  have hχ := h.straight.hasSignRatio_juxtapose h.isClosed_fst h.isClosed_snd hI h.tamedPath
    (hε t.1.2.1.1.1) (hε t.1.2.2.1.1)
  rw [t.2] at hχ
  rw [ho, ho, diskSign_eq_mul_of_hasSignRatio (hε _), diskSign_eq_mul_of_hasSignRatio (hε _),
    ← (hχ J r (mem_singleton J) hr).unique (hε χ J r (mem_singleton J) hr) (mem_singleton J) hr hb,
    ← hq, ← hq, Units.val_mul, smul_eq_mul]
  ring

/-- **The square of the signed differential is zero.** -/
theorem signedDifferential_comp_self (hF : F.ExtendsLocally) (hJ : J ∈ 𝒥)
    (o : CoherentOrientation 𝒥 Tα Tβ) (R : Type*) [CommRing R] :
    signedDifferential R o J ∘ₗ signedDifferential R o J = 0 := by
  have := h.finite_inter.to_subtype
  have hfin := h.finite_degreeOrbits hind
  have := Fintype.ofFinite ↥(Tα ∩ Tβ)
  have hn : ∀ x y : ↥(Tα ∩ Tβ), o.signedCount J x y (fun _ => True) =
      ∑ᶠ t : DegreeOrbits J deg x y, o.diskSign J t.1.1 t.2.1 := fun x y => by
    rw [← signedCount_eq_finsum o (hfin x y)]
    refine finsum_congr fun φ => ?_
    by_cases hxy : deg x - deg y = 1
    · simp [hxy]
    · rw [if_pos trivial, if_neg hxy]
      refine finsum_mem_eq_zero_of_forall_eq_zero fun O _ => by_contra fun hO => hxy ?_
      have := mem_rigidStrips_of_diskSign_ne_zero hO
      rw [hind.rigidStrips_eq h.tamedPath.1 x.2 y.2] at this
      exact this.1
  have hzero : ∀ x z : ↥(Tα ∩ Tβ), ∑ y, o.signedCount J x y (fun _ => True) *
      o.signedCount J y z (fun _ => True) = 0 := fun x z => by
    simp only [hn]
    exact sum_finsum_mul_finsum_eq_zero (fun y (t : DegreeOrbits J deg x y) =>
      o.diskSign J t.1.1 t.2.1) (fun y (t : DegreeOrbits J deg y z) => o.diskSign J t.1.1 t.2.1)
      (fun y s t => juxtapose s.1.1 t.1.1) (h.finsum_diskSign_mul_eq_zero hind hF hJ o)
  have hd : ∀ x z : ↥(Tα ∩ Tβ), signedDifferential R o J (Finsupp.single z 1) x =
      o.signedCount J x z (fun _ => True) := fun x z => by
    classical
    simp [signedDifferential, finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply,
      Finsupp.single_apply]
  refine Finsupp.lhom_ext' fun z => LinearMap.ext_ring (Finsupp.ext fun x => ?_)
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply, Finsupp.coe_zero,
    Pi.zero_apply]
  generalize signedDifferential R o J = D at hd ⊢
  rw [← Finsupp.univ_sum_single (D (Finsupp.single z 1)), map_sum, Finsupp.finsetSum_apply,
    ← Int.cast_zero, ← hzero x z, Int.cast_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← mul_one (D (Finsupp.single z 1) y), ← Finsupp.smul_single', map_smul, Finsupp.smul_apply,
    hd, hd, smul_eq_mul, Int.cast_mul, mul_comm]

end IsConfinedPair

end SeidelSmith
