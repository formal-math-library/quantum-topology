/-
Signed numbers of rigid strips that lie in a submanifold.
-/
import Canon.Lemmas.FloerAnalysis.Stab.DiscAvoidance
import Canon.Lemmas.FurtherNotions.KahlerFloer.IndexUnique
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedSign
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.SquareZero
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Blocks
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.CarriedComplex

/-!
# Signed numbers in a submanifold

Let an injective map between manifolds carry the discs between two subsets of the first onto those
between two subsets of the second, with their signs.  Then the signed numbers of rigid strips are
the same, and with them the cohomology with signs.  This is so for a crossed section that contains
the discs, if those that are rigid in the manifold are rigid in the section.

## Main results

* `SeidelSmith.signedCount_eq_of_diskSign_eq`: the signed numbers.
* `SeidelSmith.signedCohomology_equiv_of_signedCount_eq`: the cohomology.
* `SeidelSmith.IsCrossedSection.isCutOutWithIndex_comp`: discs cut out in a crossed section.
* `SeidelSmith.IsCrossedSection.signedCount_eq`: signed numbers from equal signs.
* `SeidelSmith.IsCrossedSection.IsRestriction.signedCount_eq`,
  `SeidelSmith.IsCrossedSection.IsRestriction.signedCohomology_equiv`: crossed sections.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs Function
open EmbeddedKahler (rigidStrips IsCutOutWithIndex)
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

section Sum

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {x y : ↥(Tα ∩ Tβ)}

/-- An orbit has a sign for its own class only. -/
theorem mem_unparametrizedModuli_of_diskSign_ne_zero {φ : WhitneyClass Tα Tβ (x : X) y}
    {O : Set C(closedBall (0 : ℂ) 1, X)} (h : o.diskSign J φ O ≠ 0) :
    O ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ := by
  unfold CoherentOrientation.diskSign at h
  split_ifs at h with h₁ h₂
  exacts [h₁.2.1, h₂.2.1, absurd rfl h]

/-- The signed number of rigid strips is the sum of the signs of all orbits with their classes. -/
theorem signedCount_eq_finsum_diskSign (h : (support
      fun t : WhitneyClass Tα Tβ (x : X) y × Set C(closedBall (0 : ℂ) 1, X) =>
        o.diskSign J t.1 t.2).Finite) :
    o.signedCount J x y (fun _ => True) =
      ∑ᶠ t : WhitneyClass Tα Tβ (x : X) y × Set C(closedBall (0 : ℂ) 1, X),
        o.diskSign J t.1 t.2 := by
  rw [finsum_curry _ h]
  refine finsum_congr fun φ => ?_
  rw [if_pos trivial]
  exact (finsum_mem_inter_support_eq' _ _ _ fun O hO => ⟨fun _ => mem_univ O,
    fun _ => mem_unparametrizedModuli_of_diskSign_ne_zero hO⟩).trans (finsum_mem_univ _)

/-- With finitely many rigid strips, finitely many orbits have signs. -/
theorem finite_support_diskSign (hfin : (rigidStrips J Tα Tβ (x : X) y).Finite) :
    (support fun t : WhitneyClass Tα Tβ (x : X) y × Set C(closedBall (0 : ℂ) 1, X) =>
      o.diskSign J t.1 t.2).Finite :=
  Finite.of_injOn (f := Prod.snd) (fun _ ht => mem_rigidStrips_of_diskSign_ne_zero ht)
    (fun _ ht _ ht' h => Prod.ext (Stab.eq_of_mem_unparametrizedModuli
      (mem_unparametrizedModuli_of_diskSign_ne_zero ht)
        (h ▸ mem_unparametrizedModuli_of_diskSign_ne_zero ht')) h) hfin

end Sum

variable {d m : ℕ} {Z X : Type} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X] [ChartedSpace (Fin m → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] {j : C(Z, X)} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X} {Aα Aβ : Set Z} {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X)}

section Carried

variable {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {o' : CoherentOrientation 𝒥' Aα Aβ}

/-- **The signed numbers of rigid strips agree** when an injective map carries the discs, with their
classes and signs, onto the discs. -/
theorem signedCount_eq_of_diskSign_eq {x y : ↥(Aα ∩ Aβ)} {x' y' : ↥(Tα ∩ Tβ)}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J) (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    (hj : Injective j) (hfin : (rigidStrips J Tα Tβ (x' : X) y').Finite)
    {Φ : WhitneyClass Aα Aβ (x : Z) y → WhitneyClass Tα Tβ (x' : X) y'}
    (hdisc : ∀ u (hu : IsDiscBetween Tα Tβ J (x' : X) y' u),
      ∃ w, ∃ hw : IsDiscBetween Aα Aβ J' (x : Z) y w, j.comp w = u ∧
        Φ (Quot.mk _ ⟨w, hw.isWhitneyDisk⟩) = Quot.mk _ ⟨u, hu.isWhitneyDisk⟩)
    (hsign : ∀ φ, ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J' Aα Aβ (x : Z) y φ,
      o'.diskSign J' φ {w' | IsTranslate w w'} =
        o.diskSign J (Φ φ) {u | IsTranslate (j.comp w) u}) :
    o'.signedCount J' x y (fun _ => True) = o.signedCount J x' y' (fun _ => True) := by
  have hj' : Injective fun w : C(closedBall (0 : ℂ) 1, Z) => j.comp w := fun w w' h =>
    ContinuousMap.ext fun z => hj (DFunLike.congr_fun h z)
  set F' := fun t : WhitneyClass Aα Aβ (x : Z) y × Set C(closedBall (0 : ℂ) 1, Z) =>
    o'.diskSign J' t.1 t.2
  set F := fun t : WhitneyClass Tα Tβ (x' : X) y' × Set C(closedBall (0 : ℂ) 1, X) =>
    o.diskSign J t.1 t.2
  set E := fun t : WhitneyClass Aα Aβ (x : Z) y × Set C(closedBall (0 : ℂ) 1, Z) =>
    (Φ t.1, (fun w => j.comp w) '' t.2)
  have key : ∀ t, t.2 ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J' Aα Aβ (x : Z) y t.1 →
      F' t = F (E t) := by
    rintro ⟨φ, _⟩ ⟨w, hw, rfl⟩
    exact (hsign φ w hw).trans (congrArg (o.diskSign J (Φ φ)) (setOf_isTranslate_comp j))
  have hinj : InjOn E (support F') := fun t ht t' ht' h => by
    have h2 : t.2 = t'.2 := hj'.image_injective (congrArg Prod.snd h)
    exact Prod.ext (Stab.eq_of_mem_unparametrizedModuli
      (mem_unparametrizedModuli_of_diskSign_ne_zero ht)
        (h2 ▸ mem_unparametrizedModuli_of_diskSign_ne_zero ht')) h2
  have hmaps : MapsTo E (support F') (support F) := fun t ht => by
    rw [mem_support, ← key t (mem_unparametrizedModuli_of_diskSign_ne_zero ht)]
    exact ht
  have hsurj : SurjOn E (support F') (support F) := by
    rintro ⟨ψ, O⟩ ht
    obtain ⟨u, hu, rfl⟩ := mem_unparametrizedModuli_of_diskSign_ne_zero ht
    obtain ⟨hu', hψ⟩ := (mem_moduliSpace_iff hJ x'.2 y'.2).1 hu
    obtain ⟨w, hw, rfl, hΦ⟩ := hdisc u hu'
    have hE : E (Quot.mk _ ⟨w, hw.isWhitneyDisk⟩, {w' | IsTranslate w w'}) =
        (ψ, {v | IsTranslate (j.comp w) v}) :=
      Prod.ext (hΦ.trans hψ) (setOf_isTranslate_comp j).symm
    refine ⟨_, ?_, hE⟩
    rw [mem_support, key _ ⟨w, (mem_moduliSpace_iff hJ' x.2 y.2).2 ⟨hw, rfl⟩, rfl⟩, hE]
    exact ht
  have hF := finite_support_diskSign (o := o) hfin
  rw [signedCount_eq_finsum_diskSign hF, signedCount_eq_finsum_diskSign (hF.of_injOn hmaps hinj),
    ← finsum_mem_support, ← finsum_mem_support F]
  exact finsum_mem_eq_of_bijOn E ⟨hmaps, hinj, hsurj⟩ fun t ht =>
    key t (mem_unparametrizedModuli_of_diskSign_ne_zero ht)

/-- **Equal signed numbers give isomorphic cohomologies.** -/
theorem signedCohomology_equiv_of_signedCount_eq (σ : ↥(Aα ∩ Aβ) ≃ ↥(Tα ∩ Tβ))
    (h : ∀ x y, o'.signedCount J' x y (fun _ => True) =
      o.signedCount J (σ x) (σ y) (fun _ => True)) (R : Type*) [CommRing R] :
    (signedDifferential R o' J' ∘ₗ signedDifferential R o' J' = 0 ↔
      signedDifferential R o J ∘ₗ signedDifferential R o J = 0) ∧
    ∀ (deg : X → ℤ) (deg' : Z → ℤ), (∀ x : ↥(Aα ∩ Aβ), deg' x = deg (σ x)) → ∀ k,
      Nonempty (SignedCohomology R o J deg k ≃ₗ[R] SignedCohomology R o' J' deg' k) := by
  let e : (↥(Aα ∩ Aβ) →₀ R) ≃ₗ[R] (↥(Tα ∩ Tβ) →₀ R) := Finsupp.domLCongr σ
  have he : ∀ v, signedDifferential R o J (e v) = e (signedDifferential R o' J' v) :=
    linearCombination_domLCongr σ
      (n := fun x y => (o'.signedCount J' x y (fun _ => True) : R))
      (n' := fun x y => (o.signedCount J x y (fun _ => True) : R))
      fun x y => congrArg Int.cast (h x y).symm
  refine ⟨?_, fun deg deg' hdeg k => ?_⟩
  · rw [LinearMap.ext_iff, LinearMap.ext_iff, ← e.toEquiv.forall_congr_right]
    refine forall_congr' fun v => ?_
    change _ = _ ↔ signedDifferential R o J (signedDifferential R o J (e v)) = 0
    rw [he, he, e.map_eq_zero_iff]
    rfl
  · refine (nonempty_gradedCohomology_equiv e he (fun i v => ?_) k).map LinearEquiv.symm
    rw [Finsupp.mem_supported', Finsupp.mem_supported', ← σ.forall_congr_right]
    refine forall_congr' fun x => ?_
    rw [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
      σ.symm_apply_apply]
    exact imp_congr_left (not_congr (by rw [mem_ofPred, mem_ofPred, hdeg]))

end Carried

namespace IsCrossedSection

variable {n : ℕ} {e : FibreSplitting d n m} {c : Fin n → ℝ} {N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)}
  {h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ} {o : CoherentOrientation 𝒥 Tα Tβ}
  {o' : CoherentOrientation ({J'} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)) Aα Aβ}

omit h in
/-- **Discs that are cut out in a crossed section are cut out in the manifold**, with the same
index, when the normal form of a crossing is the normal part of the linearised equation. -/
theorem isCutOutWithIndex_comp (h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ) {x y : Z}
    {φ : WhitneyClass Aα Aβ x y} {w : C(closedBall (0 : ℂ) 1, Z)} {k : ℕ}
    (hw : IsCutOutWithIndex J' φ w k)
    (hlin : ∀ r : StripRep d Z, r.IsOver φ → r.IsLinearization J' →
      (crossedRep e c j N r).IsLinearization J) :
    IsCutOutWithIndex J (crossedClass h.mapsTo_fst h.mapsTo_snd φ) (j.comp w) k := by
  obtain ⟨r, b, hr, hmap, hl, hm, hn, hb⟩ := hw
  exact ⟨crossedRep e c j N r, liftBorder e b, h.isOver_crossedRep hr, fun p hp =>
    (congrArg j (hmap p hp)).trans (MaslovTransport.diskExtension_comp j w _).symm, hlin r hr hl,
    hm, hn, h.isFraming_liftBorder hb⟩

omit h in
/-- In a regular crossed section the discs that are rigid in the manifold are rigid, if discs that
are cut out in the section are cut out in the manifold. -/
theorem mem_rigidStrips_of_isCutOutWithIndex (h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ)
    (hJa : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J) (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    (hreg : IsRegularFor J' Aα Aβ) {x y : Z} {w : C(closedBall (0 : ℂ) 1, Z)}
    (hw : IsDiscBetween Aα Aβ J' x y w)
    (hcut : ∀ (φ : WhitneyClass Aα Aβ x y), ∀ v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J' Aα Aβ x y φ,
      ∀ k, IsCutOutWithIndex J' φ v k →
        IsCutOutWithIndex J (crossedClass h.mapsTo_fst h.mapsTo_snd φ) (j.comp v) k)
    (hr : {u | IsTranslate (j.comp w) u} ∈ rigidStrips J Tα Tβ (j x) (j y)) :
    {w' | IsTranslate w w'} ∈ rigidStrips J' Aα Aβ x y := by
  obtain ⟨ψ, hψ, u, hu, hcut'⟩ := hr
  obtain ⟨-, -, _, hu', -⟩ := GLUB.eq_setOf_isTranslate hψ hu
  rw [setOf_isTranslate_comp] at hu
  obtain ⟨w', hw', rfl⟩ := hu
  have hO : {w' | IsTranslate w w'} ∈ unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J' Aα Aβ x y
      (Quot.mk _ ⟨w, hw.isWhitneyDisk⟩) :=
    ⟨w, (mem_moduliSpace_iff hJ' hw.left_mem hw.right_mem).2 ⟨hw, rfl⟩, rfl⟩
  obtain ⟨-, hmem⟩ := GLUB.eq_setOf_isTranslate hO hw'
  obtain ⟨k, hk⟩ := hreg x hw.left_mem y hw.right_mem _ w' hmem
  have hk' := hcut _ w' hmem k hk
  obtain ⟨-, _, hφ, -⟩ := hmem
  obtain rfl : ψ = crossedClass h.mapsTo_fst h.mapsTo_snd (Quot.mk _ ⟨w, hw.isWhitneyDisk⟩) := by
    rw [← hφ, ← hu']
    rfl
  exact ⟨_, hO, w', hw', hcut'.index_eq hJa hk' ▸ hk⟩

omit h in
/-- In a regular crossed section the discs that are rigid in the manifold are rigid. -/
theorem mem_rigidStrips_of_comp (h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ)
    (hJa : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J) (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    (hreg : IsRegularFor J' Aα Aβ) {x y : Z} {w : C(closedBall (0 : ℂ) 1, Z)}
    (hw : IsDiscBetween Aα Aβ J' x y w)
    (hlin : ∀ (φ : WhitneyClass Aα Aβ x y) (r : StripRep d Z), r.IsOver φ →
      r.IsLinearization J' → (crossedRep e c j N r).IsLinearization J)
    (hr : {u | IsTranslate (j.comp w) u} ∈ rigidStrips J Tα Tβ (j x) (j y)) :
    {w' | IsTranslate w w'} ∈ rigidStrips J' Aα Aβ x y :=
  h.mem_rigidStrips_of_isCutOutWithIndex hJa hJ' hreg hw
    (fun φ _ _ _ hk => h.isCutOutWithIndex_comp hk (hlin φ)) hr

/-- **The signed number of rigid strips of a crossed section** is that of the manifold, when the
section contains the discs, those that are rigid in the manifold are rigid in the section, and the
signs of these are the same. -/
theorem signedCount_eq {x y : ↥(Aα ∩ Aβ)} (hJa : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J)
    (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J') (hj : Injective j)
    (hfin : (rigidStrips J Tα Tβ (j x) (j y)).Finite)
    (hdisc : ∀ u, IsDiscBetween Tα Tβ J (j x) (j y) u →
      ∃ w, IsDiscBetween Aα Aβ J' (x : Z) y w ∧ j.comp w = u)
    (hrigid : ∀ w, IsDiscBetween Aα Aβ J' (x : Z) y w →
      {u | IsTranslate (j.comp w) u} ∈ rigidStrips J Tα Tβ (j x) (j y) →
        {w' | IsTranslate w w'} ∈ rigidStrips J' Aα Aβ (x : Z) y)
    (hsign : ∀ φ, ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J' Aα Aβ x.1 y φ, IsCutOutWithIndex J' φ w 1 →
      o'.diskSign J' φ {v | IsTranslate w v} = o.diskSign (x := h.point x) (y := h.point y) J
        (crossedClass h.mapsTo_fst h.mapsTo_snd φ) {v | IsTranslate (j.comp w) v}) :
    o'.signedCount J' x y (fun _ => True) =
      o.signedCount J (h.point x) (h.point y) (fun _ => True) := by
  refine signedCount_eq_of_diskSign_eq (x' := h.point x) (y' := h.point y) hJa hJ' hj hfin
    (Φ := crossedClass h.mapsTo_fst h.mapsTo_snd) (fun u hu => ?_) fun φ w hw => ?_
  · obtain ⟨w, hw, rfl⟩ := hdisc u hu
    exact ⟨w, hw, rfl, rfl⟩
  · have hw' := ((mem_moduliSpace_iff hJ' x.2 y.2).1 hw).1
    by_cases hr : {w' | IsTranslate w w'} ∈ rigidStrips J' Aα Aβ (x : Z) y
    · obtain ⟨φ', hφ, u, hu, hcut⟩ := hr
      obtain rfl := Stab.eq_of_mem_unparametrizedModuli ⟨w, hw, rfl⟩ hφ
      obtain ⟨hwu, hmem⟩ := GLUB.eq_setOf_isTranslate hφ hu
      refine (congrArg (o'.diskSign J' φ) hwu).trans ((hsign φ u hmem hcut).trans
        (congrArg (o.diskSign J _) ?_))
      exact (isTranslate_comp j hu).setOf_eq
    · rw [not_ne_iff.1 fun h => hr (mem_rigidStrips_of_diskSign_ne_zero h), eq_comm]
      exact not_ne_iff.1 fun h => hr (hrigid w hw' (mem_rigidStrips_of_diskSign_ne_zero h))

/-- **The signed number of rigid strips of a crossed section** is that of the manifold, when the
section contains the discs and those that are rigid in the manifold are rigid in the section. -/
theorem IsRestriction.signedCount_eq {x y : ↥(Aα ∩ Aβ)} (ho : h.IsRestriction o o') (hJ : J ∈ 𝒥)
    (hJa : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J) (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    (hj : Injective j) (hfin : (rigidStrips J Tα Tβ (j x) (j y)).Finite)
    (hdisc : ∀ u, IsDiscBetween Tα Tβ J (j x) (j y) u →
      ∃ w, IsDiscBetween Aα Aβ J' (x : Z) y w ∧ j.comp w = u)
    (hrigid : ∀ w, IsDiscBetween Aα Aβ J' (x : Z) y w →
      {u | IsTranslate (j.comp w) u} ∈ rigidStrips J Tα Tβ (j x) (j y) →
        {w' | IsTranslate w w'} ∈ rigidStrips J' Aα Aβ (x : Z) y)
    (hlin : ∀ (φ : WhitneyClass Aα Aβ (x : Z) y) (r : StripRep d Z), r.IsOver φ →
      r.IsLinearization J' → (crossedRep e c j N r).IsLinearization J) :
    o'.signedCount J' x y (fun _ => True) =
      o.signedCount J (h.point x) (h.point y) (fun _ => True) :=
  IsCrossedSection.signedCount_eq (h := h) hJa hJ' hj hfin hdisc hrigid fun φ _ hw hcut =>
    ho.diskSign_eq hJ hJa hw hcut fun r hr _ hl => hlin φ r hr hl

/-- **A crossed section that contains the common points and the discs** has the cohomology with
signs of the manifold, if the discs that are rigid in the manifold are rigid in the section. -/
theorem IsRestriction.signedCohomology_equiv (ho : h.IsRestriction o o') (hJ : J ∈ 𝒥)
    (hJa : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J) (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    (hj : Injective j) (hx : Tα ∩ Tβ ⊆ j '' (Aα ∩ Aβ))
    (hfin : ∀ x ∈ Tα ∩ Tβ, ∀ y ∈ Tα ∩ Tβ, (rigidStrips J Tα Tβ x y).Finite)
    (hdisc : ∀ x ∈ Aα ∩ Aβ, ∀ y ∈ Aα ∩ Aβ, ∀ u, IsDiscBetween Tα Tβ J (j x) (j y) u →
      ∃ w, IsDiscBetween Aα Aβ J' x y w ∧ j.comp w = u)
    (hrigid : ∀ x y w, IsDiscBetween Aα Aβ J' x y w →
      {u | IsTranslate (j.comp w) u} ∈ rigidStrips J Tα Tβ (j x) (j y) →
        {w' | IsTranslate w w'} ∈ rigidStrips J' Aα Aβ x y)
    (hlin : ∀ (x y : Z) (φ : WhitneyClass Aα Aβ x y) (r : StripRep d Z), r.IsOver φ →
      r.IsLinearization J' → (crossedRep e c j N r).IsLinearization J) (R : Type*) [CommRing R] :
    (signedDifferential R o' J' ∘ₗ signedDifferential R o' J' = 0 ↔
      signedDifferential R o J ∘ₗ signedDifferential R o J = 0) ∧
    ∀ (deg : X → ℤ) (k : ℤ),
      Nonempty (SignedCohomology R o J deg k ≃ₗ[R] SignedCohomology R o' J' (deg ∘ j) k) := by
  have hσ : Bijective h.point := by
    refine ⟨fun x y hxy => Subtype.ext (hj (congrArg Subtype.val hxy)), fun p => ?_⟩
    obtain ⟨z, hz, hzp⟩ := hx p.2
    exact ⟨⟨z, hz⟩, Subtype.ext hzp⟩
  refine (signedCohomology_equiv_of_signedCount_eq (Equiv.ofBijective _ hσ) (fun x y => ?_)
    R).imp_right fun h deg k => h deg (deg ∘ j) (fun _ => rfl) k
  exact ho.signedCount_eq hJ hJa hJ' hj (hfin _ (h.point x).2 _ (h.point y).2)
    (hdisc x x.2 y y.2) (hrigid x y) (hlin x y)

end IsCrossedSection

end SeidelSmith
