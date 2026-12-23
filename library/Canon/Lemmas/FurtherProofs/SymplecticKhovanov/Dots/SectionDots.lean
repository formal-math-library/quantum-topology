/-
Numbers of discs with a condition in a crossed section.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.DiscsInSubmanifold
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.CrossedSections
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.SameComplex

/-!
# Numbers of dots in a crossed section

If a regular crossed section contains the discs between two of its points, the signed numbers of
discs with a condition are the same in the section and in the manifold.

## Main results

* `SeidelSmith.IsCrossedSection.isDiscBetween_comp`: discs of the section in the manifold.
* `SeidelSmith.IsCrossedSection.IsRestriction.dotCount_eq`: the numbers.
* `SeidelSmith.IsCrossedSection.IsRestriction.sameComplex`: the complexes.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs Function
open MeasureTheory
open EmbeddedKahler (rigidStrips)
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

namespace IsCrossedSection

variable {d n m : ℕ} {e : FibreSplitting d n m} {Z X : Type} [TopologicalSpace Z]
  [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) X] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] {c : Fin n → ℝ} {j : C(Z, X)}
  {N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X} {Aα Aβ : Set Z} {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X)}
  {h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ} {o : CoherentOrientation 𝒥 Tα Tβ}
  {o' : CoherentOrientation ({J'} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z)) Aα Aβ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] in
/-- The discs of a crossed section are discs of the manifold. -/
theorem isDiscBetween_comp (h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ) {x y : Z}
    {w : C(closedBall (0 : ℂ) 1, Z)} (hw : IsDiscBetween Aα Aβ J' x y w) :
    IsDiscBetween Tα Tβ J (j x) (j y) (j.comp w) := by
  refine ⟨⟨h.mapsTo_fst hw.left_mem.1, h.mapsTo_snd hw.left_mem.2⟩,
    ⟨h.mapsTo_fst hw.right_mem.1, h.mapsTo_snd hw.right_mem.2⟩,
    MaslovTransport.isWhitneyDisk_comp j h.mapsTo_fst h.mapsTo_snd rfl rfl hw.isWhitneyDisk, ?_⟩
  have hext : diskExtension (j.comp w) = j ∘ diskExtension w :=
    funext fun z => MaslovTransport.diskExtension_comp j w z
  obtain ⟨hs, hw⟩ := hw.isHolomorphicDisk
  refine ⟨hext ▸ h.contMDiff.comp_contMDiffOn hs, fun z hz => ?_⟩
  have hd := (hs.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have hjd := (h.contMDiff (diskExtension w z)).mdifferentiableAt (by simp)
  rw [hext, mfderiv_comp z hjd hd]
  exact (congrArg (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin m → ℂ) j (diskExtension w z)) (hw z hz)).trans
    (h.intertwinesPaths _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ _)

/-- **The signed number of discs of a crossed section with a condition** is that of the manifold,
when the section contains the discs. -/
theorem IsRestriction.dotCount_eq {x y : ↥(Aα ∩ Aβ)} (ho : h.IsRestriction o o') (hJ : J ∈ 𝒥)
    (hJa : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J) (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    (hj : Injective j) (hreg : IsRegularFor J' Aα Aβ) {P : PointCondition m X} {a : ℂ}
    (hfin : ((P.comap h.contMDiff).rigidMembers J' Aα Aβ a (x : Z) y).Finite ∨
      (P.rigidMembers J Tα Tβ a (j x) (j y)).Finite)
    (hdisc : ∀ u, IsDiscBetween Tα Tβ J (j x) (j y) u →
      ∃ w, IsDiscBetween Aα Aβ J' (x : Z) y w ∧ j.comp w = u)
    (hlin : ∀ (φ : WhitneyClass Aα Aβ (x : Z) y) (r : StripRep d Z), r.IsOver φ →
      r.IsLinearization J' → (crossedRep e c j N r).IsLinearization J) :
    (P.comap h.contMDiff).dotCount o' J' a x y = P.dotCount o J a (h.point x) (h.point y) := by
  have hcentre : ∀ w : C(closedBall (0 : ℂ) 1, Z), stripForm (j.comp w) PointCondition.centre =
      j (stripForm w PointCondition.centre) := fun w => by
    rw [← Transverse.diskExtension_stripPoint, MaslovTransport.diskExtension_comp,
      Transverse.diskExtension_stripPoint]
  refine PointCondition.dotCount_eq_of_dotSign_eq (x' := h.point x) (y' := h.point y) hj hfin
    (Φ := crossedClass h.mapsTo_fst h.mapsTo_snd) (fun φ w hw => ?_) (fun ψ u hu => ?_)
    fun φ w hw => ?_
  · obtain ⟨hw', rfl⟩ := (mem_moduliSpace_iff hJ' x.2 y.2).1 hw.1
    refine ⟨(mem_moduliSpace_iff hJa (h.point x).2 (h.point y).2).2
      ⟨h.isDiscBetween_comp hw', rfl⟩, ?_⟩
    rw [hcentre]
    exact hw.2
  · obtain ⟨hu', rfl⟩ := (mem_moduliSpace_iff hJa (h.point x).2 (h.point y).2).1 hu.1
    obtain ⟨w, hw, rfl⟩ := hdisc u hu'
    have h1 := hu.2
    rw [hcentre] at h1
    exact ⟨_, w, ⟨(mem_moduliSpace_iff hJ' x.2 y.2).2 ⟨hw, rfl⟩, h1⟩, rfl, rfl⟩
  · obtain ⟨k, hk⟩ := hreg x x.2 y y.2 φ w hw.1
    exact ho.dotSign_eq hJ hJa hJ' hk hw.2.1 fun r hr _ hl => hlin φ r hr hl

/-- **A regular crossed section that contains the common points and the discs** has the complex with
dots of the manifold. -/
theorem IsRestriction.sameComplex (ho : h.IsRestriction o o') (hJ : J ∈ 𝒥)
    (hJa : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J) (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    (hj : Injective j) (hreg : IsRegularFor J' Aα Aβ) (hx : Tα ∩ Tβ ⊆ j '' (Aα ∩ Aβ))
    (hfin : ∀ x ∈ Tα ∩ Tβ, ∀ y ∈ Tα ∩ Tβ, (rigidStrips J Tα Tβ x y).Finite)
    (hdisc : ∀ x ∈ Aα ∩ Aβ, ∀ y ∈ Aα ∩ Aβ, ∀ u, IsDiscBetween Tα Tβ J (j x) (j y) u →
      ∃ w, IsDiscBetween Aα Aβ J' x y w ∧ j.comp w = u)
    (hlin : ∀ (x y : Z) (φ : WhitneyClass Aα Aβ x y) (r : StripRep d Z), r.IsOver φ →
      r.IsLinearization J' → (crossedRep e c j N r).IsLinearization J) (F : Type) [Field F] {k : ℕ}
    {P : Fin k → PointCondition m X} (hP : ∀ i, ∀ᵐ a : ℂ, ∀ x ∈ Aα ∩ Aβ, ∀ y ∈ Aα ∩ Aβ,
      (((P i).comap h.contMDiff).rigidMembers J' Aα Aβ a x y).Finite) {deg : X → ℤ} {deg' : Z → ℤ}
    {s : ℤ} (hdeg : ∀ x ∈ Aα ∩ Aβ, deg (j x) = deg' x + s) :
    SameComplex F o J deg P o' J' deg' (fun i => (P i).comap h.contMDiff) s := by
  have hσ : Bijective h.point := by
    refine ⟨fun x y hxy => Subtype.ext (hj (congrArg Subtype.val hxy)), fun p => ?_⟩
    obtain ⟨z, hz, hzp⟩ := hx p.2
    exact ⟨⟨z, hz⟩, Subtype.ext hzp⟩
  have key : SameComplex F o' J' deg' (fun i => (P i).comap h.contMDiff) o J deg P (-s) := by
    refine .of_equiv (Equiv.ofBijective _ hσ) (fun x y => ?_) (fun x => ?_)
      fun i => (hP i).mono fun a ha x y => ?_
    · exact ho.signedCount_eq hJ hJa hJ' hj (hfin _ (h.point x).2 _ (h.point y).2)
        (hdisc x x.2 y y.2) (fun w hw => h.mem_rigidStrips_of_comp hJa hJ' hreg hw (hlin x y))
        (hlin x y)
    · exact eq_add_neg_of_add_eq (hdeg x x.2).symm
    · exact ho.dotCount_eq hJ hJa hJ' hj hreg (.inl (ha x x.2 y y.2)) (hdisc x x.2 y y.2) (hlin x y)
  exact neg_neg s ▸ key.symm

end IsCrossedSection

end SeidelSmith
