/-
Lemmas only: a pair of systems one slide apart, with few generators, has zero differential.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Proofs.HatRegular
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.SlideCycle
import Canon.Lemmas.FloerApplications.Signs.Slide.FrameExists
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Extend.Proofs.HatGroupMoves
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Finger.Proofs.Entries
import Canon.Lemmas.FloerAnalysis.HS.SlideConfigExists

/-!
# Pairs one slide apart

When the two systems of circles of an admissible diagram with one basepoint are isotopic off it to
systems that differ by a handleslide, the nice model of that slide has isomorphic hat groups.  So
with at most `2 ^ d` generators some system of orientations has zero signed differential at
generic paths, and the differential modulo two, its reduction, vanishes there too (Ozsváth and
Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*, Lemma 9.4).

## Main results

* `FloerTheory.BorderedUniqueness.Lower.hatMatrix_eq_zero_of_hatSigned`: the reduction.
* `FloerTheory.BorderedUniqueness.Lower.holdsForGenericPath_hatMatrix_eq_zero_of_systems`: the
  reduction at generic paths.
* `FloerTheory.BorderedUniqueness.Lower.holdsForGenericPath_hatMatrix_eq_zero_of_slide`: the pairs.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower
  isDiagramFamily_upper)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- **Zero signed differential, zero differential modulo two**, at paths with finitely many
orbits, all of them of sign one or minus one. -/
theorem hatMatrix_eq_zero_of_hatSigned {D : BasedDiagram} {A : AnalyticData D} {o : Systems A}
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hcls : ∀ x y : D.Generator,
      {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 |
        IsHatClass D x y φ ∧ (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty}.Finite)
    (hpts : ∀ (x y : D.Generator) φ, IsHatClass D x y φ →
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Finite)
    (hsign : HasOrbitSigns A J) (h0 : hatSigned o J = 0) : hatMatrix D J = 0 := by
  classical
  ext x y
  have : Finite D.Generator := D.finite_generator
  have := Fintype.ofFinite ↥(univ : Set D.Generator)
  have hcount : o.signedCount J x y (IsHatClass D x y) = 0 := by
    have h : o.signedDifferential J (IsHatClass D) univ (Finsupp.single ⟨x, trivial⟩ 1)
        ⟨y, trivial⟩ = 0 :=
      DFunLike.congr_fun (LinearMap.congr_fun h0 (Finsupp.single ⟨x, trivial⟩ 1)) ⟨y, trivial⟩
    simpa [CoherentOrientation.signedDifferential, finsum_eq_sum_of_fintype,
      Finsupp.finsetSum_apply, Finsupp.single_apply] using h
  have hT := hcls x y
  have hO := hpts x y
  refine (Finger.hatMatrix_apply J).trans ?_
  rw [Matrix.zero_apply]
  unfold diskCount
  refine (finsum_eq_sum_of_support_subset _ (s := hT.toFinset) fun φ hφ => ?_).trans ?_
  rotate_left
  · rw [CoherentOrientation.signedCount, finsum_eq_sum_of_support_subset _ (s := hT.toFinset)
      fun φ hφ => ?_] at hcount
    · refine Eq.trans (Finset.sum_congr rfl fun φ hφ => ?_)
        ((Int.cast_sum _ _).symm.trans ((congrArg Int.cast hcount).trans Int.cast_zero))
      obtain ⟨hP, -⟩ := hT.mem_toFinset.1 hφ
      rw [if_pos ⟨(hP.1 1).2 rfl, hP⟩, if_pos hP, finsum_mem_eq_finite_toFinset_sum _ (hO φ hP),
        Int.cast_sum]
      refine (congrArg Nat.cast (Set.ncard_eq_toFinset_card _ (hO φ hP))).trans ?_
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun O hmem => ?_
      rcases hsign o x y φ ((hP.1 1).2 rfl) O ((hO φ hP).mem_toFinset.1 hmem) with h | h <;>
        rw [h] <;> decide
    · rw [Set.Finite.coe_toFinset]
      obtain ⟨hP, hne⟩ := ite_ne_right_iff.1 hφ
      exact ⟨hP, nonempty_iff_ne_empty.2 fun h => hne (by rw [h]; simp)⟩
  · rw [Set.Finite.coe_toFinset]
    obtain ⟨⟨-, hP⟩, hne⟩ := ite_ne_right_iff.1 hφ
    exact ⟨hP, nonempty_iff_ne_empty.2 fun h => hne
      ((congrArg Nat.cast ((congrArg Set.ncard h).trans (Set.ncard_empty _))).trans Nat.cast_zero)⟩

variable {D : BasedDiagram}

/-- At generic paths of an admissible diagram where some of given systems have zero signed
differential, the differential modulo two is zero. -/
theorem holdsForGenericPath_hatMatrix_eq_zero_of_systems (hD : D.IsAdmissible)
    {A : AnalyticData D} {W : Set (Systems A)}
    (hzero : A.HoldsForGenericPath fun J => ∃ o ∈ W, hatSigned o J = 0) :
    A.HoldsForGenericPath fun J => hatMatrix D J = 0 := by
  classical
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨U, hU, hd', h⟩ := A.toNearlySymmetricData.holdsForGenericPath_forall (ι := Fin 3)
    (P := ![fun J => ∃ o ∈ W, hatSigned o J = 0, fun J => D.IsHatRegular 4 J ∧ A.IsPath J,
      HasOrbitSigns A]) fun i => by
    fin_cases i
    · exact hzero
    · exact (A.holdsForGenericPath_isHatRegular hp hp').and_isPath
    · exact NearlySymmetricData.HoldsForGenericPath.mono
        (holdsForGenericPath_diskSign_eq_one_or A) fun J hJ o => hJ _ (fun _ h => h) o
  refine ⟨U, hU, hd', fun J hJ => ?_⟩
  obtain ⟨o, -, h0⟩ := h J hJ 0
  obtain ⟨hreg, hpath⟩ := h J hJ 1
  exact hatMatrix_eq_zero_of_hatSigned (fun x y =>
    (A.finite_classes_of_isPath hpath hD x y 1).subset
      fun φ hφ => ⟨hφ.1.2, (hφ.1.1 1).2 rfl, hφ.2⟩)
    (fun x y φ hφ => A.finite_unparametrizedModuli_of_isHatRegular hp hp' hpath hreg hφ.2
      ((hφ.1 1).2 rfl))
    (h J hJ 2) h0

/-- **A pair of systems one slide apart**: when an admissible diagram with one basepoint has at
most `2 ^ d` generators and its systems are isotopic off the basepoint to systems that differ by a
handleslide, its differential modulo two is zero at generic paths. -/
theorem holdsForGenericPath_hatMatrix_eq_zero_of_slide (hk : D.k = 1) (hD : D.IsAdmissible)
    (hcard : Nat.card D.Generator ≤ 2 ^ D.d) {a b : Fin D.d → Circle → D.Surface}
    (haf : IsDiagramFamily D a) (ha : IsSmoothCircleIsotopy (range D.w) D.lower a)
    (hb : IsSmoothCircleIsotopy (range D.w) b D.upper)
    (hab : IsSmoothHandleslide (range D.w) a b) (A : AnalyticData D) :
    A.HoldsForGenericPath fun J => hatMatrix D J = 0 := by
  classical
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have hK : IsClosed (range D.w) := (finite_range D.w).isClosed
  have haw : ∀ i, Disjoint (range (a i)) (range D.w) := fun i => by
    refine disjoint_left.2 fun p hp ⟨m, hm⟩ => haf.w_notMem m ?_
    rw [hm]
    exact mem_iUnion.2 ⟨i, hp⟩
  obtain ⟨B, π', hB, hslid, hupper⟩ :=
    FarFloer.Signs.exists_slideFrame hK haf.isSmoothEmbedding haf.disjoint haw hab
  obtain ⟨ν₀, hν₀, hparam⟩ := FarFloer.Signs.exists_thinZone (B := B) isOpen_univ (subset_univ _)
  obtain ⟨ν, hν⟩ := nonempty_Ioo.2 hν₀
  obtain ⟨η, hP, -⟩ := (hparam ν hν).exists
  obtain ⟨c, hc, hcd, hiso, hxc, hmodel⟩ := FarFloer.Signs.exists_niceModel hP
  -- the cores are `a`, renumbered, and the nice model is isotopic to the upper circles
  have hBr : range (range ∘ B.coreCurve) = range (range ∘ a) := by
    rw [hB, ← comp_assoc, π'.surjective.range_comp]
  have hBiso : IsSmoothCircleIsotopy (range D.w) D.lower B.coreCurve :=
    MOV.isSmoothCircleIsotopy_trans ha
      (HS.isSmoothCircleIsotopy_of_range_eq haf.isSmoothEmbedding haw haf.disjoint hBr)
  have hcore : IsDiagramFamily D B.coreCurve := (isDiagramFamily_lower D).move hK Subset.rfl
    hBiso B.isSmoothEmbedding_coreCurve fun i j hij => by
      rw [hB]; exact haf.disjoint (π'.injective.ne hij)
  have hciso : IsSmoothCircleIsotopy (range D.w) D.upper c :=
    MOV.isSmoothCircleIsotopy_trans (MOV.isSmoothCircleIsotopy_symm hb)
      (MOV.isSmoothCircleIsotopy_trans
        (FarFloer.Signs.isSmoothCircleIsotopy_thinFamily hP hslid hupper) hiso)
  have hnice : IsDiagramFamily D c := (isDiagramFamily_upper D).move hK Subset.rfl hciso
    (fun l => (hc l).1) hcd
  obtain ⟨idx, T, hlow, hup, hquarter⟩ := hmodel (range D.w) Subset.rfl fun p hp =>
    let ⟨m, hm, _⟩ := hcore.component p hp
    ⟨_, mem_range_self m, hm⟩
  let R : NiceRealisation (withCircles hcore hnice hxc)
      {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid} := ⟨idx, T, hlow, hup, hquarter⟩
  have hsame : HasSameHatGroups (withCircles hcore hnice hxc) D :=
    Extend.hasSameHatGroups_of_isotopic (D := withCircles hcore hnice hxc) hk R.isAdmissible
      (a := D.lower) (c := D.upper)
      ⟨D.lower_isSmoothEmbedding, D.lower_disjoint, fun k h => D.w_notMem k (Or.inl h),
        D.lower_component⟩
      ⟨D.upper_isSmoothEmbedding, D.upper_disjoint, fun k h => D.w_notMem k (Or.inr h),
        D.upper_component⟩
      D.transverse hD (MOV.isSmoothCircleIsotopy_symm hBiso)
      (MOV.isSmoothCircleIsotopy_symm hciso)
  have hd : Fintype.card {l : Fin D.d // l ≠ B.kept ∧ l ≠ B.slid} + 2 = D.d := by
    have := Fintype.card_congr idx
    simp only [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin] at this
    omega
  obtain ⟨W, -, hzero⟩ :=
    exists_systems_hatSigned_eq_zero_of_partners R A (hd.symm ▸ hcard) hsame.2
  exact holdsForGenericPath_hatMatrix_eq_zero_of_systems hD hzero

end FloerTheory.BorderedUniqueness.Lower

end
