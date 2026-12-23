/-
Lemmas only: the plus group of a diagram with two generators and a lens between them.
-/
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerApplications.Sutured.NotTaut.Proofs.PolygonPersistence
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SelfClassParity
import Canon.Lemmas.FloerAnalysis.Flavours.DataGenericPath
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.IndexPairing
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.WeaklyAdmissible
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Persistence
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.StepLens
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.NegativePairing
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.PlusSquare
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.TwoTowers
import Canon.Lemmas.FloerAnalysis.BP.ClassCalculus

/-!
# Two generators and the lens between them

Let a structure have two generators on a diagram with negative pairings, the ends of a lens that
holds the basepoint.  Near the complex structure the lens is the one disc of multiplicity one from
its first end to the second, whatever the other basepoints are, and there is none of multiplicity
zero, since the domain of such a disc would differ from the lens by a periodic domain with a
positive pairing.  So the plus group of the structure is infinite cyclic.

## Main results

* `FurtherProofs.ContactClass.eq_lens_of_le_one`: the domains of index one over the lens.
* `FurtherProofs.ContactClass.signedSums_lens`: the count of the lens.
* `FurtherProofs.ContactClass.exists_plusGroup_equiv_of_lens`: the plus group.
-/

open scoped Manifold ContDiff ENNReal
open Set Filter Topology Function Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)
open FloerAnalysis.Surgery (IsLensWindow lensSet)

noncomputable section

namespace FurtherProofs.ContactClass

/-- A periodic domain plus a constant. -/
theorem isPeriodicDomain_add_const {M : Type*} [TopologicalSpace M] {S A B b : Set M} {φ : M → ℤ}
    (hφ : IsPeriodicDomain S A B ∅ φ) {c : ℤ} (hc : ∀ y ∈ b, φ y + c = 0) :
    IsPeriodicDomain S A B b fun y => φ y + c := by
  refine ⟨fun x hx y hy => congrArg (· + c) (hφ.1 x hx y hy), hc, fun p hp e he q hq => ?_⟩
  simp only [mul_add, Finset.sum_add_distrib, hφ.2.2 p hp e he q hq, zero_add, ← Finset.sum_mul]
  rw [show (∑ j : ZMod 4, (-1 : ℤ) ^ j.val) = 0 by decide, zero_mul]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {hd : 0 < D.genus + 1 - 1}
  {G : ℝ × ℝ → D.Surface} {lo hi ρ θ₁ θ₂ : ℝ} {h : ℝ → ℝ} {i j : Fin (D.genus + 1 - 1)}
  (L : IsLensWindow (pointed D hd) G lo hi ρ θ₁ θ₂ h i j)

include L

/-- Some marked point is outside of the lens. -/
theorem exists_marked_notMem : ∃ z ∈ D.marked, z ∉ G '' lensSet θ₁ θ₂ h := by
  have hρ : 0 < ρ := L.zero_left ▸ L.small θ₁ ⟨le_rfl, L.lt.le⟩
  have hm : (θ₁ + θ₂) / 2 ∈ Ioo θ₁ θ₂ := ⟨left_lt_add_div_two.2 L.lt, add_div_two_lt_right.2 L.lt⟩
  have hpos := L.sign _ hm
  have hW : ((θ₁ + θ₂) / 2, -(ρ / 2)) ∈ Ioo lo hi ×ˢ Ioo (-ρ) ρ :=
    ⟨⟨L.lo_lt.trans hm.1, hm.2.trans L.lt_hi⟩, by constructor <;> simp only <;> linarith⟩
  have hoff : G ((θ₁ + θ₂) / 2, -(ρ / 2)) ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
    rintro (h1 | h1)
    · have h2 : -(ρ / 2) = 0 := (L.lower _ hW).1 h1
      linarith
    · have h2 : -(ρ / 2) = h ((θ₁ + θ₂) / 2) := (L.upper _ hW).1 h1
      exact hpos.not_ge (h2.symm.trans_le (neg_nonpos.2 (div_nonneg hρ.le zero_le_two)))
  have hU := offCurves_eq (a := range ∘ D.lower) (b := range ∘ D.upper)
  obtain ⟨z, hz, hzc⟩ := D.meetsEveryRegion (G ((θ₁ + θ₂) / 2, -(ρ / 2))) (hU ▸ hoff :)
  refine ⟨z, hz, fun hzl => ?_⟩
  obtain ⟨y, -, hO⟩ := L.mem_regions.1
  have h1 : G ((θ₁ + θ₂) / 2, -(ρ / 2)) ∈ G '' lensSet θ₁ θ₂ h := by
    rw [← hO] at hzl ⊢
    rw [← hU] at hzc
    rw [connectedComponentIn_eq hzl, ← connectedComponentIn_eq hzc]
    exact mem_connectedComponentIn hoff
  obtain ⟨p, hp, hpe⟩ := h1
  obtain rfl := L.inj (L.closed_subset (IsLensWindow.lensSet_subset hp)) hW hpe
  linarith [show 0 < -(ρ / 2) from hp.2.1]

/-- **One orbit of discs over the lens** near the complex structure, wherever the basepoint is. -/
theorem eventually_ncard_lens_eq_one {x y : D.Generator} {R : Multiset D.Surface}
    (hx : SymmetricProductSpace.points x.1 = G (θ₁, 0) ::ₘ R)
    (hy : SymmetricProductSpace.points y.1 = G (θ₂, 0) ::ₘ R) :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct) in
        𝓝[{K | (data D hd).IsPath K}] complexStructurePath D.SymProduct,
      (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
            (x.1 : D.SymProduct) y.1)
          (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ
            ((G '' lensSet θ₁ θ₂ h).indicator 1)),
        unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) K (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 ψ).ncard = 1 := by
  obtain ⟨z, hz, hzl⟩ := exists_marked_notMem L
  obtain ⟨⟨ψ, hψ, hμ⟩, hpoly⟩ := L.exists_class hx hy
  have L' : IsLensWindow ((pointed D hd).atPoint rfl
      ((data D hd).mem_offCurves_of_mem_marked hz)) G lo hi ρ θ₁ θ₂ h i j := { L with }
  exact FarFloer.SuturedNotTaut.eventually_ncard_eq_one_of_below ((data D hd).atPoint rfl hz)
    (x := x) (y := y) hψ (fun _ => indicator_of_notMem hzl _) hμ L'.hasNoFlatDomainsBelow
    (Or.inl hpoly)

variable [CompactSpace Y] {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **The domains of index one over the lens.**  Let the basepoint be in the lens.  On a diagram
with negative pairings, a class of index one with the ends of the lens, without negative
multiplicity and with at most one at the basepoint, has the lens as domain. -/
theorem eq_lens_of_le_one (hw : D.basepoint ∈ G '' lensSet θ₁ θ₂ h)
    (hneg : HasNegativePairings o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) s)
    {x y : D.Generator} {R : Multiset D.Surface}
    (hx : SymmetricProductSpace.points x.1 = G (θ₁, 0) ::ₘ R)
    (hy : SymmetricProductSpace.points y.1 = G (θ₂, 0) ::ₘ R)
    (hxs : x ∈ D.spinGenerators s) (hys : y ∈ D.spinGenerators s)
    {φ : Cls D.lower D.upper x y} {g : D.Surface → ℤ}
    (hφ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (hg : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ g)
    (hpos : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ g p)
    (hle : g D.basepoint ≤ 1) :
    g D.basepoint = 1 ∧ ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      g p = (G '' lensSet θ₁ θ₂ h).indicator 1 p := by
  obtain ⟨⟨ψ, hψ, hμ⟩, -⟩ := L.exists_class hx hy
  obtain ⟨z, hz, hzl⟩ := exists_marked_notMem L
  have hzo := (data D hd).mem_offCurves_of_mem_marked hz
  set f : D.Surface → ℤ := (G '' lensSet θ₁ θ₂ h).indicator 1 with hf
  have hfw : f D.basepoint = 1 := indicator_of_mem hw _
  have hC := AnalyticBridge.hasIndexPairing D (subset_refl _) x hxs y hys φ ψ g f 1 hφ hμ hg hψ
  rw [hfw] at hC
  have hP : IsPeriodicDomain univ (circleSet D.lower) (circleSet D.upper) {D.basepoint}
      fun p => (g - f) p + (1 - g D.basepoint) :=
    isPeriodicDomain_add_const (IsDomain.isPeriodicDomain_sub
      (fun i => ((pointed D hd).isClosed_circles i).1)
      (fun i => ((pointed D hd).isClosed_circles i).2) hψ hg (B := ∅) (by simp)) (by
        rintro _ rfl
        rw [Pi.sub_apply, hfw]
        ring)
  -- the domain is constant on the lens
  have hlens : ∀ p ∈ G '' lensSet θ₁ θ₂ h, g p = g D.basepoint := by
    intro p hp
    obtain ⟨y₀, hy₀, hO⟩ := L.mem_regions.1
    have hrc : ∀ q ∈ G '' lensSet θ₁ θ₂ h, g q = g y₀ := fun q hq =>
      hg.eq_of_mem_connectedComponentIn (fun i => ((pointed D hd).isClosed_circles i).1)
        (fun i => ((pointed D hd).isClosed_circles i).2) hy₀ (hO ▸ hq)
    rw [hrc p hp, hrc _ hw]
  have hz0 : ∀ p ∈ univ \ (circleSet D.lower ∪ circleSet D.upper),
      (g - f) p + (1 - g D.basepoint) = 0 := hneg.eq_zero hP (fun p hp => by
    have h1 := hpos p hp.2
    by_cases hpl : p ∈ G '' lensSet θ₁ θ₂ h
    · rw [Pi.sub_apply, hlens p hpl, hf, indicator_of_mem hpl, Pi.one_apply]
      omega
    · rw [Pi.sub_apply, hf, indicator_of_notMem hpl]
      omega) (by omega) hC
  have h1 : g D.basepoint = 1 := by
    have h2 := hz0 z ⟨mem_univ _, hzo⟩
    have h3 := hpos z hzo
    rw [Pi.sub_apply, hf, indicator_of_notMem hzl] at h2
    omega
  refine ⟨h1, fun p hp => ?_⟩
  have h2 := hz0 p ⟨mem_univ _, hp⟩
  rw [Pi.sub_apply, h1] at h2
  omega

/-- **The count of the lens.**  Between the ends of the lens the signs of the discs of multiplicity
one have the sum one or minus one, and there are no discs of less multiplicity. -/
theorem signedSums_lens (hw : D.basepoint ∈ G '' lensSet θ₁ θ₂ h)
    (hneg : HasNegativePairings o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) s)
    {x y : D.spinGenerators s} {R : Multiset D.Surface}
    (hx : SymmetricProductSpace.points x.1.1 = G (θ₁, 0) ::ₘ R)
    (hy : SymmetricProductSpace.points y.1.1 = G (θ₂, 0) ::ₘ R) {J : D.StructurePath}
    (hJ : IsRegular D hd J)
    (hone : (⋃ (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x.1.1 : D.SymProduct) y.1.1)
        (_ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ ((G '' lensSet θ₁ θ₂ h).indicator 1)),
      unparametrizedModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1.1 y.1.1 ψ).ncard = 1) (or : D.Orientations) :
    (∀ n < 1, signedSums or J (D.spinGenerators s) x y n = 0) ∧
      IsUnit (signedSums or J (D.spinGenerators s) x y 1) := by
  classical
  have hwo : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    (pointed D hd).w_notMem (0 : Fin 1)
  have hdom : ∀ t : Disc D.lower D.upper J x.1 y.1, ∀ n ≤ 1,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint t.1.1 n → n = 1 ∧
        IsDomain (range ∘ D.lower) (range ∘ D.upper) t.1.1
          ((G '' lensSet θ₁ θ₂ h).indicator 1) := by
    rintro ⟨⟨φ, hφ⟩, O, u, hu, rfl⟩ n hn hφn
    obtain ⟨g, -, hg, -⟩ := BP.exists_hasClass (D := pointed D hd) φ
    have hgn : n = g D.basepoint := (hg _ hwo n).1 hφn
    obtain ⟨h1, h2⟩ := eq_lens_of_le_one L hw hneg hx hy x.2 y.2 hφ hg (fun p hp =>
      GLUA.isClassMultiplicity_nonneg (data D hd).toNearlySymmetricData hJ.1 hu hp
        ((hg p hp _).2 rfl)) (hgn ▸ hn)
    exact ⟨hgn.trans h1, fun p hp m => (hg p hp m).trans (by rw [h2 p hp])⟩
  refine ⟨fun n hn => ?_, ?_⟩
  · refine finsum_eq_zero_of_forall_eq_zero fun t => ?_
    exact absurd (hdom t.1 n hn.le t.2).1 hn.ne
  · obtain ⟨O₀, hO₀⟩ := Set.ncard_eq_one.1 hone
    obtain ⟨ψ₀, hψ₀, hmem⟩ := mem_iUnion₂.1 (hO₀.ge (mem_singleton O₀))
    obtain ⟨⟨φ, hφ, hμ⟩, -⟩ := L.exists_class hx hy
    have hind : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ₀ 1 := by
      obtain ⟨⟨ν, hν, -⟩, -, h1⟩ :=
        existsUnique_isMaslovIndex_and_index_formula_proved (pointed D hd) x.1 y.1 ψ₀
      have h2 := (existsUnique_isMaslovIndex_and_index_formula_proved (pointed D hd)
        x.1 y.1 φ).2.2 1 _ hμ hφ
      exact (Int.cast_injective ((h1 ν _ hν hψ₀).trans h2.symm) : ν = 1) ▸ hν
    have hmult : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint ψ₀ 1 :=
      (hψ₀ _ hwo 1).2 (indicator_of_mem hw (1 : D.Surface → ℤ)).symm
    let t₀ : Disc D.lower D.upper J x.1 y.1 := ⟨⟨ψ₀, hind⟩, O₀, hmem⟩
    have huniq : ∀ t : DiscLevels.Counted
        (fun a b (t : Disc D.lower D.upper J a b) => t.1.1) D.basepoint x.1 y.1 1,
        (t : Disc D.lower D.upper J x.1 y.1) = t₀ := by
      rintro ⟨⟨⟨ψ, hψμ⟩, O, hO⟩, hn⟩
      obtain rfl : O = O₀ := hO₀.le (mem_iUnion₂.2 ⟨ψ, (hdom ⟨⟨ψ, hψμ⟩, O, hO⟩ 1 le_rfl hn).2, hO⟩)
      obtain rfl : ψ = ψ₀ := eq_of_mem_unparametrizedModuli hO hmem
      rfl
    have : Unique (DiscLevels.Counted (fun a b (t : Disc D.lower D.upper J a b) => t.1.1)
      D.basepoint x.1 y.1 1 : Type _) := ⟨⟨⟨t₀, hmult⟩⟩, fun t => Subtype.ext (huniq t)⟩
    unfold signedSums DiscLevels.weightCount
    rw [finsum_unique, huniq]
    have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    exact Int.isUnit_iff.2 <| FarFloer.Signs.diskSign_eq_one_or_of_isRegularDisc (data D hd)
      (by norm_num) ENNReal.ofNat_ne_top (fun _ hK => hK) or hJ.1 hind
      (fun u hu => hJ.2 x.1 y.1 ψ₀ u hu <| by
        obtain ⟨z, z', hz⟩ := GLUA.exists_ne_of_isMaslovIndex (pointed D hd).isCurveFamily_lower
          (pointed D hd).isCurveFamily_upper (pointed D hd).crosses x.1.2 hind one_ne_zero
          hu.2.choose hu.2.choose_spec.1
        by_contra! hne
        exact hz (by rw [hne z, hne z'])) hmem

/-- **Two generators and the lens between them.**  Let a structure have two generators, the ends of
a lens that holds the basepoint, on a diagram with negative pairings.  Then at some generic path
the plus group of the structure is infinite cyclic. -/
theorem exists_plusGroup_equiv_of_lens (hw : D.basepoint ∈ G '' lensSet θ₁ θ₂ h)
    (hneg : HasNegativePairings o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) s)
    {x y : D.spinGenerators s} {R : Multiset D.Surface}
    (hx : SymmetricProductSpace.points x.1.1 = G (θ₁, 0) ::ₘ R)
    (hy : SymmetricProductSpace.points y.1.1 = G (θ₂, 0) ::ₘ R) (hxy : ∀ z, z = x ∨ z = y)
    {P : D.StructurePath → Prop} (hP : D.HoldsForGenericPath P) :
    ∃ J, P J ∧ ∀ or : D.Orientations,
      Nonempty (D.integralHomology or J Flavour.plus (D.spinGenerators s) ≃+ ℤ) := by
  have := AnalyticBridge.finite_generator D
  obtain ⟨O, hO, hOP⟩ := AnalyticBridge.exists_holdsForGenericPath_of_diagram D hd
    (AnalyticDiagram.holdsForGenericPath_and hP (AnalyticBridge.holdsForGenericPath_isRegular D hd))
  obtain ⟨J, hJ, -, hJP⟩ := (data D hd).toNearlySymmetricData.exists_generic_near_complexStructure
    hOP (inter_mem hO (eventually_nhdsWithin_iff.1 (eventually_ncard_lens_eq_one L hx hy)))
  obtain ⟨hPJ, hreg⟩ := hJP hJ.1
  have hanti : FlavourLevels.HasDomainAntichain (pointed D hd) (D.spinGenerators s) :=
    AnalyticBridge.hasDomainAntichain_of_isWeaklyAdmissible hneg.isWeaklyAdmissible
      (AnalyticBridge.hasIndexPairing D (subset_refl _))
  refine ⟨J, hPJ, fun or => ?_⟩
  have hself : ∀ (z : D.spinGenerators s) (n : ℤ),
      signedSums or J (D.spinGenerators s) z z n = 0 := fun z n =>
    finsum_eq_zero_of_forall_eq_zero fun t => by
      have := FloerTheory.TorsionNonvanishing.even_maslov_self (D := pointed D hd) z.1 t.1.1.2
      exact absurd this (by decide)
  have hsum := (signedCoefficients_eq_weightCount hreg hanti or).2
  obtain ⟨h1, h2⟩ := signedSums_lens L hw hneg hx hy hreg (hJ.2 hreg.1) or
  exact nonempty_equiv_of_two_towers (c := signedCoefficients or J (D.spinGenerators s))
    (fun h0 : x = y => L.corner_ne ((Multiset.cons_inj_left R).1 (hx.symm.trans (h0 ▸ hy)))) hxy
    (fun n => by rw [hsum, hself]) (fun n => by rw [hsum, hself])
    (fun n hn => by rw [hsum, h1 n hn]) (by rwa [hsum])
    (fun x y n hn => if_pos hn) (levelDifferential_plus_comp_self_of_antichain hreg hanti or)

end FurtherProofs.ContactClass
