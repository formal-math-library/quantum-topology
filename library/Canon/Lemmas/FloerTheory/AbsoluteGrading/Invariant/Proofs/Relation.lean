/-
Equivalences of the counts on sets of generators that keep a degree.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Laws
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusDiffeomorphism
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusTransport

/-!
# Graded equivalence on sets of generators

Let `δ` be a degree that the moves keep.  Two diagrams with sets of generators are graded
equivalent when at regular paths of any data the counts on the sets are equivalent up to every
multiplicity by maps that keep `δ`.  A graded set is graded equivalent to itself, and diagrams are
so along a pointed diffeomorphism: the matched equivalences along a deformation keep the relative
degree, and the bijection of the diffeomorphism keeps `δ`, which fixes the shift.

## Main definitions

* `FloerTheory.AbsoluteGrading.HasGradedMap δ D S D' S'`: maps that keep the degree.
* `FloerTheory.AbsoluteGrading.AreDegreeKeptEquivalentOn δ D S D' S'`: maps in both directions.

## Main results

* `FloerTheory.AbsoluteGrading.areDegreeKeptEquivalentOn_refl`: reflexivity on graded sets.
* `FloerTheory.AbsoluteGrading.areDegreeKeptEquivalentOn_of_isPointedDiffeomorphism`: diffeomorphisms.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
open FloerAnalysis.Degeneration
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {δ : PointedDegree} {D D' D'' : PointedDiagram} {S : Set D.Generator}
  {S' : Set D'.Generator} {S'' : Set D''.Generator}

/-- At regular paths of any data, for each multiplicity, some map from the counts of `D` on `S` to
those of `D'` on `S'` is an equivalence up to it that keeps the degree. -/
def HasGradedMap (δ : PointedDegree) (D : PointedDiagram) (S : Set D.Generator)
    (D' : PointedDiagram) (S' : Set D'.Generator) : Prop :=
  ∀ (A : AnalyticData D) (A' : AnalyticData D') (J : PlusPath D) (J' : PlusPath D'),
    IsPlusRegular A J → IsPlusRegular A' J' → ∀ (m : Fin D.k) (m' : Fin D'.k) (N : ℕ),
      ∃ f, IsEquivUpTo N (setCount D m J S) (setCount D' m' J' S') f ∧
        ShiftsDegrees (setPotential δ D S) (setPotential δ D' S') f

/-- Maps that keep the degree, in both directions. -/
def AreDegreeKeptEquivalentOn (δ : PointedDegree) (D : PointedDiagram) (S : Set D.Generator)
    (D' : PointedDiagram) (S' : Set D'.Generator) : Prop :=
  ∀ (A : AnalyticData D) (A' : AnalyticData D') (J : PlusPath D) (J' : PlusPath D'),
    IsPlusRegular A J → IsPlusRegular A' J' → ∀ (m : Fin D.k) (m' : Fin D'.k) (N : ℕ),
      AreShiftEquivalentUpTo N (setPotential δ D S) (setPotential δ D' S') (setCount D m J S)
        (setCount D' m' J' S')

/-- Maps in the two directions give the equivalence. -/
theorem areDegreeKeptEquivalentOn_of_hasGradedMap (h : HasGradedMap δ D S D' S')
    (h' : HasGradedMap δ D' S' D S) : AreDegreeKeptEquivalentOn δ D S D' S' :=
  fun A A' J J' hJ hJ' m m' N => ⟨h A A' J J' hJ hJ' m m' N, h' A' A J' J hJ' hJ m' m N⟩

/-- The equivalence is symmetric. -/
theorem AreDegreeKeptEquivalentOn.symm (h : AreDegreeKeptEquivalentOn δ D S D' S') :
    AreDegreeKeptEquivalentOn δ D' S' D S :=
  fun A' A J' J hJ' hJ m' m N => (h A A' J J' hJ hJ' m m' N).symm

/-- The equivalence is transitive. -/
theorem AreDegreeKeptEquivalentOn.trans (hk : 0 < D'.k)
    (h : AreDegreeKeptEquivalentOn δ D S D' S') (h' : AreDegreeKeptEquivalentOn δ D' S' D'' S'') :
    AreDegreeKeptEquivalentOn δ D S D'' S'' := by
  intro A A'' J J'' hJ hJ'' m m'' N
  have := D.finite_generator
  have := D'.finite_generator
  have := D''.finite_generator
  obtain ⟨A'⟩ := Diag.nonempty_analyticData D'
  obtain ⟨J', hJ'⟩ := exists_isPlusRegular A'
  exact (h A A' J J' hJ hJ' m ⟨0, hk⟩ N).trans (h' A' A'' J' J'' hJ' hJ'' ⟨0, hk⟩ m'' N)
    (setCount_of_neg m J S) (setCount_of_neg _ J' S') (setCount_of_neg m'' J'' S'')

/-- A class of index `μ` and multiplicity `n` has the degree `μ - 2 n` on a diagram with one
basepoint. -/
theorem hasDegreeDifference_of_class (hk : D.k = 1) (m : Fin D.k) {x y : D.Generator}
    (φ : Cls D.lower D.upper x y) {μ n : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n) :
    D.HasDegreeDifference x y (μ - 2 * n) := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  exact ⟨φ, μ, fun _ => n, hμ, fun i => by rwa [Subsingleton.elim i m], by
    simp [maslovDifference, hk]⟩

/-- **Matched equivalences are step relations** on diagrams with one basepoint and sets closed
under classes with a domain antichain. -/
theorem isStepRelation_areMatchedEquivalentUpTo (N : ℕ) :
    IsStepRelation (fun _ _ => AreMatchedEquivalentUpTo N) N
      fun D S => D.k = 1 ∧ HasDomainAntichain D S ∧ IsClassClosed D S where
  isCountRelation :=
    { symm := fun h => h.symm
      trans := fun hc hc' hc'' h h' => h.trans h' hc hc' hc'' }
  refl {D S} h := by
    obtain ⟨hk, hanti, hS⟩ := h
    have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    have hp : (2 : ℝ≥0∞) < 3 := by norm_num
    have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
    have := D.finite_generator
    have : Finite S := Subtype.finite
    intro A A' J J' hJ hJ' m m'
    rw [Subsingleton.elim m' m]
    have hone : ∀ (B : AnalyticData D) (K K' : PlusPath D), IsPlusRegular B K →
        IsPlusRegular B K' → AreMatchedEquivalentUpTo N (setDegree D S) (setDegree D S)
          (setCount D m K S) (setCount D m K' S) := by
      intro B K K' hK hK'
      have one : ∀ {K K' : PlusPath D}, IsPlusRegular B K → IsPlusRegular B K' →
          ∃ f, IsEquivUpTo N (setCount D m K S) (setCount D m K' S) f ∧
            ShiftsAlong (setDegree D S) id f := fun {K K'} hK hK' => by
        obtain ⟨f, hf, hcls⟩ := B.exists_isEquivUpTo_setCount_classes hp ENNReal.ofNat_ne_top hk m
          hK.1 hK.2 hK'.1 hK'.2 hanti hS N
        refine ⟨f, hf, fun x y n hne => ?_⟩
        obtain ⟨φ, hμ, hn⟩ := hcls x y n hne
        have := hasDegreeDifference_of_class hk m φ hμ hn
        rwa [zero_sub] at this
      exact ⟨isDegreeLaw_setDegree D S, isDegreeLaw_setDegree D S, Equiv.refl _,
        fun _ _ _ => Iff.rfl, one hK hK', one hK' hK⟩
    refine A.rel_of_two_data A' (fun K => D.IsMinusRegular 3 K)
      (R := fun K K' => AreMatchedEquivalentUpTo N (setDegree D S) (setDegree D S)
        (setCount D m K S) (setCount D m K' S))
      (fun K L P h h' => h.trans h' (setCount_of_neg m K S) (setCount_of_neg m L S)
        (setCount_of_neg m P S))
      (fun K K' h h' hr hr' => hone A K K' ⟨h, hr⟩ ⟨h', hr'⟩)
      (fun K K' h h' hr hr' => hone A' K K' ⟨h, hr⟩ ⟨h', hr'⟩)
      (fun B _ => ?_) hJ.1 hJ.2 hJ'.1 hJ'.2
    obtain ⟨G, hG, hGd, hGP⟩ := AnalyticData.holdsForGenericPath_isMinusRegular B hp
      ENNReal.ofNat_ne_top
    exact ⟨G, hG, hGd, fun K hK => (hGP K hK).2⟩
  of_eq {D D' S S'} _ _ {A A' J J'} _ _ g m m' hd h := by
    have := D.finite_generator
    have := D'.finite_generator
    refine ⟨isDegreeLaw_setDegree D S, isDegreeLaw_setDegree D' S', g, hd,
      ⟨_, isEquivUpTo_mapCoeff g h, fun x y n hne => ?_⟩,
      _, isEquivUpTo_mapCoeff g.symm fun x y n h0 hn => by
        rw [← h (g.symm x) (g.symm y) n h0 hn, g.apply_symm_apply, g.apply_symm_apply],
      fun x y n hne => ?_⟩ <;>
    · rw [mapCoeff] at hne
      split_ifs at hne with he
      · obtain ⟨rfl, rfl⟩ := he
        simpa [setDegree] using PointedDiagram.hasDegreeDifference_self _
      · exact absurd rfl hne
  antichain h := h.2.1
  deformed {D S} h {T} _ _ _ F t :=
    ⟨h.1, hasDomainAntichain_deformedSet F h.2.1 t, isClassClosed_deformedSet F h.2.2 t⟩

/-- A bijection that keeps relative degrees carries graded sets to graded sets. -/
theorem IsGradedSet.of_equiv (h : IsGradedSet D S) (g : S ≃ S')
    (hg : ∀ x y d, setDegree D' S' (g x) (g y) d ↔ setDegree D S x y d) : IsGradedSet D' S' := by
  intro x hx y hy
  obtain ⟨a, ha⟩ := g.surjective ⟨x, hx⟩
  obtain ⟨b, hb⟩ := g.surjective ⟨y, hy⟩
  refine (existsUnique_congr fun d => ?_).2 (h a.1 a.2 b.1 b.2)
  have := hg a b d
  rwa [ha, hb] at this

/-- Matched equivalences carry graded sets to graded sets. -/
theorem IsGradedSet.of_matched (h : IsGradedSet D S) (hk : 0 < D.k) (hk' : 0 < D'.k)
    (hm : HoldsAtRegularPaths (fun _ _ => AreMatchedEquivalentUpTo 0) D S D' S') :
    IsGradedSet D' S' := by
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  obtain ⟨A'⟩ := Diag.nonempty_analyticData D'
  obtain ⟨J, hJ⟩ := exists_isPlusRegular A
  obtain ⟨J', hJ'⟩ := exists_isPlusRegular A'
  obtain ⟨-, -, g, hg, -, -⟩ := hm A A' J J' hJ hJ' ⟨0, hk⟩ ⟨0, hk'⟩
  exact h.of_equiv g hg

/-- **Pinning on graded sets**: matched equivalences keep the degree when some bijection does. -/
theorem areDegreeKeptEquivalentOn_of_matched (hδ : IsMoveDegree δ) (hk : D.k = 1)
    (hk' : D'.k = 1) (hgr : IsGradedSet D S)
    (h : ∀ N, HoldsAtRegularPaths (fun _ _ => AreMatchedEquivalentUpTo N) D S D' S') (g₀ : S ≃ S')
    (hg₀ : ∀ x, δ D' (g₀ x).1 = δ D x.1) : AreDegreeKeptEquivalentOn δ D S D' S' := by
  intro A A' J J' hJ hJ' m m' N
  have := D.finite_generator
  have := D'.finite_generator
  let _ : Fintype S := Fintype.ofFinite _
  let _ : Fintype S' := Fintype.ofFinite _
  have hgr' := hgr.of_matched (by omega) (by omega) (h 0)
  exact (h N A A' J J' hJ hJ' m m').areShiftEquivalentUpTo
    (fun x y d => hδ.sub_eq hk hgr x y d) (fun x y d => hδ.sub_eq hk' hgr' x y d)
    (fun x y => (hgr x.1 x.2 y.1 y.2).exists) g₀ hg₀

/-- **A graded set is graded equivalent to itself.** -/
theorem areDegreeKeptEquivalentOn_refl (hδ : IsMoveDegree δ) (hk : D.k = 1)
    (hS : IsClassClosed D S) (hanti : HasDomainAntichain D S) (hgr : IsGradedSet D S) :
    AreDegreeKeptEquivalentOn δ D S D S :=
  areDegreeKeptEquivalentOn_of_matched hδ hk hk hgr
    (fun N => (isStepRelation_areMatchedEquivalentUpTo N).refl ⟨hk, hanti, hS⟩) (Equiv.refl _)
    fun _ => rfl

/-- A pointed diffeomorphism matches a set of generators with its image. -/
theorem exists_equiv_of_isImageSet {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface}
    (he : D.IsPointedDiffeomorphism D' e) (himg : IsImageSet e S S') :
    ∃ g : S ≃ S', ∀ x : S, ∃ (h : D'.d = D.d) (q : Fin D.d → D.Surface),
      x.1.1 = SymmetricProductSpace.mk q ∧
        (g x).1.1 = SymmetricProductSpace.mk fun i => e (q (Fin.cast h i)) := by
  obtain ⟨g', k', d', hd1', hd0', T, hT, lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := D'
  obtain ⟨-, hl, hu, -⟩ := he
  have hd : d' = D.d := by
    have hi : Injective fun i => range (e ∘ D.lower i) := fun i i' hii' =>
      Transport.injective_range_of_disjoint D.lower_disjoint
        ((show Injective (⇑e) from e.injective).image_injective (by
          simpa only [range_comp] using hii'))
    obtain ⟨τ, -⟩ := Transport.exists_equiv_of_range_eq hi
      (Transport.injective_range_of_disjoint hld') hl
    exact Fin.equiv_iff_eq.1 ⟨τ⟩
  subst hd
  have maps : ∀ {c : Fin D.d → Circle → D.Surface} {c' : Fin D.d → Circle → T}
      {π : Equiv.Perm (Fin D.d)}, (∀ k, (range ∘ c') k = e '' (range ∘ c) (π k)) →
      ∀ z, z ∈ torus (range ∘ c) ↔
        SymFamily.symmetricHomeomorph e z ∈ torus (range ∘ c') := by
    intro c c' π hπ z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨fun k => e (q (π k)), fun k => hπ k ▸ mem_image_of_mem e (hq (π k)),
        ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨π, rfl⟩).symm.trans
          (SymFamily.symmetricMap_mk e q).symm⟩
    · rintro ⟨q, hq, hqz⟩
      refine ⟨fun k => e.symm (q (π.symm k)), fun k => ?_, ?_⟩
      · obtain ⟨z, hz, hze⟩ := hπ (π.symm k) ▸ hq (π.symm k)
        rw [π.apply_symm_apply] at hz
        show e.symm (q (π.symm k)) ∈ (range ∘ c) k
        rwa [← hze, e.symm_apply_apply]
      · rw [← (SymFamily.symmetricHomeomorph e).symm_apply_apply z, ← hqz]
        exact ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨π.symm, rfl⟩).symm.trans
          (SymFamily.symmetricMap_mk e.symm q).symm
  have hinj : Injective (⇑e) := e.injective
  obtain ⟨π, ha⟩ := Transport.exists_perm_of_range_eq hinj D.lower_disjoint hld' hl
  obtain ⟨ρ, hb⟩ := Transport.exists_perm_of_range_eq hinj D.upper_disjoint hud' hu
  let g₁ := (SymFamily.symmetricHomeomorph e).toEquiv.subtypeEquiv
    (p := (· ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)))
    (q := (· ∈ torus (range ∘ lo') ∩ torus (range ∘ up')))
    fun z => and_congr (maps ha z) (maps hb z)
  refine ⟨g₁.subtypeEquiv fun z => ?_, fun x => ?_⟩
  · obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective z.1
    exact himg rfl z (g₁ z) q hq.symm
      ((congrArg (SymFamily.symmetricMap e) hq.symm).trans (SymFamily.symmetricMap_mk e q))
  · obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective x.1.1
    exact ⟨rfl, q, hq.symm,
      (congrArg (SymFamily.symmetricMap e) hq.symm).trans (SymFamily.symmetricMap_mk e q)⟩

/-- **A pointed diffeomorphism gives graded equivalence** on a graded set and its image. -/
theorem areDegreeKeptEquivalentOn_of_isPointedDiffeomorphism (hδ : IsMoveDegree δ) (hk : D.k = 1)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface) (he : D.IsPointedDiffeomorphism D' e)
    (hS : IsClassClosed D S) (hS' : IsClassClosed D' S') (hanti : HasDomainAntichain D S)
    (hanti' : HasDomainAntichain D' S') (himg : IsImageSet e S S') (hgr : IsGradedSet D S) :
    AreDegreeKeptEquivalentOn δ D S D' S' := by
  have hk' : D'.k = 1 := (k_eq_of_image_range_eq e.injective he.2.2.2).trans hk
  obtain ⟨g, hg⟩ := exists_equiv_of_isImageSet he himg
  refine areDegreeKeptEquivalentOn_of_matched hδ hk hk' hgr (fun N =>
    (isStepRelation_areMatchedEquivalentUpTo N).holdsAtRegularPaths_of_isPointedDiffeomorphism
      hasPlusPersistence hk e he ⟨hk, hanti, hS⟩ ⟨hk', hanti', hS'⟩ himg) g fun x => ?_
  obtain ⟨h, q, hq, hq'⟩ := hg x
  exact hδ.diffeomorphism D D' e hk he h x.1 (g x).1 q hq hq' (hgr.isTorsionAt x.2)

/-- Biholomorphisms that match circles and basepoints are diffeomorphisms of pointed diagrams. -/
theorem isPointedDiffeomorphism_realMap {σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface}
    (hl : range (fun i => range (σ ∘ D.lower i)) = range (range ∘ D'.lower))
    (hu : range (fun i => range (σ ∘ D.upper i)) = range (range ∘ D'.upper))
    (hw : σ '' range D.w = range D'.w) : D.IsPointedDiffeomorphism D' (Transport.realMap σ) :=
  ⟨fun x _ => BP.det_mfderiv_pos_of_complex (σ.contMDiff.mdifferentiable (by simp) x)
    (σ.mfderivToContinuousLinearEquiv (by simp) x).injective, hl, hu, hw⟩

end FloerTheory.AbsoluteGrading

end
