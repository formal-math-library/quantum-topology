/-
Long necks under conjugation.
-/
import Canon.Lemmas.FloerTheory.Naturality.StabilisationCounts
import Canon.Lemmas.HeegaardFloer.Conjugation.ConjugateGenerator
import Canon.Lemmas.HeegaardFloer.Conjugation.GenericPaths
import Canon.Lemmas.HeegaardFloer.Conjugation.ModuliHomeomorph
import Canon.Lemmas.HeegaardFloer.Conjugation.Stabilisation
import Canon.Lemmas.HeegaardFloer.Conjugation.TransverseClass

/-!
# Long necks and conjugation

Conjugation carries the classes of disks between families of curves to classes of the same index and
multiplicities, with homeomorphic spaces of unparametrised disks, and reflection of the strip keeps
transversality.  So, if the neck of a stretched stabilisation is long enough for a `Spin^c`
structure, that of the conjugate stabilisation is long enough for the conjugate structure.

## Main results

* `HeegaardFloer.Conjugation.isTransverseClass_conjPath`: transversality of one class.
* `HeegaardFloer.Conjugation.areLowDiscsRegular_conjPath`: transversality in low index.
* `HeegaardFloer.Conjugation.exists_homeomorph_conjPath`: the disks of index one.
* `FloerAnalysis.IsLongNeck.conjugate`: long necks.
-/

open Set Metric Topology
open scoped Manifold ContDiff
open HeegaardFloer HeegaardFloer.Conjugation FloerTheory.NaturalityStabilisation

noncomputable section

namespace HeegaardFloer.Conjugation

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {h : S ≃ₜ S'} {a b : Fin d → Set S} {a' b' : Fin d → Set S'}

/-- A path and its conjugate correspond along the diffeomorphism of symmetric products. -/
theorem intertwinesConjugate_conjPath (hh : IsAntiBiholomorphic h)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    IntertwinesConjugate (symDiffeomorph hh d) J (conjPath hh J) := fun r _ q w => by
  have h1 := conjPath_symDeriv hh J (1 - r) q w
  rw [sub_sub_cancel] at h1
  exact (neg_neg _).symm.trans (congrArg Neg.neg h1).symm

/-- **The conjugate of a class cut out transversally is cut out transversally.** -/
theorem isTransverseClass_conjPath (H : IsConjugateCurves h a b a' b')
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {x y : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus a) (torus b) x y}
    (ht : IsKnotFilteredComplex.IsTransverseClass SymmetricProductSpace.mk a b J φ) :
    IsKnotFilteredComplex.IsTransverseClass SymmetricProductSpace.mk a' b' (conjPath H.anti J)
      (H.classEquiv x y φ) :=
  isTransverseClass_of_intertwines (intertwinesConjugate_conjPath H.anti J) hJ
    (isAlmostComplexPath_conjPath H.anti hJ) H.image_upper H.image_lower ht

/-- **Conjugation keeps regularity in low index.** -/
theorem areLowDiscsRegular_conjPath (H : IsConjugateCurves h a b a' b')
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {x y : SymmetricProductSpace S d}
    (hreg : FloerAnalysis.AreLowDiscsRegular a b J x y) :
    FloerAnalysis.AreLowDiscsRegular a' b' (conjPath H.anti J) (symHomeomorph h d x)
      (symHomeomorph h d y) := by
  intro φ' μ hμ1 hμ
  obtain ⟨φ, rfl⟩ := (H.classEquiv x y).surjective φ'
  exact isTransverseClass_conjPath H hJ
    (hreg φ μ hμ1 ((hasClassMaslovIndex_classEquiv_iff H φ μ).1 hμ))

/-- **The disks of index one of conjugate curves** form homeomorphic spaces. -/
theorem exists_homeomorph_conjPath (H : IsConjugateCurves h a b a' b')
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (x y : SymmetricProductSpace S d) :
    ∃ Θ : FloerAnalysis.IndexOneModuli a b J x y ≃ₜ FloerAnalysis.IndexOneModuli a' b'
        (conjPath H.anti J) (symHomeomorph h d x) (symHomeomorph h d y),
      ∀ u, (Θ u).1.1 = H.classEquiv x y u.1.1 :=
  exists_homeomorph_indexOneModuli (H.classEquiv x y)
    (fun φ => (hasClassMaslovIndex_classEquiv_iff H φ 1).symm) fun φ =>
      nonempty_unparametrizedHomeomorph (intertwinesConjugate_conjPath H.anti J) hJ
        (isAlmostComplexPath_conjPath H.anti hJ) H.image_upper H.image_lower φ

end HeegaardFloer.Conjugation

namespace FloerAnalysis

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation}

/-- The circles of a connected sum and those of the conjugate sum are conjugate families. -/
theorem StabilisationDatum.isConjugateCurves {J : D.StructurePath} (K : StabilisationDatum D J)
    (ε : Ioo (0 : ℝ) (1 / 4)) :
    IsConjugateCurves (toConj (K.ConnectedSum ε)) (K.lowerCurves ε) (K.upperCurves ε)
      (K.conjugate.lowerCurves ε) (K.conjugate.upperCurves ε) := by
  let C (c : Circle → K.Torus) (a : Fin (D.genus + 1 - 1) → Circle → D.Surface) :
      Fin (D.genus + 1) → Set (K.ConnectedSum ε) :=
    Fin.cons (K.newPart ε '' range c) fun k : Fin D.genus => K.oldPart ε '' range (a k)
  have H := isConjugateCurves_conjugateDiagram D
  have : CompactSpace D.Surface := by
    have hsp := D.isDiagram.complexStructure.isHeegaardSplitting
    have : CompactSpace X.carrier := hsp.compactSpace
    refine ⟨D.isDiagram.complexStructure.isEmbedding.isCompact_iff.2 ?_⟩
    rw [image_univ, D.isDiagram.complexStructure.range_eq]
    exact (hsp.isClosed_fst.inter hsp.isClosed_snd).isCompact
  obtain ⟨hs₁, hs₂, -, -, -, hglue⟩ := K.isPlumbing ε
  have hε : (ε : ℝ) ≤ 1 := ε.2.2.le.trans (by norm_num)
  have hold : ∀ A : Set D.Surface, A ⊆ (⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) →
      A ⊆ (K.oldPart ε).source := fun A hA x hx => by
    rw [hs₁]
    exact fun h => disjoint_left.1 K.disjoint_disc
      (image_mono (closedBall_subset_closedBall hε) h) (Or.inl (hA hx))
  have hnew : ∀ A : Set K.Torus, A ⊆ range K.lowerCircle ∪ range K.upperCircle →
      A ⊆ (K.newPart ε).source := fun A hA x hx => by
    rw [hs₂]
    exact fun h => disjoint_left.1 K.disjoint_torusDisc
      (image_mono (closedBall_subset_closedBall hε) h) (hA hx)
  have hglued : ∀ x : D.Surface, x ∈ (⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) →
      ∀ t : K.Torus, t ∈ range K.lowerCircle ∪ range K.upperCircle →
        K.oldPart ε x ≠ K.newPart ε t := fun x hx t ht he => by
    obtain ⟨hxs, -, hlt, -⟩ :=
      (hglue x (hold {x} (singleton_subset_iff.2 hx) rfl) t
        (hnew {t} (singleton_subset_iff.2 ht) rfl)).1 he
    exact disjoint_left.1 K.disjoint_disc
      ⟨K.chart x, mem_closedBall_zero_iff.2 hlt.le, K.chart.left_inv hxs⟩ (Or.inl hx)
  have hclosed : ∀ (c : Circle → K.Torus) (c' : Fin (D.genus + 1 - 1) → Circle → D.Surface),
      Continuous c → range c ⊆ range K.lowerCircle ∪ range K.upperCircle →
      (∀ k, range (c' k) ⊆ (⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i))) →
      (∀ k, IsClosed (range (c' k))) → ∀ i, IsClosed (C c c' i) :=
    fun c c' hc hcs hc's hc'c => Fin.cases
      ((isCompact_range hc).image_of_continuousOn
        ((K.newPart ε).continuousOn.mono (hnew _ hcs))).isClosed
      fun k => ((hc'c k).isCompact.image_of_continuousOn
        ((K.oldPart ε).continuousOn.mono (hold _ (hc's k)))).isClosed
  have hdisj : ∀ (c : Circle → K.Torus) (c' : Fin (D.genus + 1 - 1) → Circle → D.Surface),
      range c ⊆ range K.lowerCircle ∪ range K.upperCircle →
      (∀ k, range (c' k) ⊆ (⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i))) →
      (∀ k l, k ≠ l → Disjoint (range (c' k)) (range (c' l))) →
      Pairwise fun i j => Disjoint (C c c' i) (C c c' j) := by
    intro c c' hcs hc's hc'd
    have hnewold : ∀ l, Disjoint (K.newPart ε '' range c) (K.oldPart ε '' range (c' l)) :=
      fun l => disjoint_left.2 fun _ ⟨t, ht, ht'⟩ ⟨x, hx, he⟩ =>
        hglued x (hc's l hx) t (hcs ht) (he.trans ht'.symm)
    refine Fin.cases (Fin.cases (fun h => absurd rfl h) fun l _ => hnewold l) fun k =>
      Fin.cases (fun _ => (hnewold k).symm) fun l hkl => disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', he⟩
    exact disjoint_left.1 (hc'd k l fun h => hkl (congrArg Fin.succ h)) hx
      ((K.oldPart ε).injOn (hold _ (hc's l) hx') (hold _ (hc's k) hx) he ▸ hx')
  have hlow : ∀ k, range (D.lower k) ⊆ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i) :=
    fun k x hx => Or.inl (mem_iUnion.2 ⟨k, hx⟩)
  have hupp : ∀ k, range (D.upper k) ⊆ (⋃ i, range (D.lower i)) ∪ ⋃ i, range (D.upper i) :=
    fun k x hx => Or.inr (mem_iUnion.2 ⟨k, hx⟩)
  have himage : ∀ (c : Circle → K.Torus) (c' : Fin (D.genus + 1 - 1) → Circle → D.Surface) i,
      (Fin.cons (K.conjugate.newPart ε '' range (toConj K.Torus ∘ c)) fun k : Fin D.genus =>
          K.conjugate.oldPart ε '' range (toConj D.Surface ∘ c' k) :
        Fin (D.genus + 1) → Set (K.conjugate.ConnectedSum ε)) i =
        toConj (K.ConnectedSum ε) '' C c c' i := by
    refine fun c c' => Fin.cases ?_ fun k => ?_
    · show K.conjugate.newPart ε '' range (toConj K.Torus ∘ c) =
        toConj (K.ConnectedSum ε) '' (K.newPart ε '' range c)
      simp only [← range_comp]
      rfl
    · show K.conjugate.oldPart ε '' range (toConj D.Surface ∘ c' k) =
        toConj (K.ConnectedSum ε) '' (K.oldPart ε '' range (c' k))
      simp only [← range_comp]
      rfl
  exact ⟨isAntiBiholomorphic_toConj, ⟨Equiv.refl _, himage K.upperCircle D.upper⟩,
    ⟨Equiv.refl _, himage K.lowerCircle D.lower⟩,
    hclosed _ _ K.isSmoothEmbedding_lowerCircle.isEmbedding.continuous subset_union_left hlow
      H.isClosed_lower,
    hclosed _ _ K.isSmoothEmbedding_upperCircle.isEmbedding.continuous subset_union_right hupp
      H.isClosed_upper,
    hdisj _ _ subset_union_left hlow fun k l hkl => H.disjoint_lower hkl,
    hdisj _ _ subset_union_right hupp fun k l hkl => H.disjoint_upper hkl⟩

/-- **The conjugate of a long neck is a long neck**, for the conjugate `Spin^c` structure. -/
theorem IsLongNeck.conjugate {J : D.StructurePath} {J' : D'.StructurePath}
    {K : StabilisationDatum D J} {ε : ℝ} {s : X.SpinClass} (h : IsLongNeck K ε s J')
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J) :
    IsLongNeck K.conjugate ε (SmoothEulerStructure.conj s)
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D') J') := by
  obtain ⟨⟨hg, hε, c, hc⟩, hns, hlong⟩ := h
  have H := isConjugateCurves_conjugateDiagram D
  refine ⟨⟨hg, hε, _, hc.conjugate hg (isConjugateDiagram_conjugateDiagram D')
      (intertwinesPaths_conjPath _ J')⟩,
    (isConjugateTriple_conjugateDiagram D').isNearlySymmetricPathFor_conjPath hns,
    fun ε' h₀ hle => (hlong ε' h₀ hle).imp fun η ⟨hη, hdiscs⟩ => ⟨hη, ?_⟩⟩
  have H' := K.isConjugateCurves η
  have hK := (K.isJoinedPath η).1
  set b := toConj (K.ConnectedSum η)
  have hid : (conjugateSurfaceMap (Homeomorph.refl (K.ConnectedSum η)) b b :
      K.conjugate.ConnectedSum η → ConjSurface (K.ConnectedSum η)) = id :=
    funext fun q => b.apply_symm_apply q
  have happ : ∀ (x : D.Generator) (x' : SymmetricProductSpace (K.ConnectedSum η) (D.genus + 1)),
      K.conjugate.AppendsCrossing η id (conjugateGenerator D x).1 (symHomeomorph b _ x') →
        K.AppendsCrossing η id x.1 x' := fun x x' h =>
    (StabilisationDatum.appendsCrossing_conjugate_iff (h := Homeomorph.refl (K.ConnectedSum η))
      (b := b) (carries_conjugateGenerator D x) ((carries_iff_eq _ x' _).2 rfl)).1 (hid.symm ▸ h)
  intro x hx y hy x' y' hxx hyy
  obtain ⟨x, rfl⟩ := (conjugateGenerator D).surjective x
  obtain ⟨y, rfl⟩ := (conjugateGenerator D).surjective y
  obtain ⟨x', rfl⟩ := (symHomeomorph b _).surjective x'
  obtain ⟨y', rfl⟩ := (symHomeomorph b _).surjective y'
  obtain ⟨hreg, hreg', Θ, hΘ⟩ := hdiscs x ((mem_spinGenerators_conjugate_iff D s x).1 hx) y
    ((mem_spinGenerators_conjugate_iff D s y).1 hy) x' y' (happ x x' hxx) (happ y y' hyy)
  obtain ⟨Λ, hΛ⟩ := exists_homeomorph_conjPath H hJ x.1 y.1
  obtain ⟨Λ', hΛ'⟩ := exists_homeomorph_conjPath H' hK x' y'
  refine ⟨areLowDiscsRegular_conjPath H hJ hreg, areLowDiscsRegular_conjPath H' hK hreg',
    Λ.symm.trans (Θ.trans Λ'), fun u z hz hl hu m => ?_⟩
  obtain ⟨u, rfl⟩ := Λ.surjective u
  obtain ⟨z, rfl⟩ := (conjugateHomeomorph D).surjective z
  have hmem : ∀ c : Circle → D.Surface,
      conjugateHomeomorph D z ∈ range (toConj D.Surface ∘ c) ↔ z ∈ range c := fun c => by
    rw [range_comp]
    exact (toConj D.Surface).injective.mem_set_image
  have hdisc : K.conjugate.chart.symm '' closedBall 0 1 =
      conjugateHomeomorph D '' (K.chart.symm '' closedBall 0 1) :=
    antiChart_symm_image_closedBall (toConj D.Surface).symm K.chart 1
  have h := hΘ u z (fun h => hz (hdisc ▸ mem_image_of_mem _ h)) (fun i => (hmem _).not.1 (hu i))
    (fun i => (hmem _).not.1 (hl i)) m
  have e : ((Λ.symm.trans (Θ.trans Λ')) (Λ u)).1.1 = H'.classEquiv x' y' (Θ u).1.1 :=
    (congrArg (fun v => (Λ' (Θ v)).1.1) (Λ.symm_apply_apply u)).trans (hΛ' (Θ u))
  rw [hΛ]
  refine (hasClassMultiplicity_classEquiv_iff H z u.1.1 m).trans (h.trans
    ((hasClassMultiplicity_classEquiv_iff H' (K.oldPart η z) (Θ u).1.1 m).symm.trans ?_))
  exact iff_of_eq (congrArg (HasClassMultiplicity SymmetricProductSpace.mk _ _ _ · m) e.symm)

end FloerAnalysis

end
