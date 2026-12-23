/-
The discs of low index of the split path of every long neck are those of the diagram.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.ComparedNecks
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.FixedDiscs
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.ModelOrder
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.PlainDiscs

/-!
# The discs of a plain neck

Let the discs of index at most one of a path of a diagram between the generators of a set be regular
and meet the centre of the neck only in the crossing tuples.  Then for every long neck the discs of
index at most one of its split path, with no twist in it, are regular, and those of index one
correspond to the discs of the diagram.  For the twisted path of one long neck this is clear.  On
its model there are paths near the twisted one that look like the split paths of longer and longer
necks, and regularity and counts persist.

## Main definitions

* `FurtherTheory.FloerNaturality.HasDiagramDiscs c₀ G J P`: the path `P` of a model has the discs of
  the path `J` of the diagram.

## Main results

* `FurtherTheory.FloerNaturality.eventually_hasDiagramDiscs`: every long neck.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.Degeneration

variable {D : PointedDiagram}

/-- The discs of index at most one of the path `P` of a model between the generators that come from
`G` are regular, and those of index one correspond to the discs of the path `J` of the diagram with
the same multiplicities away from the neck. -/
structure HasDiagramDiscs [Fact (1 ≤ (3 : ℝ≥0∞))] {c : BoundaryCoordinates D.Surface 1}
    {hc : (c.coord 0).target = ball 0 4}
    {hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
    (c₀ : BoundaryCoordinates D.Surface 1) (G : Set D.Generator)
    (J : MinusContinuation.DiagramPath D)
    (P : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)) : Prop where
  /-- The path is one of some data. -/
  exists_isPath : ∃ A : AnalyticData (modelDiagram D c hc hdis), A.IsPath P
  /-- The discs are regular. -/
  isLowRegular : IsLowRegular 3 (modelGenerator hc hdis '' G) P
  /-- The discs in the classes of one domain of index one correspond. -/
  nonempty_equiv : ∀ x ∈ G, ∀ y ∈ G, ∀ φ : Cls D.lower D.upper x y,
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 → ∀ f,
    IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
    Nonempty ((Σ φ : {φ : Cls D.lower D.upper x y //
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f}, Orbits D.lower D.upper J φ.1) ≃
      Σ ψ : {ψ : Cls (modelDiagram D c hc hdis).lower (modelDiagram D c hc hdis).upper
          (modelGenerator hc hdis x) (modelGenerator hc hdis y) //
            IsClassOver (hc := hc) (hdis := hdis) c₀ f ψ},
        Orbits (modelDiagram D c hc hdis).lower (modelDiagram D c hc hdis).upper P ψ.1)
  /-- There are no others of index one. -/
  exists_class : ∀ x ∈ G, ∀ y ∈ G,
    ∀ ψ : Cls (modelDiagram D c hc hdis).lower (modelDiagram D c hc hdis).upper
      (modelGenerator hc hdis x) (modelGenerator hc hdis y),
    IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ 1 →
    (moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) P
      (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
      (modelGenerator hc hdis y).1 ψ).Nonempty →
    ∃ (φ : Cls D.lower D.upper x y) (f : D.Surface → ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
      IsClassOver (hc := hc) (hdis := hdis) c₀ f ψ

variable {A : AnalyticData D} {J : MinusContinuation.DiagramPath D} {G : Set D.Generator}

/-- The generators of the models that come from a set closed under classes are closed under
classes. -/
theorem mem_image_modelGenerator
    (hG : ∀ x ∈ G, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ G)
    {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
    {hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)} :
    ∀ x ∈ modelGenerator hc hdis '' G, ∀ y : (modelDiagram D c hc hdis).Generator,
      Nonempty (Cls (modelDiagram D c hc hdis).lower (modelDiagram D c hc hdis).upper x y) →
        y ∈ modelGenerator hc hdis '' G := by
  rintro - ⟨x, hx, rfl⟩ y' ⟨ψ⟩
  obtain ⟨y, rfl⟩ := (modelGenerator hc hdis).surjective y'
  obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    (modelDiagram D c hc hdis).isCurveFamily_lower
    (modelDiagram D c hc hdis).isCurveFamily_upper (modelDiagram D c hc hdis).crosses ψ
  obtain ⟨g, hg⟩ := exists_isDomain ψ
  obtain ⟨φ, -⟩ := exists_class_add (x := x) (y := y) hν hg
  exact ⟨y, hG x hx y ⟨φ⟩, rfl⟩

section Fixed

variable {S : StabSetup D A J} {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {t : ℝ}
  {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {β : ℂ → ℝ} {A' : AnalyticData (modelDiagram D c hc hdis)}
  {J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hM : IsNeckModel S B K χ O t c hc hdis β A' J' Θ)
  (hgen : ∀ x : D.Generator, sumTuple x.1 (AngleTorus.mk 1 1) ∈ Θ.source)
  (hconf : ∀ x ∈ G, ∀ y ∈ G,
    ∀ (ψ : Cls (modelDiagram D c hc hdis).lower (modelDiagram D c hc hdis).upper
      (modelGenerator hc hdis x) (modelGenerator hc hdis y)) (ν : ℤ),
    IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ ν → ν ≤ 1 →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
      (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
      (modelGenerator hc hdis y).1 ψ, ∀ z, u z ∈ Θ.target)
include hM hgen hconf

/-- A disc of index at most one of a fixed neck is the image of a disc of the diagram of the same
index. -/
theorem exists_disc_of_confined {x y : D.Generator} (hx : x ∈ G) (hy : y ∈ G)
    {ψ : Cls (modelDiagram D c hc hdis).lower (modelDiagram D c hc hdis).upper
      (modelGenerator hc hdis x) (modelGenerator hc hdis y)} {ν : ℤ}
    (hν : IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ ν) (hν1 : ν ≤ 1)
    {u : C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace (modelDiagram D c hc hdis).Surface (modelDiagram D c hc hdis).d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
      (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
      (modelGenerator hc hdis y).1 ψ) :
    ∃ (φ : Cls D.lower D.upper x y) (f : D.Surface → ℤ)
      (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ ν ∧
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
      IsClassOver (hc := hc) (hdis := hdis) S.coord f ψ ∧
      v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ ∧ (∀ z, sumTuple (v z) (AngleTorus.mk 1 1) ∈ Θ.source) ∧ neckImage Θ v = u := by
  obtain ⟨φ, v, hv, hs, he, h⟩ := exists_disc_of_mem_target hM (hgen x) (hgen y) hu
    (hconf x hx y hy ψ ν hν hν1 u hu)
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses φ
  obtain ⟨g, hg⟩ := exists_isDomain ψ
  have ht : 4 * t ^ 20 ≤ 1 := by
    have := pow_le_pow_left₀ hM.pos.le hM.lt_half.le 20
    linarith [show (1 / 2 : ℝ) ^ 20 ≤ 1 / 4 by norm_num]
  obtain rfl := ((h f hf).isModelDomain_and_index_eq hM.shrunk ht S.disjoint hμ hf hg hν).2
  exact ⟨φ, f, v, hμ, hf, h f hf, hv, hs, he⟩

/-- The discs of index at most one of a fixed neck are regular. -/
theorem isLowRegular_of_confined {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hreg : IsLowRegular p G J) : IsLowRegular p (modelGenerator hc hdis '' G) J' := by
  rintro - ⟨x, hx, rfl⟩ - ⟨y, hy, rfl⟩ ψ ν hν hν1 u hu ⟨z, z', hzz⟩
  obtain ⟨φ, f, v, hμ, -, -, hv, hs, rfl⟩ := exists_disc_of_confined hM hgen hconf hx hy hν hν1 hu
  exact isRegularDisc_neckImage hM hp hp' (hgen x) (hgen y) hs (hreg x hx y hy φ ν hμ hν1 v hv
    ⟨z, z', fun h => hzz <| (neckImage_apply hs z).trans
      ((congrArg (fun w => Θ (sumTuple w (AngleTorus.mk 1 1))) h).trans
        (neckImage_apply hs z').symm)⟩)

end Fixed

/-- The split path of a long neck is a path of some data. -/
theorem eventually_exists_isPath_plainPath (S : StabSetup D A J) {χ : AngleTorus → ℝ}
    (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ e ∈ (torusCoordinates.coord 0).symm '' ball 0 (7 / 2), χ e = 0)
    (hχ1 : ∀ e ∈ crossNbhd (3 / 2), χ e = 1) :
    ∀ᶠ l : ℝ in 𝓝[>] 0, ∀ (c : BoundaryCoordinates D.Surface 1)
      (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)),
      IsShrunkCoordinate c S.coord l → c.point 0 = S.coord.point 0 →
      ∃ A' : AnalyticData (modelDiagram D c hc hdis), A'.IsPath (plainPath c hc hdis χ J) := by
  obtain ⟨B, K, hmodel⟩ := exists_isNeckModel_plainPath S hχ hχI hχ0 hχ1 0
  filter_upwards [(tendsto_rpow_nhdsGT_zero (by norm_num : (0 : ℝ) < 1 / 20)).eventually hmodel,
    self_mem_nhdsWithin] with l hm hl c hc hdis hsh hpt
  have htl : (l ^ (1 / 20 : ℝ)) ^ 20 = l := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hl)]
    norm_num
  obtain ⟨β, A', Θ, hM, -⟩ := hm c hc hdis (htl.symm ▸ hsh) hpt
  exact ⟨A', hM.isPath⟩

/-- **The split path of every long neck has the discs of the diagram.** -/
theorem eventually_hasDiagramDiscs [Fact (1 ≤ (3 : ℝ≥0∞))] (S : StabSetup D A J) (hk : D.k = 1)
    (hG : ∀ x ∈ G, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ G) {N : ℕ}
    (hN : HasLowDomainBound D G N) (hord : HasShiftedDomainOrder D G) (hcr : SeesCrossings S G)
    (hreg : IsLowRegular 3 G J) {χ : AngleTorus → ℝ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ e ∈ (torusCoordinates.coord 0).symm '' ball 0 (7 / 2), χ e = 0)
    (hχ1 : ∀ e ∈ crossNbhd (3 / 2), χ e = 1) :
    ∀ᶠ l : ℝ in 𝓝[>] 0, ∀ (c : BoundaryCoordinates D.Surface 1)
      (hc : (c.coord 0).target = ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)),
      IsShrunkCoordinate c S.coord l → c.point 0 = S.coord.point 0 →
      HasDiagramDiscs S.coord G J (plainPath c hc hdis χ J) := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨B, K, χ₀, O, hχ₀, hO, hξ, hev⟩ := exists_fixedNeck S
  obtain ⟨B₁, -, hcut⟩ := exists_neckCutoff
  obtain ⟨β₁, hβ₁⟩ := hcut 1 one_pos le_rfl
  obtain ⟨r₀, hr₀, hplain⟩ :=
    hasConfinedPlainDiscs S hk hN hcr χ hχ hχI hχ0 hχ1 O hO hξ B₁ β₁ hβ₁
  obtain ⟨t₀, ⟨hfitg, hfit⟩, ht₀ : 0 < t₀⟩ := ((eventually_isFit_discs hp hp' hk hG hreg
    hord.hasDomainOrder hcr hO hξ).and self_mem_nhdsWithin).exists
  -- one fixed neck
  obtain ⟨r, hev, hr0, hrr⟩ := (hev.and (Ioo_mem_nhdsGT
    (half_pos (lt_min (pow_pos ht₀ 5) hr₀)))).exists
  have hrt₀ : 9 * r / 8 ≤ t₀ ^ 5 := by linarith [min_le_left (t₀ ^ 5) r₀]
  have hrr₀ : 9 * r / 8 ≤ r₀ := by linarith [min_le_right (t₀ ^ 5) r₀]
  obtain ⟨t, ⟨F⟩, hconf⟩ :=
    (hev.and (hasConfinedTwistedDiscs S hk hN hcr B K χ₀ O hχ₀ hO hξ)).exists
  have hconf := hconf F.c F.target F.disjoint F.β F.data F.path F.Θ F.isNeckModel
  have hgood : ∀ {x}, S.IsFit O t₀ x → sumTuple x (AngleTorus.mk 1 1) ∈ goodTuples S.coord r O :=
    fun {x} hx => by
      have h1 : ∀ {η : ℝ}, 0 < η → AngleTorus.mk 1 1 ∈ crossNbhd η := fun {η} hη =>
        ⟨0, Or.inl (by simpa using hη), by simp [AngleTorus.proj]⟩
      refine ⟨(x, AngleTorus.mk 1 1), hx.imp (fun h => ⟨fun a ha ha' => h a ha ?_, h1 one_pos⟩)
        fun h => ⟨h, h1 (by norm_num)⟩, rfl⟩
      exact image_mono (closedBall_subset_closedBall (mul_le_mul_of_nonneg_left hrt₀ zero_le_two))
          ha'
  have hgen : ∀ x : D.Generator, sumTuple x.1 (AngleTorus.mk 1 1) ∈ F.Θ.source := fun x =>
    F.goodTuples_subset (hgood (hfitg x))
  have hregF := isLowRegular_of_confined F.isNeckModel hgen hconf hp hp' hreg
  set U := F.Θ '' goodTuples S.coord r O
  have hU : IsOpen U := F.Θ.isOpen_image_of_subset_source F.isOpen_goodTuples F.goodTuples_subset
  have hUg : ∀ x ∈ modelGenerator F.target F.disjoint '' G, x.1 ∈ U := by
    rintro - ⟨x, -, rfl⟩
    exact ⟨_, hgood (hfitg x), F.isNeckModel.map_generator x⟩
  have hG' := mem_image_modelGenerator hG (hc := F.target) (hdis := F.disjoint)
  have hord' := hord.model (hc := F.target) (hdis := F.disjoint)
  have hnear := F.eventually_nearPath.mono fun l h => h.1
  filter_upwards [eventually_isLowRegular_of_tendsto F.isPath F.tendsto_nearPath hnear hk hp hp' hG'
      hregF hord',
    eventually_nonempty_equiv_orbits F.isPath F.tendsto_nearPath hnear hk hp hp' hG' hregF hord',
    eventually_mem_of_isOpen F.isPath F.tendsto_nearPath hnear hk hp hp' hG' hregF hord' hU (by
      rintro - ⟨x, hx, rfl⟩ - ⟨y, hy, rfl⟩ ψ ν hν hν1 u hu z
      obtain ⟨φ, f, v, hμ, -, -, hv, hs, rfl⟩ :=
        exists_disc_of_confined F.isNeckModel hgen hconf hx hy hν hν1 hu
      exact ⟨_, hgood (hfit x hx y hy φ ν hμ hν1 v hv z), (neckImage_apply hs z).symm⟩) hUg,
    F.eventually_nearPath, hplain, eventually_exists_isPath_plainPath S hχ hχI hχ0 hχ1,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)]
    with l hregl horb hval ⟨hpath, htransfer⟩ hpl hac hl c hc hdis hsh hpt
  have hl4 : 4 * l ≤ 1 := by linarith [hl.2]
  have ht4 : 4 * t ^ 20 ≤ 1 := by
    have := pow_le_pow_left₀ F.isNeckModel.pos.le F.isNeckModel.lt_half.le 20
    linarith [show (1 / 2 : ℝ) ^ 20 ≤ 1 / 4 by norm_num]
  obtain ⟨A', hA'⟩ := hac c hc hdis hsh hpt
  obtain ⟨T, hT, hTs, hTt⟩ := htransfer c hc hdis hsh χ fun e he =>
    hχ1 e (crossNbhd_mono (by norm_num) he)
  have hout : outerTuples (d := D.d) S.coord r₀ ⊆ outerTuples S.coord (9 * r / 8) :=
    fun w hw a ha ha' => hw a ha (image_mono (closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_left hrr₀ zero_le_two)) ha')
  -- the discs of the split path lie in the image
  have hplT : ∀ x ∈ G, ∀ y ∈ G, ∀ (ψ : Cls (modelDiagram D c hc hdis).lower
      (modelDiagram D c hc hdis).upper (modelGenerator hc hdis x) (modelGenerator hc hdis y))
      (ν : ℤ),
      IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
        (range ∘ (modelDiagram D c hc hdis).upper) ψ ν → ν ≤ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) (plainPath c hc hdis χ J)
        (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
        (modelGenerator hc hdis y).1 ψ, ∀ z, u z ∈ T.target := fun x hx y hy ψ ν hν hν1 u hu z =>
    hTt B₁ β₁ hβ₁ ((hpl c hc hdis hsh hpt x hx y hy ψ ν hν hν1 u hu z).imp
      (fun h => image_mono (Set.prod_mono hout Subset.rfl) h) id)
  -- such a disc comes from a disc of the path on the fixed neck
  have hpre : ∀ x ∈ G, ∀ y ∈ G, ∀ (ψ : Cls (modelDiagram D c hc hdis).lower
      (modelDiagram D c hc hdis).upper (modelGenerator hc hdis x) (modelGenerator hc hdis y))
      (ν : ℤ),
      IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
        (range ∘ (modelDiagram D c hc hdis).upper) ψ ν → ν ≤ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) (plainPath c hc hdis χ J)
        (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
        (modelGenerator hc hdis y).1 ψ,
      ∃ (ψ' : Cls (modelDiagram D F.c F.target F.disjoint).lower
          (modelDiagram D F.c F.target F.disjoint).upper (modelGenerator F.target F.disjoint x)
          (modelGenerator F.target F.disjoint y))
        (u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface F.c) (D.d + 1))),
        IsMaslovIndex (range ∘ (modelDiagram D F.c F.target F.disjoint).lower)
          (range ∘ (modelDiagram D F.c F.target F.disjoint).upper) ψ' ν ∧
        u' ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D F.c F.target F.disjoint).d → ℂ) (F.nearPath l)
          (torus (range ∘ (modelDiagram D F.c F.target F.disjoint).lower))
          (torus (range ∘ (modelDiagram D F.c F.target F.disjoint).upper))
          (modelGenerator F.target F.disjoint x).1 (modelGenerator F.target F.disjoint y).1 ψ' ∧
        (∀ z, u' z ∈ T.source) ∧ carriedDisc T u' = u ∧
        ∀ f, IsClassOver (hc := hc) (hdis := hdis) S.coord f ψ ↔
          IsClassOver (hc := F.target) (hdis := F.disjoint) S.coord f ψ' := by
    intro x hx y hy ψ ν hν hν1 u hu
    obtain ⟨ψ', u', hu', hs, he, h⟩ := hT.exists_eq_carriedDisc F.isNeckModel.shrunk ht4 hsh hl4
      hpath.1 hu (hplT x hx y hy ψ ν hν hν1 u hu)
    exact ⟨ψ', u', isMaslovIndex_of_isClassOver F.isNeckModel.shrunk ht4 hsh hl4 S.disjoint
      (fun f => (h f).1) hν, hu', hs, he, h⟩
  refine ⟨⟨A', hA'⟩, ?_, fun x hx y hy φ hφ f hf => ?_, fun x hx y hy ψ hψ hne => ?_⟩
  · rintro - ⟨x, hx, rfl⟩ - ⟨y, hy, rfl⟩ ψ ν hν hν1 u hu ⟨z, z', hzz⟩
    obtain ⟨ψ', u', hν', hu', hs, rfl, -⟩ := hpre x hx y hy ψ ν hν hν1 u hu
    have := TR.isRegularDisc_of_intertwines hp hp' hT.contMDiffOn hT.contMDiffOn_symm hT.intertwines
      hT.lower_iff hT.upper_iff hs (hT.generator_mem x) (hT.generator_mem y)
      (hregl _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ψ' ν hν' hν1 u' hu' ⟨z, z', fun h => hzz <|
        (carriedDisc_apply hs z).trans ((congrArg T h).trans (carriedDisc_apply hs z').symm)⟩)
      (carriedDisc T u') (carriedDisc_apply hs)
    rw [hT.map_generator x, hT.map_generator y] at this
    exact this
  · -- the index of the classes with this domain
    have hφ' : ∀ φ' : Cls D.lower D.upper x y, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' f →
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ' 1 := fun φ' hf' => by
      obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
        D.isCurveFamily_upper D.crosses φ'
      obtain rfl : μ = 1 := by
        simpa using D.isMaslovIndex_eq_add hφ hμ hf hf' (n := 0) fun _ _ => by simp
      exact hμ
    obtain ⟨e₁⟩ := nonempty_sigma_equiv_neckImage F.isNeckModel (hgen x) (hgen y) hf
      (fun φ' hf' v hv z =>
        F.goodTuples_subset (hgood (hfit x hx y hy φ' 1 (hφ' φ' hf') le_rfl v hv z)))
      fun ψ hψ => hconf x hx y hy ψ 1
        (hψ.isMaslovIndex F.isNeckModel.shrunk ht4 S.disjoint hφ hf) le_rfl
    have e₂ := Equiv.sigmaCongrRight fun ψ : {ψ : Cls (modelDiagram D F.c F.target F.disjoint).lower
        (modelDiagram D F.c F.target F.disjoint).upper (modelGenerator F.target F.disjoint x)
        (modelGenerator F.target F.disjoint y) //
          IsClassOver (hc := F.target) (hdis := F.disjoint) S.coord f ψ} =>
      (horb _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ψ.1
        (ψ.2.isMaslovIndex F.isNeckModel.shrunk ht4 S.disjoint hφ hf)).some.symm
    obtain ⟨e₃⟩ := hT.nonempty_sigma_equiv F.isNeckModel.shrunk ht4 hsh hl4 hpath.1 hA'.1 (f := f)
      (x := x) (y := y)
      (fun ψ hψ u hu z => hTs ▸ hval _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ψ 1
        (hψ.isMaslovIndex F.isNeckModel.shrunk ht4 S.disjoint hφ hf) le_rfl u hu z)
      fun ψ hψ => hplT x hx y hy ψ 1 (hψ.isMaslovIndex hsh hl4 S.disjoint hφ hf) le_rfl
    exact ⟨(e₁.trans e₂).trans e₃⟩
  · obtain ⟨u, hu⟩ := hne
    obtain ⟨ψ', u', hν', hu', -, -, h⟩ := hpre x hx y hy ψ 1 hψ le_rfl u hu
    obtain ⟨o⟩ := horb _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ψ' hν'
    obtain ⟨-, u₀, hu₀, -⟩ := o ⟨_, u', hu', rfl⟩
    obtain ⟨φ, f, v, hμ, hf, hψf, -⟩ :=
      exists_disc_of_confined F.isNeckModel hgen hconf hx hy hν' le_rfl hu₀
    exact ⟨φ, f, hμ, hf, (h f).2 hψf⟩

end FurtherTheory.FloerNaturality

end
