/-
The index of the discs with at most one pole in the total space.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedShear
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleCoordinate
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PolePhases
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ProductTarget
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.RegularSections
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalMatrices

/-!
# The index of discs with at most one pole

In the total space of the discs with poles the degrees of the fibre give the index of a disc without
poles, and one pole adds two to it.  The three conditions on a disc over the bigon with one pole are
cut out transversally for almost every phase and height, so such a disc lowers the degree, and its
index is three if it does so by one.

## Main results

* `SeidelSmith.IsComparison.exists_isRegularOfIndex`: the discs without poles.
* `SymplecticKhovanov.IsPoleTarget.exists_isRegularOfIndex_totalSpace`: those with one pole.
* `SymplecticKhovanov.IsPoleTarget.mem_range_of_mem_rigidStrips`: rigid discs have no pole.
* `SymplecticKhovanov.IsPoleTarget.ae_exists_isRegularOfIndex`: those over the bigon.
-/

open Set Function HeegaardFloer FloerAnalysis EmbeddedKahler FarFloer.Signs
open FloerAnalysis.Orientation (IsTamedPath)
open FloerAnalysis.TR (IsRegularDisc)
open Manifold (IsChartExtension)
open Manifold.IsChartExtension (restrictPath)
open Metric (closedBall)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : M → X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {deg : M → ℤ}

section Extension

variable {Tα Tβ : Set M} {A : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **The discs of a manifold** have the same indices in an extension. -/
theorem HasIndices.exists_isRegularOfIndex_image (hj : IsChartExtension (Fin d → ℂ) j)
    (h : HasIndices (restrictPath j A) Tα Tβ deg) (hT : IsStraightPair (d := d) Tα Tβ)
    (hA : IsTamedPath (j '' Tα) (j '' Tβ) A)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X)) (hp : 2 < p)
    (hp' : p ≠ ⊤) {x y : M} {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsDiscBetween (j '' Tα) (j '' Tβ) A (j x) (j y) u) (hr : ∀ z, u z ∈ range j) :
    ∃ n : ℕ, (n : ℤ) = deg x - deg y ∧
      IsRegularOfIndex p (j '' Tα) (j '' Tβ) A (j x) (j y) u n := by
  obtain ⟨j, rfl⟩ : ∃ j' : C(M, X), j' = j := ⟨⟨j, hj.isOpenEmbedding.continuous⟩, rfl⟩
  have hJ := hj.intertwinesPaths_restrictPath (A := A)
  obtain ⟨w, hw, rfl⟩ := exists_isDiscBetween_of_range hj hJ rfl rfl hu hr
  have hwm := (mem_moduliSpace_iff (hj.isAlmostComplexPath_restrictPath hA.1) hw.left_mem
    hw.right_mem).2 ⟨hw, rfl⟩
  obtain ⟨⟨n, r, b, hr, hmap, hl, hb₀, hb₁, hb⟩, hdeg⟩ :=
    h x hw.left_mem y hw.right_mem _ w hwm
  have hc := hj.isCrossedSection hJ (Aα := Tα) (Aβ := Tβ) rfl rfl
  refine ⟨n, hdeg n ⟨r, b, hr, hmap, hl, hb₀, hb₁, hb⟩, ?_⟩
  refine (hj.isStraightPair_image hT).isRegularOfIndex hA hI hu.left_mem hu.right_mem
    (hc.comp_mem_moduliSpace hA.1 hwm) hp hp' ⟨_, liftBorder (trivialSplitting d) b,
      hc.isOver_crossedRep hr, fun p hp => (congrArg j (hmap p hp)).trans
        (MaslovTransport.diskExtension_comp j w _).symm, ?_, hb₀, hb₁, hc.isFraming_liftBorder hb⟩
  exact isLinearization_crossedRep_trivialSplitting (hj.isLocalDiffeomorph _)
    hj.isOpenEmbedding.injective hJ hwm hr hmap hl

end Extension

section Planes

/-- The structure of the product with a pair of planes. -/
theorem isAlmostComplexPath_planes
    (hX : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X)) :
    IsAlmostComplexPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ)
      (complexStructurePath (d := d + (1 + 1)) (X × PlanePair)) := by
  rw [complexStructurePath_prod]
  exact isAlmostComplexPath_prodPath hX isAlmostComplexPath_complexStructurePath_planePair

variable {L V : Set M} {ν : M → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ} {gα gβ : M → ℝ}

/-- **A graded pair is graded over a pair of planes** by the suspended volume forms. -/
theorem exists_isPhasedPair_planes {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : M → E} (hV : IsExactSubset (d := d) ι V) (hν : StripIndex.IsPhasedPair ν L V gα gβ)
    (hd : HasDegrees (d := d) L V gα gβ deg) :
    ∃ gα' gβ' : M × PlanePair → ℝ,
      StripIndex.IsPhasedPair (fun p : M × PlanePair => suspendedVolume (ν p.1)) (restingSet L)
        (movingSet (fun _ => id) V) gα' gβ' ∧
      HasDegrees (d := d + (1 + 1)) (restingSet L) (movingSet (fun _ => id) V) gα' gβ'
        (suspendedDegree fun _ => deg) := by
  have hid (r : ℝ) : (fun _ : ℝ => (id : M → M)) r '' V = V := image_id V
  obtain ⟨k, hk, hkV⟩ := hV
  have hF : IsExactMotion (d := d) ι (fun _ => id) (fun _ => id) V :=
    ⟨contMDiff_snd, contMDiff_snd, fun _ _ => rfl, fun _ _ => rfl, fun _ => k,
      hk.comp contMDiff_snd, fun _ _ => hkV⟩
  have hg : IsGradedMotion ν (fun _ => id) L V gα fun _ => gβ :=
    ⟨fun r _ => (hid r).symm ▸ hν, hν.continuousOn_snd.comp continuousOn_snd fun q hq => hq.2⟩
  have hd' (r : ℝ) : HasDegrees (d := d) L ((fun _ : ℝ => (id : M → M)) r '' V) gα gβ deg :=
    (hid r).symm ▸ hd
  refine ⟨_, _, hg.isPhasedPair_suspension hF, hasDegrees_suspension (F := fun _ => id)
    (g := fun _ => gβ) (deg := fun _ => deg) (fun b x _ B θ h => ⟨_, _, isEndBasis_corners h, ?_⟩)
      (hd' 0) (hd' 1)⟩
  have h1 : Int.fract (Real.pi / 2 / Real.pi) = 1 / 2 := by
    rw [div_div_cancel_left' Real.pi_ne_zero, Int.fract_eq_self.2] <;> norm_num
  simp only [StripIndex.degree, cornerAngles, circlePhase_corners, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ring

variable {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)} {x y : X × PlanePair}
  {u : C(closedBall (0 : ℂ) 1, X × PlanePair)}

/-- **The discs without poles** over a pair of planes have the index that the degrees give, which is
positive if they are not constant. -/
theorem IsComparison.exists_isRegularOfIndex [T2Space X]
    (hC : IsComparison J (fun _ => id) L V (fun _ => deg) (restrictPath (Prod.map j id) A))
    (hj : IsChartExtension (Fin d → ℂ) j) (hLV : IsStraightPair (d := d) L V)
    (hA : IsTamedPath (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A)
    (hX : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X)) (hp : 2 < p)
    (hp' : p ≠ ⊤)
    (hu : IsDiscBetween (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A x y u)
    (hr : ∀ z, (u z).1 ∈ range j) :
    ∃ n : ℕ, (n : ℤ) = extend (Prod.map j id) (suspendedDegree fun _ => deg) 0 x -
        extend (Prod.map j id) (suspendedDegree fun _ => deg) 0 y ∧
      IsRegularOfIndex p (restingSet (j '' L)) (movingSet (fun _ => id) (j '' V)) A x y u n ∧
      ((∃ z z', u z ≠ u z') → 0 < n) := by
  have hj' := isChartExtension_prodMap (n := 1 + 1) (B := PlanePair) hj
  have hi : Injective (Prod.map j (id : PlanePair → PlanePair)) := hj'.isOpenEmbedding.injective
  have hT := SymplecticKhovanov.isStraightPair_planes (hj.isStraightPair_image hLV)
  have hX' := isAlmostComplexPath_planes hX
  refine (?_ : ∃ n : ℕ, _ ∧ _).imp fun n hn => ⟨hn.1, hn.2, fun hne =>
    hT.pos_of_isRegularOfIndex hA hp hp' (hT.hasFredholmDiscs hA hp hp' hX'
      fun z hz => hT.exists_isEndBasis hA hz) hu hn.2 hne⟩
  rw [← image_restingSet, ← image_movingSet] at hu hA ⊢
  obtain ⟨x, -, rfl⟩ := hu.left_mem.1
  obtain ⟨y, -, rfl⟩ := hu.right_mem.1
  rw [hi.extend_apply, hi.extend_apply]
  exact hC.hasIndices.exists_isRegularOfIndex_image hj'
    (SymplecticKhovanov.isStraightPair_planes hLV) hA hX' hp hp' hu
      fun z => ⟨((hr z).choose, (u z).2), Prod.ext (hr z).choose_spec rfl⟩

end Planes

end SeidelSmith

namespace SymplecticKhovanov.IsPoleTarget

open SeidelSmith FurtherProofs.SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {n N : ℕ} {M P X : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] [TopologicalSpace P] [ChartedSpace (Fin (2 * n) → ℂ) P]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ P] [TopologicalSpace X] [ChartedSpace (Fin (2 * n) → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] {ι : M → Slice n} {κ : P → Slice n} {j : M → X}
  {i : P → X} (h : IsPoleTarget ι κ j i) (hn : n ≠ 0) (hκ : IsKahlerEmbedding (d := 2 * n) κ)
  {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ) (hZ : range κ = poleSet n (fibrePolynomial μ))
  {f : X × (Fin N → ℂ) → ℂ} (hf : f = fun p => extend i (fun z => poleFunction n (κ z)) 0 p.1)
include h hn hκ hY hZ hf

omit [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ P] in
/-- The function of the poles on the product with some planes. -/
theorem isPoleFunction_extendPath [Nonempty M] {K : Set M} (hK : IsClosed (j '' K))
    {J : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (M × (Fin N → ℂ))}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, p.1 ∉ K →
      J s p = complexStructurePath (d := 2 * n + N) _ s p) :
    IsPoleFunction ((isChartExtension_prodMap (B := Fin N → ℂ) h.isChartExtension).extendPath J)
      {p | p.1 ∈ range i \ j '' K} f := by
  have h1 := h.isPoleFunction hn hκ hY hZ (J := complexStructurePath (d := 2 * n) X)
    (O := range i \ j '' K) (h.isLocalDiffeomorph.isOpen_range.sdiff hK) sdiff_subset (fun x hx =>
      ⟨(h.range_union_range.ge (mem_univ x)).resolve_left hx, fun hx' =>
        hx (image_subset_range j K hx')⟩) fun _ _ _ _ => rfl
  subst hf
  refine h1.comp_fst (B := Fin N → ℂ) fun s hs p hp v => ?_
  rw [(isChartExtension_prodMap (B := Fin N → ℂ) h.isChartExtension).extendPath_eq
    (K := K ×ˢ univ) (q := p) (fun s hs q hq => hJ s hs q fun hq' => hq ⟨hq', mem_univ _⟩) hs
    (by
      rintro ⟨q, hq, rfl⟩
      exact hp.2 ⟨q.1, hq.1, rfl⟩)]
  exact congrArg Prod.fst (joinEquiv_symm_smul Complex.I v)

omit hn hY hZ hf in
/-- The structure of the total space. -/
theorem isAlmostComplexPath_totalSpace (hι : IsKahlerEmbedding (d := 2 * n) ι) (N : ℕ) :
    IsAlmostComplexPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ)
      (complexStructurePath (d := 2 * n + N + (1 + 1)) ((X × (Fin N → ℂ)) × PlanePair)) := by
  refine isAlmostComplexPath_planes ?_
  rw [complexStructurePath_prod]
  exact isAlmostComplexPath_prodPath (h.isAlmostComplexPath_complexStructurePath hι hκ)
    ComplexStructurePath.isAlmostComplexPath_smul_I

variable (hι : IsKahlerEmbedding (d := 2 * n) ι) (hμ : Injective μ) {s : ℝ} (hs : 0 < s)
  {L V : Set (M × (Fin N → ℂ))} (hLV : IsStraightPair (d := 2 * n + N) L V)
  {gα gβ : M × (Fin N → ℂ) → ℝ} {deg : M × (Fin N → ℂ) → ℤ}
  (hV : IsExactSubset (d := 2 * n + N) (planesEmbedding s N ι) V)
  (hν : StripIndex.IsPhasedPair (pullbackVolume (isKahlerEmbedding_planesEmbedding (N := N) hs hι)
    (planeVolume N (fibreVolume n))) L V gα gβ)
  (hd : HasDegrees (d := 2 * n + N) L V gα gβ deg) {D : (X × (Fin N → ℂ)) × PlanePair → ℤ}
  (hD : D = extend (Prod.map (Prod.map j id) id) (suspendedDegree fun _ => deg) 0)
  {Tα Tβ : Set ((X × (Fin N → ℂ)) × PlanePair)} (hα : Tα = restingSet (Prod.map j id '' L))
  (hβ : Tβ = movingSet (fun _ => id) (Prod.map j id '' V))
  {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
include hι hμ hs hLV hV hν hd hD hα hβ

/-- **One pole adds two to the index** of a regular disc. -/
theorem exists_isRegularOfIndex_totalSpace (hA : IsTamedPath Tα Tβ A) {O : Set X} (hO : IsOpen O)
    (hOi : O ⊆ range i) (hOj : (range j)ᶜ ⊆ O) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {x y : (X × (Fin N → ℂ)) × PlanePair}
    {u : C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)} (hu : IsDiscBetween Tα Tβ A x y u)
    (hreg : IsRegularDisc p A Tα Tβ x y u) {a r : ℂ}
    (hr : HasResidue (Prod.fst ⁻¹' (Prod.fst ⁻¹' O)) (f ∘ Prod.fst) (stripForm u) a r) :
    ∃ m : ℕ, (m : ℤ) = D x - D y + 2 ∧ IsRegularOfIndex p Tα Tβ A x y u m := by
  have hjN := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) h.isChartExtension
  have hj' := isChartExtension_prodMap (n := 1 + 1) (B := PlanePair) hjN
  obtain ⟨gα', gβ', hν', hd'⟩ := exists_isPhasedPair_planes hV hν hd
  subst hf hD
  have hP := h.hasPoles_suspension hn hY hZ hOi hOj hι hκ hμ hs hO (N := N)
    ((StripDisc.continuousOn_stripForm u).continuousAt (Filter.mem_of_superset
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hr.re_mem, mem_univ _⟩)
        fun q hq => ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩)) hr
  have hX := h.isAlmostComplexPath_totalSpace hκ hι N
  have hi : Injective (Prod.map (Prod.map j (id : (Fin N → ℂ) → _)) (id : PlanePair → _)) :=
    hj'.isOpenEmbedding.injective
  rw [← image_restingSet] at hα
  rw [← image_movingSet] at hβ
  subst hα hβ
  obtain ⟨x, hx, rfl⟩ := hu.left_mem.1
  obtain ⟨y, hy, rfl⟩ := hu.right_mem.1
  rw [hi.extend_apply, hi.extend_apply]
  simpa using exists_isRegularOfIndex_image hj' (isStraightPair_planes hLV) hA hX hν' hd'
    ⟨hx, hi.mem_set_image.1 hu.left_mem.2⟩ ⟨hy, hi.mem_set_image.1 hu.right_mem.2⟩ hP hp hp' hu hreg

/-- **Rigid discs that lower the degree by one** have no pole. -/
theorem mem_range_of_mem_rigidStrips (hA : IsTamedPath Tα Tβ A) {O : Set X} (hOi : O ⊆ range i)
    (hOj : (range j)ᶜ ⊆ O) (hAf : IsPoleFunction A (Prod.fst ⁻¹' (Prod.fst ⁻¹' O)) (f ∘ Prod.fst))
    {x y : (X × (Fin N → ℂ)) × PlanePair}
    {u : C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)} (hxy : D x - D y = 1)
    (hu : {v | IsTranslate u v} ∈ rigidStrips A Tα Tβ x y) (z : closedBall (0 : ℂ) 1) :
    (u z).1 ∈ range (Prod.map j (id : (Fin N → ℂ) → _)) := by
  have hjN := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) h.isChartExtension
  have hj' := isChartExtension_prodMap (n := 1 + 1) (B := PlanePair) hjN
  obtain ⟨gα', gβ', hν', hd'⟩ := exists_isPhasedPair_planes hV hν hd
  have hi : Injective (Prod.map (Prod.map j (id : (Fin N → ℂ) → _)) (id : PlanePair → _)) :=
    hj'.isOpenEmbedding.injective
  rw [← image_restingSet] at hα
  rw [← image_movingSet] at hβ
  subst hα hβ hf hD
  obtain ⟨φ, hO, v, hv, hcut⟩ := hu
  obtain ⟨-, hvm⟩ := FloerAnalysis.GLUB.eq_setOf_isTranslate hO hv
  have hvd := isDiscBetween_of_isWhitneyDisk hvm.2.1 hvm.2.2.2
  obtain ⟨x, hx, rfl⟩ := hvd.left_mem.1
  obtain ⟨y, hy, rfl⟩ := hvd.right_mem.1
  rw [hi.extend_apply, hi.extend_apply] at hxy
  obtain ⟨P, hP⟩ := h.exists_hasPoles_suspension hn hY hZ hOi hOj hι hκ hμ hs hA.1 hAf
    hvd.isHolomorphicDisk fun w hw => by
      obtain ⟨q, hq⟩ := (le_total 0 (w : ℂ).re).elim
        (fun hre => image_subset_range _ _ (hvd.isWhitneyDisk.2.2.1 w hw hre))
        fun hre => image_subset_range _ _ (hvd.isWhitneyDisk.2.2.2 w hw hre)
      exact ⟨q.1.1, congrArg (fun p => p.1.1) hq⟩
  have h1 := mem_range_of_index_le hj' (isStraightPair_planes hLV) hA
    (h.isAlmostComplexPath_totalSpace hκ hι N) hν' hd' ⟨hx, hi.mem_set_image.1 hvd.left_mem.2⟩
      ⟨hy, hi.mem_set_image.1 hvd.right_mem.2⟩ hP hvd.isWhitneyDisk hcut (by rw [hxy]; norm_num)
  obtain ⟨t, rfl⟩ := FloerAnalysis.GLUB.exists_translate_eq hv.symm
  obtain ⟨q, hq⟩ := h1 (diskShift t z)
  exact ⟨q.1, congrArg Prod.fst hq⟩

/-- **The discs over the bigon with one pole** lower the degree, for almost every phase and height,
and their index is three if they do so by one. -/
theorem ae_exists_isRegularOfIndex [T2Space X] [SecondCountableTopology X] [Nonempty M]
    (hfin : (L ∩ V).Finite) {K : Set M} (hK : IsClosed (j '' K))
    {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (M × (Fin N → ℂ))}
    (hJ : ∀ r, IsTamedPath L V (J r)) (hJK : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, p.1 ∉ K →
      J r s p = complexStructurePath (d := 2 * n + N) _ s p)
    {O : Set ((X × (Fin N → ℂ)) × PlanePair)} (hO : ∀ p ∈ O, p.1.1 ∈ j '' K)
    (hA : IsSuspension (fun r => (isChartExtension_prodMap (B := Fin N → ℂ)
      h.isChartExtension).extendPath (J r)) O A)
    (hreg : ∀ x y u, IsDiscBetween Tα Tβ A x y u → (∃ z, (u z).2 ∉ restRegion) →
      IsRegularDisc 4 A Tα Tβ x y u) {U : Set (X × (Fin N → ℂ))}
    (hU : U = {p | p.1 ∈ range i \ j '' K}) :
    ∀ᵐ c : Fin 2 → ℝ, ∀ x y w θ, IsDiscBetween Tα Tβ A x y w → IsOverBigon θ w →
      w ∈ poleDiscs (Prod.fst ⁻¹' U) (((1 + c 0 * Complex.I : ℂ) • f) ∘ Prod.fst) bigonPlace (c 1)
        univ →
      ∃ m : ℕ, (m : ℤ) + 1 = D x - D y ∧ IsRegularOfIndex 4 Tα Tβ A x y w (m + (2 + 1)) ∧
        ∃ h : MeanCondition (2 * n + N + (1 + 1)) ((X × (Fin N → ℂ)) × PlanePair) (2 + 1),
          h.IsGermAt {w | IsDiscBetween Tα Tβ A x y w}
            (sectionConditions U ((1 + c 0 * Complex.I : ℂ) • f) (c 1)) w ∧
          h.IsRegularAt 4 Tα Tβ A x y w := by
  subst hf hα hβ hU
  have hjN := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) h.isChartExtension
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hT := isStraightPair_planes (hjN.isStraightPair_image hLV)
  have hAt := IsSheared.isTamedPath_extendPath hjN hA fun ζ => hJ (bend ζ)
  have hOj : (range j)ᶜ ⊆ range i \ j '' K := fun x hx =>
    ⟨(h.range_union_range.ge (mem_univ x)).resolve_left hx, fun hx' =>
      hx (image_subset_range j K hx')⟩
  have hae := hA.ae_exists_isRegularAt (p := 4)
    (fun r => h.isPoleFunction_extendPath hn hκ hY hZ rfl hK (hJK r))
    (disjoint_left.2 fun p hp hp' => hp.2 (hO p hp')) hp hp' hT hAt (hT.hasFredholmDiscs hAt hp hp'
      (h.isAlmostComplexPath_totalSpace hκ hι N) fun z hz => hT.exists_isEndBasis hAt hz)
    (((hfin.image (Prod.map j id)).prod (finite_range corners)).subset fun p hp => by
      obtain ⟨b, x, hx⟩ := exists_cornerPoint hjN.isOpenEmbedding.injective ⟨p, hp⟩
      obtain rfl : p = (Prod.map j id x.1, corners b) := congrArg Subtype.val hx
      exact ⟨mem_image_of_mem _ x.2, mem_range_self b⟩).countable
    (fun p hp hpO => by
      obtain ⟨q, -, hq⟩ := hp.1.1
      exact (h.mem_and_eq_zero_iff hn hY hZ sdiff_subset hOj p.1.1).1 hpO
        ⟨q.1, congrArg Prod.fst hq⟩)
    fun x y w θ hw hθ => hreg x y w hw hθ.exists_notMem_restRegion
  refine hae.mono fun c hc x y w θ hw hθ hwP => ?_
  obtain ⟨H, hH, hHr⟩ := hc x y w θ hw hθ hwP
  obtain ⟨a, s, r, -, hr, -⟩ := hwP
  have hc0 : (1 + c 0 * Complex.I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  obtain ⟨m, hm, hmr⟩ := h.exists_isRegularOfIndex_totalSpace hn hκ hY hZ rfl hι hμ hs hLV hV hν hd
    hD rfl rfl hAt (h.isLocalDiffeomorph.isOpen_range.sdiff hK) sdiff_subset hOj hp hp' hw
      (hreg x y w hw hθ.exists_notMem_restRegion) (hr.of_const_smul hc0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hHr.le_index hp hp' hT hAt hw hH.1 hmr)
  exact ⟨m, by push_cast at hm; linarith, hmr, H, hH, hHr⟩

end SymplecticKhovanov.IsPoleTarget
