/-
The sum formula for the discs with one pole in the total space.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedFrames
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleChains
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SectionFormula
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.SectionIndex
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ShiftedPair
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalSpace

/-!
# Regular discs with one pole in the total space

In the total space of the discs with poles the discs over the bigon with one pole are regular for
almost every phase and height of the pole and almost every residue, if all discs that leave the
region of rest are.

## Main results

* `SymplecticKhovanov.IsShiftedPair.isClosed_image`, `exists_framedTori_image`, `isTamedPath`: the
  pair in an extension of the manifold.
* `SymplecticKhovanov.IsPoleTarget.ae_hasRegularSections`: the discs are regular.
-/

open Set Function MeasureTheory HeegaardFloer FloerAnalysis EmbeddedKahler FarFloer.Signs
open SeidelSmith FurtherProofs.SeidelSmith
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (IsRegularDisc)
open Manifold (IsChartExtension)
open Manifold.IsChartExtension (restrictPath)
open Metric (closedBall)
open scoped Manifold ContDiff ENNReal

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

namespace SeidelSmith

/-- Regular discs are cut out with their index. -/
theorem IsRegularOfIndex.isCutOutWithIndex {d : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {x y : X} {u : C(closedBall (0 : ℂ) 1, X)} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {n : ℕ} (h : IsRegularOfIndex p Tα Tβ J x y u n) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath (d := d) X))
    (hu : IsDiscBetween Tα Tβ J x y u) :
    IsCutOutWithIndex J (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩ : WhitneyClass Tα Tβ x y) u n := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ⟩ := hT.exists_sectionChart hJ p hu.left_mem hu.right_mem
    hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨hs, -, hn⟩ := h Φ Ψ V W ρ R hΦ ξ hξ
  exact (hT.isCutOutWithIndex_iff hJ hI hp hp' hu hΦ hξ n).2 ⟨hs, hn⟩

end SeidelSmith

namespace SymplecticKhovanov

namespace IsShiftedPair

variable {d N : ℕ} {M X : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : M → E} {s : ℝ} {hs : 0 < s} {hι : IsKahlerEmbedding (d := d) ι} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ}
  {L₀ : Set M} {V : Set (M × (Fin N → ℂ))} {deg : M × (Fin N → ℂ) → ℤ}
  (h : IsShiftedPair hs hι η L₀ V deg) [TopologicalSpace X] {j : M → X}
include h

/-- In an extension of the manifold the lines and the submanifold are closed. -/
theorem isClosed_image [T2Space X] (hj : Topology.IsOpenEmbedding j) :
    IsClosed (Prod.map j (id : (Fin N → ℂ) → _) '' (L₀ ×ˢ antidiagonal N)) ∧
      IsClosed (Prod.map j (id : (Fin N → ℂ) → _) '' V) := by
  obtain ⟨C, hC, hVC⟩ := h.exists_isCompact
  constructor
  · rw [prodMap_image_prod, image_id]
    exact (h.isCompact.image hj.continuous).isClosed.prod isClosed_antidiagonal
  · refine isClosed_image_of_subset (hj.prodMap .id).isInducing h.isClosed
      ((hC.image hj.continuous).isClosed.prod isClosed_univ) ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨mem_image_of_mem j (hVC p hp), mem_univ _⟩
    · rintro ⟨_, z⟩ ⟨⟨m, -, rfl⟩, -⟩
      exact ⟨(m, z), rfl⟩

variable [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  (hj : IsChartExtension (Fin d → ℂ) j)
include hj

/-- The suspension of the pair in an extension of the manifold has a framing. -/
theorem exists_framedTori_image : ∃ F : FramedTori (d := d + N + (1 + 1))
    (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
      (movingSet (fun _ => id) (Prod.map j id '' V)), F.ExtendsLocally := by
  have hj' := isChartExtension_prodMap (n := 1 + 1) (B := PlanePair)
    (isChartExtension_prodMap (n := N) (B := Fin N → ℂ) hj)
  obtain ⟨F, hF⟩ := h.exists_framedTori
  rw [← image_restingSet, ← image_movingSet]
  exact IsChartExtension.exists_framedTori (j := ⟨_, hj'.isOpenEmbedding.continuous⟩) hj' hF

/-- The structures on this suspension are tamed. -/
theorem isTamedPath [Nonempty M] {C : Set (M × (Fin N → ℂ))}
    {J : PlanePair → EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))}
    (hJ : ∀ ζ, IsTamedStructure (planesEmbedding s N ι) C (J ζ))
    {O : Set ((X × (Fin N → ℂ)) × PlanePair)}
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
    (hA : IsSheared (fun ζ => (isChartExtension_prodMap hj).extendPath (J ζ)) O A) :
    IsTamedPath (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
      (movingSet (fun _ => id) (Prod.map j id '' V)) A := by
  have hι' := isKahlerEmbedding_planesEmbedding (N := N) hs hι
  exact hA.isTamedPath_extendPath _ fun ζ => (hJ ζ).isTamedPath hι'
    (h.isExactSubset_fst.inducedForm_eq_zero hι' h.isStraightPair.flattened_fst)
      (h.isExactSubset_snd.inducedForm_eq_zero hι' h.isStraightPair.flattened_snd)

end IsShiftedPair

namespace IsPoleTarget

variable {n N : ℕ} {M P X : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace P] [ChartedSpace (Fin (2 * n) → ℂ) P] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] {ι : M → Slice n} {κ : P → Slice n} {j : M → X} {i : P → X}
  (h : IsPoleTarget ι κ j i)
include h

/-- The poles have coordinates off the manifold. -/
theorem compl_range_subset (K : Set M) : (range j)ᶜ ⊆ range i \ j '' K := fun x hx =>
  ⟨(h.range_union_range.ge (mem_univ x)).resolve_left hx, fun hx' =>
    hx (image_subset_range j K hx')⟩

variable (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ)
  (hZ : range κ = poleSet n (fibrePolynomial μ)) {f : X × (Fin N → ℂ) → ℂ}
  (hf : f = fun p => extend i (fun z => poleFunction n (κ z)) 0 p.1) {K : Set M}
  {U : Set (X × (Fin N → ℂ))} (hU : U = {p | p.1 ∈ range i \ j '' K})
include hn hY hZ hf hU

/-- The poles are the zeros of every multiple of the function. -/
theorem mem_and_const_smul_eq_zero_iff {c : ℂ} (hc : c ≠ 0) (p : X × (Fin N → ℂ)) :
    p ∈ U ∧ (c • f) p = 0 ↔ p.1 ∉ range j := by
  subst hf hU
  simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]
  exact h.mem_and_eq_zero_iff hn hY hZ sdiff_subset (h.compl_range_subset K) p.1

/-- Points of the manifold are no poles. -/
theorem notMem_zeros_of_mem_image {c : ℂ} (hc : c ≠ 0) {W : Set (M × (Fin N → ℂ))}
    {p : X × (Fin N → ℂ)} (hp : p ∈ Prod.map j id '' W) : ¬(p ∈ U ∧ (c • f) p = 0) := by
  obtain ⟨q, -, rfl⟩ := hp
  exact fun h1 => (h.mem_and_const_smul_eq_zero_iff hn hY hZ hf hU hc _).1 h1 ⟨q.1, rfl⟩

/-- The suspension of the pair has no poles. -/
theorem notMem_zeros_of_mem_union {c : ℂ} (hc : c ≠ 0) {L V : Set (M × (Fin N → ℂ))} :
    ∀ q ∈ restingSet (Prod.map j id '' L) ∪ movingSet (fun _ => id) (Prod.map j id '' V),
      ¬(q.1 ∈ U ∧ (c • f) q.1 = 0) := by
  rintro q (hq | ⟨-, -, hq⟩)
  · exact h.notMem_zeros_of_mem_image hn hY hZ hf hU hc hq.1
  · exact h.notMem_zeros_of_mem_image hn hY hZ hf hU hc ((image_id _).subset hq)

variable [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ P]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] [Nonempty M] {hι : IsKahlerEmbedding (d := 2 * n) ι}
  (hκ : IsKahlerEmbedding (d := 2 * n) κ) {s : ℝ} (hK : IsClosed (j '' K))
  {C : Set (M × (Fin N → ℂ))} (hCK : ∀ p ∈ C, p.1 ∈ K)
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (M × (Fin N → ℂ))}
  (hJ : ∀ r, IsTamedStructure (planesEmbedding s N ι) C (J r))
  {O : Set ((X × (Fin N → ℂ)) × PlanePair)} (hO : ∀ p ∈ O, p.1 ∈ Prod.map j id '' C)
include hκ hK hCK hJ hO

/-- The function of the poles on a suspension of the product with the planes. -/
theorem isPoleFunction_and_disjoint : (∀ r, IsPoleFunction
    ((isChartExtension_prodMap (B := Fin N → ℂ) h.isChartExtension).extendPath (J r)) U f) ∧
      Disjoint (Prod.fst ⁻¹' U) O := by
  refine ⟨fun r => hU ▸ h.isPoleFunction_extendPath hn hκ hY hZ hf hK fun s hs p hp =>
    (hJ r).eq_complexStructure s hs p (mt (hCK p) hp), disjoint_left.2 fun p hp hp' => ?_⟩
  obtain ⟨q, hq, hqp⟩ := hO p hp'
  subst hU
  exact hp.2 ⟨q.1, hCK q hq, congrArg Prod.fst hqp⟩

variable [T2Space X] {hs : 0 < s} {L₀ : Set M} {V : Set (M × (Fin N → ℂ))}
  {deg : M × (Fin N → ℂ) → ℤ} (hP : IsShiftedPair hs hι (fibreVolume n) L₀ V deg)
  (hμ : Injective μ) {D : (X × (Fin N → ℂ)) × PlanePair → ℤ}
  (hD : D = extend (Prod.map (Prod.map j id) id) (suspendedDegree fun _ => deg) 0)
  {Tα Tβ : Set ((X × (Fin N → ℂ)) × PlanePair)}
  (hα : Tα = restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
  (hβ : Tβ = movingSet (fun _ => id) (Prod.map j id '' V))
  {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
  (hA : IsSuspension (fun r => (isChartExtension_prodMap (B := Fin N → ℂ)
    h.isChartExtension).extendPath (J r)) O A)
include hP hμ hD hα hβ hA

omit [T2Space X] in
/-- Rigid discs that lower the degree by one stay in the manifold. -/
theorem mem_range_of_rigid {x y : (X × (Fin N → ℂ)) × PlanePair}
    {u : C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)} (hxy : D x - D y = 1)
    (hu : {v | IsTranslate u v} ∈ rigidStrips A Tα Tβ x y) (z : closedBall (0 : ℂ) 1) :
    (u z).1 ∈ range (Prod.map j (id : (Fin N → ℂ) → _)) := by
  obtain ⟨gα, gβ, hν, hd⟩ := hP.exists_hasDegrees
  obtain ⟨hpf, hUO⟩ := h.isPoleFunction_and_disjoint hn hY hZ hf hU hκ hK hCK hJ hO
  subst hU
  exact h.mem_range_of_mem_rigidStrips hn hκ hY hZ hf hι hμ hs hP.isStraightPair
    hP.isExactSubset_snd hν hd hD hα hβ (hα ▸ hβ ▸ hP.isTamedPath h.isChartExtension
      (fun ζ => hJ (bend ζ)) hA) sdiff_subset (h.compl_range_subset K)
        (IsSheared.isPoleFunction hA (fun ζ => hpf (bend ζ)) hUO) hxy hu z

variable {x y : (X × (Fin N → ℂ)) × PlanePair}
  {u : C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)}
  (hu : IsDiscBetween Tα Tβ A x y u) {c : ℂ} (hc : c ≠ 0)
include hu hc

/-- Discs of index one that lower the degree by one have no pole. -/
theorem notMem_zeros_of_isRegularOfIndex (hxy : D x - D y = 1)
    (hr : IsRegularOfIndex 4 Tα Tβ A x y u 1) (z : closedBall (0 : ℂ) 1) :
    ¬((u z).1 ∈ U ∧ (c • f) (u z).1 = 0) := by
  have hT := isStraightPair_planes ((isChartExtension_prodMap (n := N) (B := Fin N → ℂ)
    h.isChartExtension).isStraightPair_image hP.isStraightPair)
  have hAt := hP.isTamedPath h.isChartExtension (fun ζ => hJ (bend ζ)) hA
  subst hα hβ
  intro h1
  obtain ⟨q, hq⟩ := h.mem_range_of_rigid hn hY hZ hf hU hκ hK hCK hJ hO hP hμ hD rfl rfl hA hxy
    ⟨_, ⟨u, (mem_moduliSpace_iff hAt.1 hu.left_mem hu.right_mem).2 ⟨hu, rfl⟩, rfl⟩, u,
      IsTranslate.refl u, hr.isCutOutWithIndex (by norm_num) (by norm_num) hT hAt
        (h.isAlmostComplexPath_totalSpace hκ hι N) hu⟩ z
  exact (h.mem_and_const_smul_eq_zero_iff hn hY hZ hf hU hc _).1 h1 ⟨q.1, congrArg Prod.fst hq⟩

variable (hAC : IsComparison J (fun _ => id) (L₀ ×ˢ antidiagonal N) V (fun _ => deg)
    (restrictPath (Prod.map (Prod.map j id) id) A))
include hAC

omit hK hCK hO hμ in
/-- Discs without pole are regular, and their index is positive if they are not constant. -/
theorem exists_index_of_forall_notMem (hu0 : ∀ z, ¬((u z).1 ∈ U ∧ (c • f) (u z).1 = 0)) :
    ∃ m : ℕ, (m : ℤ) = D x - D y ∧ IsRegularOfIndex 4 Tα Tβ A x y u m ∧
      ((∃ z z', u z ≠ u z') → 0 < m) := by
  have hX : IsAlmostComplexPath 𝓘(ℝ, Fin (2 * n + N) → ℂ)
      (complexStructurePath (d := 2 * n + N) (X × (Fin N → ℂ))) := by
    rw [complexStructurePath_prod]
    exact isAlmostComplexPath_prodPath (h.isAlmostComplexPath_complexStructurePath hι hκ)
      ComplexStructurePath.isAlmostComplexPath_smul_I
  subst hD hα hβ
  exact hAC.exists_isRegularOfIndex (isChartExtension_prodMap h.isChartExtension)
    hP.isStraightPair (hP.isTamedPath h.isChartExtension (fun ζ => hJ (bend ζ)) hA) hX
    (by norm_num) (by norm_num) hu fun z => by
      obtain ⟨q, hq⟩ := not_not.1
        (mt (h.mem_and_const_smul_eq_zero_iff hn hY hZ hf hU hc _).2 (hu0 z))
      exact ⟨(q, (u z).1.2), Prod.ext hq rfl⟩

omit hu hc

variable [IsManifold 𝓘(ℂ, Fin (2 * n) → ℂ) ω X] [SecondCountableTopology X]

/-- **The discs over the bigon with one pole are regular** for almost every phase and height of the
pole and almost every residue, if all discs that leave the region of rest are regular and those that
lower the degree by at most two have no pole at the ends of the segment. -/
theorem ae_hasRegularSections
    (hreg : ∀ x y u, IsDiscBetween Tα Tβ A x y u → (∃ z, (u z).2 ∉ restRegion) →
      IsRegularDisc 4 A Tα Tβ x y u) :
    ∀ᵐ c : Fin 2 → ℝ, ∀ᵐ δ : ℝ, ∀ s₀ s₁ : ℝ,
      (∀ x y w, IsDiscBetween Tα Tβ A x y w → D x - D y ≤ 2 →
        w ∈ bigonSections U ((1 + c 0 * Complex.I : ℂ) • f) (c 1) (Icc s₀ s₁ ×ˢ Ici δ) →
          w ∈ bigonSections U ((1 + c 0 * Complex.I : ℂ) • f) (c 1) (Ioo s₀ s₁ ×ˢ Ici δ)) →
      HasRegularSections 4 A Tα Tβ D U ((1 + c 0 * Complex.I : ℂ) • f) (c 1) δ s₀ s₁ := by
  have hjN := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) h.isChartExtension
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hT := isStraightPair_planes (hjN.isStraightPair_image hP.isStraightPair)
  have hAt := hP.isTamedPath h.isChartExtension (fun ζ => hJ (bend ζ)) hA
  have hι' := isKahlerEmbedding_planesEmbedding (N := N) hs hι
  obtain ⟨gα, gβ, hν, hd⟩ := hP.exists_hasDegrees
  obtain ⟨hcl, hcl'⟩ := hP.isClosed_image h.isChartExtension.isOpenEmbedding
  obtain ⟨F, hF⟩ := hP.exists_framedTori_image h.isChartExtension
  obtain ⟨hpf, hUO⟩ := h.isPoleFunction_and_disjoint hn hY hZ hf hU hκ hK hCK hJ hO
  have hae := h.ae_exists_isRegularOfIndex hn hκ hY hZ hf hι hμ hs hP.isStraightPair
    hP.isExactSubset_snd hν hd hD hα hβ hP.finite_inter hK (fun r => (hJ r).isTamedPath hι'
      (hP.isExactSubset_fst.inducedForm_eq_zero hι' hP.isStraightPair.flattened_fst)
        (hP.isExactSubset_snd.inducedForm_eq_zero hι' hP.isStraightPair.flattened_snd))
    (fun r s hs p hp => (hJ r).eq_complexStructure s hs p (mt (hCK p) hp)) (fun p hp => by
      obtain ⟨q, hq, hqp⟩ := hO p hp
      exact ⟨q.1, hCK q hq, congrArg Prod.fst hqp⟩) hA hreg hU
  subst hα hβ
  have : Finite ↥(Prod.map j (id : (Fin N → ℂ) → _) '' (L₀ ×ˢ antidiagonal N) ∩
      id '' (Prod.map j id '' V)) := by
    rw [image_id, ← image_inter hjN.isOpenEmbedding.injective]
    exact (hP.finite_inter.image _).to_subtype
  refine hae.mono fun c hc => ?_
  have hc0 := one_add_mul_I_ne_zero (c 0)
  have hpole := fun {p} (hp : p ∈ Prod.map j id '' (L₀ ×ˢ antidiagonal N)) =>
    h.notMem_zeros_of_mem_image hn hY hZ hf hU hc0 hp
  set g := (1 + c 0 * Complex.I : ℂ) • f with hg
  have hmono : ∀ {w P}, w ∈ poleSections U g (c 1) P →
      w ∈ poleDiscs (Prod.fst ⁻¹' U) (g ∘ Prod.fst) bigonPlace (c 1) univ := by
    rintro w P ⟨⟨a, s, r, -, hr⟩, -⟩
    exact ⟨a, s, r, mem_univ _, hr⟩
  have hres : ∀ᵐ δ : ℝ, ∀ x y, _ := ae_all_iff.2 fun x => ae_all_iff.2 fun y =>
    hA.ae_sectionResidue (x := x) (y := y) (τ := c 1) (P := univ) (fun r => (hpf r).const_smul hc0)
      hUO hp hp' (isClosed_restingSet hcl) (movingSet_id ▸ hcl'.prod
        (isClosed_unitCircle.prod isClosed_unitCircle)) hT hAt hF (hpole x.2.1) (hpole y.2.1)
      isOpen_univ fun φ w hw => ?_
  swap
  · have hM := fun {u} => mem_moduliSpace_iff (u := u) (φ := φ) hAt.1 (Subtype.prop _)
      (Subtype.prop _)
    have hwd := (hM.1 hw.2).1
    obtain ⟨m, -, hr, H, hH, hHr⟩ := hc _ _ w _ hwd (hA.isOverBigon hwd rfl rfl) (hmono hw.1)
    exact ⟨⟨_, hr⟩, H, ⟨hH.1, nhdsWithin_mono w (fun u hu => (hM.1 hu).1) hH.2⟩, hHr⟩
  refine hres.mono fun δ hδ s₀ s₁ hB => {
    exists_index := fun {x y w} hw hwP => ?_
    exists_isRegularAt := fun {x y w} hw hwP => ?_
    exists_isRegularAt_residue := fun {x y φ} w hw => ?_
    mem_of_le := fun {x y w} => hB x y w
    exists_index_corner := fun {x y v} hv hb hz hne => ?_
    notMem_zeros := fun {x y v} hv hxy hr z => ?_ }
  · obtain ⟨m, hm, hr, -⟩ := hc x y w 0 hw hwP.2 (hmono hwP.1)
    exact ⟨_, by push_cast; linarith, hr⟩
  · obtain ⟨m, -, -, H⟩ := hc x y w 0 hw hwP.2 (hmono hwP.1)
    exact H
  · have hxz := hw.1.2.eq_corners_of_isWhitneyDisk hw.2.2.1
    obtain ⟨⟨x, rfl⟩, y, rfl⟩ := exists_cornersEquiv hxz.1 hxz.2
    obtain ⟨hw1, hw2⟩ := hw
    rw [← univ_inter ({δ} : Set ℝ), ← setOf_bigonSections] at hw1
    exact hδ x y φ w ⟨(bigonSections_mono (subset_univ _) hw1.1).1, hw2⟩ hw1.2
  · obtain ⟨m, hm, hr, hpos⟩ := h.exists_index_of_forall_notMem hn hY hZ hf hU hκ hJ hP hD rfl rfl
      hA hv hc0 hAC hz
    have := hpos hne
    exact ⟨by omega, m, hm, hr⟩
  · exact h.notMem_zeros_of_isRegularOfIndex hn hY hZ hf hU hκ hK hCK hJ hO hP hμ hD rfl rfl hA hv
      hc0 hxy hr z

end IsPoleTarget

end SymplecticKhovanov
