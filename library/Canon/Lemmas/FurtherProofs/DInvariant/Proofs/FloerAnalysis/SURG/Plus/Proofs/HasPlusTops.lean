import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxPentagonData
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.AuxPairs
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.AuxTopCounts
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.AuxTopMap
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.TopCounts
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Plus.Proofs.Assembly
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Plus.Proofs.TopsVanish

/-!
# The tops of `+` of a surgery quadruple

The data of five families serve the surgery quadruple and the auxiliary one, and these share the
paths and families of the three upper families.  Near the complex structure every generic set
holds families whose triangles at the tops are counted oddly in both, so the lens counts of the
pairs and the auxiliary map make the tops cycles with product zero in every multiplicity.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame.IsAuxSmall.exists_plusTops`: the
  tops of one width.
* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.Plus.hasPlusTops`: the tops of the small widths.
  -/

open scoped Manifold ContDiff Topology Real Matrix ENNReal

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily

open FloerAnalysis.Degeneration (Gen Disc)

open FloerAnalysis.Weighted

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

open FurtherProofs.DInvariant

namespace TriangleFrame

open _root_.FloerAnalysis.Surgery.TriangleFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
  {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ}

omit [CompactSpace S] in
/-- **The count at the tops of the upper families**, in the auxiliary quadruple. -/
theorem TopRegions.hasOddCountAt_auxQuadruple {σ : ℝ} {m : ℤ} {c : ℝ} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (T : F.TopRegions hε hε' σ m c) (hε8 : ε < 1 / 8) {hr : ε ≤ F.radius}
    (hσmc : Surgery.IsCorner σ m c) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
    (hadm : (F.auxQuadruple hε hε' hε8 hr hS hc).IsAdmissible) (hp : 2 < p) (hp' : p ≠ ⊤)
    (Δ : MultiAnalyticData (F.auxQuadruple hε hε' hε8 hr hS hc))
    (hfred : HasTriangleFredholm (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 2)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    (hindex : HasTriangleFredholmIndex (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 2)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p) :
    HasOddCountAt Δ 1 2 3 (F.topFirst ε) (F.topSecond ε) F.topThird
      {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T.K k} := by
  have : ConnectedSpace S := hS.connectedSpace
  refine T.toEdgeRegions.hasOddCountAt (M := F.auxQuadruple hε hε' hε8 hr hS hc) (i := 1) (j := 2)
    (l := 3) (by decide) (by decide) (by decide) (T.disjoint (by linarith) hr hσmc) hadm hp hp' Δ
    hfred hindex ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩ ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩
    ⟨F.topThird, F.topThird_mem ε⟩ T.top₁ T.top₂ T.top₃ ?_ (fun x hx => ?_)
    (fun q hq => ⟨fun e => hq.1 (Or.inl (Or.inl e)), fun e => hq.1 (Or.inl (Or.inr e)),
      fun e => hq.1 (Or.inr e)⟩) fun q hq => hq.2
  · exact range_subset_iff.2 fun _ => ⟨fun e => F.base_outside
      (F.upperSet_subset_inner hε hε8 hr e), T.base_notMem (by linarith) hr hσmc⟩
  have hKc : IsClosed (⋃ k, T.K k) := T.toEdgeRegions.isClosed_iUnion
  refine closure_mono (fun y hy => ?_) ((F.auxQuadruple hε hε' hε8 hr hS hc
    ).dense_compl_curves.open_subset_closure_inter hKc.isOpen_compl hx)
  exact ⟨fun e => hy.2 (e.elim (fun e => e.elim (fun e => mem_iUnion.2 ⟨1, e⟩)
    fun e => mem_iUnion.2 ⟨2, e⟩) fun e => mem_iUnion.2 ⟨3, e⟩),
    fun k hk => hy.1 (mem_iUnion.2 ⟨k, hk⟩)⟩

open scoped Classical in
/-- **The tops of one width.** -/
theorem IsAuxSmall.exists_plusTops {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : F.IsAuxSmall Q K circ lo hi ch q hε hε') (hε20 : ε < 1 / 20) (hεr : ε ≤ F.radius / 2)
    (P₀ : MultiAnalyticData (auxPentagon h hS hc)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (I : MinusParity.SystemInputs) (hfacts : Plus.HasPlusTriangleFacts) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (F.quadruple h.isSmall hS hc).Surface
        (F.quadruple h.isSmall hS hc).d)),
      Plus.PlusTops (h.quadrupleData P₀) O (h.isSmall.topFirst hS hc) (h.isSmall.topSecond hS hc)
    := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hε8 : ε < 1 / 8 := hε20.trans (by norm_num)
  have hε4 : ε < 1 / 4 := hε20.trans (by norm_num)
  have hr := h.isSmall.le_radius
  let M := F.auxQuadruple hε hε' hε8 hr hS hc
  let Δ : MultiAnalyticData M := h.auxQuadrupleData hε8 P₀
  have hadm : M.IsAdmissible := F.auxQuadruple_isAdmissible hS hε hε' hε8 hr hc
  obtain ⟨G, hG, hGQ⟩ := hfacts M Δ rfl hadm
  -- the generic paths of the auxiliary quadruple
  let C : Fin 3 → ∀ i j : Fin 4, i < j → M.PathOn → Prop :=
    ![fun i j hij J => Δ.IsGoodPath 3 i j hij.ne J,
      fun i j _ J => G i j J,
      fun i j hij J => ∀ {Λ : Type} [CommRing Λ] (U : Λ), IsNilpotent U →
        (∀ x y, (support (discWeight (auxValues t U) (M.curve i) (M.curve j) (F.auxPoints ε)
          J (x := x) (y := y))).Finite) →
        F.IsAuxLensPath hε hε' hε8 hr hS hc U i j hij.ne J]
  have hC : ∀ a i j (hij : i < j), (Δ.pairData i j hij.ne).HoldsForGenericPath (C a i j hij) := by
    intro a i j hij
    fin_cases a
    · exact Δ.holdsForGenericPath_isGoodPath (by norm_num) (by norm_num) hij.ne (hadm.pair hij.ne)
    · exact hG i j hij
    · exact F.holdsForGenericPath_isAuxLensPath hε hε' hε20 hr hS hc Δ hij
  -- the lens paths among them
  have hlens : ∀ {i j : Fin 4} (hij : i < j) {J : M.PathOn}, (∀ a, C a i j hij J) → ∀ N,
      F.IsAuxLensPath hε hε' hε8 hr hS hc (AdjoinRoot.root _ : Truncation N) i j hij.ne J :=
    fun {i j} hij {J} hJ N => by
    obtain ⟨hu₁, hu₂⟩ := auxValues_apply t (AdjoinRoot.root _ : Truncation N)
    refine hJ 2 _ ⟨N + 1, by rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]⟩
      ((hJ 0).weightedDiscEnds I rfl hadm
      (fun a => mem_offCurves_of_notMem
        (fun k e => F.auxPoints_notMem hε hε' hε8 hr a i (mem_iUnion.2 ⟨k, e⟩))
        fun k e => F.auxPoints_notMem hε hε' hε8 hr a j (mem_iUnion.2 ⟨k, e⟩))
      (0 : Fin 1) (F.auxPoints_base ε i j).1 (N := N) fun e he => ?_).finite
    rw [weight_eq_pow hu₂ hu₁, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_eq_zero]
    exact pow_dvd_pow _ he
  have hmeet : ∀ {a b : Fin 4}, a < b → F.squeezedTorus ε (auxMeetCoord a b) ∈
      F.auxMeets hε hε' a b := fun hab => (F.mem_auxMeets_iff hε hε' hε4 hr hab).2 (Or.inl rfl)
  -- the counts at the corners
  have : ConnectedSpace S := hS.connectedSpace
  obtain ⟨T₁⟩ := F.nonempty_topRegions hε hε' hε4 hr (σ := -1) (m := 0) (c := 3 / 10)
    (Or.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨T₂⟩ := F.nonempty_topRegions hε hε' hε4 hr (σ := 1) (m := 1) (c := 7 / 10)
    (Or.inr ⟨rfl, rfl, rfl⟩)
  obtain ⟨S₁⟩ := F.nonempty_auxTopRegions hε hε' hε20 hr (σ := -1) (c := 13 / 20)
    (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨S₂⟩ := F.nonempty_auxTopRegions hε hε' hε20 hr (σ := 1) (c := 7 / 20)
    (Or.inl ⟨rfl, rfl⟩)
  have hfred := fun {i j l : Fin 4} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) =>
    Δ.hasTriangleFredholm_and_index_complexStructurePath hp hp' hij hjl hil 1
  let x₁₂ : M.Generator 1 2 := ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩
  let x₂₃ : M.Generator 2 3 := ⟨F.topSecond ε, F.topSecond_mem hε hε'⟩
  let x₁₃ : M.Generator 1 3 := ⟨F.topThird, F.topThird_mem ε⟩
  let x₀₁ : M.Generator 0 1 := ⟨F.auxTopFirst ε, F.auxTopFirst_mem hε hε' hε4 hr⟩
  let x₀₃ : M.Generator 0 3 := ⟨F.auxTopThird ε, F.auxTopThird_mem hε hε' hε4 hr⟩
  have hcount : ∀ {σ : ℝ} {m : ℤ} {c : ℝ}, Surgery.IsCorner σ m c →
      ∀ T : F.TopRegions hε hε' σ m c, HasOddCountAt Δ 1 2 3 x₁₂.1 x₂₃.1 x₁₃.1
        {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T.K k} := fun hσmc T =>
    T.hasOddCountAt_auxQuadruple hε8 hσmc hS hc hadm hp hp' Δ
      (hfred (by decide) (by decide) (by decide)).1 (hfred (by decide) (by decide) (by decide)).2
  obtain ⟨O₁, hO₁, hcounts⟩ := exists_nhds_forall_odd_triangles Δ (i := 1) (j := 2) (l := 3)
    (by decide) (by decide) (by decide) x₁₂ x₂₃ x₁₃
    (fun k : Bool => if k then {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₂.K k}
      else {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₁.K k})
    (Bool.rec (hcount (Or.inl ⟨rfl, rfl, rfl⟩) T₁) (hcount (Or.inr ⟨rfl, rfl, rfl⟩) T₂))
  obtain ⟨O₂, hO₂, hmap⟩ := exists_nhds_forall_odd_triangles Δ (i := 0) (j := 1) (l := 3)
    (by decide) (by decide) (by decide) x₀₁ x₁₃ x₀₃
    (fun k : Bool => if k then (⋃ a, circleSet (F.auxFamilies hε hε' a))ᶜ ∩ (⋃ k, S₂.K k)ᶜ
      else (⋃ a, circleSet (F.auxFamilies hε hε' a))ᶜ ∩ (⋃ k, S₁.K k)ᶜ)
    (Bool.rec
      (S₁.hasOddCountAt hε20 hε8 hr (Or.inr ⟨rfl, rfl⟩) hS hc hp hp' Δ
        (hfred (by decide) (by decide) (by decide)).1
        (hfred (by decide) (by decide) (by decide)).2 (x := x₀₁) (y := x₁₃) (v := x₀₃) rfl rfl rfl)
      (S₂.hasOddCountAt hε20 hε8 hr (Or.inl ⟨rfl, rfl⟩) hS hc hp hp' Δ
        (hfred (by decide) (by decide) (by decide)).1
        (hfred (by decide) (by decide) (by decide)).2 (x := x₀₁) (y := x₁₃) (v := x₀₃) rfl rfl rfl))
  refine ⟨O₁ ∩ O₂, Filter.inter_mem hO₁ hO₂, ?_, ?_, ?_⟩
  · obtain ⟨U, hU, hd, hP⟩ :=
      (Δ.pairData 1 2 (by decide)).holdsForGenericPath_forall fun a => hC a 1 2 (by decide)
    exact ⟨U, hU, hd, fun J hJ _ y n => IsAuxLensPath.count_eq_zero
      (hlens (i := 1) (j := 2) (by decide) (hP J hJ))
      (hmeet (by decide)) (F.topFirst_eq_auxTuple ε) y n⟩
  · obtain ⟨U, hU, hd, hP⟩ :=
      (Δ.pairData 2 3 (by decide)).holdsForGenericPath_forall fun a => hC a 2 3 (by decide)
    exact ⟨U, hU, hd, fun J hJ _ y n => IsAuxLensPath.count_eq_zero
      (hlens (i := 2) (j := 3) (by decide) (hP J hJ))
      (hmeet (by decide)) (F.topSecond_eq_auxTuple ε) y n⟩
  refine ⟨fun i j J => ∀ hij : i < j, i ≠ 0 → ∀ a, C a i j hij J, fun i j hij => ?_, ?_⟩
  · by_cases hi : i = 0
    · exact HS.holdsForGenericPath_of_forall ((h.quadrupleData P₀).pairData i j hij.ne)
        fun J _ hne => absurd hi hne
    obtain ⟨U, hU, hd, hP⟩ :=
      (Δ.pairData i j hij.ne).holdsForGenericPath_forall fun a => hC a i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact absurd rfl hi
      | exact ⟨U, hU, hd, fun J hJ _ _ => hP J hJ⟩
  intro Jq hJq hJO hJp P hP
  obtain ⟨J', hJ'⟩ := HS.exists_paths Δ (Filter.inter_mem hO₁ hO₂) C hC
  set J : Fin 4 → Fin 4 → M.PathOn := fun i j => if i = 0 then J' i j else Jq i j with hJdef
  have hJC : ∀ i j (hij : i < j), J i j ∈ O₁ ∩ O₂ ∧
      (Δ.pairData i j hij.ne).IsPath (J i j) ∧
      ∀ a, C a i j hij (J i j) := fun i j hij => by
    by_cases hi : i = 0
    · rw [show J i j = J' i j from if_pos hi]
      exact hJ' i j hij
    · rw [show J i j = Jq i j from if_neg hi]
      exact ⟨hJO i j hij, hJp i j hij, hJq i j hij hij hi⟩
  have hJpath : ∀ i j (hij : i < j), (Δ.pairData i j hij.ne).IsPath (J i j) := fun i j hij =>
    (hJC i j hij).2.1
  obtain ⟨Fg, hFg, hQ⟩ := hGQ J fun i j hij => (hJC i j hij).2.2 1
  obtain ⟨j₀, hdata⟩ := Δ.exists_isNearlySymmetric
  have hfam : ∀ i j l, i < j → j < l → ∀ {P : M.FamilyOn → Prop},
      HoldsForGenericTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) P →
      HoldsForGenericTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) fun L => P L ∧ Fg i j l L ∧
          ∃ T, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
            Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T L := by
    intro i j l hij hjl P hP T hT
    obtain ⟨hex, U, hU, hd, hUP⟩ := holdsForGenericTriangleFamily_forall (hdata i j).1
      (hdata j l).1 (hJpath i j hij) (hJpath j l hjl) (hJpath i l (hij.trans hjl))
      (P := fun b : Bool => if b then P else Fg i j l)
      (by rintro (_ | _); exacts [hFg i j l hij hjl, hP]) T hT
    exact ⟨hex, U, hU, hd, fun L hL => ⟨hUP L hL true, hUP L hL false, T, L.2⟩⟩
  obtain ⟨L₁, ⟨hP₁, hL₁⟩, -, hodd⟩ := hcounts (J 1 2)
    (hJC 1 2 (by decide)).1.1 (J 2 3) (hJC 2 3 (by decide)).1.1 (J 1 3) (hJC 1 3 (by decide)).1.1
    (hJC 1 2 (by decide)).2.1 (hJC 2 3 (by decide)).2.1 (hJC 1 3 (by decide)).2.1 _
    (hfam 1 2 3 (by decide) (by decide) (P := P) hP)
  obtain ⟨L₂, ⟨-, hL₂⟩, -, hodd'⟩ := hmap (J 0 1)
    (hJC 0 1 (by decide)).1.2 (J 1 3) (hJC 1 3 (by decide)).1.2 (J 0 3) (hJC 0 3 (by decide)).1.2
    (hJC 0 1 (by decide)).2.1 (hJC 1 3 (by decide)).2.1 (hJC 0 3 (by decide)).2.1 _
    (hfam 0 1 3 (by decide) (by decide) (hFg 0 1 3 (by decide) (by decide)))
  obtain ⟨L₀, hL₀⟩ := HS.exists_families Δ hJpath (ι := Unit)
    (fun _ i j l L => Fg i j l L ∧ Fg i j l L ∧ ∃ T, IsTriangleFamily (range ∘ M.curve i)
      (range ∘ M.curve j) (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric
      (J i j) (J j l) (J i l) T L)
    fun _ i j l hij hjl => hfam i j l hij hjl (hFg i j l hij hjl)
  set L : Fin 4 → Fin 4 → Fin 4 → M.FamilyOn := fun i j l =>
    if i = 1 ∧ j = 2 ∧ l = 3 then L₁ else if i = 0 ∧ j = 1 ∧ l = 3 then L₂ else L₀ i j l
    with hLdef
  have hL : ∀ i j l, i < j → j < l → Fg i j l (L i j l) ∧
      ∃ T, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T (L i j l) := by
    intro i j l hij hjl
    simp only [hLdef]
    split_ifs with e₁ e₂
    · obtain ⟨rfl, rfl, rfl⟩ := e₁; exact hL₁
    · obtain ⟨rfl, rfl, rfl⟩ := e₂; exact hL₂
    · exact (hL₀ () i j l hij hjl).2
  have e₁ : L 1 2 3 = L₁ := rfl
  have e₂ : L 0 1 3 = L₂ := rfl
  have hLg := fun i j l hij hjl => (hL i j l hij hjl).1
  obtain ⟨D, hD, hD0⟩ := F.exists_indexCount hε hε' hε20 hr hS hc (a := 1) (b := 3) (by decide)
    (by decide) (hmeet (by decide))
    (top := ⟨F.topThird, F.topThird_mem_auxFamilies hε hε'⟩) (F.topThird_eq_auxTuple ε)
  refine ⟨L₁, hP₁, fun _ v n => ?_⟩
  rw [← e₁]
  refine h.isSmall.triangleLevelCount_tops_eq_zero hε20 hεr hadm I Δ
    (fun i j hij => (hJC i j hij).2.2 0) (fun i j l hij hjl => (hL i j l hij hjl).2)
    (hQ L L hLg hLg) (fun N a b hab => hlens hab (hJC a b hab).2.2 N)
    (T₁ := T₁) (T₂ := T₂) (e₁.symm ▸ hodd false) (e₁.symm ▸ hodd true) hD hD0
    ⟨F.auxTopFirst ε, F.auxTopFirst_mem hε hε' hε4 hr⟩ rfl
    (fun N hfin j hj p hp hinv => ?_) v n
  obtain ⟨Tab, hTab, hpair⟩ := hlens (i := 0) (j := 3) (by decide) (hJC 0 3 (by decide)).2.2 N
  have : Finite (Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3)) :=
    (M.pair 0 3 (by decide)).finite_generator
  let _ : Fintype (Gen (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 3)) := Fintype.ofFinite _
  rw [e₂] at hp hfin
  obtain ⟨T₀, hT₀⟩ := hL₂.2
  exact eq_top_of_coeff_labelledTriangles_mem hε20 hr hS hc Δ hT₀ _ (hodd' false) (hodd' true)
    (hfin _ _ _) hTab hpair hj p hp fun i z hz => hinv i z hz

end TriangleFrame

/-- **The tops of the small widths**, from the weighted inputs of the quadruples. -/
theorem Plus.hasPlusTops {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (I : MinusParity.SystemInputs) (hfacts : Plus.HasPlusTriangleFacts)
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    {t : ℕ} (F : TriangleFrame S t) : Plus.HasPlusTops F := fun hF hS Q K circ lo hi ch q hfar => by
  have : CompactSpace S := hS.compactSpace
  obtain ⟨ε₁, hε₁, haux⟩ := F.exists_isAuxSmall_of_farData hF hfar
  refine ⟨min ε₁ (min (1 / 32) (F.radius / 2)), lt_min hε₁ (lt_min (by norm_num)
    (by linarith [F.radius_pos])), fun ε hε hε' hlt h hc => ?_⟩
  simp only [lt_min_iff] at hlt
  obtain ⟨h1, h32, hεr⟩ := hlt
  have h' := haux ε hε hε' h1 h
  obtain ⟨P₀⟩ := nonempty_multiAnalyticData
    (TriangleFrame.auxPentagon h' hS hc)
  exact ⟨h'.quadrupleData P₀, h'.exists_plusTops (by linarith) hεr.le P₀ hp hp' I hfacts⟩

end FurtherProofs.DInvariant.FloerAnalysis.Surgery

end
