/-
Paths and families for which the product of the tops of a frame has two labels.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.HasTriangleFacts
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.PointEnds
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.TopCounts
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopCounts
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopCycles
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.CyclicCounts
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.FrameTops
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.LabelledEnds
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.LabelledSides

/-!
# Regular data with labels

For the quadruple of a frame for the surgery triangle there are regular paths and families with all
the usual ends, also for sums with a label, for which the first and the third top are top generators
and the product of the first two tops is the third one with two labels.

## Main results

* `FurtherProofs.OpenBook.exists_labelledData`: the statement above.
-/

open Function Set FloerAnalysis FloerAnalysis.Weighted FloerAnalysis.Degeneration HeegaardFloer
open HeegaardFloer.CurveFamily Manifold3 FloerTheory.RectangleSigns
open FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame
open scoped Manifold Matrix ENNReal Topology

noncomputable section

namespace FurtherProofs.OpenBook

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : TriangleFrame S t} {ε : ℝ}
  [RiemannSurface S] [Nonempty S] {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {hε : 0 < ε} {hε' : ε ≤ 1} (h : F.IsSmall Q K circ lo hi ch q hε hε') (hε16 : ε < 1 / 16)
  (hεr : ε ≤ F.radius / 2) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)

include hε16 in
/-- The labelled points are off all circles. -/
theorem labelPoints_notMem (k : Fin 3) (a : Fin 4) :
    labelPoints F ε k ∉ circleSet ((F.quadruple h hS hc).curve a) := by
  have : CompactSpace S := hS.compactSpace
  obtain ⟨n₀, n₁, n₂, n₃⟩ := h.base_notMem
  have hm := fun b => meridianPoint_notMem F hε hε' (by linarith) h.le_radius b
  fin_cases k <;> fin_cases a
  exacts [n₀, n₁, n₂, n₃, (hm true).1, (hm true).2 1, (hm true).2 2, (hm true).2 3, (hm false).1,
    (hm false).2 1, (hm false).2 2, (hm false).2 3]

include hε16 in
/-- **The triangles at the tops** of each corner are odd in number. -/
theorem hasOddCountAt_tops (hadm : (F.quadruple h hS hc).IsAdmissible)
    (Δ : MultiAnalyticData (F.quadruple h hS hc)) {σ : ℝ} {m : ℤ} {c : ℝ}
    (T : F.TopRegions hε hε' σ m c) (hσmc : IsCorner σ m c) :
    HasOddCountAt Δ 1 2 3 (F.topFirst ε) (F.topSecond ε) F.topThird
      {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T.K k} := by
  have : CompactSpace S := hS.compactSpace
  have : ConnectedSpace S := hS.connectedSpace
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hε4 : ε < 1 / 4 := by linarith
  have hfr := Δ.hasTriangleFredholm_and_index_complexStructurePath (i := 1) (j := 2) (l := 3)
    (p := 3) (by norm_num) (by norm_num) (by decide) (by decide) (by decide) 1
  refine T.hasOddCountAt (v := ⟨F.topThird, F.topThird_mem ε⟩) h hε4 hσmc hS hc hadm (p := 3)
    (by norm_num) (by norm_num) Δ hfr.1 hfr.2 rfl
    (D := {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T.K k})
    ⟨notMem_upperSet_iff.2 h.base_notMem.2, T.base_notMem hε4 h.le_radius hσmc⟩
    (fun x hx => ?_) (fun x hx => ⟨fun e => hx.1 (Or.inl (Or.inl e)),
      fun e => hx.1 (Or.inl (Or.inr e)), fun e => hx.1 (Or.inr e)⟩) fun x hx => hx.2
  refine closure_mono (fun y hy => ?_) ((F.quadruple h hS hc).dense_compl_curves
    |>.open_subset_closure_inter T.toEdgeRegions.isClosed_iUnion.isOpen_compl hx)
  exact ⟨fun e => hy.2 (e.elim (fun e => e.elim
    (fun e => mem_iUnion.2 ⟨1, e⟩) fun e => mem_iUnion.2 ⟨2, e⟩)
    fun e => mem_iUnion.2 ⟨3, e⟩), fun k hk => hy.1 (mem_iUnion.2 ⟨k, hk⟩)⟩

/-- A weight at the basepoint that vanishes has no label. -/
theorem weight_labelValue_eq_zero {e : Fin 3 →₀ ℕ}
    (h0 : weight ![(AdjoinRoot.root _ : Truncation 0), 1, 1] e = 0) : weight labelValue e = 0 := by
  refine weight_labelledValue_eq_zero _ _ ?_
  have hn : e 0 ≠ 0 := fun h => by
    rw [weight, Fin.prod_univ_three, h] at h0
    have : Nontrivial (Truncation 0) := AdjoinRoot.nontrivial _ (by simp)
    simp at h0
  rw [weight, Fin.prod_univ_three]
  simp [hn]

/-- Generic conditions on the pairs of three of four families are conditions on all pairs. -/
theorem exists_generic_pairs {M : MultiDiagram 4} (Δ : MultiAnalyticData M)
    {P₁ P₂ P₃ : M.PathOn → Prop}
    (h₁ : (Δ.pairData 1 2 (by decide)).HoldsForGenericPath P₁)
    (h₂ : (Δ.pairData 2 3 (by decide)).HoldsForGenericPath P₂)
    (h₃ : (Δ.pairData 1 3 (by decide)).HoldsForGenericPath P₃) :
    ∃ R : ∀ i j : Fin 4, i < j → M.PathOn → Prop,
      (∀ i j hij, (Δ.pairData i j hij.ne).HoldsForGenericPath (R i j hij)) ∧
      (∀ J, R 1 2 (by decide) J → P₁ J) ∧ (∀ J, R 2 3 (by decide) J → P₂ J) ∧
      ∀ J, R 1 3 (by decide) J → P₃ J := by
  refine ⟨fun i j hij J => (i = 1 ∧ j = 2 → P₁ J) ∧ (i = 2 ∧ j = 3 → P₂ J) ∧ (i = 1 ∧ j = 3 → P₃ J),
    fun i j hij => ?_, fun J hJ => hJ.1 ⟨rfl, rfl⟩, fun J hJ => hJ.2.1 ⟨rfl, rfl⟩,
    fun J hJ => hJ.2.2 ⟨rfl, rfl⟩⟩
  by_cases e₁ : i = 1 ∧ j = 2
  · obtain ⟨rfl, rfl⟩ := e₁
    exact h₁.imp fun G h => ⟨h.1, h.2.1, fun J hJ => ⟨fun _ => h.2.2 J hJ,
      fun e => absurd e (by decide), fun e => absurd e (by decide)⟩⟩
  by_cases e₂ : i = 2 ∧ j = 3
  · obtain ⟨rfl, rfl⟩ := e₂
    exact h₂.imp fun G h => ⟨h.1, h.2.1, fun J hJ => ⟨fun e => absurd e (by decide),
      fun _ => h.2.2 J hJ, fun e => absurd e (by decide)⟩⟩
  by_cases e₃ : i = 1 ∧ j = 3
  · obtain ⟨rfl, rfl⟩ := e₃
    exact h₃.imp fun G h => ⟨h.1, h.2.1, fun J hJ => ⟨fun e => absurd e (by decide),
      fun e => absurd e (by decide), fun _ => h.2.2 J hJ⟩⟩
  exact HS.holdsForGenericPath_of_forall _ fun J =>
    ⟨fun e => absurd e e₁, fun e => absurd e e₂, fun e => absurd e e₃⟩

open scoped Classical in
include hε16 hεr in
/-- **Paths and families with all labelled ends**, for which the tops are cycles whose product has
two labels. -/
theorem exists_labelledData [Fact ((1 : ℝ≥0∞) ≤ 3)] (hadm : (F.quadruple h hS hc).IsAdmissible)
    (Δ : MultiAnalyticData (F.quadruple h hS hc)) :
    ∃ (J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x)
      (L : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x)
      (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x),
      (∀ i j (hij : i < j), Δ.IsGoodPath 3 i j hij.ne (J i j)) ∧
      (∀ i j l, i < j → j < l → Δ.IsRegularFamily 3 J i j l (L i j l) ∧
        TriangleEnds labelValue (F.families hε hε' i) (F.families hε hε' j)
          (F.families hε hε' l) (labelPoints F ε) (J i j) (J j l) (J i l) (L i j l)) ∧
      RectangleEnds labelValue F.lower F.meridianSystem (F.middleSystem hε hε')
        (F.longitudeSystem ε) (labelPoints F ε) (J 0 1) (J 1 2) (J 2 3) (J 0 3) (L 0 1 2)
        (L 0 2 3) (L 1 2 3) (L 0 1 3) Jr ∧
      IsTopGenerator (range ∘ F.meridianSystem) (range ∘ F.middleSystem hε hε') F.base (J 1 2)
        (Finsupp.single (h.topFirst hS hc, ⟨0, mem_Iic.2 le_rfl⟩) 1) ∧
      IsTopGenerator (range ∘ F.meridianSystem) (range ∘ F.longitudeSystem ε) F.base (J 1 3)
        (Finsupp.single (⟨F.topThird, F.topThird_mem ε⟩, ⟨0, mem_Iic.2 le_rfl⟩) 1) ∧
      (∀ y, discSum labelValue F.meridianSystem (F.middleSystem hε hε') (labelPoints F ε) (J 1 2)
        (h.topFirst hS hc) y = 0) ∧
      (∀ z, discSum labelValue (F.middleSystem hε hε') (F.longitudeSystem ε) (labelPoints F ε)
        (J 2 3) (h.topSecond hS hc) z = 0) ∧
      ∀ v, triangleSum labelValue F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
        (labelPoints F ε) (L 1 2 3) (h.topFirst hS hc) (h.topSecond hS hc) v =
          if v = ⟨F.topThird, F.topThird_mem ε⟩ then
            AddMonoidAlgebra.single 0 1 + AddMonoidAlgebra.single 1 1 else 0 := by
  have : CompactSpace S := hS.compactSpace
  have : ConnectedSpace S := hS.connectedSpace
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hε4 : ε < 1 / 4 := by linarith
  obtain ⟨T₁⟩ := F.nonempty_topRegions hε hε' hε4 h.le_radius (σ := -1) (m := 0) (c := 3 / 10)
    (Or.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨T₂⟩ := F.nonempty_topRegions hε hε' hε4 h.le_radius (σ := 1) (m := 1) (c := 7 / 10)
    (Or.inr ⟨rfl, rfl, rfl⟩)
  obtain ⟨O, hO, hcounts⟩ := exists_nhds_forall_odd_triangles Δ (i := 1) (j := 2) (l := 3)
    (by decide) (by decide) (by decide) (h.topFirst hS hc) (h.topSecond hS hc)
    ⟨F.topThird, F.topThird_mem ε⟩
    (fun k : Bool => if k then {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₂.K k}
      else {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₁.K k})
    (Bool.rec (hasOddCountAt_tops h hε16 hS hc hadm Δ T₁ (Or.inl ⟨rfl, rfl, rfl⟩))
      (hasOddCountAt_tops h hε16 hS hc hadm Δ T₂ (Or.inr ⟨rfl, rfl, rfl⟩)))
  obtain ⟨G, hG, hfacts⟩ := Plus.hasPlusTriangleFacts _ Δ rfl hadm
  obtain ⟨R, hR, hR₁, hR₂, hR₃⟩ := exists_generic_pairs Δ
    (holdsForGenericPath_isTopGenerator_topFirst h hε16 hεr hS hc hadm Δ (0 : Fin 1))
    (holdsForGenericPath_count_topSecond h hε16 hεr hS hc Δ (0 : Fin 1))
    (holdsForGenericPath_isTopGenerator_topThird h hε16 hS hc hadm Δ (0 : Fin 1))
  obtain ⟨J, hJ⟩ := HS.exists_paths Δ hO (ι := Option Bool)
    (fun a i j hij P => a.elim (G i j P) fun b => if b then Δ.IsGoodPath 3 i j hij.ne P
      else R i j hij P) fun a i j hij => by
    obtain _ | _ | _ := a
    exacts [hG i j hij, hR i j hij,
      Δ.holdsForGenericPath_isGoodPath hp hp' hij.ne (hadm.pair hij.ne)]
  have hJg : ∀ i j (hij : i < j), Δ.IsGoodPath 3 i j hij.ne (J i j) := fun i j hij =>
    (hJ i j hij).2.2 (some true)
  obtain ⟨Fg, hFg, hQ⟩ := hfacts J fun i j hij => (hJ i j hij).2.2 none
  obtain ⟨j₀, hdata⟩ := Δ.exists_isNearlySymmetric
  have hfam : ∀ i j l (hij : i < j) (hjl : j < l),
      HoldsForGenericTriangleFamily (range ∘ (F.quadruple h hS hc).curve i)
        (range ∘ (F.quadruple h hS hc).curve j) (range ∘ (F.quadruple h hS hc).curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l)
        fun L => ∀ b : Bool, if b then Δ.IsRegularFamily 3 J i j l L else Fg i j l L :=
    fun i j l hij hjl => holdsForGenericTriangleFamily_forall (hdata i j).1 (hdata j l).1
      (hJg i j hij).path (hJg j l hjl).path (hJg i l (hij.trans hjl)).path
      (Bool.rec (hFg i j l hij hjl) (FloerNaturality.holdsForGenericTriangleFamily_isRegularFamily
        hij.ne hjl.ne (hij.trans hjl).ne hp hp' (hJg i j hij).path (hJg j l hjl).path
        (hJg i l (hij.trans hjl)).path))
  obtain ⟨L₁, hL₁, ⟨τ, hτ⟩, hodd⟩ := hcounts (J 1 2) (hJ 1 2 (by decide)).1 (J 2 3)
    (hJ 2 3 (by decide)).1 (J 1 3) (hJ 1 3 (by decide)).1 (hJg 1 2 (by decide)).path
    (hJg 2 3 (by decide)).path (hJg 1 3 (by decide)).path _ (hfam 1 2 3 (by decide) (by decide))
  obtain ⟨L₀, hL₀⟩ := HS.exists_families Δ (fun i j hij => (hJg i j hij).path) (ι := Unit)
    (fun _ i j l L => ∀ b : Bool, if b then Δ.IsRegularFamily 3 J i j l L else Fg i j l L)
    fun _ => hfam
  set L : Fin 4 → Fin 4 → Fin 4 → (F.quadruple h hS hc).FamilyOn := fun i j l =>
    if i = 1 ∧ j = 2 ∧ l = 3 then L₁ else L₀ i j l with hLdef
  have hL : ∀ i j l, i < j → j < l → ∀ b : Bool,
      if b then Δ.IsRegularFamily 3 J i j l (L i j l) else Fg i j l (L i j l) := by
    intro i j l hij hjl
    simp only [hLdef]
    split_ifs with e
    · obtain ⟨rfl, rfl, rfl⟩ := e
      exact hL₁
    · exact hL₀ () i j l hij hjl
  have hplus : Plus.PlusFacts _ J L := hQ L L (fun i j l hij hjl => hL i j l hij hjl false)
    fun i j l hij hjl => hL i j l hij hjl false
  obtain ⟨Jr, hJr⟩ := hplus.exists_pointEnds (Δ := Δ) (w := (labelPoints F ε : Fin 3 → S))
    MinusParity.systemInputs rfl hadm hJg (fun i j l hij hjl => (hL i j l hij hjl true).2.imp
      fun _ h => h.2) (fun k a c e => labelPoints_notMem h hε16 hS hc k a (mem_iUnion.2 ⟨c, e⟩))
    (k₀ := 0) (0 : Fin 1) rfl 0
  obtain ⟨-, htri, hrec⟩ := hJr ![AdjoinRoot.root _, 1, 1] rfl fun k hk => by
    fin_cases k
    exacts [absurd rfl hk, rfl, rfl]
  have hends := (htri 1 2 3 (by decide) (by decide)).of_values (u' := labelValue)
    fun _ => weight_labelValue_eq_zero
  have hfam := fun i => (F.quadruple h hS hc).isCurveFamily_curve i
  refine ⟨J, L, Jr, hJg, fun i j l hij hjl => ⟨hL i j l hij hjl true,
      (htri i j l hij hjl).of_values fun _ => weight_labelValue_eq_zero⟩,
    hrec.of_values fun _ => weight_labelValue_eq_zero,
    (hR₁ _ ((hJ 1 2 (by decide)).2.2 (some false))).2 (hJg 1 2 (by decide)).toIsRegularPath,
    (hR₃ _ ((hJ 1 3 (by decide)).2.2 (some false))).2 (hJg 1 3 (by decide)).toIsRegularPath,
    fun y => ?_, fun z => ?_, fun v => ?_⟩
  · obtain ⟨Z, hZ, hZ', hw₁, hw₂⟩ := exists_isPreconnected_first F hε hε' h.lt_half h.le_radius
    refine (discSum_eq_single_of_isPreconnected (hfam 1) (hfam 2) (h.crosses 1 2 (by decide))
      (fun i => mem_offCurves_of_notMem (fun k => (hends.off i k).1) fun k => (hends.off i k).2.1)
      (hends.finite_ab _ y) (hends.nonneg_ab _ y) hZ hZ' hw₁ hw₂).trans
        ((congrArg (AddMonoidAlgebra.single 0) ?_).trans (AddMonoidAlgebra.single_zero 0))
    exact (hR₁ _ ((hJ 1 2 (by decide)).2.2 (some false))).1 y 0
  · obtain ⟨Z, hZ, hZ', hw₁, hw₂⟩ := exists_isPreconnected_last F hε hε' h.lt_half h.le_radius
    refine (discSum_eq_single_of_isPreconnected (hfam 2) (hfam 3) (h.crosses 2 3 (by decide))
      (fun i => mem_offCurves_of_notMem (fun k => (hends.off i k).2.1) fun k => (hends.off i k).2.2)
      (hends.finite_bc _ z) (hends.nonneg_bc _ z) hZ
      (hZ'.trans (compl_subset_compl.2 (union_subset_union_left _ subset_union_right))) hw₁
        hw₂).trans
      ((congrArg (AddMonoidAlgebra.single 0) ?_).trans (AddMonoidAlgebra.single_zero 0))
    exact hR₂ _ ((hJ 2 3 (by decide)).2.2 (some false)) z
  refine triangleSum_tops h hε16 hεr hS hc hends (x := h.topFirst hS hc) rfl
    (y := h.topSecond hS hc) rfl (z := ⟨F.topThird, F.topThird_mem ε⟩) rfl (fun v s => ?_)
    (hodd false) (hodd true) v
  obtain ⟨f, hf, hnn, hm⟩ := HS.exists_nonneg_domain_of_mem_triangleModuli Δ hτ s.2.2
  exact ⟨f, hf, fun p hp => hnn p ⟨⟨trivial, fun e => hp (Or.inl e)⟩, fun e => hp (Or.inr e)⟩,
    fun p hp => hm p (notMem_upperSet_iff.1 hp).1 (notMem_upperSet_iff.1 hp).2.1
      (notMem_upperSet_iff.1 hp).2.2⟩

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
