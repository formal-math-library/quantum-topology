/-
Marked bifold connections over cones with other charts.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.CornerBundle
import Canon.Lemmas.FurtherProofs.FoamMaps.UnionMarked
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FunctionCharts
import Canon.Lemmas.FurtherProofs.Orbifold.Partition

/-!
# Marked connections over cones with other charts

Two bifolds are the same off finitely many points, at which both are cones.  Then a marked
connection over the first one extends to an atlas of the second one, which has the charts of the
first one off these points, after a change of the connection near them.

## Main results

* `InstantonWeb.MarkedConnection.exists_isPart_corners`: the atlas and the marked connection.
-/

open scoped Manifold ContDiff
open Set Function FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A A' B : BifoldAtlas n I M S} {f : A.Index → B.Index}
  {O W : Set M}

/-- The connection over cones with other charts, in which the bundle is flat. -/
private theorem exists_isConnection_corners [LindelofSpace M] [T2Space M] {P : BifoldBundle A}
    {R : BifoldBundle B} (hf : A.IsPart B f O) (hd : ∀ i, B.domain (f i) ⊆ A.domain i)
    (hi : Injective f) (hO : IsOpen O) (hR : P.IsPart R f) {K : Set B.Index}
    (hK : IsConnectionIn R K 0) (hKO : ∀ p ∉ O, ∃ b ∈ K, ∃ x ∈ B.domain b, B.chart b x = p)
    {C : FrameOneForm A} (hC : P.IsConnection C) (hW : IsOpen W) (hWO : Oᶜ ⊆ W) :
    ∃ C', R.IsConnection C' ∧
      ∀ i, ∀ x ∈ B.domain (f i), A.chart i x ∉ W → C' (f i) x = C i x := by
  have h1 : IsConnectionIn R (range f) (extend f C 0) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩ μ
      rw [hi.extend_apply]
      exact (hC.1 i μ).mono (hd i)
    · rintro _ ⟨i, rfl⟩ x μ
      rw [hi.extend_apply]
      exact hC.2.2.1 i x μ
    · rintro _ _ U ψ r ⟨i, rfl⟩ ⟨j, rfl⟩ hψ hr hrf μ
      rw [hi.extend_apply, hi.extend_apply, hR]
      exact hC.2.2.2 i j U ψ (BifoldBundle.isLift_of_isPart hf hd hψ) r hr (hf.axes_eq i ▸ hrf) μ
  have h2 : IsOpen (⋃ b ∈ K, B.chart b '' B.domain b) :=
    isOpen_biUnion fun b _ => B.isOpen_image b _ (B.isOpen_domain b) subset_rfl
  obtain ⟨ρ, hρ, hs⟩ := exists_smoothPartition (I := 𝓘(ℝ, Coord n)) (X := Bifold B) isClosed_univ
    (fun b : Bool => cond b O (W ∩ ⋃ b ∈ K, B.chart b '' B.domain b))
    (Bool.rec (hW.inter h2) hO) fun p _ => mem_iUnion.2 <| by
      by_cases hp : (p : M) ∈ O
      · exact ⟨true, hp⟩
      · obtain ⟨b, hb, x, hx, e⟩ := hKO p hp
        exact ⟨false, hWO hp, mem_iUnion₂.2 ⟨b, hb, x, hx, e⟩⟩
  have h3 (m : M) : ∑ b : Bool, ρ b m = 1 :=
    (finsum_eq_sum_of_fintype _).symm.trans (ρ.sum_eq_one (mem_univ m))
  obtain ⟨C', hC', h4⟩ := exists_isConnection_of_charts (P := R)
    (K := fun b : Bool => cond b (range f) K) (B := fun b => cond b (extend f C 0) 0)
    (Bool.rec hK h1) (ρ := fun b => ρ b) (fun b => contDiffOn_comp_chart (hρ b)) h3 (by
      rintro (_ | _) m hm
      · obtain ⟨b, hb, x, hx, e⟩ := mem_iUnion₂.1 (hs false hm).2
        exact ⟨b, hb, x, hx, e⟩
      · have hmO : m ∈ O := hs true hm
        obtain ⟨i, x, hx, rfl⟩ := A.exists_chart m
        exact ⟨f i, ⟨i, rfl⟩, x, ((hf.domain_inter_eq i).ge ⟨hx, hmO⟩).1,
          congrFun (hf.chart_eq i) x⟩)
  refine ⟨C', hC', fun i x hx hxW => (h4 true (f i) ⟨i, rfl⟩ x hx ?_).trans
    (congrFun (hi.extend_apply C 0 i) x)⟩
  rintro (_ | _) hb
  · rw [hf.chart_eq]
    exact notMem_support.1 fun h => hxW (hs false (subset_tsupport _ h)).1
  · exact (hb rfl).elim

/-- **Marked connections extend over cones with other charts**, after a change near them. -/
theorem MarkedConnection.exists_isPart_corners [LindelofSpace M] [T2Space M] {U w : Set M}
    (c : MarkedConnection A U w) (hO : IsOpen O) (hOf : Oᶜ.Finite)
    (h : ∀ p ∈ O, A.IsIsoAt A' id p) (hA : ∀ p ∉ O, ∃ i, 0 ∈ A.domain i ∧ A.chart i 0 = p)
    (hA' : ∀ p ∉ O, ∃ j, 2 < (A'.axes j).card ∧ 0 ∈ A'.domain j ∧ A'.chart j 0 = p)
    (hW : IsOpen W) (hWO : Oᶜ ⊆ W) :
    ∃ (B : BifoldAtlas n I M S) (f : A.Index → B.Index) (c' : MarkedConnection B U w),
      A.IsPart B f O ∧ (∀ i, B.domain (f i) ⊆ A.chart i ⁻¹' O) ∧ B.HasLifts A' ∧ A'.HasLifts B ∧
        c.bundle.IsPart c'.bundle f ∧ c.spin.IsPart c'.spin f ∧
          ∀ i, ∀ x ∈ B.domain (f i), A.chart i x ∉ W → c'.form (f i) x = c.form i x := by
  have hS : Sᶜ ⊆ O := fun p hp => by_contra fun hpO => by
    obtain ⟨j, hj, hj0, rfl⟩ := hA' p hpO
    exact hp ((A'.chart_mem_iff j 0 hj0).2 (BifoldBundle.not_isFree_zero hj))
  obtain ⟨B, f, K, R, hi, hf, hfO, h1, h2, hR, hK, hKO⟩ :=
    c.bundle.exists_isPart_corners hO hOf h hA hA'
  have hd (i) : B.domain (f i) ⊆ A.domain i := fun x hx => ((hf.domain_inter_eq i).le
    ⟨hx, hfO i hx⟩).1
  obtain ⟨C, hC, hCc⟩ := exists_isConnection_corners hf hd hi hO hR hK hKO c.isConnection hW hWO
  obtain ⟨L, hL, -⟩ := SpinLift.exists_isPart hf hS hi hR c.spin
  exact ⟨B, f, ⟨R, C, hC, L, (hL.isMarking_iff hf hS hi hR).1 c.isMarking⟩, hf, hfO, h1, h2, hR, hL,
    hCc⟩

end InstantonWeb
