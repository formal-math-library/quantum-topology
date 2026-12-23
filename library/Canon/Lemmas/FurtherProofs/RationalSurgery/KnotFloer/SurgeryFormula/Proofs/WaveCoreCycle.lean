/-
The tuples of tops of a family of waves and the cores are cycles of the minus complex.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.Grid.MinusEntries
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.SquareZeroPath
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.LensCounts
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.WaveCoreFlat

/-!
# The cycle of a family of waves and the cores

In the pair of a family of waves with a fractional curve and the cores the index less twice the
multiplicity at a basepoint is the change of the number of lower crossings at the tunnels.  So at
regular paths the discs of index one are finitely many when the pair is admissible, and for
generic such paths a generator through all tops is a cycle of the minus complex: the coefficients
of its differential are those of its weighted disc sums, which the lenses cancel in pairs.

## Main definitions

* `KnotFloer.SurgeryFormula.IsFractionalSystem.coreDiagram`: the pair about the basepoint `w`.

## Main results

* `KnotFloer.SurgeryFormula.IsFractionalSystem.exists_degree_wave_core`: the grading.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.finite_discs_wave_core`: finitely many discs.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.holdsForGenericPath_cycle_wave_core`: the cycle.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (wave abs_wave_le topPoint)
open FurtherProofs.RationalSurgery.FloerAnalysis.Isotopy.LensTable (IsLensPair lowerCount)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsFractionalSystem

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S}
  (D : IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b η L γ) {v : ℝ × ℝ}
  (hv : |v.1| + |v.2| ≤ 1 / 4) (hv0 : v ≠ 0)
  (hpre : IsPreconnected (circleSet (waveFamily F v γ))ᶜ) (hwγ : F.wPoint ∉ range γ)

include D hv hv0 hpre hwγ

omit [TopologicalSpace Y] [ChartedSpace E3 Y] [RiemannSurface S] [Nonempty S] D hv0 hpre in
/-- The basepoint is a marked point of the pair. -/
theorem wPoint_mem_tunnelOutside : F.wPoint ∈ tunnelOutside F (waveFamily F v γ) F.core := by
  have hw : |(-(1 / 4) : ℝ)| < 1 := by norm_num
  refine ⟨?_, fun j hj p hp e => hj (F.band_disjoint j F.μ _ _
    (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith) hw e)⟩
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
  refine ⟨fun l h => ?_, fun l h => F.notMem_core hw (by norm_num) (mem_iUnion.2 ⟨l, h⟩)⟩
  rcases eq_or_ne l F.μ with rfl | hl
  · exact hwγ (by simpa [waveFamily_self] using h)
  · obtain ⟨u, hu⟩ := h
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [waveFamily_exp v γ hl] at hu
    exact hl (F.band_disjoint l F.μ _ _
      ((abs_wave_le v s).trans_lt (hv.trans_lt (by norm_num))) hw hu)

/-- The diagram of the family and the cores about the basepoint `w`. -/
def coreDiagram : PointedDiagram where
  genus := t + 1
  k := 1
  d := t + 1
  d_add_one := rfl
  d_pos := Nat.succ_pos t
  Surface := S
  isOfType := F.isOfType
  lower := waveFamily F v γ
  upper := F.core
  w := fun _ => F.wPoint
  lower_isSmoothEmbedding :=
    isSmoothEmbedding_waveFamily (hv.trans_lt (by norm_num)) D.curve.isSmoothEmbedding
  upper_isSmoothEmbedding := F.isSmoothEmbedding_core
  lower_disjoint := (D.isMovePair_wave_core hv hv0 hpre).isCurveFamily.disjoint
  upper_disjoint := F.isCurveFamily_core.disjoint
  transverse := fun i j s u e =>
    (show Crosses (waveFamily F v γ) F.core by
      simpa only [waveFamily_core] using (D.isMovePair_wave_core hv hv0 hpre).crosses_families)
      i j s u e
  w_injective := fun _ _ _ => Subsingleton.elim _ _
  w_notMem := fun _ h => h.elim
    (fun h => (wPoint_mem_tunnelOutside hv hwγ).1 (Or.inl h))
    fun h => (wPoint_mem_tunnelOutside hv hwγ).1 (Or.inr h)
  lower_component := fun _ hx => existsUnique_of_exists_of_unique
    ⟨0, hpre.subset_connectedComponentIn hx subset_rfl
      fun e => (wPoint_mem_tunnelOutside hv hwγ).1 (Or.inl e)⟩
    fun _ _ _ _ => Subsingleton.elim _ _
  upper_component := fun _ hx => existsUnique_of_exists_of_unique
    ⟨0, F.core_isPreconnected.subset_connectedComponentIn hx subset_rfl
      fun e => (wPoint_mem_tunnelOutside hv hwγ).1 (Or.inr e)⟩
    fun _ _ _ _ => Subsingleton.elim _ _

variable (hε : 0 < ε) (hεη : |b - F.s₀| + ε * q ≤ η / 2) (hι : Topology.IsEmbedding ι)

include hε hεη hι

/-- **The grading.**  Some height on the generators, zero exactly at those through all tops,
changes along a class by the index less twice the multiplicity at the basepoint. -/
theorem exists_degree_wave_core :
    ∃ Dg : Gen (waveFamily F v γ) F.core → ℕ,
      (∀ z, (∀ k, k ≠ F.μ → topPoint F.band v 0 k ∈ SymmetricProductSpace.points z.1) → Dg z = 0) ∧
      ∀ x y (φ : WhitneyClass (torus (range ∘ waveFamily F v γ)) (torus (range ∘ F.core)) x.1 y.1)
        (μ m : ℤ), IsMaslovIndex (range ∘ waveFamily F v γ) (range ∘ F.core) φ μ →
        IsClassMultiplicity (range ∘ waveFamily F v γ) (range ∘ F.core) F.wPoint φ m →
        μ - 2 * m = (Dg y : ℤ) - Dg x := by
  classical
  have := F.isOfType.compactSpace
  have hP := D.isMovePair_wave_core hv hv0 hpre
  have hW : IsWavePair F ((2 : ℝ) • v) ((2 : ℝ) • (0 : ℝ × ℝ)) (waveFamily F v γ) F.core := by
    simpa only [waveFamily_core] using hP.isWavePair
  obtain ⟨Tb, hT⟩ := hW.exists_table
  have hne : ∀ c ∉ range (Sum.inl : Tunnel F × Bool → _), ∀ j, Tb.quarter c j = none := by
    rintro (c | p) hc j
    exacts [absurd ⟨c, rfl⟩ hc, hT.quarter_meet p j]
  have hchoice := fun z : Gen (waveFamily F v γ) F.core => hT.choice hP.isCurveFamily z.2
  have hw := wPoint_mem_tunnelOutside hv hwγ
  refine ⟨fun z => lowerCount Tb Sum.inl z.1, fun z hz => ?_, fun x y φ μ m hμ hm => ?_⟩
  · refine Finset.sum_eq_zero fun i _ => ?_
    have h2 := (hchoice z).2 i
    have h3 := Multiset.count_pos.2 (hz i.1 i.2)
    rw [← IsMovePair.topPoint_tunnelBand v 0 i.1, ← hT.crossing_top i] at h3
    omega
  · obtain ⟨f, hf⟩ := exists_isDomain φ
    have hfm : f F.wPoint = m := ((hf F.wPoint hw.1 m).1 hm).symm
    have key := Isotopy.LensTable.maslovIndex_eq_lowerCount
      (D := D.coreDiagram hv hv0 hpre hwγ) (T := Tb) Sum.inl_injective hT.quarter hne rfl
      (x := x) (y := y) (hchoice x) (hchoice y) hμ hf (n := m) fun p hp =>
        (D.wave_core_flat hv hv0 hpre hε hεη hι hf hp hw).trans hfm
    exact (congrArg (fun k => k - 2 * m) key).trans (add_sub_cancel_right _ _)

omit D hε hεη hι hv hv0 hpre hwγ in
/-- A height that changes as the grading gives the degree for one basepoint. -/
private theorem neg_sub_neg_eq {Dg : Gen (waveFamily F v γ) F.core → ℕ}
    (hDg : ∀ x y (φ : WhitneyClass (torus (range ∘ waveFamily F v γ)) (torus (range ∘ F.core))
        x.1 y.1) (μ m : ℤ), IsMaslovIndex (range ∘ waveFamily F v γ) (range ∘ F.core) φ μ →
      IsClassMultiplicity (range ∘ waveFamily F v γ) (range ∘ F.core) F.wPoint φ m →
        μ - 2 * m = (Dg y : ℤ) - Dg x) (x y : Gen (waveFamily F v γ) F.core)
    (φ : WhitneyClass (torus (range ∘ waveFamily F v γ)) (torus (range ∘ F.core)) x.1 y.1) (μ : ℤ)
    (nw : Fin 1 → ℤ) (hμ : IsMaslovIndex (range ∘ waveFamily F v γ) (range ∘ F.core) φ μ)
    (hn : ∀ i, IsClassMultiplicity (range ∘ waveFamily F v γ) (range ∘ F.core)
      ((fun _ : Fin 1 => F.wPoint) i) φ (nw i)) :
    -(Dg x : ℤ) - -(Dg y : ℤ) = maslovDifference μ nw := by
  rw [maslovDifference, Fin.sum_univ_one, hDg x y φ μ (nw 0) hμ (hn 0)]
  ring

variable (A : AnalyticData (D.coreDiagram hv hv0 hpre hwγ)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : 2 < p) (hp' : p ≠ ⊤) (hadm : (D.coreDiagram hv hv0 hpre hwγ).IsAdmissible)
  {J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}

include A hp hp' hadm

/-- **Finitely many discs of index one** at a regular path when the pair is admissible. -/
theorem finite_discs_wave_core (hJ : A.IsPath J)
    (hreg : (D.coreDiagram hv hv0 hpre hwγ).IsMinusRegular p J)
    (x y : Gen (waveFamily F v γ) F.core) :
    Finite (Degeneration.Disc (waveFamily F v γ) F.core J x y) := by
  obtain ⟨Dg, -, hDg⟩ := D.exists_degree_wave_core hv hv0 hpre hwγ hε hεη hι
  refine A.finite_indexOneDiscs_of_sum hp hp' hJ hreg hadm (M := fun z => -(Dg z : ℤ))
    (fun x y φ μ nw hμ hn => neg_sub_neg_eq hDg x y φ μ nw hμ hn) x y

/-- **The generators through all tops are cycles** of the minus complex at generic regular
paths. -/
theorem holdsForGenericPath_cycle_wave_core :
    A.HoldsForGenericPath fun (J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) =>
      A.IsPath J →
      (D.coreDiagram hv hv0 hpre hwγ).IsMinusRegular p J →
      ∀ θ : Gen (waveFamily F v γ) F.core,
        (∀ k, k ≠ F.μ → topPoint F.band v 0 k ∈ SymmetricProductSpace.points θ.1) →
        minusDifferential (range ∘ waveFamily F v γ) (range ∘ F.core) (fun _ : Fin 1 => F.wPoint) J
          (Finsupp.single θ 1) = 0 := by
  classical
  have := F.isOfType.compactSpace
  have hP := D.isMovePair_wave_core hv hv0 hpre
  have hW : IsWavePair F ((2 : ℝ) • v) ((2 : ℝ) • (0 : ℝ × ℝ)) (waveFamily F v γ) F.core := by
    simpa only [waveFamily_core] using hP.isWavePair
  obtain ⟨Tb, hT⟩ := hW.exists_table
  have hw := wPoint_mem_tunnelOutside hv hwγ
  have hne : ∀ c ∉ range (Sum.inl : Tunnel F × Bool →
      (Tunnel F × Bool) ⊕ ↥(range (waveFamily F v γ F.μ) ∩ range (F.core F.μ))),
      ∀ r, Tb.quarter c r = none := by
    rintro (c | c) hc r
    exacts [absurd (mem_range_self c) hc, hT.quarter_meet c r]
  obtain ⟨G, hG, hd, hodd⟩ := Isotopy.LensTable.holdsForGenericPath_oddLenses_of_flat
    (D := D.coreDiagram hv hv0 hpre hwγ) (T := Tb)
    Sum.inl_injective hT.quarter hne rfl (by rintro _ ⟨r, rfl⟩; exact hw)
    (fun x y ψ f hf h0 u hu =>
      (D.wave_core_flat hv hv0 hpre hε hεη hι hf hu hw).trans (h0 (0 : Fin 1)))
    (fun x => hT.choice hP.isCurveFamily x.2)
    (fun h => Nat.succ_le_succ (show 1 ≤ t by
      obtain ⟨⟨r, hr⟩⟩ := h
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · exact absurd (Fin.ext (by omega)) hr
      · exact ht))
    hT.closed A
  refine ⟨G, hG, hd, fun J hJ hpath hreg θ hθ => ?_⟩
  obtain ⟨Dg, -, hDg⟩ := D.exists_degree_wave_core hv hv0 hpre hwγ hε hεη hι
  have : Finite ↥(torus (range ∘ waveFamily F v γ) ∩ torus (range ∘ F.core)) :=
    (D.coreDiagram hv hv0 hpre hwγ).finite_generator
  let J₀ : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x := J.1
  refine Finsupp.ext fun y => MvPolynomial.ext _ _ fun n => ?_
  rw [Finsupp.zero_apply, MvPolynomial.coeff_zero]
  have hpair : IsLensPair (D := D.coreDiagram hv hv0 hpre hwγ) Tb Sum.inl (truncValue (n 0))
      (fun _ : Fin 1 => F.wPoint) 0 J₀ :=
    { injective := Sum.inl_injective
      quarter := hT.quarter
      quarter_other := hne
      k_eq := rfl
      choice := fun x => hT.choice hP.isCurveFamily x.2
      flat := fun x y ψ f hf u hu => D.wave_core_flat hv hv0 hpre hε hεη hι hf hu hw
      base_mem := hw
      off := fun _ => hw.1
      nilpotent := ⟨n 0 + 1, by
        rw [truncValue, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]⟩
      value_one := fun k hk => absurd (Subsingleton.elim k 0) hk
      finite := fun x y => by
        have := D.finite_discs_wave_core hv hv0 hpre hwγ hε hεη hι A hp hp' hadm hpath hreg x y
        exact @Set.toFinite _ _ (@Subtype.finite _ this _)
      nonneg := fun x y u f hf w hw => by
        obtain ⟨V, hV, -⟩ := u.2.2
        exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData J.2.1
          hV hw ((hf w hw _).2 rfl)
      odd := hodd J hJ }
  have hlower : lowerCount Tb Sum.inl θ.1 = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h2 := (hT.choice hP.isCurveFamily θ.2).2 i
    have h3 := Multiset.count_pos.2 (hθ i.1 i.2)
    rw [← IsMovePair.topPoint_tunnelBand v 0 i.1, ← hT.crossing_top i] at h3
    omega
  have hsum : Weighted.truncCoeff (n 0) (n 0) (discSum (truncValue (n 0)) (waveFamily F v γ) F.core
      (fun _ : Fin 1 => F.wPoint) J₀ θ y) = 0 :=
    (congrArg _ (hpair.discSum_eq_zero (top := θ) hlower y)).trans (map_zero _)
  rw [Weighted.truncCoeff_discSum hP.isCurveFamily F.isCurveFamily_core
    (D.coreDiagram hv hv0 hpre hwγ).crosses hw.1 le_rfl (hpair.finite θ y)
    (fun u k hk => by
      obtain ⟨V, hV, -⟩ := u.2.2
      exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData J.2.1 hV hw.1 hk)] at hsum
  refine (Grid.coeff_minusDifferential (J := J₀) (M := fun z => -(Dg z : ℤ))
    (neg_sub_neg_eq hDg) θ y n).trans (Eq.trans ?_ hsum)
  rw [DiscLevels.count, levelCount, if_neg (by omega)]
  simp only [Fin.forall_fin_one]

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsFractionalSystem
