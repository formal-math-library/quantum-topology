/-
Generic perturbations of families of equations on manifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.Families
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.GenericTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.LateFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.NearbySolutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.UniversalSurjective

/-!
# Regular families exist

Let a family of equations on a four-manifold with ends have unique continuation from the ends.
Then for most perturbations on the ends the solutions of the family are regular up to dimension one,
where these perturbations are not switched off.

## Main results

* `FurtherProofs.InstantonKnot.Family.exists_isGδ_withTerms`: generic perturbations.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_isRegularOver`: regular data.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε}
  {𝓣 : ∀ k, Set (SliceTerm (N k).bundle)} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [SecondCountableTopology X]
  {ι : Type} [Fintype ι] {P : Family F Λ} {D : PerturbationSpace F X} {b : ι → Λ → ℝ} {f : Λ → Φ}
  {R : ℝ}

namespace Family

/-- **Generic perturbations** make a family regular up to dimension one, if the linearised equation
with variable perturbations is onto. -/
theorem exists_isGδ_of_surjective (hPD : Disjoint P.core D.domain) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hW : P.IsAdapted W) (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) [∀ k, Finite (N k).CriticalClass] (hf : ContDiff ℝ ∞ f)
    (h : ∀ z, (P.universal D b fun l _ => f l).IsSolution z → (∃ i, b i z.1.1 ≠ 0) → ∀ x,
      z.2 ∈ W.withLimits x → ∀ L, (P.universal D b fun l _ => f l).IsLinearization z L →
        Surjective L) :
    ∃ G : Set (ι → X), IsGδ G ∧ Dense G ∧ ∀ w ∈ G, ∀ x,
      ((P.withTerms D w hPD hb).problem fun l _ => f l).IsRegularTo
        {z | z.2 ∈ W.withLimits x ∧ ∃ i, b i z.1 ≠ 0} 1 := by
  have h (x : ∀ k, (N k).CriticalClass) : ∃ G : Set (ι → X), IsGδ G ∧ Dense G ∧ ∀ w ∈ G,
      ((P.withTerms D w hPD hb).problem fun l _ => f l).IsRegularTo
        {z | z.1 ∈ {l | ∃ i, b i l ≠ 0} ∧ z.2 ∈ W.withLimits x} 1 := by
    have h1 := (isGaugeInvariant_universal (f := f) hPD hb hf).isInvariant
      (K := {z | z.1.1 ∈ {l | ∃ i, b i l ≠ 0}}) fun _ h _ _ => h
    refine exists_isGδ_isRegularTo hPD hb hW hM hN hf (fun z hz hi hzx L hL => h z hz hi x hzx L hL)
      fun z hz Ψ hΨ _ U hU => ?_
    exact eventually_exists_isTranslate_universal hM (fun k B _ f hf hre h =>
      (hN k).eq_zero_of_covForm B.2 ⟨hf, .of_compactSpace _, hre⟩ h) (fun i => (hb i).continuous)
        z hz hΨ hU
  choose G hG hGd h1 using h
  exact ⟨⋂ x, G x, .iInter hG, dense_iInter_of_Gδ hG hGd, fun w hw x z hz =>
    h1 x w (mem_iInter.1 hw x) z ⟨hz.1, hz.2.symm⟩⟩

/-- **Generic perturbations** make a family with unique continuation regular up to dimension
one. -/
theorem exists_isGδ_withTerms (hPD : Disjoint P.core D.domain) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hP : ∀ l, (P.metric l, P.term l) ∈ W.continuationData R) (hc : ∀ x ∈ P.core, W.time x ≤ R)
    (hW : ∀ k, (W.toEnd k).IsSliceTermAfter P.fixedTerm.toFun R)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) [∀ k, Finite (N k).CriticalClass]
    (hD : D.IsDetecting W 𝓣 R) (h𝓣 : ∀ k, SliceTerm.Detects (𝓣 k)) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ l, f l = 0 → Surjective (fderiv ℝ f l)) :
    ∃ G : Set (ι → X), IsGδ G ∧ Dense G ∧ ∀ w ∈ G, ∀ x,
      ((P.withTerms D w hPD hb).problem fun l _ => f l).IsRegularTo
        {z | z.2 ∈ W.withLimits x ∧ ∃ i, b i z.1 ≠ 0} 1 :=
  exists_isGδ_of_surjective hPD hb ⟨R, hW⟩ hM hN hf fun _ hz ⟨_, hi⟩ _ hzx _ hL =>
    surjective_universal hPD hb hc hW hM hN hf hD h𝓣 (hP _) hz hzx hi
      (hf0 _ hz.condition_eq_zero) hL

end Family

/-- **Regular data exist** on a manifold with ends, if the critical connections on the slices are
regular.  The terms may begin as late on the ends as one likes. -/
theorem QuaternionBundle.Ends.exists_isRegularOver {κ : Type} [Finite κ] {N : κ → SliceDatum J}
    [∀ k, PreconnectedSpace (N k).Slice] {ε : κ → ℝ} (W : F.Ends N ε)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) [∀ k, Finite (N k).CriticalClass]
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣) (hR : 0 < R) :
    ∃ P : Family F Unit, P.metric () = 1 ∧ P.IsWithin {x | R ≤ W.time x} ∧
      P.IsSlicedAfter W 0 R ∧ P.IsRegularOver W (fun _ _ => ()) univ 0 := by
  obtain ⟨Q, hQR, hQl, hQ, hQ'⟩ := W.exists_isLate hR
  have hc : (Q.family Unit).IsCylindrical W := ⟨fun _ _ => Matrix.PosDef.one, ⟨_, hQ'⟩, 0,
    hQl.mono fun x y hxy => by rw [hxy], Empty.rec⟩
  have hs : (Q.family Unit).IsSlicedAfter W 0 R := fun l => by
    obtain ⟨t, N', J', h1⟩ := W.exists_isProductSystem (G := (Q.family Unit).metric l)
      (fun _ _ => rfl) le_rfl hR
    have h2 : F.IsSliced {x | W.time x < R} t N' Q.toFun :=
      (hQ.isSliced h1 le_rfl hR le_rfl).mono fun x hx => ⟨hx, hx⟩
    exact ⟨κ, _, t, N', J', h1, h2, (Q.family_term l).symm ▸ h2⟩
  choose 𝓣 h𝓣 hd using h𝓣
  obtain ⟨D, hD⟩ := W.exists_isDetecting h𝓣 (R + 1)
  have hPD : Disjoint (Q.family Unit).core D.domain := Set.empty_disjoint _
  have hb (i : Unit) : ContDiff ℝ ∞ fun _ : Unit => (1 : ℝ) := contDiff_const
  obtain ⟨G, -, hGd, h⟩ := Family.exists_isGδ_withTerms (f := fun _ : Unit => ()) hPD hb
    ((hs.isSliced hR (hR.trans (lt_add_one R))).mem_continuationData hM)
      (fun x hx => absurd hx (Set.notMem_empty x)) hQ' hM hN hD hd contDiff_const
        fun _ _ _ => ⟨(), rfl⟩
  obtain ⟨w, hw⟩ := hGd.nonempty
  have h1 (x : ∀ k, (N k).CriticalClass) (k : ℤ) (hk : k ≤ 1) :
      (((Q.family Unit).withTerms D w hPD hb).problem fun _ _ => ()).IsRegularTo
        {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ closure univ} k := fun z hz L hL hF hi =>
    h w hw x z ⟨hz.1, hz.2.1, (), one_ne_zero⟩ L hL hF (hi.trans hk)
  have h2 {S : Perturbation F} (hS : ∀ x ∈ S.support, R ≤ W.time x) (hSl : S.IsLocalOver W.time) :
      S.IsWithin {x | R ≤ W.time x} := ⟨hS, fun {f g} hfg x hx => hSl f g x fun y hy =>
    hfg (hx.trans_eq hy.symm)⟩
  exact ⟨(Q.family Unit).withTerms D w hPD hb, rfl, ⟨h2 hQR hQl, Sum.rec Empty.rec fun i =>
      h2 (fun x hx => (lt_add_one R).le.trans (hD.lt_time hx).le)
        (D.isLocalOver_perturbation hD.isLocalOver (w i))⟩,
    hs.withTerms hPD hb w le_rfl hR (lt_add_one R).le hD, hc.withTerms hPD hb w hD.isLocalOver,
    F.theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const, isOpen_univ,
    (toFinite _).isCompact, fun x => h1 x _ zero_le_one, fun x => h1 x _ (by norm_num),
    fun x z _ => by simp⟩

end FurtherProofs.InstantonKnot
