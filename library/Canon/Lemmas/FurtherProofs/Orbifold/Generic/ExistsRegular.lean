/-
Generic perturbations of families of equations on orbifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Families
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.GenericTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LateFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.NearbySolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.UniversalSurjective

/-!
# Regular families exist over orbifolds

Let a family of equations on a four-dimensional orbifold with ends have unique continuation from the
ends.  Then for most perturbations on the ends the solutions of the family are regular up to
dimension one, where these perturbations are not switched off.

## Main results

* `FurtherProofs.Orbifold.Family.exists_isGδ_withTerms`: generic perturbations.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isRegularOver`: regular data.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Function

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {𝓣 : ∀ k, Set (SliceTerm (N k).bundle)} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ]
  [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [CompleteSpace X] [SecondCountableTopology X] {ι : Type} [Fintype ι] {P : Family F Λ}
  {D : PerturbationSpace F X} {b : ι → Λ → ℝ} {f : Λ → Φ} {R : ℝ}

namespace Family

/-- **Generic perturbations** make a family regular up to dimension one, if the linearised equation
with variable perturbations is onto. -/
theorem exists_isGδ_of_surjective (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hW : P.IsAdapted W) (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) [∀ k, Finite (N k).CriticalClass] (hf : ContDiff ℝ ∞ f)
    (h : ∀ z, (P.universal D b fun l _ => f l).IsSolution z → (∃ i, b i z.1.1 ≠ 0) → ∀ x,
      z.2 ∈ W.withLimits x → ∀ L, (P.universal D b fun l _ => f l).IsLinearization z L →
        Surjective L) :
    ∃ G : Set (ι → X), IsGδ G ∧ Dense G ∧ ∀ w ∈ G, ∀ x,
      ((P.withTerms D w hb).problem fun l _ => f l).IsRegularTo
        {z | z.2 ∈ W.withLimits x ∧ ∃ i, b i z.1 ≠ 0} 1 := by
  have h (x : ∀ k, (N k).CriticalClass) : ∃ G : Set (ι → X), IsGδ G ∧ Dense G ∧ ∀ w ∈ G,
      ((P.withTerms D w hb).problem fun l _ => f l).IsRegularTo
        {z | z.1 ∈ {l | ∃ i, b i l ≠ 0} ∧ z.2 ∈ W.withLimits x} 1 := by
    have h1 := (isGaugeInvariant_universal (P := P) (D := D) (f := f) hb hf).isInvariant
      (K := {z | z.1.1 ∈ {l | ∃ i, b i l ≠ 0}}) fun _ h _ _ => h
    refine exists_isGδ_isRegularTo hb hW hM hN hf (fun z hz hi hzx L hL => h z hz hi x hzx L hL)
      fun z hz Ψ hΨ _ U hU => ?_
    exact eventually_exists_isTranslate_universal hM (fun k B _ f hf hre h =>
      (hN k).eq_zero_of_covForm B.2 ⟨hf, .of_compactSpace _, hre⟩ h) (fun i => (hb i).continuous)
        z hz hΨ hU
  choose G hG hGd h1 using h
  exact ⟨⋂ x, G x, .iInter hG, dense_iInter_of_Gδ hG hGd, fun w hw x z hz =>
    h1 x w (mem_iInter.1 hw x) z ⟨hz.1, hz.2.symm⟩⟩

/-- **Generic perturbations** make a family with unique continuation regular up to dimension
one. -/
theorem exists_isGδ_withTerms (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hP : ∀ l, (P.metric l, P.term l) ∈ W.continuationData R) (hc : ∀ x ∈ P.core, W.time x ≤ R)
    (hW : ∀ k, (W.toEnd k).IsSliceTermAfter P.fixedTerm.toFun R)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) [∀ k, Finite (N k).CriticalClass]
    (hD : D.IsDetecting W 𝓣 R) (h𝓣 : ∀ k, SliceTerm.Detects (𝓣 k)) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ l, f l = 0 → Surjective (fderiv ℝ f l)) :
    ∃ G : Set (ι → X), IsGδ G ∧ Dense G ∧ ∀ w ∈ G, ∀ x,
      ((P.withTerms D w hb).problem fun l _ => f l).IsRegularTo
        {z | z.2 ∈ W.withLimits x ∧ ∃ i, b i z.1 ≠ 0} 1 :=
  exists_isGδ_of_surjective hb ⟨R, hW⟩ hM hN hf fun _ hz ⟨_, hi⟩ _ hzx _ hL =>
    surjective_universal hb ⟨R, hW⟩ hM hN hf hD h𝓣 (hP _) (hasSliceTerms
      (QuaternionBundle.Ends.pos_of_mem_continuationData (hP 0)).le hc hW) hz hzx hi
        (hf0 _ hz.condition_eq_zero) hL

end Family

omit [SigmaCompactSpace M] [Finite κ] [T2Space M] in
/-- Data whose solutions are regular up to dimension one. -/
theorem Family.IsCylindrical.isRegularOver {P : Family F Unit} (hP : P.IsCylindrical W)
    (hr : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 1) :
    P.IsRegularOver W (fun _ _ => ()) univ 0 := by
  have h1 (x : ∀ k, (N k).CriticalClass) (k : ℤ) (hk : k ≤ 1) :
      (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ closure univ} k :=
    fun z hz L hL hF hi => hr x z ⟨hz.1, hz.2.1⟩ L hL hF (hi.trans hk)
  exact ⟨hP, F.theory.isCondition_of_contDiff (f := fun _ : Unit => ()) contDiff_const, isOpen_univ,
    (toFinite _).isCompact, fun x => h1 x _ zero_le_one, fun x => h1 x _ (by norm_num),
    fun x z _ => by simp⟩

/-- **Regular data whose terms begin late**: a late term `Q` with the terms of the slices, and a
further perturbation on the ends.  With variable perturbations the linearised equation has to be
onto. -/
theorem QuaternionBundle.Ends.exists_isRegularTo_late {κ : Type} [Finite κ] {N : κ → SliceDatum J}
    [∀ k, PreconnectedSpace (N k).Slice] {ε : κ → ℝ} {W : F.Ends N ε}
    {𝓣 : ∀ k, Set (SliceTerm (N k).bundle)} {Q : Perturbation F}
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) [∀ k, Finite (N k).CriticalClass] (hR : 0 < R)
    (hQR : ∀ x ∈ Q.support, R ≤ W.time x) (hQl : Q.IsLocalOver W.time) (hQ : W.IsLate Q.toFun R)
    (hQ' : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun (R + 1)) (hD : D.IsDetecting W 𝓣 (R + 1))
    (h : ∀ z, ((Q.family Unit).universal D (fun _ : Unit => 1) fun _ _ => ()).IsSolution z →
      ∀ x, z.2 ∈ W.withLimits x → ∀ L, ((Q.family Unit).universal D (fun _ : Unit => 1)
        fun _ _ => ()).IsLinearization z L → Surjective L) :
    ∃ (P : Family F Unit) (w : X), (∀ A, P.term () A = Q.toFun A + (D.perturbation w).toFun A) ∧
      P.metric () = 1 ∧ P.IsWithin {x | R ≤ W.time x} ∧ P.IsSlicedAfter W 0 R ∧
        P.IsCylindrical W ∧
          ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ W.withLimits x} 1 := by
  have hc : (Q.family Unit).IsCylindrical W := ⟨fun _ _ => .one, ⟨_, hQ'⟩, 0,
    hQl.mono fun x y hxy => by rw [hxy], Empty.rec⟩
  have hs : (Q.family Unit).IsSlicedAfter W 0 R := fun l => by
    obtain ⟨t, N', J', h1⟩ := W.exists_isProductSystem (G := (Q.family Unit).metric l)
      (fun _ _ => rfl) le_rfl hR
    have h2 : F.IsSliced {x | W.time x < R} t N' Q.toFun :=
      (hQ.isSliced h1 le_rfl hR le_rfl).mono fun x hx => ⟨hx, hx⟩
    exact ⟨κ, _, t, N', J', h1, h2, (Q.family_term l).symm ▸ h2⟩
  have hb (i : Unit) : ContDiff ℝ ∞ fun _ : Unit => (1 : ℝ) := contDiff_const
  obtain ⟨G, -, hGd, h1⟩ := Family.exists_isGδ_of_surjective (f := fun _ : Unit => ()) hb
    hc.isAdapted hM hN contDiff_const fun z hz _ x hx L hL => h z hz x hx L hL
  obtain ⟨w, hw⟩ := hGd.nonempty
  have h2 {S : Perturbation F} (hS : ∀ x ∈ S.support, R ≤ W.time x) (hSl : S.IsLocalOver W.time) :
      S.IsWithin {x | R ≤ W.time x} := ⟨hS, fun {f g} hfg x hx => hSl f g x fun y hy =>
    hfg (hx.trans_eq hy.symm)⟩
  refine ⟨(Q.family Unit).withTerms D w hb, w (), fun A => ?_, rfl, ⟨h2 hQR hQl, Sum.rec Empty.rec
    fun i => h2 (fun x hx => (lt_add_one R).le.trans (hD.lt_time hx).le)
      (D.isLocalOver_perturbation hD.isLocalOver (w i))⟩,
    hs.withTerms hb w le_rfl hR (lt_add_one R).le hD, hc.withTerms hb w hD.isLocalOver,
    fun x z hz => h1 w hw x z ⟨hz.1, hz.2, (), one_ne_zero⟩⟩
  refine ((Q.family Unit).addTerms_term _ _ _ _ () A).trans ?_
  rw [Fintype.sum_unique, one_smul, Q.family_term]

/-- **Regular data exist** on an orbifold with ends, if the critical connections on the slices are
regular.  The terms may begin as late on the ends as one likes. -/
theorem QuaternionBundle.Ends.exists_isRegularOver {κ : Type} [Finite κ] {N : κ → SliceDatum J}
    [∀ k, PreconnectedSpace (N k).Slice] {ε : κ → ℝ} (W : F.Ends N ε)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hN : ∀ k, (N k).term.IsRegular) [∀ k, Finite (N k).CriticalClass]
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣) (hR : 0 < R) :
    ∃ P : Family F Unit, P.metric () = 1 ∧ P.IsWithin {x | R ≤ W.time x} ∧
      P.IsSlicedAfter W 0 R ∧ P.IsRegularOver W (fun _ _ => ()) univ 0 := by
  obtain ⟨Q, hQR, hQl, hQ, hQ'⟩ := W.exists_isLate hR
  choose 𝓣 h𝓣 hd using h𝓣
  obtain ⟨D, hD⟩ := W.exists_isDetecting h𝓣 (R + 1)
  have h1 : ((Q.family Unit).metric (), (Q.family Unit).term ()) ∈ W.continuationData (R + 1) :=
    slicedData_subset hM (slicedData_mono (le_add_of_nonneg_right zero_le_one)
      ((Q.family_term ()).symm ▸ mem_slicedData_of_isLate hQ (fun _ _ => rfl) le_rfl hR))
  obtain ⟨P, -, -, h0, hPw, hPs, hPc, hr⟩ := exists_isRegularTo_late hM hN hR hQR hQl hQ hQ' hD
    fun z hz x hx L hL => Family.surjective_universal (f := fun _ : Unit => ())
      (fun _ => contDiff_const) ⟨R + 1, hQ'⟩ hM hN contDiff_const hD hd h1 (Family.hasSliceTerms
        (by linarith) (fun x hx => absurd hx (Set.notMem_empty x)) hQ') hz hx (i := ()) one_ne_zero
          (fun _ => ⟨(), rfl⟩) hL
  exact ⟨P, h0, hPw, hPs, hPc.isRegularOver hr⟩

end FurtherProofs.Orbifold
