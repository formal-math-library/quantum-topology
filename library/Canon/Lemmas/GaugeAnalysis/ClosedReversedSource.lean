/-
The constant solution from reversed to unreversed orientation data counts minus one.
-/
import Canon.Lemmas.FloerApplications.Taubes.FramingReversal
import Canon.Lemmas.GaugeAnalysis.ConstantSolutionSign

/-!
# A generator sent to its negative

Orientation data with a stabilised framing at a class, and the same data with the added equation
reversed, orient that class oppositely.  From the reversed data to the others the constant line at
a non-degenerate representative has the sign `-1` alone, and the continuation map of constant data
sends the generator to its negative: the count has signs, which depend on the orientations of
both ends.

* `GaugeAnalysis.exists_orientationData_opposite`: the two data.
* `GaugeAnalysis.exists_continuationMap_single_neg_binaryIcosahedral`: on the Poincaré sphere.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed
  FarTopology.InstantonClosed.Cylinder
open SingularInstanton (Border TransportSign)

noncomputable section

namespace GaugeAnalysis

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element}

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The evaluations are closed under change of sign. -/
theorem neg_mem_evalForms_pair {q : PairPath M → ℝ} (hq : q ∈ evalForms M) :
    (fun u => -q u) ∈ evalForms M := by
  obtain ⟨p, w, rfl⟩ := hq
  exact ⟨p, -w, funext fun u => by simp [Finset.sum_neg_distrib]; ring⟩

/-- The border with one more unknown and one more equation, which reads it off. -/
def stabilisedPair (b : Border (PairPath M) (PairPath M)) : Border (PairPath M) (PairPath M) :=
  ⟨b.m + 1, b.n + 1, b.padψ _, b.padQ _, b.padM _ _⟩

omit [MeasurableSpace M] [BorelSpace M] in
/-- It is a framing with the border. -/
theorem isFraming_stabilisedPair [Nonempty M] {b : Border (PairPath M) (PairPath M)}
    {D : PairPath M → PairPath M}
    (hb : b.IsFraming D (orientationSections e) (orientationSections e) (evalForms M)) :
    (stabilisedPair b).IsFraming D (orientationSections e) (orientationSections e)
      (evalForms M) := by
  have h0 : (0 : PairPath M) ∈ orientationSections e :=
    (coe_orientationSubmodule (e := e)) ▸ (orientationSubmodule e).zero_mem
  refine ⟨fun j => hb.padψ_mem h0 _ j, fun i => ?_, fun u hu v hv => funext fun i => ?_,
    fun c u hu => funext fun i => ?_, fun f hf y => hb.existsUnique_pad 1 hf y⟩
  · by_cases h : (i : ℕ) < b.n
    · rw [show (fun u => (stabilisedPair b).Q u i) = fun u => b.Q u ⟨i, h⟩ from
        funext fun u => dif_pos h]
      exact hb.2.1 _
    · rw [show (fun u => (stabilisedPair b).Q u i) = fun _ => 0 from funext fun u => dif_neg h]
      exact ⟨(0, Classical.arbitrary M), 0, funext fun u => by simp⟩
  · show b.padQ _ (u + v) i = b.padQ _ u i + b.padQ _ v i
    unfold Border.padQ
    split_ifs
    · exact congrFun (hb.2.2.1 u hu v hv) _
    · simp
  · show b.padQ _ (c • u) i = c * b.padQ _ u i
    unfold Border.padQ
    split_ifs
    · exact congrFun (hb.2.2.2.1 c u hu) _
    · simp

/-- **Two orientations of one class**: data that differ by the sign of one equation there. -/
theorem exists_orientationData_opposite [Nonempty M] (d : OrientationData P π)
    (a : IrreducibleCriticalClass P π) :
    ∃ (d₁ d₂ : OrientationData P π) (i : Fin (d₁.framing a).n),
      d₁.representative = d.representative ∧ d₂.representative = d.representative ∧
        d₂.framing a = (d₁.framing a).negRow i := by
  classical
  have hst := isFraming_stabilisedPair (d.orientation a).2
  let d₁ : OrientationData P π :=
    ⟨d.representative, Function.update d.orientation a ⟨_, hst⟩⟩
  have h₁ : d₁.framing a = stabilisedPair (d.framing a) :=
    congrArg Subtype.val (Function.update_self a _ d.orientation)
  let i : Fin (stabilisedPair (d.framing a)).n := Fin.last _
  let d₂ : OrientationData P π := ⟨d.representative, Function.update d.orientation a
    ⟨_, hst.negRow (fun _ hq => neg_mem_evalForms_pair hq) i⟩⟩
  have h₂ : d₂.framing a = (stabilisedPair (d.framing a)).negRow i :=
    congrArg Subtype.val (Function.update_self a _ d.orientation)
  have key : ∀ (b : Border (PairPath M) (PairPath M)), b = stabilisedPair (d.framing a) →
      ∃ j : Fin b.n, d₂.framing a = b.negRow j := fun b hb => by
    subst hb
    exact ⟨i, h₂⟩
  obtain ⟨j, hj⟩ := key _ h₁
  exact ⟨d₁, d₂, j, rfl, rfl, hj⟩

variable {H : Homotopy P π P π}

/-- Reversing the orientation of the source reverses the sign of a solution. -/
theorem isSolutionSign_negRow_source {d₁ d₂ d' : OrientationData P π}
    {a b : IrreducibleCriticalClass P π} (hrep : d₂.rep a = d₁.rep a)
    {i : Fin (d₁.framing a).n} (hfr : d₂.framing a = (d₁.framing a).negRow i)
    {A : ℝ → Form M} {σ : ℤ} (h : H.IsSolutionSign d₁ d' a b A σ) :
    H.IsSolutionSign d₂ d' a b A (-σ) := by
  obtain ⟨g, hg, bA, c, hm, hn, hf, hc, T₀, hT⟩ := h
  refine ⟨g, ?_, bA, c, hm, hn, hf, hc, T₀, fun T hT₀ => ?_⟩
  · simpa only [Homotopy.indexZeroSolutions, hrep] using hg
  rw [hfr]
  have hts := hT T hT₀
  have key : ∀ f : Border (PairPath M) (PairPath M), ∀ j : Fin f.n,
      ∃ k, (f.negRow j).transport (shift (-T)) (shift T) =
        (f.transport (shift (-T)) (shift T)).negRow k :=
    fun ⟨_, _, _, _, _⟩ j => ⟨j, rfl⟩
  obtain ⟨j, hj⟩ := key (d₁.framing a) i
  obtain ⟨k, hk⟩ := FarFloer.Taubes.Reversal.exists_append_negRow
    (bA.transport (shift T) (shift (-T))) ((d₁.framing a).transport (shift (-T)) (shift T)) j
  rw [hj, hk]
  rw [← coe_orientationSubmodule] at hts ⊢
  exact hts.negRow_left (fun q hq => neg_mem_evalForms_pair hq) (Submodule.zero_mem _)
    (fun _ hv _ hw => Submodule.sub_mem _ hv hw) k

variable [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- **From the reversed data the constant line has the sign `-1` alone, and the generator goes to
its negative.** -/
theorem continuationMap_constantData_single_opposite (hf : ∀ t, H.frame t = e)
    (hc : ∀ t, H.coeff t = 0) {d₁ d₂ : OrientationData P π}
    (hrep : d₂.representative = d₁.representative) {a : IrreducibleCriticalClass P π}
    {i : Fin (d₁.framing a).n} (hfr : d₂.framing a = (d₁.framing a).negRow i)
    (hnd : IsNondegenerate P π (d₁.rep a)) :
    (∀ σ, H.IsSolutionSign d₂ d₁ a a (fun _ => d₁.rep a) σ ↔ σ = -1) ∧
      H.continuationMap d₂ d₁ (Finsupp.single a 1) = -Finsupp.single a 1 := by
  classical
  have hr : ∀ b, d₂.rep b = d₁.rep b := fun b => by simp [OrientationData.rep, hrep]
  have key : ∀ f : Border (PairPath M) (PairPath M), f = (d₁.framing a).negRow i →
      ∃ j : Fin f.n, d₁.framing a = f.negRow j := by
    rintro f rfl
    exact ⟨i, (Border.negRow_negRow _ i).symm⟩
  obtain ⟨j, hj⟩ := key _ hfr
  have hsign : ∀ σ, H.IsSolutionSign d₂ d₁ a a (fun _ => d₁.rep a) σ ↔ σ = -1 := fun σ => by
    refine ⟨fun h => ?_, fun h => h ▸ isSolutionSign_negRow_source (hr a) hfr
      ((isSolutionSign_constantData_eq_one_iff hf hc d₁ a hnd 1).2 rfl)⟩
    have := (isSolutionSign_constantData_eq_one_iff hf hc d₁ a hnd (-σ)).1
      (isSolutionSign_negRow_source (hr a).symm hj h)
    omega
  refine ⟨hsign, ?_⟩
  have hval : ∀ b, signedSum (Prod.fst '' H.indexZeroSolutions d₂ d₁ a b)
      (H.IsSolutionSign d₂ d₁ a b) = if a = b then -1 else 0 := fun b => by
    rw [show H.indexZeroSolutions d₂ d₁ a b = H.indexZeroSolutions d₁ d₁ a b by
      simp only [Homotopy.indexZeroSolutions, hr], fst_indexZeroSolutions_constantData hf hc]
    by_cases hab : a = b
    · subst hab
      rw [if_pos rfl, signedSum_eq_finsum (s := fun _ => (-1 : ℤ)) fun A hA => ?_]
      · simp
      · obtain ⟨-, rfl⟩ := hA
        exact ⟨(hsign _).2 rfl, fun σ hσ => (hsign σ).1 hσ⟩
    · rw [if_neg hab, show {A : ℝ → Form M | a = b ∧ A = fun _ => d₁.rep a} = ∅ by simp [hab]]
      simp [signedSum]
  simp only [Homotopy.continuationMap, matrixMap, Finsupp.linearCombination_single, one_smul]
  rw [finsum_eq_single _ a fun b hb => by rw [hval, if_neg (Ne.symm hb), Finsupp.single_zero],
    hval, if_pos rfl, Finsupp.single_neg]

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.fact_finrank_euclideanSpace_four Quaternion.connectedSpace_sphere

/-- **On the Poincaré sphere some generator is sent to its negative.** -/
theorem exists_continuationMap_single_neg_binaryIcosahedral
    [MeasurableSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)]
    [BorelSpace (Manifold3.SphereQuotient Quaternion.binaryIcosahedral)] :
    ∃ (e : OrientedFrame (Manifold3.SphereQuotient.orientation Quaternion.binaryIcosahedral))
      (π : (loopFreeFamily e).Element) (d d' : OrientationData (loopFreeFamily e) π)
      (a : IrreducibleCriticalClass (loopFreeFamily e) π)
      (H : Homotopy (loopFreeFamily e) π (loopFreeFamily e) π),
      H.continuationMap d d' (Finsupp.single a 1) = -Finsupp.single a 1 := by
  obtain ⟨-, e, he⟩ := exists_binaryIcosahedral_example
  obtain ⟨-, hnd, ⟨a⟩⟩ := he (loopFreeFamily e).zero
  obtain ⟨d⟩ := nonempty_orientationData_of_nondegenerate fun A hA _ => hnd A hA
  obtain ⟨H, hf, hc⟩ := exists_constantData (loopFreeFamily e) (loopFreeFamily e).zero
  obtain ⟨d₁, d₂, i, h₁, h₂, hfr⟩ := exists_orientationData_opposite d a
  obtain ⟨B, hB, -⟩ := (d₁.representative a).2
  have hnd' := hnd (d₁.rep a) ((show B.1 = d₁.rep a from hB) ▸ B.2.1)
  exact ⟨e, _, d₂, d₁, a, H,
    (continuationMap_constantData_single_opposite hf hc (h₂.trans h₁.symm) hfr hnd').2⟩

end GaugeAnalysis

end
