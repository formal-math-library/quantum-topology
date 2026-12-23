/-
Solutions of small dimension on a sequence of bundles over a four-orbifold with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.StratumExtension
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.GluedSequences
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.InnerLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.IsomorphicConnections
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.IsomorphicSequences
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.RegluedEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Transitive

/-!
# Solutions on one bundle

A sequence of solutions on a four-orbifold with cylindrical ends, where each solution may live on
another bundle, lives on one bundle up to isomorphism if the dimension of the solutions is small.

## Main result

* `FurtherProofs.Orbifold.Family.HasRegluedDimensions.exists_areIsomorphicAlong_or_le`
-/

open scoped Manifold Quaternion Topology
open Set Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type} [Finite κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {C : Set M} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {P : Family F Λ} {ν m : ℕ}
  {c₀ : (∀ k, (N k).CriticalClass) → ℝ} {U : Set Λ} {ι : Type} {l : Ultrafilter ι}
  {T' : ι → MetricFrame I M 4} {F' : ∀ n, QuaternionBundle (T' n)}
  {z : ι → Λ × (M → FormSpace)} {t : ι → ℝ} {l₀ : Λ} {u : ∀ k, (N k).CriticalClass} {q : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SigmaCompactSpace M] in
/-- **Isomorphisms along smaller sets**, where the given bundle is the same as another one. -/
theorem QuaternionBundle.AreIsomorphicAlong.of_isRelative {T₀ T₁ T₂ : MetricFrame I M 4}
    {F₀ : QuaternionBundle T₀} {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂} {D : Set M}
    (h : F₀.AreIsomorphicAlong C F₁ F₂) (hF : F₀.IsRelative F D) (hDC : D ⊆ C) :
    F.AreIsomorphicAlong D F₁ F₂ := by
  obtain ⟨U, b, g, hU, hg⟩ := h
  obtain ⟨K, hK, -, hKD, e⟩ := hF.exists_isIdentification
  refine ⟨U, b, g, hU, ?_⟩
  filter_upwards [hg.filter_mono (nhdsSet_mono hDC),
    hK.isOpen_compl.mem_nhdsSet.2 fun x hx => disjoint_right.1 hKD hx] with x hx hxK
  exact ⟨⟨(e.isSmoothAt_comp_iff hxK).1 hx.1.1, hx.1.2⟩, hx.2⟩

variable {C₀ : Set M} (hC₀ : IsClosed C₀) (hWC₀ : ∀ x, 0 < W.time x → x ∈ C₀)
include hC₀ hWC₀

variable (hC : C₀ ⊆ C)
  (hWC : ∀ U, IsClopenOnStrata I U → (U ∩ C).Nonempty → ∃ y ∈ U, 0 < W.time y) (hM : IsSharp I M)
  (hI : ∀ x : M, ¬IsClopenOnStrata I {x}) (hI' : ∀ x : M, HasSignChart 4 I x)
include hC hWC hM hI hI'

variable [∀ k, ConnectedSpace (N k).Slice] {hPC₀ : P.IsWithin C₀}
  {hF : ∀ n, (F' n).IsRelative F C₀}
  (h : ∀ n, ((hF n).carryFamily hC₀ hPC₀).HasRegluedDimensions ((hF n).ends W hWC₀) C U m)
  (hν : HasIndexStep ν I M) (hP : P.IsCylindrical W)
  (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) {r : ℝ} (hr : 0 < r)
  (hPr : P.IsWithin {x | r ≤ W.time x})
include h hν hP hW hr hPr

/-- **Solutions up to later and later times** live on one bundle if their dimension is small. -/
theorem Family.HasRegluedDimensions.exists_areIsomorphicAlong_or_le (hN : ∀ k, (N k).term.IsRegular)
    (hl₀ : l₀ ∈ U) (hl : Tendsto (fun n => (z n).1) l (𝓝 l₀))
    (hz : ∀ n, (F' n).IsConnection (z n).2)
    (h0 : ∀ r, ∀ᶠ n in l, ∀ x, W.time x < t n + r →
      (((hF n).carryFamily hC₀ hPC₀).problem fun _ _ => ()).equation (z n) x = 0)
    (hq : W.AreNearUntil F' l (fun n => (z n).2) t u q)
    (hc : ∀ᶠ n in l, ((hF n).ends W hWC₀).HasIndices ((hF n).carryFamily hC₀ hPC₀).fixedTerm c₀) :
    (∀ᶠ m in l, ∀ᶠ n in l, F.AreIsomorphicAlong {x | r ≤ W.time x} (F' m) (F' n)) ∨
      ν + m ≤ 4 * q + c₀ u + finrank ℝ Λ := by
  have : SecondCountableTopology M := secondCountableTopology_quotient I M
  have : LocallyCompactSpace M := locallyCompactSpace_quotient I M
  have hτ := W.isEndSystem.contMDiff.continuous
  have hDc : IsClosed {x | r ≤ W.time x} := isClosed_le continuous_const hτ
  have hDC₀ : {x | r ≤ W.time x} ⊆ C₀ := fun x hx => hWC₀ x (hr.trans_le hx)
  -- bundles which are glued from one bundle
  obtain ⟨S, hS, hSC, h1⟩ := W.exists_forall_isReglued hWC₀ hWC hI'
  obtain ⟨m₀, ⟨s, hs, h2⟩, hcm⟩ := ((h1 l hF r hr).and hc).exists
  obtain ⟨Q, hQC, hQ, hSQ, h3⟩ := h2 Cᶜ (h m₀).isClosed.isOpen_compl fun x hx =>
    disjoint_left.1 hSC hx
  obtain ⟨B, hBS, hB, -⟩ := PropertyP.exists_seq_nhdsSet hS
  have h4 (n : ι) : ∃ (T'' : MetricFrame I M 4) (F'' : QuaternionBundle T''),
      F''.IsRelative (F' m₀) C ∧ (n ∈ s → F''.IsReglued (F' m₀) Q (B ⌊t n⌋₊) ∧
        F.AreIsomorphicAlong {x | r ≤ W.time x} (F' n) F'') := by
    by_cases hn : n ∈ s
    · obtain ⟨T'', F'', h4, h5⟩ := h3 _ (hBS ⌊t n⌋₊) n hn
      exact ⟨T'', F'', by rwa [compl_compl] at h4, fun _ => h5⟩
    · exact ⟨_, F' m₀, .refl _ _, fun h => absurd h hn⟩
  choose T'' F'' hF'' h5 using h4
  have hF₀ (n : ι) : (F'' n).IsRelative F C₀ := (hF'' n).trans (hF m₀) hC
  -- their connections
  have h6 (n : ι) : ∃ A, (F'' n).IsConnection A ∧ (n ∈ s →
      (∀ x, (F'' n).HasSameCurvature (F' n) A (z n).2 x) ∧
      (∃ g : M → ℍ[ℝ], ∀ x, r ≤ W.time x →
        (F.IsSmoothAt g x ∧ ‖g x‖ = 1) ∧ A x = F.gaugeTransform g (z n).2 x) ∧
      ∀ x, (((hF n).carryFamily hC₀ hPC₀).problem fun _ _ => ()).equation (z n) x = 0 →
        (((hF'' n).carryFamily (h m₀).isClosed (h m₀).isWithin).problem fun _ _ => ()).equation
          ((z n).1, A) x = 0) := by
    by_cases hn : n ∈ s
    · obtain ⟨O, g, V, hO, hDO, hg, h6⟩ := (h5 n hn).2.exists_isConnection ((hF n).mono hDC₀)
        ((hF₀ n).mono hDC₀)
      obtain ⟨A, hA, hV, hAg⟩ := h6 _ (hz n)
      refine ⟨A, hA, fun _ => ⟨fun x => ⟨V x, hV x⟩, ⟨g, fun x hx => ⟨(hg x (hDO hx)).1,
        hAg x (hDO hx)⟩⟩, fun x hx => PiLp.ext fun i => ?_⟩⟩
      rw [(hF'' n).equation_carryFamily_carryFamily (hF m₀) hC (h m₀).isClosed hC₀ hPC₀
        (h m₀).isWithin _ hA, (hF n).equation_eq_apply (hF₀ n) hC₀ hPC₀ hDc hDC₀ hPr hO hDO hg
          (hz n) hA hV hAg, hx, PiLp.zero_apply, map_zero]
    · exact ⟨0, isConnection_zero, fun h => absurd h hn⟩
  choose A hA h6 using h6
  have hq' : ((hF m₀).ends W hWC₀).AreNearUntil F'' l A t u q :=
    hq.of_gaugeTransform (hF m₀) hWC₀ (fun n => (hF₀ n).isIdentification_frame.volume_eq.trans
      (hF n).isIdentification_frame.volume_eq.symm) (eventually_of_mem hs fun n hn => (h6 n hn).1)
        (eventually_of_mem hs fun n hn => (h6 n hn).2.1)
  have h7 (r : ℝ) : ∀ᶠ n in l, ∀ x, W.time x < t n + r →
      (((hF'' n).carryFamily (h m₀).isClosed (h m₀).isWithin).problem fun _ _ => ()).equation
        ((z n).1, A n) x = 0 := by
    filter_upwards [h0 r, hs] with n hn hns x hx using (h6 n hns).2.2 x (hn x hx)
  have h8 (B' : Set M) (hB' : B' ∈ 𝓝ˢ S) : ∀ᶠ n in l, (F'' n).IsReglued (F' m₀) Q B' := by
    filter_upwards [(tendsto_nat_floor_atTop.comp hq.tendsto).eventually (hB B' hB'), hs]
      with n hn hns using (h5 n hns).1.mono hn
  refine ((h m₀).areCalmAt_or_le (z := fun n => ((z n).1, A n)) hν
    (hP.carry_of_isRelative (hF m₀) hC₀ hPC₀ hWC₀) hN hM hW (fun x hx =>
      ((hF m₀).ends W hWC₀).isEndSystem.hasOuterExtension_of_mem (fun U hU hx' => hWC U hU
        ⟨x, hx', hx⟩) fun k => (((hF m₀).ends W hWC₀).endAt k).isIdentification) hI
          (fun x _ => hI' x) hS hSC hQ hSQ hF'' h8 hcm hl₀ hl hA h7 hq').imp_left fun hE => ?_
  obtain ⟨s', hs', h9⟩ := Family.exists_forall_areIsomorphicAlong
    (z := fun n => ((z n).1, A n)) ((hF m₀).ends W hWC₀)
    (fun x hx => hC (hWC₀ x hx)) (h m₀).isClosed (h m₀).isWithin hS hSC hQ hSQ hF'' h8 hl hA
      (fun r => by
        filter_upwards [h7 0, hq.tendsto.eventually_ge_atTop r] with n hn hr x hx
          using hn x (hx.trans_le (hr.trans_eq (add_zero _).symm))) hE
  refine eventually_of_mem (inter_mem hs hs') fun m hm => eventually_of_mem (inter_mem hs hs')
    fun n hn => ?_
  exact ((h5 m hm.1).2.trans ((h9 m hm.2 n hn.2).of_isRelative ((hF m₀).mono hDC₀)
    (hDC₀.trans hC))).trans (h5 n hn.1).2.symm

end FurtherProofs.Orbifold
