/-
Regular paths of metrics and perturbations for all bundles that are the same near a closed set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.RegularFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CommutingTerms

/-!
# Regular paths on related bundles

Two data over a four-dimensional orbifold with ends are regular on all bundles which are the same
near a closed set, and they commute with the automorphisms whose slices are given symmetries.  Then
they are joined by a path of such data.

## Main result

* `FurtherProofs.Orbifold.Family.IsRegularBelow.exists_isPathTo`
-/

open scoped Manifold Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {W : F.Ends N ε} {C : Set M}

/-- Where a family does not depend on the last parameter it is regular on related bundles if the
family without this parameter is. -/
private theorem Family.IsRegularBelow.isRegularTo_singleton {p : Family F Λ} {k : ℤ}
    (hp : p.IsRegularBelow W C univ k) {P : Family F (Λ × ℝ)} (hP : P.IsWithin C) {l : Λ × ℝ}
    (hl : ∀ᶠ m in 𝓝 l, P.AgreesAt m p m.1) {T' : MetricFrame I M 4} {F' : QuaternionBundle T'}
    (h : F'.IsRelative F C) {x} {A : M → FormSpace} (hA : A ∈ (h.ends W hp.mem).withLimits x) :
    ((h.carryFamily hp.isClosed hP).problem fun _ _ => ()).IsRegularTo {(l, A)} (k + 1) := by
  classical
  let p' := (h.carryFamily hp.isClosed hp.isWithin).problem fun _ _ => ()
  let P' := (h.carryFamily hp.isClosed hP).problem fun _ _ => ()
  -- the family without the parameter has the same terms at connections
  let P₁ : Problem F'.theory (Λ × ℝ) Unit :=
    { P' with term := fun m => if P.AgreesAt m p m.1 then p'.term m.1 else P'.term m }
  have h1 : P'.Coincides P₁ := by
    refine ⟨rfl, rfl, fun {A w} m hA hw => ?_⟩
    by_cases hm : P.AgreesAt m p m.1
    · have h2 := hA.1.add (QuaternionBundle.isConnection_toForm hw)
      obtain ⟨B, hB, hBA⟩ := h.exists_eqOn hp.isClosed h2
      exact (congrFun (if_pos hm) _).trans
        ((h.term_carryFamily hp.isClosed hp.isWithin hB h2 hBA m.1).trans
          ((congrFun hm.2 B).symm.trans (h.term_carryFamily hp.isClosed hP hB h2 hBA m).symm))
    · exact congrFun (if_neg hm) _
  have h2 : P₁.AgreesNear (p'.comp Prod.fst) (l.1, l.2) := hl.mono fun m hm =>
    ⟨congrArg h.isIdentification_frame.carryMetric hm.1, if_pos hm, rfl⟩
  exact h1.isRegularTo_iff.1 (h2.isRegularTo_iff.2 ((hp.isRegularTo h x).mono
    (singleton_subset_iff.2 ⟨hA, mem_univ _⟩)))

variable [SigmaCompactSpace M] [Finite κ] [∀ k, PreconnectedSpace (N k).Slice]
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} (hG : ∀ k, (N k).IsUniformGroup (G k))
  (hN : ∀ k, (N k).IsMorse)
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ k, (N k).IsSymmetryGroup (G k) ∧
    (N k).IsDetected (G k) ∧ ∃ p, 0 < ε k * p.1 ∧ (W.endAt k).map p ∈ U) {Q : Perturbation F}
  {R : ℝ}
include hG hN hM

/-- **Two data which are regular on all bundles** are joined by such a path.  It stays in each set
`𝒮` which contains the straight path and does not change under terms which are given slice by slice.
-/
theorem Family.IsRegularBelow.exists_isPathTo (hQ : W.IsLate Q.toFun R)
    (hQG : (1, Q.toFun) ∈ F.commutingData (W.symmetries G)) {p q : Family F Unit}
    (hp : p.IsIn W Q (W.slicedData R ∩ F.commutingData (W.symmetries G)))
    (hq : q.IsIn W Q (W.slicedData R ∩ F.commutingData (W.symmetries G)))
    (hpr : p.IsRegularBelow W C univ 0) (hqr : q.IsRegularBelow W C univ 0)
    {𝒮 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))} (h𝒮 : Q.IsPathClosed 𝒮)
    (h𝒮' : ∀ {g τ σ}, (g, τ) ∈ 𝒮 → W.IsSlicewise G σ → (g, σ + τ) ∈ 𝒮)
    (hp𝒮 : (p.metric (), p.term ()) ∈ 𝒮) (hq𝒮 : (q.metric (), q.term ()) ∈ 𝒮) :
    ∃ P : Family F (Unit × ℝ),
      P.IsIn W Q (W.slicedData R ∩ F.commutingData (W.symmetries G)) ∧
      P.IsRegularBelow W C univ 1 ∧ P.IsPathTo p q ∧ ∀ l, (P.metric l, P.term l) ∈ 𝒮 := by
  have h𝒟 := (QuaternionBundle.Ends.isPathClosed_slicedData hQ).inter_commutingData hQG
  obtain ⟨P₀, hP₁, ht, U, V, hU, hUc, hV, hUV, h0⟩ :=
    Family.IsIn.exists_isPathTo_of_agreesAt (𝒟 := _ ∩ 𝒮)
      (⟨hp.toIsOver, fun l => ⟨hp.mem l, hp𝒮⟩⟩ : p.IsIn W Q (_ ∩ 𝒮))
      (⟨hq.toIsOver, fun l => ⟨hq.mem l, hq𝒮⟩⟩ : q.IsIn W Q (_ ∩ 𝒮))
      ⟨fun h hc hτ => ⟨h𝒟.switch_mem h.1 hc hτ, h𝒮.switch_mem h.2 hc hτ⟩,
        fun h hc hG => ⟨h𝒟.shrink_mem h.1 hc hG, h𝒮.shrink_mem h.2 hc hG⟩⟩
  have hP₀ : P₀.IsIn W Q (W.slicedData R ∩ F.commutingData (W.symmetries G)) :=
    ⟨hP₁.toIsOver, fun l => (hP₁.mem l).1⟩
  have hP₀' : P₀.IsWithin C :=
    ⟨hP₀.fixedTerm_eq.trans hp.fixedTerm_eq.symm ▸ hpr.isWithin.fixedTerm, fun m =>
      (ht ⟨m, rfl⟩).elim (fun ⟨n, hn⟩ => hn ▸ hpr.isWithin.localTerm n)
        fun ⟨n, hn⟩ => hn ▸ hqr.isWithin.localTerm n⟩
  have hr {P : Family F (Unit × ℝ)} (hP : P.IsWithin C) {l : Unit × ℝ}
      (hl : (∀ᶠ m in 𝓝 l, P.AgreesAt m p m.1) ∨ ∀ᶠ m in 𝓝 l, P.AgreesAt m q m.1)
      {T' : MetricFrame I M 4} {F' : QuaternionBundle T'} (h : F'.IsRelative F C) {x}
      {A : M → FormSpace} (hA : A ∈ (h.ends W hpr.mem).withLimits x) :
      ((h.carryFamily hpr.isClosed hP).problem fun _ _ => ()).IsRegularTo {(l, A)} 1 :=
    hl.elim (fun hl => hpr.isRegularTo_singleton hP hl h hA)
      fun hl => hqr.isRegularTo_singleton hP hl h hA
  obtain ⟨P, hP, ⟨K, hKU, hK, hPK⟩, hPr, hPs⟩ := hP₀.exists_isRegularBelow hG hN hM hU hUc hV
    (fun l hl => hUV (hU.frontier_eq ▸ hl).2) le_rfl ⟨hpr.isClosed, hpr.mem, hP₀',
      fun h x z hz => hr hP₀' ((h0 P₀ ∅ (empty_subset U) isCompact_empty fun _ _ => ⟨rfl, rfl⟩).2 _
        hz.2.2 (notMem_empty _)) h hz.2.1 z ⟨hz.1, rfl⟩⟩
  have h1 := h0 P K hKU hK hPK
  refine ⟨P, hP, ⟨hPr.isClosed, hPr.mem, hPr.isWithin, fun h x z hz => ?_⟩, h1.1, fun l => ?_⟩
  swap
  · obtain ⟨h2, σ, h3, h4⟩ := hPs l
    exact h2 ▸ h4 ▸ h𝒮' (hP₁.mem l).2 h3
  by_cases hzU : z.1 ∈ U
  · exact hPr.isRegularTo h x z ⟨hz.1, hz.2.1, subset_closure hzU⟩
  · exact hr hPr.isWithin (h1.2 _ (hUV hzU) fun h => hzU (hKU h)) h hz.2.1 z ⟨hz.1, rfl⟩

end FurtherProofs.Orbifold
