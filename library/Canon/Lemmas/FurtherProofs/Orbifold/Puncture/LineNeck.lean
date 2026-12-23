/-
Solutions on a four-orbifold which consists of another one and a line over a link.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.LineSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LeftPairs
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.OrbitPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.OuterBoundary
import Canon.Lemmas.FurtherProofs.Orbifold.SignLift

/-!
# Lines over links

The link of a conical point is a three-orbifold whose flat connections correspond under
automorphisms.  A four-orbifold may consist of another one and a line over a link, with a neck
between them.  Then both have the same number of solutions modulo automorphisms, up to a boundary.

## Main result

* `FurtherProofs.Orbifold.ModTwoSlice.exists_orbitBoundary_eq_of_line`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set

noncomputable section

namespace FurtherProofs.Orbifold.ModTwoSlice

open OrbifoldSpace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {E₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*}
  [TopologicalSpace L] [OrbifoldSpace I₁ L] [T2Space L] [SigmaCompactSpace L] [MeasurableSpace L]
  [BorelSpace L] {K : ModTwoSlice} {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × K.datum.Slice) 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {κ : Type} [Fintype κ]
  {N : κ → ModTwoSlice} {ε : κ → ℝ} {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {W : F.Ends (Sum.elim (fun k => (N k).datum) fun _ : Fin 1 => K.datum) (Sum.elim ε fun _ => 1)}
  {W' : F'.Ends (Sum.elim (fun _ : Fin 1 => K.datum) fun k => (N k).datum)
    (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim (fun _ : Fin 1 => K.datum) fun _ : Fin 1 => K.datum)
    (Sum.elim (fun _ => -1) fun _ => 1)}
  {a : OpenPartialHomeomorph L M} {a' : OpenPartialHomeomorph (ℝ × K.datum.Slice) M}
  {c : Fin 1 → OpenPartialHomeomorph (ℝ × K.datum.Slice) M} {C : Set M} {C' : Set L} {ν : ℕ}
  {R r : ℝ} {U : ℝ × K.datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **A line over a link** does not change the number of solutions, up to a boundary.  The bundle
over the line is that of the cylinder with the fibres identified anew by `U`, and connections
without charge have the index zero there. -/
theorem exists_orbitBoundary_eq_of_line (hK : K.IsLink) (h : IsJoin F W' W'' a a' c)
    (hWa : ∀ k t y, 0 < ε k * t →
      (W.endAt (.inl k)).map (t, y) = a ((W'.endAt (.inr k)).map (t, y)))
    (hWa' : ∀ t y, 0 < t → (W.endAt (.inr 0)).map (t, y) = a' ((W''.endAt (.inr 0)).map (t, y)))
    (hν : 1 < ν) (hM : HasIndexStep ν I M) (hL : HasIndexStep ν I₁ L) (hMs : IsSharp I M)
    (hLs : IsSharp I₁ L) (hMc : ∀ x : M, HasSignChart 4 I x)
    (hMi : ∀ x : M, ¬IsClopenOnStrata I {x}) (hLi : ∀ x : L, ¬IsClopenOnStrata I₁ {x})
    (hMe : ∀ S : Set M, IsClopen S → S.Nonempty → ∃ k, (N k).datum.IsSymmetryGroup (G k) ∧
      (N k).datum.IsDetected (G k) ∧ ∃ p, 0 < ε k * p.1 ∧ (W.endAt (.inl k)).map p ∈ S)
    (hLe : ∀ S : Set L, IsClopen S → S.Nonempty → ∃ y ∈ S, 0 < W'.time y)
    (hMC : ∀ S, IsClopenOnStrata I S → (S ∩ C).Nonempty → ∃ y ∈ S, 0 < W.time y)
    (hLC : ∀ S, IsClopenOnStrata I₁ S → (S ∩ C').Nonempty → ∃ y ∈ S, 0 < W'.time y)
    (hG : ∀ k, (N k).datum.IsUniformGroup (G k))
    (hN : ∀ k, IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) (N k).datum.Slice))ᶜ)
    (hN₀ : IsSlight (𝓡 3) (regular : Set (Cover (𝓡 3) K.datum.Slice))ᶜ)
    -- the line
    [SimplyConnectedSpace (Cover (𝓡 3) K.datum.Slice)] {s₀ : Finset (Move (𝓡 3) K.datum.Slice)}
    (hs₀ : IsUniformized (univ : Set (Cover (𝓡 3) K.datum.Slice)) s₀) (hd : W''.HasIndices 0 0)
    (hT : K.datum.frame.cylinder.IsPositive T'' (.refl _))
    (hU : K.datum.bundle.cylinder.toMetricBundle.IsCovered F''.toMetricBundle (.refl _) U)
    (hUm : ∀ x p q, U x (p * q) = U x p * U x q)
    (hUr : ∀ t y, t < -r → (W''.endAt (.inl 0)).map (t, y) = (t, y) ∧ U (t, y) = .refl ℝ ℍ[ℝ])
    -- the data
    {B : Set K.datum.Slice} (hCB : ∀ φ ∈ neckSlices W' W'' a a' (fun k => c k) 0, φ ⁻¹' C = B)
    (hR : 0 < R) {P : Family F Unit}
    (hP : IsRegularDatum P (N := outerSlice N K) W (outerGroups (fun _ => K.datum) G) C)
    (hP1 : P.metric () = 1) (hPR : P.IsWithin {x | R ≤ W.time x}) (hPl : W.IsLate (P.term ()) R)
    {Q : Family F' Unit} (hQ : Q.IsCylindrical W') (hQ1 : Q.metric () = 1)
    (hQR : Q.IsWithin {x | R ≤ W'.time x}) (hQl : W'.IsLate (Q.term ()) R)
    (hQC : Q.IsWithin (a ⁻¹' C)) (hQG : (Q.metric (), Q.term ()) ∈ F'.commutingData
      (W'.symmetries (Sum.rec (fun _ => K.datum.bundle.automorphisms) G)))
    (hQr : Q.IsRegularBelow W' C' univ 0) (t : K.datum.Orbit K.datum.bundle.automorphisms) :
    ∃ f, ∀ s, (W.outerNumber G P s fun _ => t : ZMod 2) +
        F'.orbitNumber (W'.symmetries (Sum.rec (fun _ => K.datum.bundle.automorphisms) G))
          (Q.problem fun _ _ => ()) {z | z.2 ∈ W'.withOrbits
            (Sum.rec (fun _ => K.datum.bundle.automorphisms) G) (Sum.rec (fun _ => t) s)} 1 =
      orbitBoundary G ε f s := by
  have hKc : ConnectedSpace K.datum.Slice := K.connectedSpace
  obtain ⟨Z, hZ⟩ := hK.isUniformGroup.exists_isStabilizer
  -- the line
  have hRC (S : Set (ℝ × K.datum.Slice)) (hS : IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) S)
      (hne : S.Nonempty) : ∃ y ∈ S, 0 < W''.time y := by
    obtain ⟨p, hp⟩ := hne
    have h1 : (0 : ℝ) < -1 * -(max r 0 + 1) := by linarith [le_max_right r 0]
    refine ⟨_, (hS.mem_iff p.2 _ (-(max r 0 + 1))).1 hp, ?_⟩
    exact (h1.trans_eq (W''.time_map (.inl 0) (p := (-(max r 0 + 1), p.2)) h1).symm).trans_eq
      (congrArg W''.time (hUr _ p.2 (by linarith [le_max_left r 0])).1)
  have hRi (x : ℝ × K.datum.Slice) : ¬IsClopenOnStrata (𝓘(ℝ, ℝ).prod (𝓡 3)) {x} := fun hx => by
    have h1 : ((x.1 + 1, x.2) : ℝ × K.datum.Slice) = x := (hx.mem_iff x.2 x.1 (x.1 + 1)).1 rfl
    simpa using congrArg Prod.fst h1
  have h0 (S) : ((0 : Perturbation F'').family Unit).IsWithin S :=
    ⟨⟨empty_subset _, fun _ _ _ => rfl⟩, Empty.rec⟩
  have h0' (A p) : ((0 : Perturbation F'').family Unit).term () A p = 0 :=
    congrFun (congrFun (Perturbation.family_term 0 ()) A) p
  let K' (k : Fin 1 ⊕ Fin 1) := Sum.elim (fun _ : Fin 1 => K.datum) (fun _ : Fin 1 => K.datum) k
  let G'' (k) : Subgroup ((K' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :=
    k.rec (fun _ => K.datum.bundle.automorphisms) fun _ => K.datum.bundle.automorphisms
  have hG'' (k) : (K' k).IsUniformGroup (G'' k) := by
    rcases k with k | k <;> exact hK.isUniformGroup
  have hG₁ (k) : (K' k).bundle.automorphisms ≤ G'' k := by
    rcases k with k | k <;> exact le_rfl
  -- automorphisms of the left part
  have hGi (V) (hV : V ∈ W.symmetries (outerGroups (fun _ => K.datum) G)) :
      (fun x => V (a x)) ∈ W'.symmetries (Sum.rec (fun _ => K.datum.bundle.automorphisms) G) := by
    obtain ⟨hV, R₁, h1⟩ := hV
    have h2 := h.comp_left_mem_automorphisms hV
    refine ⟨h2, max R₁ 0, Sum.rec (fun k t ht => W'.slice_mem_automorphisms h2
      (k := .inl k) ((le_max_right _ _).trans_lt ht)) fun k t ht => ?_⟩
    have h3 := h1 (.inl k) t ((le_max_left _ _).trans_lt ht)
    have h4 (y) := congrArg V (hWa k t y ((le_max_right _ _).trans_lt ht))
    exact (funext h4).subst (motive := (· ∈ G k)) h3
  obtain ⟨f, hf⟩ := exists_orbitBoundary_eq_orbitPairs (N := outerSlice N K) (K := K)
    (ε := Sum.elim ε fun _ => 1) (G := outerGroups (fun _ => K.datum) G)
    (GK := K.datum.bundle.automorphisms) (W := W) (W' := W') (W'' := W'') (C'' := univ) (ν'' := 2)
    h hWa (fun k t y ht => by
      obtain rfl := Subsingleton.elim k 0
      exact hWa' t y ((one_mul t).subst ht)) hν (zero_lt_one.trans hν) two_pos hM hL
    K.datum.hasIndexStep.prod hMs hLs IsNearlyDouble.isSharp.prod hMc
    (fun x => let ⟨_, h1, _⟩ := h.agreesAlong_left.isPositive x (h.source_left ▸ mem_univ x)
      .of_isLift h1 (hMc _))
    (fun x => let ⟨_, h1, _⟩ := h.agreesAlong_right.isPositive x (h.source_right ▸ mem_univ x)
      .of_isLift h1 (hMc _)) hMi hLi hRi
    (fun S hS hne => let ⟨k, h1⟩ := hMe S hS hne; ⟨.inl k, h1⟩) hLe
    (fun S hS => hRC S (isClopenOnStrata hS)) hMC hLC
    (fun S hS hne => hRC S hS (hne.mono inter_subset_left))
    (Sum.rec hG fun _ => hK.isUniformGroup) (Sum.rec hN fun _ => hN₀) hK.isUniformGroup hZ hGi hCB
    hR hP hP1 hPR hPl hQ hQ1 hQR hQl hQC hQG hQr (isCylindrical_zero W'' hK.term_eq_zero) rfl (h0 _)
    ⟨fun _ _ => h0' _ _, fun _ _ _ _ _ _ _ _ => (h0' _ _).trans (h0' _ _).symm⟩ (h0 _)
    (QuaternionBundle.mem_commutingData_zero _)
    (isRegularBelow_zero W'' hK.term_eq_zero K.isRegular hd hs₀)
    (liftsStabilizers_zero (G := G'') W'' hK.term_eq_zero K.isRegular hd hT hU hUm hUr hG'' hG₁ hZ)
  refine ⟨fun s => f fun k => k.rec s fun _ => t, fun s => ?_⟩
  rw [← orbitBoundary_outerGroups hK f s fun _ => t, ← hf]
  refine congrArg₂ (· + ·) rfl ?_
  have h5 := LongNeck.ncard_orbitPairs_eq_orbitNumber (W' := W') (W'' := W'')
    (Q'' := (0 : Perturbation F'').family Unit) (G := G)
    (G' := fun _ => K.datum.bundle.automorphisms) (t := fun _ => t) K.isMorse
    (fun k => (N k).isMorse) hLe hQ (Sum.rec (fun _ => hK.isUniformGroup.innerAutomorphisms_le)
      fun k => (hG k).innerAutomorphisms_le) hQG hK.subsingleton
    (areSymmetric_of_isRegular (G := G'') W'' hK.term_eq_zero K.isRegular hd hT hU hUm hUr hG'' hG₁
      hK.isUniformGroup hK.subsingleton)
    (fun b hb => by
      obtain ⟨A, B', h6, h7, h8⟩ := exists_isRegular_of_isCritical W'' hK.term_eq_zero K.isRegular
        hd hs₀ hT hU hUm hUr hb
      exact ⟨A, fun _ => ⟦B'⟧, fun _ => B'.1, h6, h7, h8, fun _ => hK.subsingleton.elim _ _⟩) s t
  exact (congrArg (Int.cast : ℤ → ZMod 2) h5.symm).trans (Int.cast_natCast _)

end FurtherProofs.Orbifold.ModTwoSlice
