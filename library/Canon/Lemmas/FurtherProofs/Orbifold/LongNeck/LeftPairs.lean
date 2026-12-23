/-
Pairs of solutions on the halves of a neck which are given by the solution on the left half.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cardinality
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.OrbitPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedOrbits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CoarserCounts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SymmetricSolutions

/-!
# Pairs of solutions and solutions on the left half

The solutions on an orbifold with a long neck are near pairs of solutions on the halves which have
the same limit on the neck.  If all solutions on the right half correspond under automorphisms and
have all limits, then the pairs modulo automorphisms are the solutions on the left half.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.orbitNumber_one_eq_ncard`: the number of solutions
  modulo automorphisms is a number of orbits.
* `FurtherProofs.Orbifold.LongNeck.ncard_orbitPairs_eq_orbitNumber`: **the number of pairs**.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {𝒰 : Subgroup (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {P : Family F Unit}

/-- **The number of solutions without signs** modulo automorphisms which commute with the
perturbation is the number of orbits of regular solutions. -/
theorem QuaternionBundle.orbitNumber_one_eq_ncard (h𝒰 : F.innerAutomorphisms ≤ 𝒰)
    (hP : (P.metric (), P.term ()) ∈ F.commutingData 𝒰) (K : Set (Unit × (M → FormSpace))) :
    F.orbitNumber 𝒰 (P.problem fun _ _ => ()) K 1 =
      (Quot.mk (F.AreSymmetric 𝒰) '' {A | ((), A) ∈ (P.problem fun _ _ => ()).solutions K ∧
        (P.problem fun _ _ => ()).IsRegular ((), A)}).ncard := by
  have hs := (P.problem fun _ _ => ()).solutions_coarsen (r := F.AreSymmetric 𝒰) K
  rw [← Nat.card_coe_set_eq]
  refine Problem.count_one_eq_natCard (f := fun A : {A | ((), A) ∈
      (P.problem fun _ _ => ()).solutions K ∧ (P.problem fun _ _ => ()).IsRegular ((), A)} =>
        (⟨_, A.1, A.2, rfl⟩ : Quot.mk (F.AreSymmetric 𝒰) '' _)) (fun ⟨_, A, hA, h⟩ =>
          ⟨⟨A, hA⟩, Subtype.ext h⟩) (φ := fun A => ((), A.1)) (fun A => ⟨hs.superset A.2.1, A.2.2⟩)
            (fun y hy hr => ⟨⟨y.2, hs.subset hy, hr⟩, rfl, (F.theory.coarsen _).equivalence.refl _⟩)
              (fun A B => ?_) fun y hy y' hy' _ h hr => ?_
  · refine Subtype.ext_iff.trans (Iff.trans ?_ (and_iff_right rfl).symm)
    refine Iff.trans ?_ (isGaugeEquivalent_coarsen_iff h𝒰 A.2.1.1.isField B.2.1.1.isField).symm
    exact ⟨fun h => (equivalence_areSymmetric (F := F) (𝒰 := 𝒰)).eqvGen_iff.1 (Quot.eqvGen_exact h),
      fun h => Quot.sound h⟩
  · have h1 := (isGaugeEquivalent_coarsen_iff h𝒰 (hs.subset hy).1.isField
      (hs.subset hy').1.isField).1 h
    exact (h1.isSolution (c := fun _ => ()) (fun _ => hP) (hs.subset hy).1).2.2 hr

end

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L] [T2Space L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} [I₂.Boundaryless] {R : Type*}
  [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R] [BorelSpace R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ κ' : Type*} [Finite κ] {K : SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim (fun _ : Fin 1 => K) N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim (fun _ : Fin 1 => K) N') (Sum.elim (fun _ => -1) ε')}
  {Q' : Family F' Unit} {Q'' : Family F'' Unit} {GK : Subgroup (K.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {G' : ∀ k, Subgroup ((N' k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

/-- **Pairs of solutions** on the halves of a neck are solutions on the left one, if each limit on
the neck belongs to exactly one orbit of solutions on the right one. -/
theorem LongNeck.ncard_orbitPairs_eq_orbitNumber (hK : K.IsMorse) (hN : ∀ k, (N k).IsMorse)
    (hL : ∀ S : Set L, IsClopen S → S.Nonempty → ∃ y ∈ S, 0 < W'.time y)
    (hQ' : Q'.IsCylindrical W')
    (hG : ∀ k, (Sum.elim (fun _ : Fin 1 => K) N k).bundle.innerAutomorphisms ≤
      (Sum.rec (fun _ => GK) G :
        ∀ k, Subgroup ((Sum.elim (fun _ : Fin 1 => K) N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) k)
    (hQG : (Q'.metric (), Q'.term ()) ∈ F'.commutingData (W'.symmetries (Sum.rec (fun _ => GK) G)))
    (hKO : Subsingleton (K.Orbit GK)) {t : ∀ k, (N' k).Orbit (G' k)}
    (h1 : ∀ {y y' B B'}, ((), B) ∈ (Q''.problem fun _ _ => ()).solutions
        {z | z.2 ∈ W''.withLimits y} → (Q''.problem fun _ _ => ()).IsRegular ((), B) →
      ((), B') ∈ (Q''.problem fun _ _ => ()).solutions {z | z.2 ∈ W''.withLimits y'} →
      (Q''.problem fun _ _ => ()).IsRegular ((), B') →
        F''.AreSymmetric (W''.symmetries (Sum.rec (fun _ => GK) G')) B B')
    (h2 : ∀ b (hb : K.term.IsCritical b), ∃ (B : R → FormSpace) (y : ∀ k, (N' k).CriticalClass)
      (b' : ∀ k, (N' k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]),
      ((), B) ∈ (Q''.problem fun _ _ => ()).solutions {z | z.2 ∈ W''.withLimits
        (Sum.rec (fun _ => (⟦⟨b, hb⟩⟧ : K.CriticalClass)) y)} ∧
      (Q''.problem fun _ _ => ()).IsRegular ((), B) ∧ W''.IsAsymptotic B (Sum.rec (fun _ => b) b') ∧
        ∀ k, SliceDatum.orbit (G' k) (y k) = t k)
    (s : ∀ k, (N k).Orbit (G k)) (u : K.Orbit GK) :
    ((LongNeck.orbitPairs W' W'' Q' Q'' GK G G' s t).ncard : ℤ) =
      F'.orbitNumber (W'.symmetries (Sum.rec (fun _ => GK) G)) (Q'.problem fun _ _ => ())
        {z | z.2 ∈ W'.withOrbits (Sum.rec (fun _ => GK) G) (Sum.rec (fun _ => u) s)} 1 := by
  rw [QuaternionBundle.orbitNumber_one_eq_ncard
    (QuaternionBundle.innerAutomorphisms_le_symmetries hG) hQG]
  have hKN : ∀ k, (Sum.elim (fun _ : Fin 1 => K) N k).IsMorse := Sum.rec (fun _ => hK) hN
  have (k : Fin 1 ⊕ κ) : ConnectedSpace (Sum.elim (fun _ : Fin 1 => K) N k).Slice :=
    (hKN k).connectedSpace
  have h3 : InjOn Prod.fst (LongNeck.orbitPairs W' W'' Q' Q'' GK G G' s t) := by
    rintro _ ⟨x, y, v, A, B, -, -, hp, rfl⟩ _ ⟨x', y', v', A', B', -, -, hp', rfl⟩ h
    exact Prod.ext h (Quot.sound (h1 ⟨hp.mem_right.1, hp.mem_right.2.1⟩ hp.isRegular_right
      ⟨hp'.mem_right.1, hp'.mem_right.2.1⟩ hp'.isRegular_right))
  rw [← h3.ncard_image]
  refine congrArg (fun S : Set _ => (S.ncard : ℤ)) (Subset.antisymm ?_ ?_)
  · rintro _ ⟨_, ⟨x, y, v, A, B, hx, -, hp, rfl⟩, rfl⟩
    exact ⟨A, ⟨⟨hp.mem_left.1, Sum.rec v x, Sum.rec (fun k => hKO.elim _ _) hx, hp.mem_left.2.1⟩,
      hp.isRegular_left⟩, rfl⟩
  · rintro _ ⟨A, ⟨⟨hA, x, hx, hAx⟩, hr⟩, rfl⟩
    obtain ⟨g, hg, B₀, hB₀, h4⟩ := W'.exists_isAsymptotic (fun k => (hKN k).isRegular) hA.isField.1
      hAx (hQ'.isAdapted.exists_isSolutionAfter hA.isField.1 hA.equation_eq_zero)
    obtain ⟨⟨h5, h6, -⟩, B, hB, rfl, h7⟩ := QuaternionBundle.Ends.exists_isCritical_of_isRegular hQ'
      (F'.theory.isCondition_of_subsingleton fun (_ : Unit) _ => ()) hKN hL hA hAx hr
        ⟨g, hg, rfl⟩ h4
    obtain ⟨C, y, b', ⟨hC, hCy⟩, hCr, hCb, hy⟩ := h2 _ (B (.inl 0)).2
    have h8 : (Sum.rec (fun _ => (⟦B (.inl 0)⟧ : K.CriticalClass)) fun k => ⟦B (.inr k)⟧ :
        ∀ k, (Sum.elim (fun _ : Fin 1 => K) N k).CriticalClass) = fun k => ⟦B k⟧ :=
      funext (Sum.rec (fun k => by obtain rfl := Subsingleton.elim k 0; rfl) fun _ => rfl)
    refine ⟨(Quot.mk _ (F'.gaugeTransform g A), Quot.mk _ C), ⟨fun k => ⟦B (.inr k)⟧, y,
      fun _ => ⟦B (.inl 0)⟧, _, C, fun k => hx (.inr k), hy,
      ⟨⟨h5, h8 ▸ W'.near_subset B h7, trivial⟩, ⟨hC, hCy, trivial⟩, h6, hCr, _, _, h4, hCb,
        fun k => ?_⟩, rfl⟩, ?_⟩
    · obtain rfl := Subsingleton.elim k 0
      exact (hB (.inl 0)).symm
    · exact Quot.sound (QuaternionBundle.areSymmetric_of_isGaugeEquivalent
        (QuaternionBundle.innerAutomorphisms_le_symmetries hG) h5.isField hA.isField
          (.symm ⟨g, hg, rfl⟩))

end FurtherProofs.Orbifold
