/-
Solutions over orbifolds which correspond under automorphisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Parts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.HiddenGroup
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.StaticLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SymmetricFields

/-!
# Solutions which correspond under automorphisms

Automorphisms which commute with a perturbation carry solutions to solutions.  If there are finitely
many gauge classes of regular solutions with given limits, then the orbit of each solution consists
of finitely many gauge classes.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.equivalence_areSymmetric`: an equivalence relation.
* `FurtherProofs.Orbifold.QuaternionBundle.AreSymmetric.isSolution`: solutions which correspond.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_finite_of_isCounted`: **orbits of finitely
  many gauge classes**.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.InstantonKnot (formMap_one_apply)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {𝒰 : Subgroup (M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {P : Family F Λ} {c : Λ → Φ} {l : Λ}
  {A B : M → FormSpace}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- To correspond under automorphisms in a group is an equivalence relation. -/
theorem equivalence_areSymmetric : Equivalence (F.AreSymmetric 𝒰) :=
  ⟨fun A => ⟨1, one_mem _, 0, isTurn_one, funext fun x => (IsTurn.carry_apply _ A x).trans
    ((add_zero _).trans (PiLp.ext fun i => formMap_one_apply _ _ i))⟩, .symm, .trans⟩

/-- **Solutions which correspond** under automorphisms which commute with the perturbation. -/
theorem AreSymmetric.isSolution (h : F.AreSymmetric 𝒰 A B)
    (hP : ∀ l, (P.metric l, P.term l) ∈ F.commutingData 𝒰)
    (hA : (P.problem fun l _ => c l).IsSolution (l, A)) :
    (P.problem fun l _ => c l).IsSolution (l, B) ∧
      ((P.problem fun l _ => c l).IsRegular (l, B) ↔
        (P.problem fun l _ => c l).IsRegular (l, A)) := by
  obtain ⟨U, hU, b, h, rfl⟩ := h
  have h1 : h.IsImage (P.problem fun l _ => c l) (P.problem fun l _ => c l) :=
    ⟨fun _ _ => rfl, fun l A x hA => hP l U hU b h A hA x, fun _ _ => rfl⟩
  set e := h1.transfer.isomorphism
  have h2 : e.pairs (l, A) = (l, h.carry A) := rfl
  have h3 := e.isRegular_iff hA
  have h4 := (e.isSolution_iff l A).2 hA
  rw [h2] at h3
  exact ⟨h4, h3⟩

namespace Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.Ends N ε} {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

/-- **Orbits of finitely many gauge classes.**  Let the regular solutions with given limits have
finitely many classes.  Then finitely many connections represent all of them, and also the
connections which correspond to them under automorphisms. -/
theorem exists_finite_of_isCounted [Finite κ] [∀ k, Finite (N k).CriticalClass]
    (hG : ∀ k, (N k).IsUniformGroup (G k))
    (hP : ∀ l, (P.metric l, P.term l) ∈ F.commutingData (W.symmetries G))
    (hf : ∀ x, (P.problem fun l _ => c l).IsCounted {z | z.2 ∈ W.withLimits x} 1) :
    ∃ S : Set (M → FormSpace), S.Finite ∧ (∀ D ∈ S, F.theory.IsField D) ∧
      ∀ x l A, A ∈ W.withLimits x →
        (P.problem fun l _ => c l).IsSolution (l, A) →
          (P.problem fun l _ => c l).IsRegular (l, A) → (∃ D ∈ S, F.IsGaugeEquivalent D A) ∧
            ∀ C, F.AreSymmetric (W.symmetries G) A C → ∃ D ∈ S, F.IsGaugeEquivalent D C := by
  choose R hR hR' using fun x => (hf x).exists_finset
  have key (x l A) (hx : A ∈ W.withLimits x) (hA : (P.problem fun l _ => c l).IsSolution (l, A))
      (hr : (P.problem fun l _ => c l).IsRegular (l, A)) :
      ∃ D ∈ ⋃ x, Prod.snd '' (R x : Set (Λ × (M → FormSpace))), F.IsGaugeEquivalent D A := by
    obtain ⟨r, ⟨h1, -, h2⟩, -⟩ := hR' x (l, A) ⟨hA, hx⟩ hr
    exact ⟨r.2, mem_iUnion.2 ⟨x, r, h1, rfl⟩, h2⟩
  refine ⟨_, finite_iUnion fun x => (R x).finite_toSet.image Prod.snd, fun D hD => ?_,
    fun x l A hx hA hr => ⟨key x l A hx hA hr, fun C hC => ?_⟩⟩
  · obtain ⟨x, r, hr, rfl⟩ := mem_iUnion.1 hD
    exact (hR x r hr).1.1.isField
  obtain ⟨h1, h2⟩ := hC.isSolution hP hA
  obtain ⟨U, hU, b, h, rfl⟩ := hC
  obtain ⟨y, hy⟩ := exists_carry_mem_withLimits hG hU h hx
  exact key y l _ hy h1 (h2.2 hr)

end Ends

end FurtherProofs.Orbifold.QuaternionBundle
