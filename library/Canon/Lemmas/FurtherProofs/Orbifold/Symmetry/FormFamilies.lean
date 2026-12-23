/-
Families of equations on a bordism which automorphisms keep, with signs which belong to a two-form.
-/
import Canon.Lemmas.Algebra.SumPi
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Parts
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FiniteZero
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.KeptSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitMatrices
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitNumbers

/-!
# Families whose solutions are counted modulo automorphisms

Groups of automorphisms act on the slices at the ends of a bordism.  Let the automorphisms of the
bundle whose slices are in these groups keep a family of equations, and let its signs belong to a
two-form.  The numbers of solutions for limits which correspond agree, and the numbers of solutions
modulo automorphisms are sums of them.

## Main definition

* `FurtherProofs.Orbifold.Bordism.Model.IsFormFamily`: such families.

## Main results

* `FurtherProofs.Orbifold.Bordism.Model.IsFormFamily.entries_congr`,
  `FurtherProofs.Orbifold.Bordism.Model.IsFormFamily.hiddenOrder_dvd_entries`: the numbers of
  solutions for given limits.
* `FurtherProofs.Orbifold.Bordism.Model.IsFormFamily.orbitNumber_eq`,
  `FurtherProofs.Orbifold.Bordism.Model.IsFormFamily.relIndex_dvd_and_orbitNumber_eq_div`: **the
  numbers of solutions modulo automorphisms** are sums over the limits, and quotients.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {N : ι → FloerSlice}
  {N' : κ → FloerSlice} {X : Bordism N N'} {S : ∀ i, (N i).Symmetry}
  {S' : ∀ k, (N' k).Symmetry} {r : ι → ℕ} {r' : κ → ℕ}

/-- The solutions of the family `P` with parameters in `V` can be counted modulo automorphisms: the
automorphisms keep `P`, and the orientations `o` belong to the two-form `w`. -/
structure Model.IsFormFamily (m : X.Model) (S : ∀ i, (N i).Symmetry) (S' : ∀ k, (N' k).Symmetry)
    (r : ι → ℕ) (r' : κ → ℕ) (w : m.bundle.TwoForm) {Λ : Type} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] (P : Family m.bundle Λ)
    (o : ∀ x, P.Signs (m.ends.withLimits x)) (V : Set Λ) : Prop where
  isRegularOver : P.IsRegularOver m.ends (fun _ _ => ()) V 0
  mem_commutingData (l : Λ) :
    (P.metric l, P.term l) ∈ m.bundle.commutingData (m.ends.symmetries (groups S S'))
  isCoherent : IsCoherent r r' P o
  isOrientedBy : m.ends.IsOrientedBy (normalSigns S S') (Sum.elim r r') w o

variable {m : X.Model} {w : m.bundle.TwoForm} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] {P : Family m.bundle Λ} {o : ∀ x, P.Signs (m.ends.withLimits x)}
  {V : Set Λ}

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- The sign of a solution with given limits. -/
theorem solutionSign_eq {z : Λ × (X.Space → FormSpace)} {x} (hz : z.2 ∈ m.ends.withLimits x) :
    solutionSign o z = (o x).sgn z ((P.problem fun _ _ => ()).linearization z) := by
  have h : ∃ x, z.2 ∈ m.ends.withLimits x := ⟨x, hz⟩
  rw [solutionSign, dif_pos h]
  obtain rfl := QuaternionBundle.Ends.eq_of_mem_withLimits h.choose_spec hz
  rfl

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- The numbers of solutions for given limits. -/
private theorem entries_eq_count (z : ∀ e, (slice N N' e).CriticalClass) :
    entries o (P.problem fun _ _ => ()) V (fun i => z (.inl i)) (fun k => z (.inr k)) =
      (P.problem fun _ _ => ()).count {p | p.2 ∈ m.ends.withLimits z ∧ p.1 ∈ V}
        (solutionSign o) := by
  obtain ⟨x, y, rfl⟩ : ∃ x y, z = limits x y :=
    ⟨fun i => z (.inl i), fun k => z (.inr k), funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩
  classical
  exact finsum_congr fun c => if_ctx_congr .rfl (fun _ => (solutionSign_eq c.out.2.2.1).symm)
    fun _ => rfl

namespace Model.IsFormFamily

variable (h : m.IsFormFamily S S' r r' w P o V)
include h

/-- What the counts modulo automorphisms use. -/
private theorem isSymmetryGroup_and (hm : ∃ l, P.metric l = 1) :
    (∀ e, (slice N N' e).IsSymmetryGroup (groups S S' e)) ∧ (∀ e, (slice N N' e).IsMorse) ∧
    (∀ l A B, (P.problem fun _ _ => ()).IsSolution (l, A) →
      (P.problem fun _ _ => ()).IsRegular (l, A) → (∃ x, A ∈ m.ends.withLimits x) →
      m.bundle.AreSymmetric (m.ends.symmetries (groups S S')) A B →
        solutionSign o (l, A) = solutionSign o (l, B)) ∧
    ∀ x, (P.problem fun _ _ => ()).IsCounted {z | z.2 ∈ m.ends.withLimits x ∧ z.1 ∈ V}
      (solutionSign o) := by
  have hN (e : ι ⊕ κ) : (slice N N' e).IsMorse := (Sum.elim N N' e).isMorse
  refine ⟨Sum.rec (fun i => (S i).isSymmetryGroup) fun k => (S' k).isSymmetryGroup, hN,
    fun l A B hA hR ⟨x, hx⟩ hAB => solutionSign_eq_of_areSymmetric h.isRegularOver.isCylindrical
      hm h.mem_commutingData h.isCoherent.isInvariant h.isOrientedBy hA hR hx hAB,
    fun x => ?_⟩
  have h1 := h.isRegularOver.isCounted le_rfl hN X.isLocallyDouble.hasIndexStep
    (fun _ => m.exists_time_pos) (Module.finrank_zero_of_subsingleton.trans_lt (by norm_num))
    (h.isCoherent.isInvariant x)
  refine ⟨fun z hz z' hz' hl he hr => ?_, h1.exists_finset⟩
  rw [solutionSign_eq hz.2.1, solutionSign_eq hz'.2.1]
  exact h1.eq_of_isGaugeEquivalent z hz z' hz' hl he hr

/-- The number of automorphisms which move no limits divides the numbers of solutions. -/
theorem hiddenOrder_dvd_entries (hm : ∃ l, P.metric l = 1) (x : ∀ i, (N i).Generator)
    (y : ∀ k, (N' k).Generator) :
    (m.ends.hiddenOrder : ℤ) ∣ entries o (P.problem fun _ _ => ()) V x y := by
  obtain ⟨hG, hN, hσ, hf⟩ := h.isSymmetryGroup_and hm
  exact (QuaternionBundle.Ends.hiddenOrder_dvd_count hG hN
    (fun U hU => m.exists_time_pos (isClopenOnStrata hU)) h.mem_commutingData (fun _ _ _ _ => rfl)
    hσ hf (limits x y)).trans (entries_eq_count (limits x y)).symm.dvd

/-- The numbers of solutions for limits which correspond agree. -/
theorem entries_congr (hm : ∃ l, P.metric l = 1) {z z' : ∀ e, (slice N N' e).CriticalClass}
    (hz : m.ends.limitSetoid (groups S S') z z') : entries o (P.problem fun _ _ => ()) V
      (fun i => z (.inl i)) (fun k => z (.inr k)) = entries o (P.problem fun _ _ => ()) V
        (fun i => z' (.inl i)) fun k => z' (.inr k) :=
  let ⟨hG, _, hσ, hf⟩ := h.isSymmetryGroup_and hm
  (entries_eq_count z).trans ((QuaternionBundle.Ends.count_eq_of_limitSetoid
    (fun e => (hG e).isUniformGroup) h.mem_commutingData (fun _ _ _ _ => rfl) hσ hf hz).trans
      (entries_eq_count z').symm)

omit h in
/-- **The numbers of solutions modulo automorphisms** are sums over the limits. -/
theorem orbitNumber_eq {P : Family m.bundle Unit} {o} (h : m.IsFormFamily S S' r r' w P o univ)
    (hm : P.metric () = 1) :
    (fun s t => QuaternionBundle.orbitNumber (m.ends.symmetries (groups S S'))
      (P.problem fun _ _ => ()) {z | z.2 ∈ m.ends.withOrbits (groups S S') (orbits s t)}
        (solutionSign o)) = toOrbits m.ends S S' fun x y =>
          entries o (P.problem fun _ _ => ()) univ x y / m.ends.hiddenOrder := by
  obtain ⟨hG, hN, hσ, hf⟩ := h.isSymmetryGroup_and ⟨(), hm⟩
  refine funext₂ fun s t => Eq.trans ?_ ((QuaternionBundle.Ends.orbitNumber_eq_orbitSum hG hN
    (fun U hU => m.exists_time_pos (isClopenOnStrata hU)) h.mem_commutingData (fun _ _ _ _ => rfl)
    hσ hf (orbits s t)).trans (congrArg (m.ends.orbitSum _ · _) (funext fun z =>
      congrArg (· / (m.ends.hiddenOrder : ℤ)) (entries_eq_count z).symm)))
  simp only [mem_univ, and_true]

omit h in
/-- **The numbers of solutions modulo automorphisms** as quotients: all automorphisms act freely on
the solutions, apart from the gauge transformations. -/
theorem relIndex_dvd_and_orbitNumber_eq_div {P : Family m.bundle Unit} {o}
    (h : m.IsFormFamily S S' r r' w P o univ) (hm : P.metric () = 1) (s : ∀ i, (S i).Orbit)
    (t : ∀ k, (S' k).Orbit) :
    (m.bundle.innerAutomorphisms.relIndex (m.ends.symmetries (groups S S')) : ℤ) ∣
        ∑ x with ∀ i, SliceDatum.orbit (S i).group (x i) = s i,
          ∑ y with ∀ k, SliceDatum.orbit (S' k).group (y k) = t k,
            entries o (P.problem fun _ _ => ()) univ x y ∧
      QuaternionBundle.orbitNumber (m.ends.symmetries (groups S S')) (P.problem fun _ _ => ())
          {z | z.2 ∈ m.ends.withOrbits (groups S S') (orbits s t)} (solutionSign o) =
        (∑ x with ∀ i, SliceDatum.orbit (S i).group (x i) = s i,
          ∑ y with ∀ k, SliceDatum.orbit (S' k).group (y k) = t k,
            entries o (P.problem fun _ _ => ()) univ x y) /
              m.bundle.innerAutomorphisms.relIndex (m.ends.symmetries (groups S S')) := by
  classical
  obtain ⟨hG, hN, hσ, hf⟩ := h.isSymmetryGroup_and ⟨(), hm⟩
  let (e : ι ⊕ κ) : Fintype (slice N N' e).CriticalClass :=
    inferInstanceAs (Fintype (Sum.elim N N' e).Generator)
  have h1 := QuaternionBundle.Ends.relIndex_dvd_and_orbitNumber_eq_div hG hN
    (fun U hU => m.exists_time_pos (isClopenOnStrata hU)) h.mem_commutingData (fun _ _ _ _ => rfl)
    hσ hf (s := orbits s t) fun x => Finset.mem_filter_univ x
  rw [Finset.sum_congr rfl fun x _ => (entries_eq_count x).symm, Finset.sum_filter_sumPi
    (q := fun x => ∀ i, SliceDatum.orbit (S i).group (x i) = s i)
    (r := fun y => ∀ k, SliceDatum.orbit (S' k).group (y k) = t k) fun _ _ => Sum.forall] at h1
  simp only [mem_univ, and_true] at h1
  exact h1

end Model.IsFormFamily

end FurtherProofs.Orbifold.Bordism
