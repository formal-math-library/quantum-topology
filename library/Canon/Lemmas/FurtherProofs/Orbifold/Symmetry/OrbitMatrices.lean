/-
Matrices for orbits of generators, from matrices for given generators, over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ChangedLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.KeptDifferential
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitDegrees

/-!
# Matrices for orbits

Groups of automorphisms act on the generators of the slices at the ends of a bordism.  The numbers
of solutions for given limits give numbers for orbits of limits.  This is compatible with the
differentials of the ends.

## Main definition

* `FurtherProofs.Orbifold.Bordism.toOrbits W S S' n`: the matrix for the orbits.

## Main results

* `FurtherProofs.Orbifold.FloerSlice.Symmetry.differential_orbit`,
  `FurtherProofs.Orbifold.FloerSlice.Symmetry.differential_orbit_right`: the numbers of
  trajectories between orbits.
* `FurtherProofs.Orbifold.Bordism.differentialRight_toOrbits`,
  `FurtherProofs.Orbifold.Bordism.differentialLeft_toOrbits`: **the differentials** for orbits.
-/

open scoped Quaternion
open Function

noncomputable section

namespace FurtherProofs.Orbifold

namespace FloerSlice.Symmetry

open SliceDatum (orbit)

variable {N : FloerSlice} (S : N.Symmetry)

/-- The permutations by automorphisms in the group keep the differential. -/
private theorem differential_perm {p : Equiv.Perm N.Generator}
    (hp : p ∈ N.datum.permutations S.group) (x y : N.Generator) :
    N.differential (p x) (p y) = N.differential x y := by
  obtain ⟨u, hu, c, h, hp⟩ := hp
  exact (S.differential_eq_of_carries h hu (hp x) (hp y)).symm

/-- The numbers of trajectories which start at a generator. -/
theorem differential_orbit (x : N.Generator) (o : S.Orbit) :
    S.differential (orbit S.group x) o = ∑ y with orbit S.group y = o, N.differential x y := by
  obtain ⟨p, hp, hx⟩ := S.isSymmetryGroup.orbit_eq_iff.1 (orbit S.group x).out_eq
  refine Finset.sum_equiv p (fun y => ?_) fun y _ => ?_
  · have h1 : orbit S.group y = orbit S.group (p y) :=
      S.isSymmetryGroup.orbit_eq_iff.2 ⟨p, hp, rfl⟩
    simp [h1]
  · rw [← S.differential_perm hp, hx]

/-- The numbers of trajectories which end at a generator. -/
theorem differential_orbit_right (o : S.Orbit) (y : N.Generator) :
    S.differential o (orbit S.group y) = ∑ x with orbit S.group x = o, N.differential x y := by
  obtain ⟨x, rfl⟩ := Quot.exists_rep o
  have := Fintype.ofFinite (N.datum.permutations S.group)
  rw [← orbit, differential_orbit, Finset.sum_filter, Finset.sum_filter,
    sum_orbit (fun b hb x => S.isSymmetryGroup.eq_one_of_apply_eq hb)
      (fun x y => S.isSymmetryGroup.orbit_eq_iff),
    sum_orbit (fun b hb x => S.isSymmetryGroup.eq_one_of_apply_eq hb)
      (fun x y => S.isSymmetryGroup.orbit_eq_iff), ← Equiv.sum_comp (Equiv.inv _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← S.differential_perm b.2]
  simp

end FloerSlice.Symmetry

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

namespace QuaternionBundle.Ends

open SliceDatum (orbit Carries)

variable {W : F.Ends N ε} {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  (hN : ∀ k, (N k).IsMorse)
include hN

/-- Sums over limits are additive. -/
private theorem orbitSum_sum [Finite κ] {ι R : Type*} [Fintype ι] [AddCommMonoid R]
    (g : ι → (∀ k, (N k).CriticalClass) → R) (s : ∀ k, (N k).Orbit (G k)) :
    W.orbitSum G (fun x => ∑ i, g i x) s = ∑ i, W.orbitSum G (g i) s := by
  have (j : κ) : Finite (N j).CriticalClass := (hN j).finite
  have := Fintype.ofFinite (Quotient (W.limitSetoid G))
  simp only [orbitSum, finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

variable [T2Space M] (hG : ∀ k, (N k).IsSymmetryGroup (G k))
include hG

/-- **Sums over limits** in which one limit after the other is changed by a matrix. -/
private theorem orbitSum_signedSum [Finite κ] [inst : DecidableEq κ] {ι : Type*} [Fintype ι]
    {φ : ι → κ} [∀ i, Fintype (N (φ i)).CriticalClass] [∀ i, Fintype ((N (φ i)).Orbit (G (φ i)))]
    [∀ i, DecidableEq ((N (φ i)).Orbit (G (φ i)))] {f : (∀ k, (N k).CriticalClass) → ℤ}
    (hf : ∀ x y, W.limitSetoid G x y → f x = f y) (r : ι → ℕ)
    {d : ∀ i, (N (φ i)).CriticalClass → ZMod 2} {d' : ∀ i, (N (φ i)).Orbit (G (φ i)) → ZMod 2}
    (hd : ∀ i x, d' i (orbit (G (φ i)) x) = d i x)
    {D : ∀ i, (N (φ i)).CriticalClass → (N (φ i)).CriticalClass → ℤ}
    (hD : ∀ i, ∀ u ∈ G (φ i), ∀ c, ∀ h : (N (φ i)).bundle.IsTurn (N (φ i)).bundle u c,
      ∀ x x' y y', Carries h x x' → Carries h y y' → D i x y = D i x' y')
    {D' : ∀ i, (N (φ i)).Orbit (G (φ i)) → (N (φ i)).Orbit (G (φ i)) → ℤ}
    (hD' : ∀ i x o, D' i (orbit (G (φ i)) x) o = ∑ y with orbit (G (φ i)) y = o, D i x y)
    (s : ∀ k, (N k).Orbit (G k)) :
    ∑ i, degreeSign (∑ j with r i < r j, d' j (s (φ j))) *
        ∑ o, D' i (s (φ i)) o * W.orbitSum G f (update s (φ i) o) =
      W.orbitSum G (fun x => ∑ i, degreeSign (∑ j with r i < r j, d j (x (φ j))) *
        ∑ y, D i (x (φ i)) y * f (update x (φ i) y)) s := by
  obtain rfl : inst = fun _ _ => Classical.propDecidable _ := Subsingleton.elim _ _
  obtain ⟨x, rfl⟩ : ∃ x : ∀ k, (N k).CriticalClass, (fun k => orbit (G k) (x k)) = s :=
    ⟨fun k => (s k).out, funext fun k => Quot.out_eq _⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (orbitSum_sum hN _ _).symm
  have h1 := orbitSum_update (fun k => (hG k).isUniformGroup) hN hf (k := φ i)
    (t := fun x y => degreeSign (∑ j with r i < r j, d j (x (φ j))) * D i (x (φ i)) y)
    (fun x x' y y' h ⟨u, hu, c, hc, h1, h2⟩ => by
      simp only [← hd, h, hD i u hu c hc _ _ _ _ h1 h2]) x
  simp only [finsum_eq_sum_of_fintype, mul_assoc, ← Finset.mul_sum] at h1
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [(hD' i _ o).trans (Finset.sum_filter _ _), ← mul_assoc, Finset.mul_sum]
  refine congrArg (· * _) (Finset.sum_congr rfl fun y _ => ?_)
  split_ifs <;> simp [hd]

end QuaternionBundle.Ends

namespace Bordism

variable [T2Space M] {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {W : F.Ends (slice N N') (endSign ι κ)} {S : ∀ i, (N i).Symmetry} {S' : ∀ k, (N' k).Symmetry}

variable (W S S') in
/-- The sums of the numbers `n` over the limits in given orbits, modulo automorphisms. -/
def toOrbits (n : Entries N N') : OrbitEntries S S' := fun s t =>
  W.orbitSum (groups S S') (fun z => n (fun i => z (.inl i)) fun k => z (.inr k)) (orbits s t)

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {n : Entries N N'}
  (hn : ∀ z z', W.limitSetoid (groups S S') z z' →
    n (fun i => z (.inl i)) (fun k => z (.inr k)) = n (fun i => z' (.inl i)) fun k => z' (.inr k))
include hn

/-- **The differential of the incoming ends** for orbits. -/
theorem differentialRight_toOrbits (r : ι → ℕ) :
    (toOrbits W S S' n).differentialRight r = toOrbits W S S' (n.differentialRight r) := by
  funext s t
  let (i : ι) : Fintype (slice N N' (.inl i)).CriticalClass :=
    inferInstanceAs (Fintype (N i).Generator)
  let (i : ι) : Fintype ((slice N N' (.inl i)).Orbit (groups S S' (.inl i))) :=
    inferInstanceAs (Fintype (S i).Orbit)
  let (i : ι) : DecidableEq ((slice N N' (.inl i)).Orbit (groups S S' (.inl i))) :=
    inferInstanceAs (DecidableEq (S i).Orbit)
  have h1 (i : ι) (o : (S i).Orbit) :
      orbits (update s i o) t = update (orbits s t) (.inl i) o := by
    refine eq_update_iff.2 ⟨update_self _ _ _, ?_⟩
    rintro (j | k) hj
    exacts [update_of_ne (fun h => hj (congrArg _ h)) _ _, rfl]
  refine (Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (Finset.sum_congr rfl fun o _ =>
    congrArg (_ * W.orbitSum _ _ ·) (h1 i o))).trans
      ((QuaternionBundle.Ends.orbitSum_signedSum (N := slice N N')
        (fun e => (Sum.elim N N' e).isMorse)
        (by rintro (i | k); exacts [(S i).isSymmetryGroup, (S' k).isSymmetryGroup]) (φ := .inl) hn r
          (fun i => (S i).degree_orbit)
            (fun i u hu c h y y' z z' => (S i).differential_eq_of_carries h hu)
              (fun i => (S i).differential_orbit) (orbits s t)).trans ?_)
  refine congrArg (W.orbitSum _ · _) (funext fun z => Finset.sum_congr rfl fun i _ =>
    congrArg (_ * ·) (Finset.sum_congr rfl fun y _ => congrArg (_ * ·) (congrArg₂ n ?_ ?_)))
  · exact update_comp_eq_of_injective' z Sum.inl_injective i y
  · exact funext fun k => update_of_ne Sum.inr_ne_inl _ _

/-- **The differential of the outgoing ends** for orbits. -/
theorem differentialLeft_toOrbits (r' : κ → ℕ) :
    (toOrbits W S S' n).differentialLeft r' = toOrbits W S S' (n.differentialLeft r') := by
  funext s t
  let (k : κ) : Fintype (slice N N' (.inr k)).CriticalClass :=
    inferInstanceAs (Fintype (N' k).Generator)
  let (k : κ) : Fintype ((slice N N' (.inr k)).Orbit (groups S S' (.inr k))) :=
    inferInstanceAs (Fintype (S' k).Orbit)
  let (k : κ) : DecidableEq ((slice N N' (.inr k)).Orbit (groups S S' (.inr k))) :=
    inferInstanceAs (DecidableEq (S' k).Orbit)
  have h1 (k : κ) (o : (S' k).Orbit) :
      orbits s (update t k o) = update (orbits s t) (.inr k) o := by
    refine eq_update_iff.2 ⟨update_self _ _ _, ?_⟩
    rintro (i | j) hj
    exacts [rfl, update_of_ne (fun h => hj (congrArg _ h)) _ _]
  refine (Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (Finset.sum_congr rfl fun o _ =>
    congrArg (_ * W.orbitSum _ _ ·) (h1 k o))).trans
      ((QuaternionBundle.Ends.orbitSum_signedSum (N := slice N N')
        (fun e => (Sum.elim N N' e).isMorse)
        (by rintro (i | k); exacts [(S i).isSymmetryGroup, (S' k).isSymmetryGroup]) (φ := .inr) hn
          r' (fun k => (S' k).degree_orbit)
            (fun k u hu c h y y' z z' h1 h2 => (S' k).differential_eq_of_carries h hu h2 h1)
              (fun k y o => (S' k).differential_orbit_right o y) (orbits s t)).trans ?_)
  refine congrArg (W.orbitSum _ · _) (funext fun z => Finset.sum_congr rfl fun k _ =>
    congrArg (_ * ·) (Finset.sum_congr rfl fun y _ => congrArg (_ * ·) (congrArg₂ n ?_ ?_)))
  · exact funext fun i => update_of_ne Sum.inl_ne_inr _ _
  · exact update_comp_eq_of_injective' z Sum.inr_injective k y

end Bordism

end FurtherProofs.Orbifold
