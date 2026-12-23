/-
Numbers of solutions modulo automorphisms on composites of bordisms.
-/
import Canon.Lemmas.Algebra.SumPi
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.TrivialSign
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.FormMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.StretchedComposite
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CompositeSymmetries
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.FormFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.GluedForms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.JoinedData
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.NeckGroups
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitSizes
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ShiftedEnds

/-!
# Numbers of solutions modulo automorphisms on composites

A bordism is cut into two parts.  Groups of automorphisms act on the slices at the ends and on those
in the middle, and orienting two-forms on the parts are pull-backs of one on the whole bordism.  If
the neck is long then the solutions are pairs of solutions on the parts.  Modulo automorphisms their
numbers are the sums over the orbits in the middle of the products of the numbers on the parts.

## Main results

* `FurtherProofs.Orbifold.Bordism.IsComposite.isOrbitCount`: **composites**.
-/

open scoped Manifold Quaternion
open Set Function Filter
open FurtherProofs.InstantonKnot (basisSign_of_subsingleton)
open FurtherProofs.PropertyP (lateTime_lt_iff)

noncomputable section

namespace FurtherProofs.Orbifold

section Algebra

open Finset

/-- Numbers of orbits of pairs. -/
private theorem sum_div_eq {η : Type*} [Fintype η] [DecidableEq η] {U V : η → Type*}
    [∀ k, Fintype (U k)] [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] {π : ∀ k, U k → V k}
    (hπ : ∀ k, Surjective (π k)) (τ : (∀ k, V k) → ℤ) {a b : (∀ k, U k) → ℤ}
    (ha : ∀ u u', (∀ k, π k (u k) = π k (u' k)) → a u = a u') {ΓX ΓL ΓR β : ℕ} {B : η → ℕ}
    (hβ : β ≠ 0) (hB : ∀ k v, #{u | π k u = v} = B k) (hΓ : ΓX * ∏ k, B k = β * (ΓL * ΓR))
    {n n' : (∀ k, V k) → ℤ}
    (hn : ∀ v, (ΓL : ℤ) ∣ ∑ u with ∀ k, π k (u k) = v k, a u ∧
      n v = (∑ u with ∀ k, π k (u k) = v k, a u) / ΓL)
    (hn' : ∀ v, (ΓR : ℤ) ∣ ∑ u with ∀ k, π k (u k) = v k, b u ∧
      n' v = (∑ u with ∀ k, π k (u k) = v k, b u) / ΓR) :
    (β * ∑ u, τ (fun k => π k (u k)) * (a u * b u)) / ΓX = ∑ v, τ v * (n v * n' v) := by
  have hB' (v : ∀ k, V k) : #{u : ∀ k, U k | ∀ k, π k (u k) = v k} = ∏ k, B k := by
    rw [← prod_congr rfl fun k _ => hB k (v k), ← Fintype.card_piFinset]
    congr 1
    ext u
    simp
  obtain hV | ⟨⟨v₀⟩⟩ := isEmpty_or_nonempty (∀ k, V k)
  · have : IsEmpty (∀ k, U k) := ⟨fun u => hV.false fun k => π k (u k)⟩
    simp
  obtain rfl | hX := eq_or_ne ΓX 0
  · rw [zero_mul, eq_comm, mul_eq_zero, or_iff_right hβ, mul_eq_zero] at hΓ
    rw [Nat.cast_zero, Int.ediv_zero, eq_comm]
    refine sum_eq_zero fun v _ => ?_
    obtain rfl | rfl := hΓ
    · rw [(hn v).2]
      simp
    · rw [(hn' v).2]
      simp
  have hB0 : ((∏ k, B k : ℕ) : ℤ) ≠ 0 := by
    choose u hu using fun k => hπ k (v₀ k)
    rw [← hB' v₀]
    exact Nat.cast_ne_zero.2 (card_pos.2 ⟨u, by simpa using hu⟩).ne'
  refine Int.ediv_eq_of_eq_mul_right (Nat.cast_ne_zero.2 hX) (mul_left_cancel₀ hB0 ?_)
  have h1 : ((∏ k, B k : ℕ) : ℤ) * ∑ u, τ (fun k => π k (u k)) * (a u * b u) =
      ΓL * ΓR * ∑ v, τ v * (n v * n' v) := by
    rw [mul_sum, mul_sum, ← sum_fiberwise univ fun u k => π k (u k)]
    refine sum_congr rfl fun v _ => ?_
    simp only [funext_iff]
    have h2 : ∑ u with ∀ k, π k (u k) = v k, b u = ΓR * n' v := by
      rw [(hn' v).2, Int.mul_ediv_cancel' (hn' v).1]
    have h3 (u) (hu : ∀ k, π k (u k) = v k) : (∏ k, B k : ℕ) * a u = ΓL * n v := by
      rw [(hn v).2, Int.mul_ediv_cancel' (hn v).1, ← hB' v, ← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun u' hu' => ha _ _ fun k => (hu k).trans ((mem_filter.1 hu').2 k).symm
    rw [show (ΓL : ℤ) * ΓR * (τ v * (n v * n' v)) = τ v * (ΓL * n v) * (ΓR * n' v) by ring, ← h2,
      mul_sum]
    refine sum_congr rfl fun u hu => ?_
    have h4 := (mem_filter.1 hu).2
    rw [← h3 u h4, funext h4]
    ring
  have h2 : (ΓX : ℤ) * (∏ k, B k : ℕ) = β * (ΓL * ΓR) := mod_cast hΓ
  rw [mul_left_comm, h1]
  linear_combination -(∑ v, τ v * (n v * n' v)) * h2

/-- Products of double sums. -/
private theorem sum_mul_sum_mul {α α' β β' U : Type*} [Fintype U] (A : Finset α) (A' : Finset α')
    (B : Finset β) (B' : Finset β') (c : ℤ) (τ : U → ℤ) (f : α → β → U → ℤ) (g : α' → β' → U → ℤ) :
    ∑ x ∈ A, ∑ x' ∈ A', ∑ y ∈ B, ∑ y' ∈ B', c * ∑ u, τ u * (f x y u * g x' y' u) =
      c * ∑ u, τ u * ((∑ x ∈ A, ∑ y ∈ B, f x y u) * ∑ x' ∈ A', ∑ y' ∈ B', g x' y' u) := by
  simp_rw [sum_mul_sum, mul_sum]
  exact (sum_comm.trans (sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ =>
    sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)))).symm

end Algebra

/-- Orientations which belong to a two-form, in other coordinates of the parameters. -/
theorem QuaternionBundle.Ends.IsOrientedBy.change {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
    [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ Λ Λ' : Type*} [Fintype κ]
    [DecidableEq κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ']
    {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {D : ∀ k, (N k).NormalSigns} {r : κ → ℕ}
    {w : F.TwoForm} {P : Family F Λ} {o : ∀ x, P.Signs (W.withLimits x)}
    (ho : W.IsOrientedBy D r w o) (e : Λ' ≃L[ℝ] Λ) :
    W.IsOrientedBy D r w fun x => (o x).change e := by
  obtain ⟨σ, hσ, h1⟩ := ho
  exact ⟨σ, hσ, fun l G hG B A hA hB p q R hR hi => h1 (e l) G hG B hA hB R (hR.trans
    (Problem.fieldOperator_change (P := P.problem fun _ _ => ()) e (.refl ℝ Unit))) hi⟩

namespace Bordism

open SliceDatum (orbit)

section Sums

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {N : ι → FloerSlice}
  {N' : κ → FloerSlice} {S : ∀ i, (N i).Symmetry} {S' : ∀ k, (N' k).Symmetry}

/-- The sum of the entries of a matrix for the generators in given orbits. -/
private def orbitEntry (E : Entries N N') (s : ∀ i, (S i).Orbit) (t : ∀ k, (S' k).Orbit) : ℤ :=
  ∑ x with ∀ i, orbit (S i).group (x i) = s i, ∑ y with ∀ k, orbit (S' k).group (y k) = t k, E x y

/-- Sums over the generators in given orbits, if these are permuted. -/
private theorem sum_orbit_perm {σ : ∀ i, Equiv.Perm (N i).Generator}
    (hσ : ∀ i, σ i ∈ (N i).datum.permutations (S i).group) (s : ∀ i, (S i).Orbit)
    (f : (∀ i, (N i).Generator) → ℤ) :
    ∑ x : ∀ i, (N i).Generator with ∀ i, orbit (S i).group (x i) = s i, f (fun i => σ i (x i)) =
      ∑ x with ∀ i, orbit (S i).group (x i) = s i, f x :=
  Finset.sum_equiv (Equiv.piCongrRight σ) (fun x => by
    simp only [Finset.mem_filter_univ]
    exact forall_congr' fun i => Eq.congr_left
      ((S i).isSymmetryGroup.orbit_eq_iff.2 ⟨σ i, hσ i, rfl⟩)) fun _ _ => rfl

/-- The sum of the entries if the generators are permuted. -/
private theorem orbitEntry_perm {σ : ∀ i, Equiv.Perm (N i).Generator}
    (hσ : ∀ i, σ i ∈ (N i).datum.permutations (S i).group) {τ : ∀ k, Equiv.Perm (N' k).Generator}
    (hτ : ∀ k, τ k ∈ (N' k).datum.permutations (S' k).group) (E : Entries N N')
    (s : ∀ i, (S i).Orbit) (t : ∀ k, (S' k).Orbit) :
    orbitEntry (fun x y => E (fun i => σ i (x i)) fun k => τ k (y k)) s t = orbitEntry E s t := by
  unfold orbitEntry
  refine .trans (Finset.sum_congr rfl fun x _ => ?_) (sum_orbit_perm hσ s _)
  exact sum_orbit_perm hτ t _

/-- The data of numbers of solutions modulo automorphisms. -/
private theorem IsOrbitCount.exists_isFormFamily {X : Bordism N N'} {r : ι → ℕ} {r' : κ → ℕ}
    {a : X.OrientingForm S S'} {n : OrbitEntries S S'} (h : X.IsOrbitCount r r' a n) :
    ∃ (m : X.Model) (w : m.bundle.TwoForm) (P : Family m.bundle Unit)
      (o : ∀ x, P.Signs (m.ends.withLimits x)), m.IsFormFamily S S' r r' w P o univ ∧
      P.metric () = 1 ∧ (∃ R > 0, P.IsSlicedAfter m.ends 0 R) ∧
      w.IsPartOf X.frame (.refl X.Space) a.toFun ∧ ∀ s t,
        (m.bundle.innerAutomorphisms.relIndex (m.ends.symmetries (groups S S')) : ℤ) ∣
          orbitEntry (entries o (P.problem fun _ _ => ()) univ) s t ∧
        n s t = orbitEntry (entries o (P.problem fun _ _ => ()) univ) s t /
          m.bundle.innerAutomorphisms.relIndex (m.ends.symmetries (groups S S')) := by
  obtain ⟨-, -, m, w, P, o, hm, hs, hP, hk, hw, ho, hD, rfl⟩ := h
  have h1 : m.IsFormFamily S S' r r' w P o univ := ⟨hP, fun _ => hm.symm ▸ hk, ho, hD⟩
  exact ⟨m, w, P, o, h1, hm, hs, hw, h1.relIndex_dvd_and_orbitNumber_eq_div hm⟩

variable {M : κ → FloerSlice} {T : ∀ i, (Sum.elim N M i).Symmetry} (s : ∀ i, (T i).Orbit)
  (f : (∀ i, (Sum.elim N M i).Generator) → ℤ)

/-- Sums over the generators in given orbits for two families of slices. -/
private theorem sum_orbits :
    ∑ x with ∀ i, orbit (T i).group (x i) = s i, f x =
      ∑ x : ∀ i, (N i).Generator with ∀ i, orbit (T (.inl i)).group (x i) = s (.inl i),
        ∑ y : ∀ k, (M k).Generator with ∀ k, orbit (T (.inr k)).group (y k) = s (.inr k),
          f (Sum.rec x y) :=
  Finset.sum_filter_sumPi (fun _ _ => Sum.forall) f

/-- Sums over the generators in given orbits if the second family is empty. -/
private theorem sum_orbits_of_isEmpty [IsEmpty κ] :
    ∑ x with ∀ i, orbit (T i).group (x i) = s i, f x =
      ∑ x : ∀ i, (N i).Generator with ∀ i, orbit (T (.inl i)).group (x i) = s (.inl i),
        f (Sum.rec x isEmptyElim) :=
  Finset.sum_filter_sumPi_of_isEmpty (fun _ => Sum.forall.trans (and_iff_left isEmptyElim)) f

end Sums

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂] [Fintype η]
  [Fintype η'] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂] [DecidableEq η]
  [DecidableEq η'] [IsEmpty η'] {N₁ : ι₁ → FloerSlice} {N₂ : ι₂ → FloerSlice}
  {N₁' : κ₁ → FloerSlice} {N₂' : κ₂ → FloerSlice} {K : η → FloerSlice} {K' : η' → FloerSlice}
  {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')} {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)}
  {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')} {S₁ : ∀ i, (N₁ i).Symmetry}
  {S₂ : ∀ i, (N₂ i).Symmetry} {S₁' : ∀ k, (N₁' k).Symmetry} {S₂' : ∀ k, (N₂' k).Symmetry}
  {SK : ∀ k, (K k).Symmetry} {SK' : ∀ k, (K' k).Symmetry} {left right c c'}

section Counts

variable (E₁ : Entries (Sum.elim N₁ K') (Sum.elim N₁' K))
  (E₂ : Entries (Sum.elim N₂ K) (Sum.elim N₂' K')) (s₁ : ∀ i, (S₁ i).Orbit) (s₂ : ∀ i, (S₂ i).Orbit)
  (t₁ : ∀ k, (S₁' k).Orbit) (t₂ : ∀ k, (S₂' k).Orbit)

/-- The entries of the first part for given generators in the middle. -/
private def leftEntries (u : ∀ k, (K k).Generator) : Entries N₁ N₁' := fun x y =>
  E₁ (Sum.rec x isEmptyElim) (Sum.rec y u)

/-- The entries of the second part for given generators in the middle. -/
private def rightEntries (u : ∀ k, (K k).Generator) : Entries N₂ N₂' := fun x y =>
  E₂ (Sum.rec x u) (Sum.rec y isEmptyElim)

/-- The sum of the entries of the first part for the generators in given orbits. -/
private theorem orbitEntry_left (v : ∀ k, (SK k).Orbit) :
    orbitEntry (S := Sum.rec S₁ SK') (S' := Sum.rec S₁' SK) E₁ (Sum.rec s₁ isEmptyElim)
      (Sum.rec t₁ v) = ∑ u with ∀ k, orbit (SK k).group (u k) = v k,
        orbitEntry (leftEntries E₁ u) s₁ t₁ :=
  (sum_orbits_of_isEmpty _ _).trans ((Finset.sum_congr rfl fun _ _ =>
    (sum_orbits _ _).trans Finset.sum_comm).trans Finset.sum_comm)

/-- The sum of the entries of the second part for the generators in given orbits. -/
private theorem orbitEntry_right (v : ∀ k, (SK k).Orbit) :
    orbitEntry (S := Sum.rec S₂ SK) (S' := Sum.rec S₂' SK') E₂ (Sum.rec s₂ v)
      (Sum.rec t₂ isEmptyElim) = ∑ u with ∀ k, orbit (SK k).group (u k) = v k,
        orbitEntry (rightEntries E₂ u) s₂ t₂ :=
  (sum_orbits _ _).trans ((Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    sum_orbits_of_isEmpty _ _).trans Finset.sum_comm)

variable {E₁ E₂} in
omit [Fintype η'] [DecidableEq η'] in
/-- The sum of the entries of a composite for the generators in given orbits. -/
private theorem orbitEntry_eq {E : Entries (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')}
    {q : (ι₁ ⊕ κ₁ → ZMod 2) → (ι₂ ⊕ κ₂ → ZMod 2) → ZMod 2 → ZMod 2} {β : ℕ}
    (hE : ∀ x y, E x y = β * ∑ u : ∀ k, (K k).Generator,
      (-1) ^ (q (Sum.elim (fun i => degrees x (.inl i)) fun k => degrees y (.inl k))
        (Sum.elim (fun i => degrees x (.inr i)) fun k => degrees y (.inr k))
          (∑ k, degrees u k)).val *
        (leftEntries E₁ u (fun i => x (.inl i)) (fun k => y (.inl k)) *
          rightEntries E₂ u (fun i => x (.inr i)) fun k => y (.inr k))) :
    orbitEntry (S := Sum.rec S₁ S₂) (S' := Sum.rec S₁' S₂') E (Sum.rec s₁ s₂) (Sum.rec t₁ t₂) =
      β * ∑ u : ∀ k, (K k).Generator,
        (-1) ^ (q (Sum.elim (fun i => (S₁ i).degree (s₁ i)) fun k => (S₁' k).degree (t₁ k))
          (Sum.elim (fun i => (S₂ i).degree (s₂ i)) fun k => (S₂' k).degree (t₂ k))
            (∑ k, (SK k).degree (orbit (SK k).group (u k)))).val *
          (orbitEntry (leftEntries E₁ u) s₁ t₁ * orbitEntry (rightEntries E₂ u) s₂ t₂) := by
  have key {N : FloerSlice} (S : N.Symmetry) {x : N.Generator} {v : S.Orbit}
      (h : orbit S.group x = v) : N.degree x = S.degree v :=
    (S.degree_orbit x).symm.trans (congrArg _ h)
  refine (sum_orbits _ _).trans (.trans ?_ (sum_mul_sum_mul _ _ _ _ _ _
    (fun x y u => leftEntries E₁ u x y) fun x y u => rightEntries E₂ u x y))
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun x' hx' => ?_
  refine (sum_orbits _ _).trans (Finset.sum_congr rfl fun y hy => Finset.sum_congr rfl fun y' hy' =>
    (hE _ _).trans (congrArg (_ * ·) (Finset.sum_congr rfl fun u _ => congrArg (· * _) ?_)))
  refine congrArg (fun a : ZMod 2 => (-1 : ℤ) ^ a.val) (congr (congrArg₂ q ?_ ?_) ?_)
  · exact congrArg₂ Sum.elim (funext fun i => key (S₁ i) ((Finset.mem_filter_univ _).1 hx i))
      (funext fun k => key (S₁' k) ((Finset.mem_filter_univ _).1 hy k))
  · exact congrArg₂ Sum.elim (funext fun i => key (S₂ i) ((Finset.mem_filter_univ _).1 hx' i))
      (funext fun k => key (S₂' k) ((Finset.mem_filter_univ _).1 hy' k))
  · exact Finset.sum_congr rfl fun k _ => key (SK k) rfl

end Counts

/-- **Composites with long necks** have data which automorphisms keep. -/
private theorem IsComposite.exists_isFormFamily [Nonempty L.Space] [Nonempty R.Space]
    (h : X.IsComposite L R left right c c')
    {a : X.OrientingForm (Sum.rec S₁ S₂) (Sum.rec S₁' S₂')}
    {a₁ : L.OrientingForm (Sum.rec S₁ SK') (Sum.rec S₁' SK)}
    {a₂ : R.OrientingForm (Sum.rec S₂ SK) (Sum.rec S₂' SK')} (ha₁ : a₁.IsPullback a left)
    (ha₂ : a₂.IsPullback a right)
    (hX : ∀ U ∈ X.symmetries (Sum.rec S₁ S₂) (Sum.rec S₁' S₂'), ∀ k, ∃ ε > 0, ∀ t, |t| < ε →
      (fun y => U (c k (t, y))) ∈ (SK k).group)
    {r : ι₁ ⊕ ι₂ → ℕ} {r' : κ₁ ⊕ κ₂ → ℕ} (hr : Injective r) (hr' : Injective r')
    {r₁ : ι₁ ⊕ η' → ℕ} {r₁' : κ₁ ⊕ η → ℕ} {r₂ : ι₂ ⊕ η → ℕ} {r₂' : κ₂ ⊕ η' → ℕ} {q}
    (hq : LongNeck.IsFormDegree (endSign ι₁ κ₁) (endSign ι₂ κ₂)
      (Sum.elim (fun k => r₁' (.inr k)) (Sum.elim (fun i => r₁ (.inl i)) fun k => r₁' (.inl k)))
      (Sum.elim (fun k => r₂ (.inr k)) (Sum.elim (fun i => r₂ (.inl i)) fun k => r₂' (.inl k)))
      (Sum.elim (Sum.elim (fun i => r (.inl i)) fun k => r' (.inl k))
        (Sum.elim (fun i => r (.inr i)) fun k => r' (.inr k))) q)
    {m₁ : L.Model} {w₁ : m₁.bundle.TwoForm} {P₁ : Family m₁.bundle Unit}
    {o₁ : ∀ x, P₁.Signs (m₁.ends.withLimits x)} {m₂ : R.Model} {w₂ : m₂.bundle.TwoForm}
    {P₂ : Family m₂.bundle Unit} {o₂ : ∀ x, P₂.Signs (m₂.ends.withLimits x)}
    (h₁ : m₁.IsFormFamily (Sum.rec S₁ SK') (Sum.rec S₁' SK) r₁ r₁' w₁ P₁ o₁ univ)
    (hm₁ : P₁.metric () = 1) (hs₁ : ∃ R > 0, P₁.IsSlicedAfter m₁.ends 0 R)
    (hw₁ : w₁.IsPartOf L.frame (.refl L.Space) a₁.toFun)
    (h₂ : m₂.IsFormFamily (Sum.rec S₂ SK) (Sum.rec S₂' SK') r₂ r₂' w₂ P₂ o₂ univ)
    (hm₂ : P₂.metric () = 1) (hs₂ : ∃ R > 0, P₂.IsSlicedAfter m₂.ends 0 R)
    (hw₂ : w₂.IsPartOf R.frame (.refl R.Space) a₂.toFun) :
    ∃ (m : X.Model) (w : m.bundle.TwoForm) (P : Family m.bundle Unit)
      (o : ∀ x, P.Signs (m.ends.withLimits x)), P.metric () = 1 ∧
      (∃ R > 0, P.IsSlicedAfter m.ends 0 R) ∧ w.IsPartOf X.frame (.refl X.Space) a.toFun ∧
      m.IsFormFamily (Sum.rec S₁ S₂) (Sum.rec S₁' S₂') r r' w P o univ ∧
      ∀ x y, entries o (P.problem fun _ _ => ()) univ x y =
        Nat.card ((η → ℤˣ) ⧸ m₁.leftEnds.neckSigns m₂.rightEnds) * ∑ u : ∀ k, (K k).Generator,
          (-1) ^ (q (Sum.elim (fun i => degrees x (.inl i)) fun k => degrees y (.inl k))
            (Sum.elim (fun i => degrees x (.inr i)) fun k => degrees y (.inr k))
              (∑ k, degrees u k)).val *
            (leftEntries (entries o₁ (P₁.problem fun _ _ => ()) univ) u (fun i => x (.inl i))
              (fun k => y (.inl k)) *
            rightEntries (entries o₂ (P₂.problem fun _ _ => ()) univ) u (fun i => x (.inr i))
              fun k => y (.inr k)) := by
  have (k : η) : ConnectedSpace (SliceType.datum (K k)).Slice := (K k).connectedSpace
  have (e : (ι₁ ⊕ ι₂) ⊕ κ₁ ⊕ κ₂) :
      ConnectedSpace (slice (Sum.elim N₁ N₂) (Sum.elim N₁' N₂') e).Slice :=
    inferInstanceAs (ConnectedSpace (Sum.elim (Sum.elim N₁ N₂) (Sum.elim N₁' N₂') e).datum.Slice)
  have hN (e : (ι₁ ⊕ ι₂) ⊕ κ₁ ⊕ κ₂) :
      (slice (Sum.elim N₁ N₂) (Sum.elim N₁' N₂') e).term.IsRegular :=
    (Sum.elim (Sum.elim N₁ N₂) (Sum.elim N₁' N₂') e).isRegular
  obtain ⟨R₁, hR₁, hs₁⟩ := hs₁
  obtain ⟨R₂, hR₂, hs₂⟩ := hs₂
  obtain ⟨d, hd, s, s', ρ, m, Y, Q, hst, hQ, hY⟩ := h.exists_isStretching
    h₁.isRegularOver.isCylindrical h₂.isRegularOver.isCylindrical hm₁ hm₂ hR₁ hR₂ hs₁ hs₂
  choose w hw hwW using fun n => a.exists_isPartOf (m n)
  have hQc (n : ℕ) : (Q n).IsCylindrical (m n).ends :=
    (m n).isReindexed_ends.isCylindrical ((hQ n).2.1.of_late hd)
  choose o ho hoD using fun n => (hwW n).exists_isOrientedBy (r := Sum.elim r r') hN
    (eq_of_order_eq hr hr') (hQc n)
    (d := fun e => (Sum.elim (Sum.elim N₁ N₂) (Sum.elim N₁' N₂') e).degree)
    (Sum.rec (Sum.rec (fun i => (S₁ i).degree_inl) fun i => (S₂ i).degree_inl)
      (Sum.rec (fun k => (S₁' k).degree_inl) fun k => (S₂' k).degree_inl))
    (o₀ := fun e => (Sum.elim (Sum.elim N₁ N₂) (Sum.elim N₁' N₂') e).signs)
    (Sum.rec (Sum.rec (fun i => (S₁ i).isGivenBy) fun i => (S₂ i).isGivenBy)
      (Sum.rec (fun k => (S₁' k).isGivenBy) fun k => (S₂' k).isGivenBy))
  have e₁ : (fun k => Sum.elim r₁ r₁' (leftOrder ι₁ κ₁ η η' k)) = Sum.elim (fun k => r₁' (.inr k))
      (Sum.elim (fun i => r₁ (.inl i)) fun k => r₁' (.inl k)) :=
    funext (by rintro (k | i | k) <;> rfl)
  have e₂ : (fun k => Sum.elim r₂ r₂' (rightOrder ι₂ κ₂ η η' k)) = Sum.elim (fun k => r₂ (.inr k))
      (Sum.elim (fun i => r₂ (.inl i)) fun k => r₂' (.inl k)) :=
    funext (by rintro (k | i | k) <;> rfl)
  have e₃ : (fun k => Sum.elim r r' (Equiv.sumSumSumComm ι₁ κ₁ ι₂ κ₂ k)) =
      Sum.elim (Sum.elim (fun i => r (.inl i)) fun k => r' (.inl k))
        (Sum.elim (fun i => r (.inr i)) fun k => r' (.inr k)) :=
    funext (by rintro ((i | k) | (i | k)) <;> rfl)
  rw [← e₁, ← e₂, ← e₃] at hq
  obtain ⟨n, hn, hn'⟩ := ((eventually_isRegularOver hst h₁.isRegularOver h₂.isRegularOver
    (fun N => N.isMorse) four_pos fun n => (hQ n).2.1).and (eventually_all.2 fun x =>
      eventually_all.2 fun y => eventually_entries_eq_of_isOrientedBy
        (DK := fun k => (SK k).signs) (D₁ := normalSigns S₁ S₁') (D₂ := normalSigns S₂ S₂') hst
        h₁.isRegularOver h₂.isRegularOver (fun n => (hQ n).2.1) hm₁ hm₂ (fun n => (hQ n).1)
        h₁.isCoherent h₂.isCoherent ho (by rintro (k | i | k) <;> rfl)
        (by rintro (k | i | k) <;> rfl) (by rintro ((i | k) | (i | k)) <;> rfl)
        (fun k => (SK k).degree_inl)
        (Sum.rec (fun i => (S₁ i).degree_inl) fun k => (S₁' k).degree_inl)
        (Sum.rec (fun i => (S₂ i).degree_inl) fun k => (S₂' k).degree_inl) (a₁.isAtEnds hw₁)
        (a₂.isAtEnds hw₂) hwW
        (h.eventually_areGluedForms ha₁ ha₂ hw₁ hw₂ hw hst.tendsto hst.joinsEnds fun n => (hY n).2)
        h₁.isOrientedBy h₂.isOrientedBy hoD hq x y)).exists
  have hk : ((Q n).metric ((), ()), (Q n).term ((), ())) ∈ (m n).bundle.commutingData
      ((m n).ends.symmetries (groups (Sum.rec S₁ S₂) (Sum.rec S₁' S₂'))) := by
    have h3 := (hst.joinsEnds n).mem_commutingData (hst.hasOuterEnds n) (hst.isGluedProblem n)
      (GK := fun k => (SK k).group) (G := groups S₁ S₁') (G' := groups S₂ S₂')
      (fun k => (SK k).isSymmetryGroup.innerAutomorphisms_le)
    rw [((m n).outerEnds.isShift_late hd).symmetries_eq, (m n).symmetries_outerEnds,
      (m₁.leftEnds.isShift_late hd).symmetries_eq, m₁.symmetries_leftEnds (SK' := SK'),
      (m₂.rightEnds.isShift_late hd).symmetries_eq, m₂.symmetries_rightEnds (SK' := SK')] at h3
    refine h3 (fun U hU k t ht => ?_) (h₁.mem_commutingData ()) (h₂.mem_commutingData ())
    rw [(m n).symmetries_eq] at hU
    obtain ⟨hU0, hU1, -⟩ := (h.mem_symmetries_iff (SK' := SK') hX U).1 hU
    rw [← m₁.symmetries_eq, ← m₁.symmetries_leftEnds] at hU1
    obtain ⟨y⟩ : Nonempty (SliceType.datum (K k)).Slice := inferInstance
    have ht₁ : 0 < 1 * t := (one_mul t).symm ▸ ht.1
    refine (h.isJoin m₁ m₂).comp_mem_of_mem_neckSlices (k := k)
      (SK k).isSymmetryGroup.innerAutomorphisms_le hU0 hU1 ((hY n).2.left_mem (y := y)
        (t := t + 1 * d) (by linarith) ((Y n).isNeckHalf_left.source_eq.superset ?_))
    have h5 := (hst.joinsEnds n).isEndTime_left.apply_map k (t, y)
      ((((m₁.leftEnds.late hd).endAt (.inl k)).mem_source_map (t, y)).2 ht₁)
    refine h5.trans_lt ((lateTime_lt_iff (by linarith [(Y n).pos])).2 ?_)
    show 1 * t - 1 < _
    linarith [ht.2]
  let e : Unit ≃L[ℝ] Unit × Unit := (ContinuousLinearEquiv.prodUnique ℝ Unit Unit).symm
  obtain ⟨q, hq, hs⟩ := (hQ n).2.2
  refine ⟨m n, w n, (Q n).comp e.contDiff, fun x => (o n x).change e, (hQ n).1,
    ⟨q, hq, ((m n).isReindexed_ends.isSlicedAfter hs).comp e.contDiff⟩, hw n,
    ⟨hn.change e e.symm ((m n).bundle.theory.isCondition_of_subsingleton fun _ _ => _),
      fun _ => hk, (ho n).change e, (hoD n).change e⟩, fun x y => ?_⟩
  have h4 := ((ho n).isInvariant (limits x y)).number_change e e.symm
    ((m n).bundle.theory.isCondition_of_subsingleton fun (_ : Unit × Unit) _ => ((), ())) univ
  rw [basisSign_of_subsingleton, basisSign_of_subsingleton, one_mul, one_mul] at h4
  refine h4.trans ((hn' x y).trans ?_)
  rw [QuaternionBundle.Ends.neckSigns_late]
  rfl

omit [Fintype ι₂] [Fintype κ₂] [DecidableEq ι₂] [DecidableEq κ₂] in
/-- **The numbers of solutions on the first part** for given orbits far out depend only on the
orbits in the middle. -/
private theorem Model.IsFormFamily.orbitEntry_congr {m₁ : L.Model} {w₁ : m₁.bundle.TwoForm}
    {P₁ : Family m₁.bundle Unit} {o₁ : ∀ x, P₁.Signs (m₁.ends.withLimits x)} {r₁ : ι₁ ⊕ η' → ℕ}
    {r₁' : κ₁ ⊕ η → ℕ}
    (h₁ : m₁.IsFormFamily (Sum.rec S₁ SK') (Sum.rec S₁' SK) r₁ r₁' w₁ P₁ o₁ univ)
    (hm₁ : P₁.metric () = 1)
    (hL : ∀ u : ∀ k, (K k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ k, u k ∈ (SK k).group) →
      ∃ U ∈ L.symmetries (Sum.rec S₁ SK') (Sum.rec S₁' SK), ∀ k, ∃ q, ∀ t > q,
        (fun y : (K k).Space => U (L.outgoing (.inr k) (t, y))) * (u k)⁻¹ ∈
          (K k).bundle.innerAutomorphisms) (s : ∀ i, (S₁ i).Orbit) (t : ∀ k, (S₁' k).Orbit)
    {u u' : ∀ k, (K k).Generator}
    (hu : ∀ k, orbit (SK k).group (u k) = orbit (SK k).group (u' k)) :
    orbitEntry (leftEntries (entries o₁ (P₁.problem fun _ _ => ()) univ) u) s t =
      orbitEntry (leftEntries (entries o₁ (P₁.problem fun _ _ => ()) univ) u') s t := by
  choose p hp hpu using fun k => (SK k).isSymmetryGroup.orbit_eq_iff.1 (hu k)
  choose g hg c hc hgp using hp
  have hgu (k : η) : SliceDatum.Carries (hc k) (u k) (u' k) := hpu k ▸ hgp k (u k)
  obtain ⟨U, hU, hUg⟩ := m₁.exists_hasSlice hL hg
  obtain ⟨σ, hσ, h3, h4⟩ := QuaternionBundle.Ends.exists_limitSetoid
    (Sum.rec (Sum.rec (fun i => (S₁ i).isSymmetryGroup) fun k => (SK' k).isSymmetryGroup)
      (Sum.rec (fun k => (S₁' k).isSymmetryGroup) fun k => (SK k).isSymmetryGroup)) hU
  refine .trans (congrArg (orbitEntry · s t) (funext₂ fun x y => ?_)) (orbitEntry_perm
    (fun i => hσ (.inl (.inl i))) (fun k => hσ (.inr (.inl k))) _ s t)
  refine (h₁.entries_congr ⟨(), hm₁⟩ (h3 (limits (Sum.rec x isEmptyElim) (Sum.rec y u)))).trans ?_
  refine congrArg₂ (entries o₁ (P₁.problem fun _ _ => ()) univ) (funext ?_) (funext ?_)
  · rintro (i | i)
    exacts [rfl, isEmptyElim i]
  · rintro (k | k)
    exacts [rfl, h4 (.inr (.inr k)) (g k) (c k) (hc k) (hUg k) _ _ (hgu k)]

/-- **Composites**: the numbers of solutions modulo automorphisms are sums of products of those on
the parts. -/
theorem IsComposite.isOrbitCount [Nonempty L.Space] [Nonempty R.Space]
    (h : X.IsComposite L R left right c c')
    {a : X.OrientingForm (Sum.rec S₁ S₂) (Sum.rec S₁' S₂')}
    {a₁ : L.OrientingForm (Sum.rec S₁ SK') (Sum.rec S₁' SK)}
    {a₂ : R.OrientingForm (Sum.rec S₂ SK) (Sum.rec S₂' SK')} (ha₁ : a₁.IsPullback a left)
    (ha₂ : a₂.IsPullback a right)
    (hX : ∀ U ∈ X.symmetries (Sum.rec S₁ S₂) (Sum.rec S₁' S₂'), ∀ k, ∃ ε > 0, ∀ t, |t| < ε →
      (fun y => U (c k (t, y))) ∈ (SK k).group)
    (hL : ∀ u : ∀ k, (K k).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ k, u k ∈ (SK k).group) →
      ∃ U ∈ L.symmetries (Sum.rec S₁ SK') (Sum.rec S₁' SK), ∀ k, ∃ q, ∀ t > q,
        (fun y : (K k).Space => U (L.outgoing (.inr k) (t, y))) * (u k)⁻¹ ∈
          (K k).bundle.innerAutomorphisms)
    {r : ι₁ ⊕ ι₂ → ℕ} {r' : κ₁ ⊕ κ₂ → ℕ} (hr : Injective r) (hr' : Injective r')
    {r₁ : ι₁ ⊕ η' → ℕ} {r₁' : κ₁ ⊕ η → ℕ} {r₂ : ι₂ ⊕ η → ℕ} {r₂' : κ₂ ⊕ η' → ℕ} {q}
    (hq : LongNeck.IsFormDegree (endSign ι₁ κ₁) (endSign ι₂ κ₂)
      (Sum.elim (fun k => r₁' (.inr k)) (Sum.elim (fun i => r₁ (.inl i)) fun k => r₁' (.inl k)))
      (Sum.elim (fun k => r₂ (.inr k)) (Sum.elim (fun i => r₂ (.inl i)) fun k => r₂' (.inl k)))
      (Sum.elim (Sum.elim (fun i => r (.inl i)) fun k => r' (.inl k))
        (Sum.elim (fun i => r (.inr i)) fun k => r' (.inr k))) q)
    {n n'} (hn : L.IsOrbitCount r₁ r₁' a₁ n) (hn' : R.IsOrbitCount r₂ r₂' a₂ n') :
    X.IsOrbitCount r r' a fun s t => ∑ u : ∀ k, (SK k).Orbit,
      (-1) ^ (q
        (Sum.elim (fun i => (S₁ i).degree (s (.inl i))) fun k => (S₁' k).degree (t (.inl k)))
        (Sum.elim (fun i => (S₂ i).degree (s (.inr i))) fun k => (S₂' k).degree (t (.inr k)))
        (∑ k, (SK k).degree (u k))).val *
      (n (Sum.rec (fun i => s (.inl i)) isEmptyElim) (Sum.rec (fun k => t (.inl k)) u) *
        n' (Sum.rec (fun i => s (.inr i)) u) (Sum.rec (fun k => t (.inr k)) isEmptyElim)) := by
  obtain ⟨m₁, w₁, P₁, o₁, h₁, hm₁, hs₁, hw₁, hn⟩ := hn.exists_isFormFamily
  obtain ⟨m₂, w₂, P₂, o₂, h₂, hm₂, hs₂, hw₂, hn'⟩ := hn'.exists_isFormFamily
  obtain ⟨m, w, P, o, hm, hs, hw, hP, hc⟩ := h.exists_isFormFamily ha₁ ha₂ hX hr hr' hq h₁ hm₁ hs₁
    hw₁ h₂ hm₂ hs₂ hw₂
  refine ⟨hr, hr', m, w, P, o, hm, hs, hP.isRegularOver, hm ▸ hP.mem_commutingData (), hw,
    hP.isCoherent, hP.isOrientedBy, funext₂ fun s t => ?_⟩
  obtain ⟨s₁, s₂, rfl⟩ : ∃ (s₁ : ∀ i, (S₁ i).Orbit) (s₂ : ∀ i, (S₂ i).Orbit), s = Sum.rec s₁ s₂ :=
    ⟨fun i => s (.inl i), fun i => s (.inr i), funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩
  obtain ⟨t₁, t₂, rfl⟩ : ∃ (t₁ : ∀ k, (S₁' k).Orbit) (t₂ : ∀ k, (S₂' k).Orbit),
      t = Sum.rec t₁ t₂ :=
    ⟨fun k => t (.inl k), fun k => t (.inr k), funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩
  refine .trans ?_ (hP.relIndex_dvd_and_orbitNumber_eq_div hm _ _).2.symm
  refine .trans ?_ (congrArg (· / _) (orbitEntry_eq (SK := SK) s₁ s₂ t₁ t₂ hc).symm)
  have hB (k) (v : (SK k).Orbit) : Finset.card {x : (K k).Generator | orbit (SK k).group x = v} =
      (K k).bundle.innerAutomorphisms.relIndex (SK k).group := by
    obtain ⟨x, rfl⟩ : ∃ x, orbit (SK k).group x = v := Quot.exists_rep v
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact (SK k).isSymmetryGroup.natCard_orbit x
  have hl (v : ∀ k, (SK k).Orbit) := hn (Sum.rec s₁ isEmptyElim) (Sum.rec t₁ v)
  have hl' (v : ∀ k, (SK k).Orbit) := hn' (Sum.rec s₂ v) (Sum.rec t₂ isEmptyElim)
  simp only [orbitEntry_left] at hl
  simp only [orbitEntry_right] at hl'
  have h3 := sum_div_eq (π := fun k => orbit (SK k).group) (fun k => Quot.exists_rep)
    (fun v => (-1 : ℤ) ^ (q
      (Sum.elim (fun i => (S₁ i).degree (s₁ i)) fun k => (S₁' k).degree (t₁ k))
      (Sum.elim (fun i => (S₂ i).degree (s₂ i)) fun k => (S₂' k).degree (t₂ k))
      (∑ k, (SK k).degree (v k))).val)
    (a := fun u => orbitEntry (leftEntries (entries o₁ (P₁.problem fun _ _ => ()) univ) u) s₁ t₁)
    (b := fun u => orbitEntry (rightEntries (entries o₂ (P₂.problem fun _ _ => ()) univ) u) s₂ t₂)
    (fun u u' hu => h₁.orbitEntry_congr hm₁ hL s₁ t₁ hu) Nat.card_pos.ne' hB
      (h.relIndex_mul_prod hL hX m m₁ m₂) hl hl'
  exact h3.symm

end Bordism

end FurtherProofs.Orbifold
