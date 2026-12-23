/-
Numbers of solutions modulo two on cylinders.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderModel
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Constant
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CylinderFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CylinderData
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Isomorphism
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.StaticEquation

/-!
# Cylinders modulo two

On the cylinder over a slice the numbers of solutions of the equation which is the same at all times
are the unit matrix.  Other data on the cylinder give the same numbers modulo two, up to a boundary.
The numbers on a bordism do not depend on the numbering of its ends.

## Main results

* `FurtherProofs.Orbifold.ModTwoSlice.exists_isKeptCount_line`: **the product of the line with a
  slice**, with symmetries.
* `FurtherProofs.Orbifold.Bordism.IsCylinder.exists_boundary_eq`: **cylinders**.
* `FurtherProofs.Orbifold.Bordism.IsKeptCount.of_reindex`: other numberings.
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism ModTwoSlice SliceType
open QuaternionBundle.Ends (isReindexed_ofCobordism ofCobordism)
open FurtherProofs.InstantonKnot (formMap_one_apply headForm timeSlice)
open FurtherProofs.PropertyP (FormSpace)

namespace ModTwoSlice

variable {N : ModTwoSlice} {Γ : Type*} (u : N.datum.Symmetries Γ)

/-- The equation which is the same at all times. -/
private theorem exists_isKeptDatum [mM : MeasurableSpace (ℝ × N.datum.Slice)]
    [hM : BorelSpace (ℝ × N.datum.Slice)] :
    ∃ P : Family N.datum.bundle.cylinder Unit,
      IsKeptDatum (N := Sum.elim (fun _ : Unit => N) fun _ : Unit => N) P
        (ofCobordism (K := N) (K' := N) N.datum.cylinder) (fun g => (u.isTurn g).cylinder) ∧
      ∀ x, (P.problem fun _ _ => ()).parity
          {z | z.2 ∈ (ofCobordism (K := N) (K' := N) N.datum.cylinder).withLimits x} =
        (1 : Matrix N.Generator N.Generator (ZMod 2)) (x (.inl ())) (x (.inr ())) := by
  have hW := isReindexed_ofCobordism (K := N) (K' := N) N.datum.cylinder
  obtain rfl : mM = Prod.instMeasurableSpace := hM.measurable_eq.trans BorelSpace.measurable_eq.symm
  refine ⟨N.datum.family Unit, isKeptDatum_family u hW, fun x => ?_⟩
  exact (congrArg (fun S => ((N.datum.family Unit).problem fun _ _ => ()).parity {z | z.2 ∈ S})
    (hW.withLimits_eq (x' := x) (x := SliceDatum.limits (x (.inl ())) (x (.inr ())))
      fun k => by rcases k with k | k <;> rfl)).trans (parity_family (N := N) _ _)

/-- The symmetries of the slice at both ends of the cylinder. -/
def lineSymmetries (e : Unit ⊕ Unit) :
    (slice (fun _ : Unit => N) (fun _ : Unit => N) e).Symmetries Γ :=
  Sum.rec (fun _ => u) (fun _ => u) e

/-- **The symmetries of the slice** act on the product of the line with it. -/
theorem isSymmetry_line : (line N N.datum.hasIndexStep).IsSymmetry (fun g p => u.turn g p.2)
    (lineSymmetries u) where
  exists_isBundleMap g := ⟨_, (u.isTurn g).cylinder.isBundleMap⟩
  exists_incoming _ := ⟨0, fun _ _ _ => rfl⟩
  exists_outgoing _ := ⟨0, fun _ _ _ => rfl⟩

variable {u}

/-- **The product of the line with a slice**: the numbers of solutions are the unit matrix, up to
the boundary of a function which the symmetries keep. -/
theorem exists_isKeptCount_line (hu : u.Detects) :
    ∃ c f : EndFunction (Sum.elim (fun _ : Unit => N) fun _ : Unit => N),
      (line N N.datum.hasIndexStep).IsKeptCount (fun g p => u.turn g p.2) c ∧
      (∀ g x, f (fun e => (lineSymmetries u e).perm g (x e)) = f x) ∧
      (c + fun x => (1 : Matrix N.Generator N.Generator (ZMod 2)) (x (.inl ())) (x (.inr ()))) =
        EndFunction.boundary (endSign Unit Unit) f := by
  let m := lineModel N N.datum.hasIndexStep
  have h (g : Γ) : m.bundle.IsTurn m.bundle (fun p => u.turn g p.2) _ := (u.isTurn g).cylinder
  have hU : m.ends.IsSymmetry (fun g p => u.turn g p.2) (fun g e => (lineSymmetries u e).isTurn g)
      0 := {
    nonneg := le_rfl
    apply_map := fun g e p _ => by rcases e with e | e <;> rfl
    isFreeSymmetry := fun g e => (lineSymmetries u e).isFreeSymmetry g }
  have hu' (e : Unit ⊕ Unit) : (lineSymmetries u e).Detects := by rcases e with e | e <;> exact hu
  have (e : Unit ⊕ Unit) :
      PreconnectedSpace (slice (fun _ : Unit => N) (fun _ : Unit => N) e).Slice :=
    inferInstanceAs (PreconnectedSpace (Sum.elim (fun _ : Unit => N) (fun _ => N) e).datum.Slice)
  have (e : Unit ⊕ Unit) : Finite (slice (fun _ : Unit => N) (fun _ : Unit => N) e).CriticalClass :=
    inferInstanceAs (Finite (Sum.elim (fun _ : Unit => N) (fun _ : Unit => N) e).Generator)
  have hM (V : Set (line N N.datum.hasIndexStep).Space) (hV : IsClopen V) :=
    m.exists_time_pos (isClopenOnStrata hV)
  obtain ⟨P, h0, -, hPs, hPc, hr, hk⟩ := hU.exists_isRegularTo h hM
    (fun e => (Sum.elim (fun _ : Unit => N) (fun _ : Unit => N) e).isRegular) hu' one_pos
  have hb : @BorelSpace (ℝ × N.datum.Slice) _ (borel _) := @BorelSpace.mk _ _ (borel _) rfl
  obtain ⟨P₀, hP₀, h1⟩ := @exists_isKeptDatum N Γ u (borel _) hb
  obtain ⟨f, hf, h2⟩ := exists_boundary_eq_of_isKeptDatum
    (N := Sum.elim (fun _ : Unit => N) fun _ : Unit => N) (W := m.ends) (h := h)
    (line N N.datum.hasIndexStep).hasIndexStep one_lt_two (fun _ => m.exists_time_pos) hU hu'
    ⟨hPc, ⟨1, QuaternionBundle.Ends.slicedData_subset hM
      ((hPs.isSliced one_pos one_pos).mem_slicedData ())⟩, hk, fun x z hz L hL hF hk =>
        hr x z hz L hL hF (hk.trans zero_le_one)⟩ hP₀
  refine ⟨_, f, ⟨m, P, h0, ⟨1, one_pos, hPs⟩, hPc.isRegularOver hr, ⟨fun g => ⟨_, h g, hk g⟩,
    fun g e s t y _ _ => by rcases e with e | e <;> rfl⟩, rfl⟩, hf, ?_⟩
  rw [← h2]
  exact congrArg _ (funext fun x => (h1 x).symm)

end ModTwoSlice

/-- **The numbers of solutions on a cylinder** are the unit matrix, up to a boundary. -/
theorem Bordism.IsCylinder.exists_boundary_eq {N : ModTwoSlice}
    {X : Bordism (fun _ : Unit => N) fun _ : Unit => N} (h : X.IsCylinder) {Γ : Type*}
    {U : Γ → X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c : EndFunction (Sum.elim (fun _ : Unit => N) fun _ : Unit => N)} (hc : X.IsKeptCount U c) :
    ∃ b : EndFunction (Sum.elim (fun _ : Unit => N) fun _ : Unit => N),
      (c + fun x => (1 : Matrix N.Generator N.Generator (ZMod 2)) (x (.inl ())) (x (.inr ()))) =
        EndFunction.boundary (endSign Unit Unit) b := by
  let u : N.datum.Symmetries Empty := ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  have hu : u.Detects := u.detects_of_isEmpty
    (N.exists_isSmoothTerm_detects.imp fun _ h => ⟨h.1, h.2.2⟩)
  obtain ⟨j, hj⟩ := h.exists_isIsomorphism N.datum.hasIndexStep
  obtain ⟨c₀, f, hc₀, -, hf⟩ := exists_isKeptCount_line hu
  have hX : X.IsSymmetry (fun g : Empty => U (isEmptyElim g)) (lineSymmetries u) :=
    ⟨isEmptyElim, fun _ => ⟨0, isEmptyElim⟩, fun _ => ⟨0, isEmptyElim⟩⟩
  obtain ⟨b, -, hb⟩ := hj.exists_boundary_eq (isSymmetry_line u) hX isEmptyElim
    (fun e => by rcases e with e | e <;> exact hu) hc₀ (hc.comp isEmptyElim)
  have h1 (p q r : ZMod 2) : p + r = q + p + (q + r) := by
    revert p q r
    decide
  exact ⟨b + f, by rw [map_add, ← hb, ← hf]; exact funext fun x => h1 _ _ _⟩

/-- **The numbers of solutions** do not depend on the numbering of the ends. -/
theorem Bordism.IsKeptCount.of_reindex {ι κ ι' κ' : Type} {N : ι → ModTwoSlice}
    {N' : κ → ModTwoSlice} {X : Bordism N N'} {e : ι' ≃ ι} {e' : κ' ≃ κ} {Γ : Type*}
    {U : Γ → X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c : EndFunction (Sum.elim (fun i => N (e i)) fun k => N' (e' k))}
    (hc : (X.reindex e e').IsKeptCount U c) :
    X.IsKeptCount U fun x => c (Sum.rec (fun i => x (.inl (e i))) fun k => x (.inr (e' k))) := by
  obtain ⟨m, P, hm, ⟨R, hR, hs⟩, hP, hk, rfl⟩ := hc
  set f := (e.sumCongr e').symm
  have h1 (k : ι ⊕ κ) :
      Sum.elim N N' k = Sum.elim (fun i => N (e i)) (fun k => N' (e' k)) (f k) := by
    rcases k with k | k
    · exact congrArg N (e.apply_symm_apply k).symm
    · exact congrArg N' (e'.apply_symm_apply k).symm
  obtain ⟨W, hW⟩ := m.ends.exists_isReindexed (N' := slice N N') (ε' := endSign ι κ) f
    (fun k => congrArg ModTwoSlice.datum (h1 k)) fun k => by rcases k with k | k <;> rfl
  have h2 {k j} (h : f k = j) : HEq (W.endAt k) (m.ends.endAt j) := h ▸ hW.endAt_heq k
  have h3 (i : ι') : W.endAt (.inl (e i)) = m.ends.endAt (.inl i) :=
    eq_of_heq (h2 (congrArg Sum.inl (e.symm_apply_apply i)))
  have h4 (k : κ') : W.endAt (.inr (e' k)) = m.ends.endAt (.inr k) :=
    eq_of_heq (h2 (congrArg Sum.inr (e'.symm_apply_apply k)))
  refine ⟨{ frame := m.frame
            bundle := m.bundle
            agreesAlong := m.agreesAlong
            ends := W
            exists_incoming := fun i => ?_
            exists_outgoing := fun k => ?_ }, P, hm, ⟨R, hR, hW.isSlicedAfter hs⟩,
    hW.isRegularOver hP, ⟨hk.exists_keeps, fun g k s t y hs ht => ?_⟩, funext fun x => ?_⟩
  · obtain ⟨i, rfl⟩ := e.surjective i
    rw [h3]
    exact m.exists_incoming i
  · obtain ⟨k, rfl⟩ := e'.surjective k
    rw [h4]
    exact m.exists_outgoing k
  · rcases k with i | k
    · obtain ⟨i, rfl⟩ := e.surjective i
      rw [h3]
      exact hk.apply_map g (.inl i) y hs ht
    · obtain ⟨k, rfl⟩ := e'.surjective k
      rw [h4]
      exact hk.apply_map g (.inr k) y hs ht
  · have h5 {α : Type} {N : α → ModTwoSlice} (x : ∀ i, (N i).Generator) {i j : α} (h : j = i) :
        HEq (x i) (x j) := by
      subst h
      rfl
    refine congrArg (fun S => (P.problem fun _ _ => ()).parity {z | z.2 ∈ S})
      (hW.withLimits_eq fun k => ?_).symm
    rcases k with k | k
    · exact h5 (fun i => x (.inl i)) (e.apply_symm_apply k)
    · exact h5 (fun k => x (.inr k)) (e'.apply_symm_apply k)

end FurtherProofs.Orbifold
