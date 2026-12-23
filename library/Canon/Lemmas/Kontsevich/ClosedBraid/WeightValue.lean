/-
The weight system of the framed Kontsevich integral as a trace over the word read backwards.
-/
import Canon.Lemmas.Kontsevich.ClosedBraid.Cycle
import Canon.Lemmas.Kontsevich.ClosedBraid.Drinfeld
import Canon.Lemmas.StrandChord.ClosedPlat.TurnAll
import Canon.Lemmas.StrandChord.ClosedPlat.TurnSeries
import Canon.Lemmas.StrandChord.LieWeight.ClosedBraid
import Canon.Lemmas.StrandChord.LieWeight.ColourTrace

/-!
# The weight of the framed integral of a closed braid, read backwards

For a Drinfeld associator `φ` the series `φ(-A, -B)` is one too, and turning all strands exchanges
the two representations of the braid groups with the word read backwards.  So, when the weight
system does not see the reversal of all circles, the weight of the framed integral of a closed
braid is the trace for `φ` of the operator of the word read backwards
(`Kontsevich.lieWeightSystem_framedLinkIntegral_eq_trace`).  The same holds for a functional with
coloured state sums, one idempotent commuting with the representation for each component, with the
colours on the strands (`Kontsevich.apply_framedLinkIntegral_eq_trace`).

## Main results

* `StrandChord.apply_closures_pull_perm`: moving the strands along the cycles.
* `Kontsevich.apply_framedLinkIntegral_eq_trace`.
* `Kontsevich.lieWeightSystem_framedLinkIntegral_eq_trace`.
-/

open scoped TensorProduct Manifold
open UniversalEnvelopingAlgebra Braid Braid.BraidGroup
open GradedCompletion (component)

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A list whose images under a map make it rotated by one, read backwards, is so for the
inverse map. -/
theorem List.map_reverse_eq_rotate_one {α : Type*} {σ : Equiv.Perm α} {l : List α}
    (h : l.map σ = l.rotate 1) : l.reverse.map σ.symm = l.reverse.rotate 1 := by
  apply List.map_injective_iff.mpr σ.injective
  rw [List.map_map, Equiv.self_comp_symm, List.map_id, List.map_rotate, List.map_reverse, h]
  cases l with
  | nil => rfl
  | cons a l => simp [List.rotate_cons_succ, List.reverse_append]

namespace StrandChord

universe u v

variable {k : Type u} [Field k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V] {N : ℕ}
  {b : Module.Basis (Fin N) k g}
  (hx : Raw.IsInvariantFamily k fun a => UniversalEnvelopingAlgebra.ι k (b a))

include hx in
/-- A functional with coloured state sums takes the same value on the closure along the cycles of
a permutation when the strands are moved by it. -/
theorem apply_closures_pull_perm (ρ : g →ₗ⁅k⁆ Module.End k V) {ι : Type} [Fintype ι]
    [DecidableEq ι] {m : ℕ} {p : Fin m → Module.End k V} (hp : ∀ c, IsIdempotentElem (p c))
    (hρp : ∀ c a, Commute (UniversalEnvelopingAlgebra.lift k ρ a) (p c))
    {W : ChordDiagram.Space k m →ₗ[k] k}
    (hW : ∀ (w : Fin m → List ℕ) (hw : ChordDiagram.IsCode w),
      W (ChordDiagram.Space.of k (ChordDiagram.OnCircles.mk w hw)) =
        ∑ s : ↥(ChordDiagram.flat w).toFinset → Fin N,
          ∏ c, LinearMap.trace k V (p c * (ChordDiagram.stateOps b ρ w s c).prod))
    (σ : Equiv.Perm ι) {comp : ι → Fin m} {o : Fin m → List ι} (ho : ∀ s i, s ∈ o i ↔ comp s = i)
    (hnd : ∀ i, (o i).Nodup) (hne : ∀ i, o i ≠ []) (hcyc : ∀ i, (o i).map σ = (o i).rotate 1)
    (X : ChordAlgebra k ι) :
    W (ChordAlgebra.closures k comp o (ChordAlgebra.pull k (fun a => some (σ.symm a)) X)) =
      W (ChordAlgebra.closures k comp o X) := by
  set η := UniversalEnvelopingAlgebra.lift k ρ
  have hρ : ∀ a, η (UniversalEnvelopingAlgebra.ι k (b a)) = ρ (b a) :=
    fun a => lift_ι_apply k ρ _
  rw [apply_closures_eq_trace b ρ η hx hρ hp hρp hW σ.symm ho hnd hne hcyc,
    apply_closures_eq_trace b ρ η hx hρ hp hρp hW σ.symm ho hnd hne hcyc,
    ChordAlgebra.lieWeight_pull _ hx, UniversalEnvelopingAlgebra.pull_perm_apply]
  have hQ : Commute (colourEnd fun s => p (comp s)) (permEnd σ) :=
    commute_colourEnd_permEnd fun s => congrArg p (comp_apply_eq_of_map_eq_rotate ho hcyc s)
  have h1 : tensorEnd η (PiTensorProduct.reindex k (fun _ => UniversalEnvelopingAlgebra k g) σ
      (ChordAlgebra.lieWeight k hx X)) * permEnd (V := V) σ.symm =
      permEnd σ *
        (tensorEnd η (ChordAlgebra.lieWeight k hx X) * permEnd σ.symm * permEnd σ.symm) := by
    rw [← mul_assoc, ← mul_assoc, permEnd_mul_tensorEnd, mul_assoc, mul_assoc, ← map_mul permEnd,
      ← map_mul permEnd]
    congr 2
    ext a
    simp
  rw [h1, ← mul_assoc, hQ.eq, mul_assoc, LinearMap.trace_mul_comm, mul_assoc (colourEnd _),
    mul_assoc _ (permEnd σ.symm), mul_assoc (tensorEnd η _), ← map_mul permEnd,
    ← map_mul permEnd]
  congr 4
  ext a
  simp

end StrandChord

namespace Kontsevich

open StrandChord

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]
  {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {N : ℕ}
  {b : Module.Basis (Fin N) ℂ g}
  (hx : Raw.IsInvariantFamily ℂ fun a => UniversalEnvelopingAlgebra.ι ℂ (b a))
  {φ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin 2))}

/-- **The coloured weight of the framed integral as a trace.**  For a functional with coloured
state sums that does not see the reversal of all circles, the value on the framed integral of a
framed closure of `w` is the trace of the colours of the strands times the operator of `w` read
backwards times the coproduct of the inverse zigzag; `lab` gives every strand its component. -/
theorem apply_framedLinkIntegral_eq_trace (hKZ : IsAssociator ℂ kzAssociator)
    (hφ : Associator.IsDrinfeldAssociator (1 : ℂ) φ) (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V) {n m : ℕ}
    {p : Fin m → Module.End ℂ V} (hp : ∀ c, IsIdempotentElem (p c))
    (hρp : ∀ c a, Commute (UniversalEnvelopingAlgebra.lift ℂ ρ a) (p c))
    {W : ChordDiagram.Space ℂ m →ₗ[ℂ] ℂ}
    (hW : ∀ (w : Fin m → List ℕ) (hw : ChordDiagram.IsCode w),
      W (ChordDiagram.Space.of ℂ (ChordDiagram.OnCircles.mk w hw)) =
        ∑ s : ↥(ChordDiagram.flat w).toFinset → Fin N,
          ∏ c, LinearMap.trace ℂ V (p c * (ChordDiagram.stateOps b ρ w s c).prod))
    (hrev : ∀ {comp : Fin n → Fin m} {o : Fin m → List (Fin n)},
      (∀ s i, s ∈ o i ↔ comp s = i) → (∀ i, (o i).Nodup) → ∀ X : ChordAlgebra ℂ (Fin n),
      W (ChordAlgebra.closures ℂ comp (fun i => (o i).reverse)
          (ChordAlgebra.glue ℂ (fun a : Fin n => (a, 0)) (fun _ => true) X)) =
        W (ChordAlgebra.closures ℂ comp o X))
    {w : List (Fin (n - 1) × Bool)}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    {e : Fin m → ReshetikhinTuraev.Component w} (he : Braid.IsFramedClosure w L.toSphere e)
    {lab : Fin n → Fin m} (hlab : ∀ s, e (lab s) = ReshetikhinTuraev.Component.mk w s) :
    (PowerSeries.mk fun d => W ((framedLinkIntegral L).term d)) =
      PowerSeries.mapCoeffs (LinearMap.trace ℂ (⨂[ℂ] (_ : Fin n), V))
        (PowerSeries.C (colourEnd fun s => p (lab s)) *
          (PowerSeries.map (tensorEnd (UniversalEnvelopingAlgebra.lift ℂ ρ)).toRingHom
              (PowerSeries.map (UniversalEnvelopingAlgebra.lift ℂ
                (legSumOn ℂ g (Fin n) Finset.univ)).toRingHom
                (zigzagSeries hx (CompletedChordAlgebra.evalChords ℂ 1 φ))) *
            CompletedChordAlgebra.weightOperator hx (UniversalEnvelopingAlgebra.lift ℂ ρ)
              (braidRep (isAssociator_evalChords hφ) n
                (BraidGroup.mk n (FreeGroup.mk w.reverse))))) := by
  have hφ' := hφ.rescale_neg_one
  have e' : CompletedChordAlgebra.evalChords ℂ 1 (Associator.rescale (-1 : ℂ) (Fin 2) φ) =
      CompletedChordAlgebra.evalChords ℂ (-1) φ := by
    apply Subtype.ext
    rw [CompletedChordAlgebra.coe_evalChords, CompletedChordAlgebra.coe_evalChords,
      Associator.eval_rescale]
    simp
  set Φ := CompletedChordAlgebra.evalChords ℂ 1 φ with hΦdef
  set Φ₂ := CompletedChordAlgebra.evalChords ℂ 1 (Associator.rescale (-1 : ℂ) (Fin 2) φ)
    with hΦ₂def
  have hturn : CompletedChordAlgebra.glue ℂ (fun a : Fin 3 => (a, 0)) (fun _ => true) Φ₂ =
      Ring.inverse Φ := by
    rw [e', glue_turnAll_evalChords (-1) hφ.groupLike, neg_neg]
  obtain ⟨f, C, hC, hL, hef, hw⟩ := L.exists_isClosedBraidFrom_of_isFramedClosure he
  obtain ⟨comp, o, ho, hnd, hf, hcyc⟩ := Braid.exists_cycleLists hC.1
  have hcyc₀ := hcyc
  set τ := toPerm n (BraidGroup.mk n (FreeGroup.mk w)) with hτ
  have hτ' : toPerm n (BraidGroup.mk n (FreeGroup.mk w.reverse)) = τ⁻¹ := by
    have h := congrArg (fun p => p.unop.right) (turnBraidHom_braidRep
      (isAssociator_evalChords hφ') (isAssociator_evalChords hφ) hturn w)
    simp only [turnBraidHom, MonoidHom.coe_mk, OneHom.coe_mk, MulOpposite.unop_op] at h
    rw [show (braidRep (isAssociator_evalChords hφ') n (BraidGroup.mk n (FreeGroup.mk w))).right
        = τ from right_braidRepOfPair _ _ _] at h
    rw [h]
    exact (right_braidRepOfPair _ _ _).symm
  rw [strandPerm_eq_toPerm_inv, ← hτ] at hcyc
  have hcyc' : ∀ i, (o i).reverse.map τ = (o i).reverse.rotate 1 := fun i => by
    have h := List.map_reverse_eq_rotate_one (hcyc i)
    rwa [Equiv.Perm.inv_def, Equiv.symm_symm] at h
  have hne : ∀ i, (o i).reverse ≠ [] := fun i h => by
    simpa [List.reverse_eq_nil_iff.mp h] using hf i
  have hor : ∀ s i, s ∈ (o i).reverse ↔ comp s = i := fun s i => by simp [ho]
  have hndr : ∀ i, (o i).reverse.Nodup := fun i => List.nodup_reverse.mpr (hnd i)
  have hzz : CompletedChordAlgebra.glue ℂ (fun a : Fin 1 => (a, 0)) (fun _ => true)
      (Ring.inverse (zigzag ℂ Φ₂)) = Ring.inverse (zigzag ℂ Φ) := by
    rw [CompletedChordAlgebra.glue_turnAll_inverse (isUnit_zigzag (isAssociator_evalChords hφ')),
      glue_turnAll_zigzag (isAssociator_evalChords hφ) hturn]
  have hlc : lab = comp := funext fun s => by
    refine (hC.1 s).unique ?_ ?_
    · exact Quotient.exact ((hef _).symm.trans (hlab s))
    · exact (List.mem_iff_sameCycle_of_map_eq_rotate (hcyc₀ (comp s)) (hf _) s).1 ((ho _ _).2 rfl)
  rw [hlc]
  ext d
  rw [PowerSeries.coeff_mk]
  rw [show (framedLinkIntegral L).term d = ChordAlgebra.closures ℂ comp o
      (component (ChordAlgebra.degreePart ℂ (Fin n)) d
        ((braidRep (isAssociator_evalChords hφ') n (BraidGroup.mk n (FreeGroup.mk w))).left.val *
          CompletedChordAlgebra.pull ℂ (fun _ => some 0) (Ring.inverse (zigzag ℂ Φ₂)))) from
      framedLinkIntegral_eq_closures_evalChords hKZ hφ' hC L hL hw ho hnd hf
        (by rw [strandPerm_eq_toPerm_inv, ← hτ]; exact hcyc) d,
    ← hrev ho hnd, ← CompletedChordAlgebra.component_glue,
    CompletedChordAlgebra.glue_turnAll_mul, CompletedChordAlgebra.glue_turnAll_pull, hzz,
    glue_turnAll_left_braidRep (isAssociator_evalChords hφ') (isAssociator_evalChords hφ) hturn,
    ← hτ]
  have hconst : CompletedChordAlgebra.pull ℂ (fun _ : Fin n => some (0 : Fin 1))
        (Ring.inverse (zigzag ℂ Φ)) =
      CompletedChordAlgebra.pull ℂ (fun a => some (τ.symm a))
        (CompletedChordAlgebra.pull ℂ (fun _ : Fin n => some (0 : Fin 1))
          (Ring.inverse (zigzag ℂ Φ))) := by
    rw [CompletedChordAlgebra.pull_pull]
    rfl
  rw [hconst, ← map_mul, (CompletedChordAlgebra.commute_pull_const ℂ 0 _ _).eq,
    CompletedChordAlgebra.component_pull,
    apply_closures_pull_perm hx ρ hp hρp hW τ hor hndr hne hcyc']
  refine coeff_trace_colour_closedBraid hx _ ρ (fun z => lift_ι_apply ℂ ρ z)
    (isAssociator_evalChords hφ) hp hρp hW _ hor hndr hne (fun i => ?_) d
  rw [hτ']
  exact hcyc' i

/-- **The weight of the framed integral as a trace.**  When the weight system does not see the
reversal of all circles, the weight of the framed integral of a framed closure of `w` is the
trace of the operator of `w` read backwards times the coproduct of the inverse zigzag. -/
theorem lieWeightSystem_framedLinkIntegral_eq_trace (hKZ : IsAssociator ℂ kzAssociator)
    (hφ : Associator.IsDrinfeldAssociator (1 : ℂ) φ)
    (B : LinearMap.BilinForm ℂ g) (hB : B.lieInvariant g)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hrev : ∀ {n m : ℕ} {comp : Fin n → Fin m} {o : Fin m → List (Fin n)},
      (∀ s i, s ∈ o i ↔ comp s = i) → (∀ i, (o i).Nodup) → ∀ X : ChordAlgebra ℂ (Fin n),
      ChordDiagram.lieWeightSystem B hB b hb ρ m (ChordAlgebra.closures ℂ comp
          (fun i => (o i).reverse)
          (ChordAlgebra.glue ℂ (fun a : Fin n => (a, 0)) (fun _ => true) X)) =
        ChordDiagram.lieWeightSystem B hB b hb ρ m (ChordAlgebra.closures ℂ comp o X))
    {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
    {e : Fin m → ReshetikhinTuraev.Component w} (he : Braid.IsFramedClosure w L.toSphere e) :
    ChordDiagram.lieWeightSeries B hB b hb ρ m (framedLinkIntegral L) =
      PowerSeries.mapCoeffs (LinearMap.trace ℂ (⨂[ℂ] (_ : Fin n), V))
        (PowerSeries.map (tensorEnd (UniversalEnvelopingAlgebra.lift ℂ ρ)).toRingHom
            (PowerSeries.map (UniversalEnvelopingAlgebra.lift ℂ
              (legSumOn ℂ g (Fin n) Finset.univ)).toRingHom
              (zigzagSeries hx (CompletedChordAlgebra.evalChords ℂ 1 φ))) *
          CompletedChordAlgebra.weightOperator hx (UniversalEnvelopingAlgebra.lift ℂ ρ)
            (braidRep (isAssociator_evalChords hφ) n
              (BraidGroup.mk n (FreeGroup.mk w.reverse)))) := by
  have hinj := L.exists_isClosedBraidFrom_of_isFramedClosure he
  obtain ⟨f, C, hC, -, hef, -⟩ := hinj
  choose lab hlab _ using hC.1
  refine ((apply_framedLinkIntegral_eq_trace hx hKZ hφ ρ (p := fun _ => 1)
    (fun _ => IsIdempotentElem.one) (fun _ _ => Commute.one_right _)
    (W := ChordDiagram.lieWeightSystem B hB b hb ρ m) (fun _ hw => by
      simp only [one_mul]
      exact ChordAlgebra.lieWeightSystem_of_code B hB b hb ρ hw)
    hrev L he (lab := lab) fun s => (hef _).trans (Quotient.sound (hlab s))).trans ?_)
  rw [colourEnd_one, map_one, one_mul]

end Kontsevich

end
