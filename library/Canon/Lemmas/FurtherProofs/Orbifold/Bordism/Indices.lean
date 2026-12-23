/-
The numbers of bordisms over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderModel
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.LongNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Model
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.EqualIndices
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Models
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LateFamily
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NeckIndices

/-!
# Numbers of bordisms over orbifolds

The index of the linearised equation on a bordism is four times the charge plus a number of the
limits.  This number does not depend on the metric and on the perturbation.  It is the same for
isomorphic bordisms, and the numbers of the two parts of a composite add up.

## Main definition

* `FurtherProofs.Orbifold.Bordism.HasIndices X c`: the number of the limits `x` and `y` is
  `c x y`.

## Main results

* `FurtherProofs.Orbifold.Bordism.HasIndices.of_reindex`: the numbering of the ends.
* `FurtherProofs.Orbifold.Bordism.exists_hasIndices`: every bordism has numbers.
* `FurtherProofs.Orbifold.Bordism.IsIsomorphism.hasIndices`: isomorphic bordisms.
* `FurtherProofs.Orbifold.Bordism.IsComposite.eq_add_of_hasIndices`: **composites**.
* `FurtherProofs.Orbifold.Bordism.IsCylinder.eq_zero_of_hasIndices`: **cylinders**.
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.Bordism

open QuaternionBundle SliceType

variable {𝒮 : Type*} [SliceType 𝒮]

section

variable {ι κ : Type} {N : ι → 𝒮} {N' : κ → 𝒮} {X X' : Bordism N N'}
  {j : OpenPartialHomeomorph X.Space X'.Space} {U : X.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {c c' : (∀ i, (datum (N i)).CriticalClass) → (∀ k, (datum (N' k)).CriticalClass) → ℝ}

variable (X c) in
/-- The numbers of the bordism `X` are `c`: for all metrics and perturbations the index of the
linearised equation is four times the charge plus the number `c x y` of the limits `x` and `y`. -/
def HasIndices : Prop :=
  ∀ (m : X.Model) ⦃P : Perturbation m.bundle⦄,
    (∃ R, ∀ e, (m.ends.toEnd e).IsSliceTermAfter P.toFun R) →
      m.ends.HasIndices P fun z => c (fun i => z (.inl i)) fun k => z (.inr k)

/-- **The numbering of the ends** does not matter. -/
theorem HasIndices.of_reindex {ι' κ' : Type} {e : ι' ≃ ι} {e' : κ' ≃ κ} {d}
    (h : (X.reindex e e').HasIndices d) :
    X.HasIndices fun x y => d (fun i => x (e i)) fun k => y (e' k) := by
  intro m P hP
  let W : m.bundle.Ends (slice (fun i => N (e i)) fun k => N' (e' k)) (endSign ι' κ') :=
    { endAt := Sum.rec (fun i => m.ends.endAt (.inl (e i))) fun k => m.ends.endAt (.inr (e' k))
      sign_mul_self := by rintro (i | k) <;> simp [endSign]
      time := m.ends.time
      isEndSystem := by
        convert m.ends.isEndSystem.comp (e.sumCongr e').bijective using 2 with k
        rcases k with k | k <;> rfl }
  let m' : (X.reindex e e').Model :=
    { frame := m.frame
      bundle := m.bundle
      agreesAlong := m.agreesAlong
      ends := W
      exists_incoming := fun i => m.exists_incoming (e i)
      exists_outgoing := fun k => m.exists_outgoing (e' k) }
  exact fun z A R C hA hb hC hz => h m' (hP.imp fun R hR => Sum.rec (fun i => hR (.inl (e i)))
    fun k => hR (.inr (e' k))) hA hb hC (x := Sum.rec (fun i => z (.inl (e i)))
      fun k => z (.inr (e' k))) (R := R) (Sum.rec (fun i => hz (.inl (e i)))
        fun k => hz (.inr (e' k)))

variable [Finite ι] [Finite κ] (hN : ∀ i, (datum (N i)).term.IsRegular)
  (hN' : ∀ k, (datum (N' k)).term.IsRegular)
include hN hN'

/-- The numbers of one metric and one perturbation. -/
private theorem exists_hasIndices_of_model (m : X.Model) {P : Perturbation m.bundle}
    (hP : ∃ R, ∀ e, (m.ends.toEnd e).IsSliceTermAfter P.toFun R) :
    ∃ c : (∀ i, (datum (N i)).CriticalClass) → (∀ k, (datum (N' k)).CriticalClass) → ℝ,
      m.ends.HasIndices P fun z => c (fun i => z (.inl i)) fun k => z (.inr k) := by
  obtain ⟨c, -, hc, -⟩ := m.ends.exists_hasIndices (Sum.rec hN hN') hP
    (Q := fun e => (slice N N' e).perturbation)
    fun e => ⟨0, fun i A _ t y _ => by rcases i with i | i <;> exact one_smul ℝ _⟩
  refine ⟨fun x y => c (Sum.rec x y), ?_⟩
  convert hc using 3 with z
  funext e
  rcases e with i | k <;> rfl

/-- One perturbation on one of two isomorphic bordisms gives the numbers of the other one. -/
private theorem IsIsomorphism.hasIndices_of_model (h : X.IsIsomorphism X' j U) {m : X.Model}
    {P : Perturbation m.bundle} (hP : ∃ R, ∀ e, (m.ends.toEnd e).IsSliceTermAfter P.toFun R)
    (hc : m.ends.HasIndices P fun z => c (fun i => z (.inl i)) fun k => z (.inr k)) :
    X'.HasIndices c := by
  intro m' P' hP'
  obtain ⟨r, -, hj, hE⟩ := h.exists_isEquivalence m m'
  obtain ⟨c', hc'⟩ := exists_hasIndices_of_model hN hN' m' hP'
  exact hE.eq_of_hasIndices ⟨r, hj⟩ (Sum.rec hN hN') hP' hP hc' hc ▸ hc'

/-- **Every bordism has numbers.** -/
theorem exists_hasIndices (X : Bordism N N') : ∃ c, X.HasIndices c := by
  obtain ⟨m⟩ := X.nonempty_model
  obtain ⟨Q, -, -, -, hQ⟩ := m.ends.exists_isLate one_pos
  obtain ⟨c, hc⟩ := exists_hasIndices_of_model hN hN' m ⟨_, hQ⟩
  exact ⟨c, X.isIsomorphism_refl.hasIndices_of_model hN hN' ⟨_, hQ⟩ hc⟩

/-- **Isomorphic bordisms** have the same numbers. -/
theorem IsIsomorphism.hasIndices (h : X.IsIsomorphism X' j U) (hX : X.HasIndices c) :
    X'.HasIndices c := by
  obtain ⟨m⟩ := X.nonempty_model
  obtain ⟨Q, -, -, -, hQ⟩ := m.ends.exists_isLate one_pos
  exact h.hasIndices_of_model hN hN' ⟨_, hQ⟩ (hX m ⟨_, hQ⟩)

/-- **The numbers of a bordism** are unique. -/
theorem HasIndices.eq (h : X.HasIndices c) (h' : X.HasIndices c') : c = c' := by
  obtain ⟨m⟩ := X.nonempty_model
  obtain ⟨Q, -, -, -, hQ⟩ := m.ends.exists_isLate one_pos
  obtain ⟨r, -, hj, hE⟩ := X.isIsomorphism_refl.exists_isEquivalence m m
  have h1 := hE.eq_of_hasIndices ⟨r, hj⟩ (Sum.rec hN hN') ⟨_, hQ⟩ ⟨_, hQ⟩ (h' m ⟨_, hQ⟩)
    (h m ⟨_, hQ⟩)
  funext x y
  exact congrFun h1 (Sum.rec x y)

end

section

variable {ι₁ ι₂ κ₁ κ₂ η η' : Type} [Finite ι₁] [Finite ι₂] [Finite κ₁] [Finite κ₂] [Finite η]
  [IsEmpty η'] {N₁ : ι₁ → 𝒮} {N₂ : ι₂ → 𝒮} {N₁' : κ₁ → 𝒮} {N₂' : κ₂ → 𝒮} {K : η → 𝒮} {K' : η' → 𝒮}
  {X : Bordism (Sum.elim N₁ N₂) (Sum.elim N₁' N₂')} {L : Bordism (Sum.elim N₁ K') (Sum.elim N₁' K)}
  {R : Bordism (Sum.elim N₂ K) (Sum.elim N₂' K')} [Nonempty L.Space] [Nonempty R.Space]

/-- **The numbers of a composite** are the sums of those of its parts, for all limits at the
slices in the middle. -/
theorem IsComposite.eq_add_of_hasIndices {left right e e'} (h : X.IsComposite L R left right e e')
    (hN₁ : ∀ i, (datum (N₁ i)).term.IsRegular) (hN₂ : ∀ i, (datum (N₂ i)).term.IsRegular)
    (hN₁' : ∀ k, (datum (N₁' k)).term.IsRegular) (hN₂' : ∀ k, (datum (N₂' k)).term.IsRegular)
    (hK : ∀ k, (datum (K k)).term.IsRegular) {c c₁ c₂} (hX : X.HasIndices c)
    (hL : L.HasIndices c₁) (hR : R.HasIndices c₂) (ξ : ∀ k, (datum (K k)).CriticalClass)
    (x₁ : ∀ i, (datum (N₁ i)).CriticalClass) (x₂ : ∀ i, (datum (N₂ i)).CriticalClass)
    (y₁ : ∀ k, (datum (N₁' k)).CriticalClass) (y₂ : ∀ k, (datum (N₂' k)).CriticalClass) :
    c (Sum.rec x₁ x₂) (Sum.rec y₁ y₂) =
      c₁ (Sum.rec x₁ isEmptyElim) (Sum.rec y₁ ξ) + c₂ (Sum.rec x₂ ξ) (Sum.rec y₂ isEmptyElim) := by
  obtain ⟨m₁⟩ := L.nonempty_model
  obtain ⟨m₂⟩ := R.nonempty_model
  obtain ⟨s, hs⟩ := m₁.leftEnds.isEndSystem.exists_isEndTime (.inl : η → η ⊕ ι₁ ⊕ κ₁)
  obtain ⟨s', hs'⟩ := m₂.rightEnds.isEndSystem.exists_isEndTime (.inl : η → η ⊕ ι₂ ⊕ κ₂)
  obtain ⟨m, Y, hY, hW, -⟩ := h.exists_joinsEnds m₁ m₂ hs hs' one_pos
  obtain ⟨Q, -, -, -, hQ⟩ := m.ends.exists_isLate one_pos
  obtain ⟨Q₁, -, -, -, hQ₁⟩ := m₁.ends.exists_isLate one_pos
  obtain ⟨Q₂, -, -, -, hQ₂⟩ := m₂.ends.exists_isLate one_pos
  have h1 : m.outerEnds.HasIndices Q fun z =>
      c (Sum.rec (fun i => z (.inl (.inl i))) fun i => z (.inr (.inl i)))
        (Sum.rec (fun k => z (.inl (.inr k))) fun k => z (.inr (.inr k))) :=
    fun z A r C hA hb hC hz => hX m ⟨_, hQ⟩ hA hb hC
      (x := Sum.rec (Sum.rec (fun i => z (.inl (.inl i))) fun i => z (.inr (.inl i)))
        (Sum.rec (fun k => z (.inl (.inr k))) fun k => z (.inr (.inr k)))) (R := r) (by
          rintro ((i | i) | (k | k))
          exacts [hz (.inl (.inl i)), hz (.inr (.inl i)), hz (.inl (.inr k)), hz (.inr (.inr k))])
  have h2 : m₁.leftEnds.HasIndices Q₁ fun z =>
      c₁ (Sum.rec (fun i => z (.inr (.inl i))) isEmptyElim)
        (Sum.rec (fun k => z (.inr (.inr k))) fun k => z (.inl k)) :=
    fun z A r C hA hb hC hz => hL m₁ ⟨_, hQ₁⟩ hA hb hC
      (x := Sum.rec (Sum.rec (fun i => z (.inr (.inl i))) isEmptyElim)
        (Sum.rec (fun k => z (.inr (.inr k))) fun k => z (.inl k))) (R := r) (by
          rintro ((i | i) | (k | k))
          exacts [hz (.inr (.inl i)), isEmptyElim i, hz (.inr (.inr k)), hz (.inl k)])
  have h3 : m₂.rightEnds.HasIndices Q₂ fun z =>
      c₂ (Sum.rec (fun i => z (.inr (.inl i))) fun k => z (.inl k))
        (Sum.rec (fun k => z (.inr (.inr k))) isEmptyElim) :=
    fun z A r C hA hb hC hz => hR m₂ ⟨_, hQ₂⟩ hA hb hC
      (x := Sum.rec (Sum.rec (fun i => z (.inr (.inl i))) fun k => z (.inl k))
        (Sum.rec (fun k => z (.inr (.inr k))) isEmptyElim)) (R := r) (by
          rintro ((i | k) | (k | i))
          exacts [hz (.inr (.inl i)), hz (.inl k), hz (.inr (.inr k)), isEmptyElim i])
  exact hY.eq_add_of_hasIndices hW hK (Sum.rec hN₁ hN₁') (Sum.rec hN₂ hN₂')
    ⟨_, Sum.rec (Sum.rec (fun i => hQ (.inl (.inl i))) fun k => hQ (.inr (.inl k)))
      (Sum.rec (fun i => hQ (.inl (.inr i))) fun k => hQ (.inr (.inr k)))⟩
    ⟨_, Sum.rec (fun k => hQ₁ (.inr (.inr k)))
      (Sum.rec (fun i => hQ₁ (.inl (.inl i))) fun k => hQ₁ (.inr (.inl k)))⟩
    ⟨_, Sum.rec (fun k => hQ₂ (.inl (.inr k)))
      (Sum.rec (fun i => hQ₂ (.inl (.inl i))) fun k => hQ₂ (.inr (.inl k)))⟩
    h1 h2 h3 ξ (Sum.rec x₁ y₁) (Sum.rec x₂ y₂)

end

/-- The numbers of the cylinder over a slice are zero if both limits are the same. -/
private theorem eq_zero_of_hasIndices_datum {N : SliceDatum (𝓡 3)} (hN : N.term.IsRegular)
    {c : (∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).CriticalClass) → ℝ}
    (hc : N.cylinder.HasIndices N.perturbation c) (x : N.CriticalClass) :
    c (SliceDatum.limits x x) = 0 := by
  have hN' (k : Fin 1 ⊕ Fin 1) : (Sum.elim (fun _ => N) (fun _ => N) k).term.IsRegular := by
    rcases k with k | k <;> exact hN
  have hP : ∃ R, ∀ i, (N.cylinder.toEnd i).IsSliceTermAfter N.perturbation.toFun R :=
    ⟨0, fun i A _ t y _ => by rcases i with i | i <;> exact one_smul ℝ _⟩
  obtain ⟨-, c₁, -, h1, h2, -⟩ := N.cylinder.exists_hasIndices hN' hP
    (Q := Sum.rec (fun _ => N.perturbation) fun _ => N.perturbation)
    (Sum.rec (fun _ => hP) fun _ => hP)
  obtain ⟨δ, hδ⟩ := (Filter.eventually_all.2 fun k : Fin 1 ⊕ Fin 1 =>
    (Sum.elim (fun _ => N) (fun _ => N) k).eventually_hasGap).exists
  exact (hc.eq_innerPart_add hN' hP hδ _).trans <| ((h1 (.inl 0)).eq_innerPart_add hN' hP hδ
    (SliceDatum.limits x x)).symm.trans (add_eq_left.1 (h2 (.inl 0) x x x))

open QuaternionBundle.Ends (ofCobordism) in
/-- The numbers of the product of the line with a slice. -/
private theorem eq_zero_of_hasIndices_line {N : 𝒮} (hN : (datum N).term.IsRegular)
    [mM : MeasurableSpace (ℝ × (datum N).Slice)] [hM : BorelSpace (ℝ × (datum N).Slice)]
    (x : (datum N).CriticalClass) : ∃ P : Perturbation (datum N).bundle.cylinder,
      (∃ R, ∀ e, ((ofCobordism (K := N) (K' := N) (datum N).cylinder).toEnd e).IsSliceTermAfter
        P.toFun R) ∧ ∀ c : (Unit → (datum N).CriticalClass) → (Unit → (datum N).CriticalClass) → ℝ,
          ((ofCobordism (K := N) (K' := N) (datum N).cylinder).HasIndices P fun z =>
            c (fun i => z (.inl i)) fun k => z (.inr k)) → c (fun _ => x) (fun _ => x) = 0 := by
  obtain rfl : mM = Prod.instMeasurableSpace := hM.measurable_eq.trans BorelSpace.measurable_eq.symm
  refine ⟨(datum N).perturbation, ⟨0, ?_⟩, fun c hc => ?_⟩
  · rintro (_ | _) A _ t y _ <;> exact one_smul ℝ _
  · exact eq_zero_of_hasIndices_datum hN (c := fun z => c (fun _ => z (.inl 0)) fun _ => z (.inr 0))
      (fun z A R C hA hb hC hz => hc hA hb hC (x := Sum.rec (fun _ => z (.inl 0))
        fun _ => z (.inr 0)) (R := R) (Sum.rec (fun _ => hz (.inl 0)) fun _ => hz (.inr 0))) x

/-- **The numbers of a cylinder** are zero if both limits are the same. -/
theorem IsCylinder.eq_zero_of_hasIndices {N : 𝒮} {X : Bordism (fun _ : Unit => N) fun _ : Unit => N}
    (h : X.IsCylinder) (hN : (datum N).term.IsRegular)
    (hN' : HasIndexStep (indexStep 𝒮) (𝓡 3) (datum N).Slice) {c} (hX : X.HasIndices c)
    (x : (datum N).CriticalClass) : c (fun _ => x) (fun _ => x) = 0 := by
  obtain ⟨j, hj⟩ := h.exists_isIsomorphism hN'
  obtain ⟨c', hc'⟩ := exists_hasIndices (fun _ => hN) (fun _ => hN) (line N hN')
  obtain rfl := (hj.hasIndices (fun _ => hN) (fun _ => hN) hc').eq (fun _ => hN) (fun _ => hN) hX
  have hM : @BorelSpace (ℝ × (datum N).Slice) _ (borel _) := @BorelSpace.mk _ _ (borel _) rfl
  obtain ⟨P, hP, h1⟩ := @eq_zero_of_hasIndices_line _ _ N hN (borel _) hM x
  exact h1 _ (hc' (lineModel N hN') hP)

end FurtherProofs.Orbifold.Bordism
