/-
Framings and signs carried by changes of sections which intertwine operators only on the sections.
-/
import Canon.InstantonFloer.Orientation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderEquiv
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Homotopy

/-!
# Changes of sections which intertwine two operators on the sections

A change of sections which intertwines two operators on the admitted unknowns carries framings,
complex framings and signs.  These are the general statements of
`Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderSections`, kept apart from the sections
of closed three-manifolds, which need much more of the library.

## Main results

* `FurtherProofs.InstantonKnot.Official.isFraming_push_on`: framings.
* `FurtherProofs.InstantonKnot.Official.transportSign_push_on`: signs.
* `FurtherProofs.InstantonKnot.Official.isComplexFraming_push`: complex framings.
-/

open Set FarTopology.InstantonClosed
open SingularInstanton (Border TransportSign)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {U U' T T' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup U'] [Module ℝ U']
  [AddCommGroup T] [Module ℝ T] [AddCommGroup T'] [Module ℝ T']
  {U0 : Set U} {T0 : Set T} {Q0 : Set (U → ℝ)} {U0' : Set U'} {T0' : Set T'}
  {Q0' : Set (U' → ℝ)} (C : BorderEquiv U0 T0 Q0 U0' T0' Q0')

/-- A map intertwined on the admitted unknowns agrees there with the conjugate map. -/
private theorem eq_conj_on {D : U → T} {D' : U' → T'}
    (hD : ∀ u ∈ U0, D' (C.unknown u) = C.rhs (D u)) {u' : U'} (hu' : u' ∈ U0') :
    D' u' = C.rhs (D (C.unknown.symm u')) := by
  obtain ⟨u, rfl⟩ := C.unknown.surjective u'
  rw [C.unknown.symm_apply_apply]
  exact hD u ((C.mem_unknown u).1 hu')

/-- Framings correspond for maps intertwined on the admitted unknowns. -/
theorem isFraming_push_on {D : U → T} {D' : U' → T'}
    (hD : ∀ u ∈ U0, D' (C.unknown u) = C.rhs (D u)) (b : Border U T) :
    (C.push b).IsFraming D' U0' T0' Q0' ↔ b.IsFraming D U0 T0 Q0 := by
  rw [FloerAnalysis.Orientation.isFraming_congr fun _ => eq_conj_on C hD]
  exact C.isFraming_push_iff (fun u => by simp) b

/-- Transported signs correspond for maps intertwined on the admitted unknowns. -/
theorem transportSign_push_on (hT : ∀ w ∈ T0, ∀ w' ∈ T0, w - w' ∈ T0) (h0 : (0 : T) ∈ T0)
    {D : ℝ → U → T} {D' : ℝ → U' → T'}
    (hD : ∀ t, ∀ u ∈ U0, D' t (C.unknown u) = C.rhs (D t u)) {f₀ f₁ : Border U T} {s : ℤ}
    (h : TransportSign D U0 T0 Q0 f₀ f₁ s) :
    TransportSign D' U0' T0' Q0' (C.push f₀) (C.push f₁) s :=
  FloerAnalysis.Orientation.transportSign_congr
    (D := fun t u' => C.rhs (D t (C.unknown.symm u')))
    (fun t _ _ hu => (eq_conj_on C (hD t) hu).symm)
    (C.transportSign_push hT h0 (fun t u => by simp) h)

/-- Joined borders are pushed piece by piece. -/
theorem push_append (a b : Border U T) : C.push (a.append b) = (C.push a).append (C.push b) := by
  obtain ⟨m, n, ψ, Q, A⟩ := a
  obtain ⟨m', n', φ, P, B⟩ := b
  have hψ : (fun j => C.rhs (Fin.append ψ φ j)) =
      Fin.append (fun j => C.rhs (ψ j)) fun j => C.rhs (φ j) :=
    funext fun j => Fin.addCases (fun j => by simp) (fun j => by simp) j
  show (⟨m + m', n + n', fun j => C.rhs (Fin.append ψ φ j), _, _⟩ : Border U' T') = _
  rw [hψ]
  rfl

/-- Pushing commutes with transports by maps that commute with the equivalences. -/
theorem transport_push {k : T → T} {l : U → U} {k' : T' → T'} {l' : U' → U'}
    (hk : ∀ w, k' (C.rhs w) = C.rhs (k w)) (hl : ∀ u, l' (C.unknown u) = C.unknown (l u))
    (b : Border U T) : (C.push b).transport k' l' = C.push (b.transport k l) := by
  obtain ⟨m, n, ψ, Q, A⟩ := b
  have h1 : (fun j => k' (C.rhs (ψ j))) = fun j => C.rhs (k (ψ j)) := funext fun j => hk _
  have h2 : (fun u => Q (C.unknown.symm (l' u))) = fun u => Q (l (C.unknown.symm u)) := by
    funext u
    obtain ⟨v, rfl⟩ := C.unknown.surjective u
    simp [hl]
  show (⟨m, n, fun j => k' (C.rhs (ψ j)), fun u => Q (C.unknown.symm (l' u)), A⟩ :
    Border U' T') = _
  rw [h1, h2]
  rfl

/-- Complex framings correspond when the complex structures do. -/
theorem isComplexFraming_push {D : U → T} {D' : U' → T'} {J : U → U} {JT : T → T} {J' : U' → U'}
    {JT' : T' → T'} (hD : ∀ u ∈ U0, D' (C.unknown u) = C.rhs (D u))
    (hJ : ∀ u, J' (C.unknown u) = C.unknown (J u)) (hJT : ∀ w, JT' (C.rhs w) = C.rhs (JT w))
    {b : Border U T} (hb : b.IsComplexFraming D J JT U0 T0 Q0) :
    (C.push b).IsComplexFraming D' J' JT' U0' T0' Q0' := by
  obtain ⟨k, l, ψ, Q, A, rfl, hQ, hf⟩ := hb
  refine ⟨k, l, fun j => C.rhs (ψ j), fun u => Q (C.unknown.symm u), A, ?_, fun u hu i => ?_,
    (isFraming_push_on C hD _).2 hf⟩
  · have h1 : (fun j : Fin (k * 2) =>
        C.rhs (if (j.modNat : ℕ) = 0 then ψ j.divNat else JT (ψ j.divNat))) =
        fun j => if (j.modNat : ℕ) = 0 then C.rhs (ψ j.divNat) else JT' (C.rhs (ψ j.divNat)) :=
      funext fun j => by split <;> simp [hJT]
    show (⟨k * 2, l * 2, fun j : Fin (k * 2) =>
      C.rhs (if (j.modNat : ℕ) = 0 then ψ j.divNat else JT (ψ j.divNat)), _, _⟩ :
        Border U' T') = _
    rw [h1]
    rfl
  · obtain ⟨v, rfl⟩ := C.unknown.surjective u
    simpa [hJ] using hQ v ((C.mem_unknown v).1 hu) i

end FurtherProofs.InstantonKnot.Official
