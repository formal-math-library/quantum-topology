/-
The incidence numbers of a cube of circles with structure constants in a commutative ring.
-/
import Canon.Lemmas.Khovanov.CubeFace
import Canon.Lemmas.KhovanovR3.FlipCube

/-!
# Cubes of circles over a commutative ring

The cube of resolutions of a rank two Frobenius system over a commutative ring `Λ`, with basis
`1, X` indexed by `false, true`, has as incidence numbers the structure constants of the product
and of the coproduct, with the signs of the edges read in `Λ`.  This file defines these numbers
for structure constants `m`, `Δ` with values in `Λ`, shows that they are an incidence function
in the sense of `ReidemeisterII.IsCubeIncidence`, and that a relabelling of the crossings
multiplies them by signs of the states.

## Main results

* `KhovanovB.CubeFace.cubeIncidenceOver`, with `isCubeIncidence_cubeIncidenceOver`.
* `KhovanovB.CubeFace.inc_relabel`: relabelling of the crossings.
-/

namespace KhovanovB

namespace CubeFace

open Function ReidemeisterII CubeCommutes

section Over

variable {Λ : Type*} [CommRing Λ] {n : ℕ} {X : Type*} [Fintype X]
  {Circ : (Fin n → Bool) → Type*} [∀ s, DecidableEq (Circ s)]

/-- The incidence number from `x` to `y` in the cube of resolutions with structure constants `m`
and `Δ` in a commutative ring: the sum over the edges from the state of `x` to that of `y` of
the sign of the edge, read in the ring, times the coefficient of the edge. -/
def cubeIncidenceOver (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (m Δ : Bool → Bool → Bool → Λ) (x y : Σ s : Fin n → Bool, Circ s → Bool) : Λ :=
  ∑ c : Fin n,
    if x.1 c = false ∧ y.1 = update x.1 c true then
      (edgeSign x.1 c : Λ) *
        KhovanovR3.edgeValue (circleOf x.1) (circleOf y.1) (p c) (q c) m Δ x.2 y.2
    else 0

/-- Along an edge the incidence number is the sign times the coefficient of the edge. -/
theorem cubeIncidenceOver_edge (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (m Δ : Bool → Bool → Bool → Λ) {x y : Σ s : Fin n → Bool, Circ s → Bool} {c : Fin n}
    (hc : x.1 c = false) (hy : y.1 = update x.1 c true) :
    cubeIncidenceOver circleOf p q m Δ x y = (edgeSign x.1 c : Λ) *
      KhovanovR3.edgeValue (circleOf x.1) (circleOf y.1) (p c) (q c) m Δ x.2 y.2 := by
  unfold cubeIncidenceOver
  rw [Finset.sum_eq_single c]
  · rw [if_pos ⟨hc, hy⟩]
  · intro c' _ hne
    rw [if_neg]
    rintro ⟨hc', hy'⟩
    exact hne (eq_of_update_eq_update hc (hy.symm.trans hy')).symm
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- The incidence numbers over a commutative ring form an incidence function, with the signs of
the edges read in the ring. -/
theorem isCubeIncidence_cubeIncidenceOver (circleOf : ∀ s, X → Circ s) (p q : Fin n → X)
    (m Δ : Bool → Bool → Bool → Λ) :
    IsCubeIncidence circleOf p q m Δ (fun s c => (edgeSign s c : Λ))
      (cubeIncidenceOver circleOf p q m Δ) where
  support x y hne := by
    by_contra hno
    apply hne
    unfold cubeIncidenceOver
    exact Finset.sum_eq_zero fun c _ => if_neg fun h => hno ⟨c, h⟩
  of_not_agree x y c hc hy hag := by
    unfold Agree at hag
    rw [cubeIncidenceOver_edge circleOf p q m Δ hc hy, KhovanovR3.edgeValue, if_neg hag,
      mul_zero]
  split x y c hc hy hag hpq := by
    unfold Agree at hag
    rw [cubeIncidenceOver_edge circleOf p q m Δ hc hy, KhovanovR3.edgeValue, if_pos hag,
      if_pos hpq]
  merge x y c hc hy hag hpq := by
    unfold Agree at hag
    rw [cubeIncidenceOver_edge circleOf p q m Δ hc hy, KhovanovR3.edgeValue, if_pos hag,
      if_neg hpq]

end Over

section Relabel

variable {Λ : Type*} [CommRing Λ] {n n' : ℕ} {X X' : Type*} {Circ : (Fin n → Bool) → Type*}
  {Circ' : (Fin n' → Bool) → Type*} {circ : ∀ s, X → Circ s} {p q : Fin n → X}
  {circ' : ∀ s, X' → Circ' s} {p' q' : Fin n' → X'} {m Δ : Bool → Bool → Bool → Λ}
  {inc : Gen Circ → Gen Circ → Λ} {inc' : Gen Circ' → Gen Circ' → Λ}

/-- **Relabelling a cube over a ring.**  Let two cubes of circles be related by a bijection `π`
of the crossings and a surjection `ξ` of the points which respects the circles and the pairs of
circles at the crossings, and let `m` and `Δ` be symmetric.  The incidence numbers of enhanced
states of the second cube that correspond to those of the first are the incidence numbers of the
latter times the signs of their states under the reordering `π`. -/
theorem inc_relabel (π : Fin n ≃ Fin n') (ξ : X → X') (hξ : Surjective ξ)
    (hsurj : ∀ s, Surjective (circ s)) (hsurj' : ∀ s, Surjective (circ' s))
    (hker : ∀ s z₁ z₂, circ s z₁ = circ s z₂ ↔
      circ' (CubeRelabel.relabelState π s) (ξ z₁) = circ' (CubeRelabel.relabelState π s) (ξ z₂))
    (hpq : ∀ s c,
      (circ' (CubeRelabel.relabelState π s) (p' (π c)) =
          circ' (CubeRelabel.relabelState π s) (ξ (p c)) ∧
        circ' (CubeRelabel.relabelState π s) (q' (π c)) =
          circ' (CubeRelabel.relabelState π s) (ξ (q c))) ∨
      (circ' (CubeRelabel.relabelState π s) (p' (π c)) =
          circ' (CubeRelabel.relabelState π s) (ξ (q c)) ∧
        circ' (CubeRelabel.relabelState π s) (q' (π c)) =
          circ' (CubeRelabel.relabelState π s) (ξ (p c))))
    (hMS : ∀ s c, s c = false → MergeOrSplit (circ s) (circ (update s c true)) (p c) (q c))
    (hMS' : ∀ (s' : Fin n' → Bool) (c' : Fin n'), s' c' = false →
      MergeOrSplit (circ' s') (circ' (update s' c' true)) (p' c') (q' c'))
    (hm : ∀ a b c, m a b c = m b a c) (hΔ : ∀ a b c, Δ a b c = Δ a c b)
    (hI : IsCubeIncidence circ p q m Δ (fun s c => (edgeSign s c : Λ)) inc)
    (hI' : IsCubeIncidence circ' p' q' m Δ (fun s c => (edgeSign s c : Λ)) inc')
    {x y : Gen Circ} {x' y' : Gen Circ'} (hx1 : x'.1 = CubeRelabel.relabelState π x.1)
    (hx2 : ∀ z, x'.2 (circ' x'.1 (ξ z)) = x.2 (circ x.1 z))
    (hy1 : y'.1 = CubeRelabel.relabelState π y.1)
    (hy2 : ∀ z, y'.2 (circ' y'.1 (ξ z)) = y.2 (circ y.1 z)) :
    inc' x' y' =
      (CubeRelabel.reorderSign π x.1 * CubeRelabel.reorderSign π y.1 : ℤ) * inc x y := by
  have hF : IsFace circ p q circ' p' q' π (fun s => CubeRelabel.relabelState π s) ξ ∅ :=
    { surj := hsurj
      surj' := fun s => hsurj' _
      inj := π.injective
      ext_apply := fun s c => by
        show CubeRelabel.relabelState π s (π c) = s c
        rw [CubeRelabel.relabelState_apply, Equiv.symm_apply_apply]
      ext_update := fun s c b => CubeRelabel.relabelState_update π s c b
      ext_off := fun s t c' h => absurd (π.apply_symm_apply c') (h (π.symm c'))
      iff := fun s a b => (hker s a b).symm
      cover := fun s x' _ => by
        obtain ⟨a, rfl⟩ := hξ x'
        exact ⟨a, rfl⟩
      spect := fun s w hw => absurd hw (Set.notMem_empty w)
      notMem := fun a => Set.notMem_empty _
      marked := fun s c => hpq s c }
  have key := inc_lift hF (hI.gauge fun s => (CubeRelabel.reorderSign π s : Λ)) hI' hm hΔ
    (fun s c hc => by
      show (edgeSign (CubeRelabel.relabelState π s) (π c) : Λ) =
        (CubeRelabel.reorderSign π s : Λ) * (edgeSign s c : Λ) *
          (CubeRelabel.reorderSign π (update s c true) : Λ)
      rw [← Int.cast_mul, ← Int.cast_mul, CubeRelabel.reorderSign_update π s c hc]
      congr 1
      linear_combination (-(edgeSign (CubeRelabel.relabelState π s) (π c))) *
        (edgeSign s c * edgeSign s c * CubeRelabel.reorderSign_mul_self π s +
          CubeRelabel.edgeSign_mul_self s c))
    hMS (fun s c hc => by
      rw [CubeRelabel.relabelState_update]
      exact hMS' _ _ (by rw [CubeRelabel.relabelState_apply, Equiv.symm_apply_apply]; exact hc))
    (x := x) (y := y) (x' := x') (y' := y') (ℓ := false)
    ⟨hx1, hx2, fun w hw => absurd hw (Set.notMem_empty w)⟩
    ⟨hy1, hy2, fun w hw => absurd hw (Set.notMem_empty w)⟩
  rw [key, Int.cast_mul]
  ring

end Relabel

end CubeFace

end KhovanovB
