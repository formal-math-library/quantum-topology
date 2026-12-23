/-
The dots at bubbles from the exchanges of caps and crossings.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.CrossingExchanges
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.LayerBubbles

/-!
# The dots at bubbles from the exchanges of caps and crossings

A cap off the left end keeps the direction of that end, a crossing exchanges the directions of its
two places.  So if the kernels of caps and of crossings exchange the dots as their lifts relate the
directions, caps and crossings carry the dots at the places up to a sign, as asked at bubbles.

These lemmas repeat those of `Kh/BubbleExchanges`, in a namespace of their own: that file and
`Kh/EdgeLargeCrossing`, beneath the edges of the cube, both declare
`CautisKamnitzer.swapDirection_single`, so no module can import both.

## Main results

* `FloerLinks.LayerCube.isBubbleDots_rowPlaceTheta`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Diagram

open CautisKamnitzer

namespace FloerLinks.LayerCube

attribute [local instance] wordOrder

variable (w : Fin 2 → ℤ) {N : ℕ}

/-- A morphism and its negative are isomorphic arrows. -/
def arrowNegIso {C : Type*} [Category* C] [Preadditive C] {X Y : C} (f : X ⟶ Y) :
    Arrow.mk (-f) ≅ Arrow.mk f :=
  Arrow.isoMk' (-f) f (Iso.refl _) ⟨-𝟙 Y, -𝟙 Y, by simp, by simp⟩ (by simp)

/-- The dot at a place is, up to sign, that of the direction of the place. -/
theorem nonempty_rowPlaceTheta_arrow {n : ℕ} (hn : n < N) (a : ℕ)
    (A : DerivedCategory (chartDiagram hn.le 2 w).Modules) :
    Nonempty (Arrow.mk ((rowPlaceTheta w n hn a).app A) ≅
      Arrow.mk ((deformedTheta hn (fun k => (Pi.single a 1 : ℕ → ℂ) k) 2 w).app A)) := by
  rw [rowPlaceTheta, ← directionTheta_apply]
  rcases neg_one_pow_eq_or ℤ a with h | h <;> rw [h]
  · rw [one_smul]
    exact ⟨Iso.refl _⟩
  · rw [neg_smul, one_smul, NatTrans.app_neg]
    exact ⟨arrowNegIso _⟩

variable {w}

/-- Exchanging two neighbouring places moves a unit direction with its place. -/
theorem swapDirection_unit {n a b : ℕ} (i : Fin (n + 1)) (h : ∀ k : Fin (n + 2),
    (if (k : ℕ) = i then (i : ℕ) + 1 else if (k : ℕ) = i + 1 then (i : ℕ) else k) = a ↔
      (k : ℕ) = b) :
    swapDirection i (fun k => (Pi.single a 1 : ℕ → ℂ) k) =
      fun k : Fin (n + 2) => (Pi.single b 1 : ℕ → ℂ) k := by
  funext k
  simp only [swapDirection, Function.comp_apply, Equiv.swap_apply_def, Fin.ext_iff, Pi.single_apply,
    apply_ite Fin.val, h k]

/-- An exchange of the directions of two places makes the transform carry the dots. -/
theorem nonempty_mapArrow_iso_of_exchangesDots {n m a b : ℕ} {hn : n < N} {hm : m < N}
    {K : DerivedCategory ((chartDiagram hn.le 2 w).prod (chartDiagram hm.le 2 w)).Modules}
    {A : DerivedCategory (chartDiagram hn.le 2 w).Modules}
    (h : ExchangesDots w hn hm K (fun k => (Pi.single a 1 : ℕ → ℂ) k)
      (fun k => (Pi.single b 1 : ℕ → ℂ) k) A) :
    Nonempty ((kernelTransform w K).mapArrow.obj (Arrow.mk ((rowPlaceTheta w n hn a).app A)) ≅
      Arrow.mk ((rowPlaceTheta w m hm b).app ((kernelTransform w K).obj A))) := by
  obtain ⟨e⟩ := nonempty_rowPlaceTheta_arrow w hn a A
  obtain ⟨e'⟩ := nonempty_rowPlaceTheta_arrow w hm b ((kernelTransform w K).obj A)
  exact ⟨(kernelTransform w K).mapArrow.mapIso e ≪≫ arrowIsoOfExchange (F := kernelTransform w K)
    ((deformedTheta hn (fun k => (Pi.single a 1 : ℕ → ℂ) k) 2 w).app A)
    (((fourierMukaiObjectTwistShiftIso 2 (-2) (chartDiagram hn.le 2 w)
      (chartDiagram hm.le 2 w)).app K).app A) h ≪≫ e'.symm⟩

/-- **Caps and crossings carry the dots of the places of a bubble.** -/
theorem isBubbleDots_rowPlaceTheta (hE : HasDotExchanges w N)
    (hZ : HasCrossingExchanges w N) : IsBubbleDots (N := N) w (rowPlaceTheta w) where
  point := rowPlaceTheta_capTransform_pointObject_ne_zero w
  cap {n} hn hn₂ j hj A hA := by
    have hrel : StateLayers.Relates (.inl (false, (j : ℕ)))
        (Pi.single 0 1 : ℕ → ℂ) (Pi.single 0 1) := by
      refine ⟨?_, fun a _ => rfl, fun a ha => ?_⟩ <;>
        rw [Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne (by omega)]
    have h := hE.cap hn hn₂ j ((Pi.single 0 1 : ℕ → ℂ) (j : ℕ))
      (fun k => (Pi.single 0 1 : ℕ → ℂ) k) hA
    rw [← hrel.capInsert_eq (Nat.le_of_lt_succ j.2)] at h
    exact nonempty_mapArrow_iso_of_exchangesDots h
  crossing {n} hn₂ i hi A hA := by
    constructor
    · have h := hZ.kernel (hn := hn₂) (crossingType false false false) ⟨i + 1, by omega⟩
        (fun k => (Pi.single i 1 : ℕ → ℂ) k) hA
      rw [swapDirection_unit _ (a := i) (b := i)
        (fun k => by simp only; split_ifs <;> omega)] at h
      exact nonempty_mapArrow_iso_of_exchangesDots h
    · have h := hZ.kernel (hn := hn₂) (crossingType true false true) ⟨i, by omega⟩
        (fun k => (Pi.single (i + 1) 1 : ℕ → ℂ) k) hA
      rw [swapDirection_unit _ (a := i + 1) (b := i)
        (fun k => by simp only; split_ifs <;> omega)] at h
      exact nonempty_mapArrow_iso_of_exchangesDots h

end FloerLinks.LayerCube
