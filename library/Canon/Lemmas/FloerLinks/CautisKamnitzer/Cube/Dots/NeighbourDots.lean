/-
The squares of neighbouring dots of a row.
-/
import Canon.Lemmas.FloerLinks.CautisKamnitzer.Cube.Dots.BubbleDots
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.DotSquares
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.EdgeLargeRows
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.LayerValues
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.LayerInstanceModels
import Canon.Lemmas.Diagram.LayerSquares

/-!
# The squares of neighbouring dots at models

The kernel of a crossing exchanges the dots of the two places it crosses and the diagonal keeps
them, while the dot of a direction supported on the pair of a cap vanishes on what comes from that
cap.  So at a bounded coherent object of a row the dots of two neighbouring places have one square
in the value of every word of layers.

This repeats `Kh/NeighbourSquares` over `Cube/Dots/BubbleDots`, so that it can be imported with the
edges of the cube, which clash with `Kh/BubbleExchanges`.

## Main results

* `FloerLinks.LayerCube.dotEnd_sq_eq_succ`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Diagram

open CautisKamnitzer

namespace FloerLinks.LayerCube

open StateLayers

/-- An additive functor takes a multiple of a morphism to one of the operator. -/
theorem map_zsmul_comp_hom {C : Type*} [Category* C] [Preadditive C]
    (G : C ⥤ ModuleCat.{0} ℂ) [G.Additive] (z : ℤ) {X Y : C} (f : X ⟶ Y)
    (g : G.obj Y ⟶ G.obj X) : (G.map (z • f) ≫ g).hom = z • (G.map f ≫ g).hom := by
  simp

/-- Signs change neither commuting nor squares of operators. -/
theorem sq_eq_sq_of_signs {M : Type*} [AddCommGroup M] [Module ℂ M] {p q u v : Module.End ℂ M}
    {a b : ℕ} (hp : p = ((-1 : ℤ) ^ a) • u) (hq : q = ((-1 : ℤ) ^ b) • v) :
    (q * p = p * q → Commute u v) ∧ (u * u = v * v → p * p = q * q) := by
  subst hp hq
  rcases neg_one_pow_eq_or ℤ a with h | h <;> rcases neg_one_pow_eq_or ℤ b with h' | h' <;>
    simp [h, h', Commute, SemiconjBy, eq_comm]

variable (w : Fin 2 → ℤ) {N : ℕ}

variable (hN : 0 < N)

/-- **Neighbouring dots have one square at models.** -/
theorem dotEnd_sq_eq_succ (hE : HasDotExchanges w N) (hZ : HasCrossingExchanges w N) {n : ℕ}
    {X : RowCategory w N n} (hX : (layerFunctors w hN).IsModel (pointBase w hN) n X) (a : ℕ)
    (ha : a + 1 < n) (B : List LayerStep) :
    (layerFunctors w hN).dotEnd B X (B.length, a) *
        (layerFunctors w hN).dotEnd B X (B.length, a) =
      (layerFunctors w hN).dotEnd B X (B.length, a + 1) *
        (layerFunctors w hN).dotEnd B X (B.length, a + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  by_cases hn : m + 2 < N
  swap
  · exact LayerFunctors.dotEnd_sq_eq_of_comp_eq B (funext fun h => absurd h.down hn)
  let _ := wordOrder m
  let _ := wordOrder (m + 2)
  have hm : m < N := by omega
  let i : Fin (m + 1) := ⟨a, by omega⟩
  have hA := isBoundedCoherent_of_isModel w hN hX hn
  let A := X ⟨hn⟩
  let c : ℕ → ℕ → ℂ := fun b => Pi.single b 1
  let θ := deformedTheta hn (fun k => c a k) 2 w
  let θ' := deformedTheta hn (fun k => c (a + 1) k) 2 w
  have swap₁ : swapDirection i (fun k => c a k) = fun k : Fin (m + 2) => c (a + 1) k :=
    swapDirection_unit i fun k => by simp only [i]; split_ifs <;> omega
  have swap₂ : swapDirection i (fun k => c (a + 1) k) = fun k : Fin (m + 2) => c a k :=
    swapDirection_unit i fun k => by simp only [i]; split_ifs <;> omega
  -- the sum of the two dots vanishes on what comes from the cap
  let Z := (((fourierMukai (chartDiagram hn.le 2 w) (chartDiagram hm.le 2 w)).obj
    (cupObject hn.le hm.le 2 w i)).obj A)⟦(1 : ℤ)⟧
  have hcap : (θ + θ').app (((fourierMukai (chartDiagram hm.le 2 w) (chartDiagram hn.le 2 w)).obj
      (capObject hn.le hm.le 2 w i)).obj Z) = 0 := by
    have hZ' : isBoundedCoherent _ Z :=
      (isBoundedCoherent _).le_shift 1 _ (isBoundedCoherent_fourierMukai hn.le 2 w
        (isPolynomialLocalization_chartDiagram hm.le 2 w)
        (isBoundedCoherent_singleFunctor (isCoherent_cupSheaf _ _ _ _ i) 0) hA)
    have hW := isBoundedCoherent_shiftTwist w hZ' 0 ((i : ℕ) : ℤ)
    -- the cap sheaf alone is the kernel of the cap twisted by its place
    let v : capObject hn.le hm.le 2 w i ≅
        (shiftTwist _ 0 ((i : ℕ) : ℤ)).obj (capKernel w hm.le hn.le i) :=
      ((shiftTwistZeroIso _).app _).symm ≪≫
        ((shiftTwistAddIso _ (show (0 : ℤ) + 0 = 0 from rfl)
          (show -((i : ℕ) : ℤ) + (i : ℕ) = 0 by omega)).app _).symm ≪≫
        (shiftTwist _ 0 ((i : ℕ) : ℤ)).mapIso (capKernelIso w hn.le hm.le i).symm
    obtain ⟨g⟩ := nonempty_capTransform_shiftTwist w hm.le hn.le i 0 ((i : ℕ) : ℤ) Z
    have h := directionTheta_app_eq_zero (c := c a + c (a + 1)) hm (show a ≤ m by omega)
      (fun b e => hE.cap hm hn i b e hW)
      (((fourierMukai _ _).mapIso v).app Z ≪≫ fourierMukaiShiftTwistAppIso _ _ _ _ _ Z ≪≫
        g.symm)
      (by simp [c]) (fun b h₁ h₂ => by simp [c, h₁, h₂])
    rw [map_add] at h
    exact h
  obtain ⟨u⟩ := nonempty_stillTransform_obj w (hn := hn.le) hA
  let H : DerivedCategory (chartDiagram hn.le 2 w).Modules ⥤ ModuleCat.{0} ℂ :=
    rowLift w hn ⋙ (layerFunctors w hN).along B (m + 2)
  have : H.Additive :=
    have : (rowLift w hn).Additive := ⟨fun {_ _ _ _} => rfl⟩
    inferInstanceAs (_ ⋙ _).Additive
  let e : dotShift hn.le 2 w ⋙ H ⟶ H :=
    { app := fun Y => ((layerFunctors w hN).alongShift B (m + 2)).hom.app
        ((rowLift w hn).obj Y)
      naturality := fun _ _ f => ((layerFunctors w hN).alongShift B (m + 2)).hom.naturality
        ((rowLift w hn).map f) }
  have hdot : ∀ b, (layerFunctors w hN).dotEnd B X (B.length, b) =
      ((-1 : ℤ) ^ b) • dotOperator e (deformedTheta hn (fun k => c b k) 2 w) A := fun b => by
    refine (congrArg ModuleCat.Hom.hom
      (StepFunctors.dotAt_bottom (F := layerFunctors w hN) B (m + 2) b X)).trans ?_
    exact map_zsmul_comp_hom (rowLift w hn ⋙ (layerFunctors w hN).along B (m + 2))
      ((-1 : ℤ) ^ b) ((deformedTheta hn (fun k => c b k) 2 w).app A) (e.app A)
  have hcomm : Commute (dotOperator e θ A) (dotOperator e θ' A) := by
    have h := ((layerFunctors_isCompatible w hN).dot_comm (n := m + 2) a (a + 1) X)
    have hab := congrArg ModuleCat.Hom.hom
      (StepFunctors.dotAt_comp_bottom (F := layerFunctors w hN) B (m + 2) a (a + 1) X)
    have hba := congrArg ModuleCat.Hom.hom
      (StepFunctors.dotAt_comp_bottom (F := layerFunctors w hN) B (m + 2) (a + 1) a X)
    rw [h] at hab
    have hc : (layerFunctors w hN).dotEnd B X (B.length, a + 1) *
          (layerFunctors w hN).dotEnd B X (B.length, a) =
        (layerFunctors w hN).dotEnd B X (B.length, a) *
          (layerFunctors w hN).dotEnd B X (B.length, a + 1) := hab.trans hba.symm
    exact (sq_eq_sq_of_signs (M := H.obj A) (hdot a) (hdot (a + 1))).1 hc
  have hZ₁ : ExchangesDots w hn hn (inDegreeZero hn.le 2 w (crossingSheaf 2 w hn.le i))
      (fun k : Fin (m + 2) => c a k) (fun k : Fin (m + 2) => c (a + 1) k) A :=
    swap₁ ▸ hZ.sheaf (hn := hn) i (fun k => c a k) hA
  have hZ₂ : ExchangesDots w hn hn (inDegreeZero hn.le 2 w (crossingSheaf 2 w hn.le i))
      (fun k : Fin (m + 2) => c (a + 1) k) (fun k : Fin (m + 2) => c a k) A :=
    swap₂ ▸ hZ.sheaf (hn := hn) i (fun k => c (a + 1) k) hA
  have key := dotOperator_sq_eq (θ := θ) (θ' := θ') i (A := A) hZ₁ hZ₂
    (hE.still hn i false (fun k => c a k) hA) (hE.still hn i false (fun k => c (a + 1) k) hA)
    u hcap H e hcomm
  exact (sq_eq_sq_of_signs (M := H.obj A) (hdot a) (hdot (a + 1))).2 key

end FloerLinks.LayerCube

end
