/-
Lifted kernels of caps, cups, identities and turns, and their twists, checked cheaply.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.CapLiftSheaf
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.DiagonalLiftSheaf
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Dots.TurnLiftSheaf
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Deformation.Thickening
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TwistExternalProduct
import Canon.Lemmas.KhovanovStudies.CautisKamnitzer.KernelLift.TransformLift

/-!
# Lifted kernels and their twists

The kernels of caps, cups, identities and turns lift to products of deformations, and twisting a
lift gives a lift of the twisted kernel.  Lowering weights leaves the function of a morphism of
sites unchanged by definition, so no equation of morphisms has to be unfolded.

## Main results

* `KhovanovStudies.KernelShift.isKernelLift_twist`
* `KhovanovStudies.KernelShift.isKernelLift_cap`, `isKernelLift_cup`, `isKernelLift_diagonal`,
  `isKernelLift_turn`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram CautisKamnitzer
open KhovanovStudies.KernelLift

namespace KhovanovStudies.KernelShift

section Twist

variable {P Q : Type} [Preorder P] [Preorder Q] {W : GradedRingDiagram P}
  {X : GradedRingDiagram Q} (m : ℤ) (σ : Comorphism W X) {M : W.Modules} {N : X.Modules}
  (p : M ⟶ σ.directImage.obj N)

/-- A map to a direct image, twisted to the direct image of the twist. -/
def twistedMap : (W.twist m).obj M ⟶ σ.directImage.obj ((X.twist m).obj N) :=
  CategoryStruct.comp (Y := (W.twist m).obj (σ.directImage.obj N)) ((W.twist m).map p)
    ((σ.twistImage m).hom.app N)

/-- Where the map kills only the multiples of a function, so does its twist. -/
theorem exists_map_eq_of_twistedMap {e : ℤ} {f : ∀ U, W.ring U}
    (hf : ∀ (U : P) {j j' : ℤ}, j' + e = j → f U ∈ W.piece U (j - j'))
    (hker : ∀ (U : P) {j j' : ℤ} (hj : j' + e = j) (x : M.obj.obj (⟨U, j⟩ : W.Site)),
      p.hom.app ⟨U, j⟩ x = 0 → ∃ y, M.obj.map
        (Site.homMk (w := j') (A := (⟨U, j⟩ : W.Site)) le_rfl (hf U hj)) y = x)
    (U : P) {j j' : ℤ} (hj : j' + e = j) (x : ((W.twist m).obj M).obj.obj (⟨U, j⟩ : W.Site))
    (hx : (twistedMap m σ p).hom.app ⟨U, j⟩ x = 0) :
    ∃ y, ((W.twist m).obj M).obj.map
      (Site.homMk (w := j') (A := (⟨U, j⟩ : W.Site)) le_rfl (hf U hj)) y = x := by
  obtain ⟨y, hy⟩ := hker U (show j' - m + e = j - m by omega) x hx
  exact ⟨y, hy⟩

/-- Exactness of multiplication by a function on the sums of all weights passes to twists. -/
theorem exact_smul_twist {U : P} {f : W.ring U}
    (h : Function.Exact (fun z : Tot M U => f • z) fun z => f • z) :
    Function.Exact (fun z : Tot ((W.twist m).obj M) U => f • z) fun z => f • z := fun z => by
  obtain ⟨hi, hs⟩ := bijective_shiftTot m M U
  refine ⟨fun hz => ?_, fun ⟨y, hy⟩ => hi ?_⟩
  · obtain ⟨y, hy⟩ := (h (shiftTot m M U z)).1
      ((shiftTot_act m M U f z).symm.trans ((congrArg (shiftTot m M U) hz).trans (map_zero _)))
    obtain ⟨y', rfl⟩ := hs y
    exact ⟨y', hi ((shiftTot_act m M U f y').trans hy)⟩
  · subst hy
    exact (shiftTot_act m M U f _).trans ((congrArg (f • ·) (shiftTot_act m M U f y)).trans
      (((h _).2 ⟨_, rfl⟩).trans (map_zero _).symm))

end Twist

/-- **A twisted lift lifts the twisted kernel.** -/
theorem isKernelLift_twist {N a b : ℕ} {ha : a < N} {hb : b < N} {c : Fin a → ℂ}
    {c' : Fin b → ℂ} {d : ℤ} {w : Fin 2 → ℤ} {P : (chartPair ha hb d w).Modules}
    {Pt : (deformedPair ha hb c c' d w).Modules}
    {p : Pt ⟶ (deformedProductImage ha hb c c' d w).directImage.obj P}
    (hP : IsKernelLift ha hb c c' d w p) (t : ℤ) :
    IsKernelLift ha hb c c' d w (twistedMap t (deformedProductImage ha hb c c' d w) p) where
  surjective B := hP.surjective ((Site.shiftWeight t).obj B)
  exists_map_eq U _ _ hj x hx :=
    exists_map_eq_of_twistedMap t (deformedProductImage ha hb c c' d w) p (e := -d)
      (f := fun U => productEps ha hb c c' d w U)
      (fun U _ _ h => productEps_mem_piece ha hb c c' d w U h)
      (fun U _ _ h x hx => hP.exists_map_eq U h x hx) U hj x hx
  smul_exact U := exact_smul_twist t (hP.smul_exact U)
  smul_eq U z := (bijective_shiftTot t Pt U).1 ((shiftTot_act t Pt U _ z).trans
    ((hP.smul_eq U _).trans (shiftTot_act t Pt U _ z).symm))

variable {N n : ℕ} (hn : n < N) (hn₂ : n + 2 < N) (i : Fin (n + 1)) (a : ℂ) (c : Fin n → ℂ)
  (d : ℤ) (w : Fin 2 → ℤ)

/-- The sheaf of a cap lifts in the directions with two equal entries inserted. -/
theorem isKernelLift_cap :
    IsKernelLift hn hn₂ c (capInsert i a c) d w (deformedCapSheafImage hn hn₂ i a c d w) :=
  ⟨surjective_deformedCapSheafImage hn hn₂ i a c d w,
    fun U _ _ hj x hx =>
      exists_map_eq_of_deformedCapSheafImage_eq_zero hn hn₂ i a c d w U hj x hx,
    smulExact_tot_deformedCapSheaf hn hn₂ i a c d w,
    productEps_smul_eq_deformedCapSheaf hn hn₂ i a c d w⟩

/-- The sheaf of a cup lifts in the directions with two equal entries deleted. -/
theorem isKernelLift_cup :
    IsKernelLift hn₂ hn (capInsert i a c) c d w (deformedCupSheafImage hn hn₂ i a c d w) :=
  ⟨surjective_deformedCupSheafImage hn hn₂ i a c d w,
    fun U _ _ hj x hx =>
      exists_map_eq_of_deformedCupSheafImage_eq_zero hn hn₂ i a c d w U hj x hx,
    smulExact_tot_deformedCupSheaf hn hn₂ i a c d w,
    productEps_smul_eq_deformedCupSheaf hn hn₂ i a c d w⟩

/-- The sheaf of the diagonal lifts in every direction. -/
theorem isKernelLift_diagonal :
    IsKernelLift hn hn c c d w (diagonalSheafLift hn d w c) :=
  ⟨surjective_diagonalSheafLift hn d w c,
    fun U _ _ hj x hx => exists_map_eq_of_diagonalSheafLift_eq_zero hn d w c U hj x hx,
    smulExact_tot_diagonalSheafLift hn d w c,
    productEps_smul_eq_diagonalSheafLift hn d w c⟩

/-- The sheaf of the component of a turn lifts in every inserted direction. -/
theorem isKernelLift_turn :
    IsKernelLift hn₂ hn₂ (capInsert i a c) (capInsert i a c) d w
      (deformedTurnSheafImage hn₂ d w i a c) :=
  ⟨surjective_deformedTurnSheafImage hn₂ d w i a c,
    fun U _ _ hj x hx =>
      exists_map_eq_of_deformedTurnSheafImage_eq_zero hn₂ d w i a c U hj x hx,
    smulExact_tot_deformedTurnSheaf hn₂ d w i a c,
    productEps_smul_eq_deformedTurnSheaf hn₂ d w i a c⟩

end KhovanovStudies.KernelShift

end
