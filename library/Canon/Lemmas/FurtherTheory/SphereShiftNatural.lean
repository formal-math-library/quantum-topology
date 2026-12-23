import Canon.Lemmas.StableHomotopy.SphereShiftClasses

/-!
# `[S^k, X] ≅ π_k X` is natural in the spectrum

The bijections between the homotopy classes of maps out of the suspended and the looped sphere
spectra and the homotopy groups are built from the adjunctions between suspension and loops and
the shifts of the homotopy groups, all of them natural in the target.

## Main results

* `FurtherTheory.exists_natural_equiv_homotopyClasses_suspension_sphere`: for `k ≥ 0`.
* `FurtherTheory.exists_natural_equiv_homotopyClasses_loop_sphere`: for `-k ≤ 0`.
-/

universe u

open CategoryTheory SequentialSpectrum

namespace FurtherTheory

/-- Homotopy groups at equal indices are identified naturally. -/
theorem exists_natural_homotopyGroup_congr {n n' : ℤ} (h : n = n') :
    ∃ c : ∀ X : SequentialSpectrum.{u}, X.homotopyGroup n ≃ X.homotopyGroup n',
      ∀ {X Y : SequentialSpectrum.{u}} (f : X ⟶ Y) (z : X.homotopyGroup n),
        c Y (f.homotopyGroupMap n z) = f.homotopyGroupMap n' (c X z) := by
  subst h
  exact ⟨fun _ => Equiv.refl _, fun _ _ => rfl⟩

/-- **`[S^k, X] ≅ π_k X` for `k ≥ 0`, naturally in `X`.** -/
theorem exists_natural_equiv_homotopyClasses_suspension_sphere (k : ℕ) :
    ∃ e : ∀ X : SequentialSpectrum.{u},
        HomotopyClasses (suspension^[k] sphereSpectrum.{u}) X ≃ X.homotopyGroup k,
      ∀ {X Y : SequentialSpectrum.{u}} (f : X ⟶ Y) (φ : HomotopyClasses _ X),
        e Y (φ ≫ toHomotopyCategory.map f) = f.homotopyGroupMap k (e X φ) := by
  induction k with
  | zero =>
    exact ⟨sphereHomotopyClassesEquiv, fun f φ => sphereHomotopyClassesEquiv_comp φ f⟩
  | succ k ih =>
    obtain ⟨e, he⟩ := ih
    rw [Function.iterate_succ_apply']
    let a := fun X : SequentialSpectrum.{u} => hoSuspensionLoopAdjunction.homEquiv
      (toHomotopyCategory.obj (suspension^[k] sphereSpectrum.{u})) (toHomotopyCategory.obj X)
    refine ⟨fun X => ((a X).trans (e X.loop)).trans (X.loopHomotopyGroupEquiv k).toEquiv,
      fun {X Y} f φ => ?_⟩
    have h : a Y (φ ≫ toHomotopyCategory.map f) =
        a X φ ≫ toHomotopyCategory.map (loopMap f) :=
      (Adjunction.homEquiv_naturality_right _ _ _).trans (congrArg (_ ≫ ·) (hoLoop_map f))
    exact ((congrArg (fun ψ => Y.loopHomotopyGroupEquiv k (e Y.loop ψ)) h).trans
      (congrArg (Y.loopHomotopyGroupEquiv k) (he (loopMap f) (a X φ)))).trans
        (loopHomotopyGroupEquiv_homotopyGroupMap f k _)

/-- **`[S^{-k}, X] ≅ π_{-k} X`, naturally in `X`.** -/
theorem exists_natural_equiv_homotopyClasses_loop_sphere (k : ℕ) :
    ∃ e : ∀ X : SequentialSpectrum.{u},
        HomotopyClasses (loop^[k] sphereSpectrum.{u}) X ≃ X.homotopyGroup (-(k : ℤ)),
      ∀ {X Y : SequentialSpectrum.{u}} (f : X ⟶ Y) (φ : HomotopyClasses _ X),
        e Y (φ ≫ toHomotopyCategory.map f) = f.homotopyGroupMap (-(k : ℤ)) (e X φ) := by
  induction k with
  | zero =>
    exact ⟨sphereHomotopyClassesEquiv, fun f φ => sphereHomotopyClassesEquiv_comp φ f⟩
  | succ k ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨c, hc⟩ := exists_natural_homotopyGroup_congr.{u}
      (show (-((k + 1 : ℕ) : ℤ)) + 1 = -(k : ℤ) by push_cast; ring)
    rw [Function.iterate_succ_apply']
    let a := fun X : SequentialSpectrum.{u} =>
      hoSuspensionLoopEquivalence.symm.toAdjunction.homEquiv
      (toHomotopyCategory.obj (loop^[k] sphereSpectrum.{u})) (toHomotopyCategory.obj X)
    let d := fun X : SequentialSpectrum.{u} =>
      (X.suspensionHomotopyGroupEquiv (-((k + 1 : ℕ) : ℤ))).toEquiv.trans (c X.suspension)
    refine ⟨fun X => ((a X).trans (e X.suspension)).trans (d X).symm, fun {X Y} f φ => ?_⟩
    have h : a Y (φ ≫ toHomotopyCategory.map f) =
        a X φ ≫ toHomotopyCategory.map (suspensionMap f) :=
      (Adjunction.homEquiv_naturality_right _ _ _).trans (congrArg (_ ≫ ·) (hoSuspension_map f))
    have hd : ∀ z : X.homotopyGroup (-((k + 1 : ℕ) : ℤ)),
        d Y (f.homotopyGroupMap _ z) = (suspensionMap f).homotopyGroupMap _ (d X z) := fun z =>
      (congrArg (c Y.suspension) (f.homotopyGroupMap_suspensionHomotopyGroupEquiv _ z).symm).trans
        (hc _ _)
    refine ((d Y).symm_apply_eq).2 (Eq.trans ?_ (hd _).symm)
    exact ((congrArg (e Y.suspension) h).trans (he (suspensionMap f) (a X φ))).trans
      (congrArg _ ((d X).apply_symm_apply _).symm)

end FurtherTheory
