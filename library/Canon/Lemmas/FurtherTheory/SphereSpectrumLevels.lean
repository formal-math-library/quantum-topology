import Canon.Lemmas.CobordismProgram.InfiniteLoop.Stages
import Canon.Lemmas.CobordismProgram.SpectrumStabilisation.Bridge
import Canon.Lemmas.StableHomotopy.Sphere
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# The level `0` of the stabilised sphere spectrum is not connected

Two vertices of one component of the colimit of a sequence of simplicial sets lie in one component
at a finite stage.  At the stage `q` of the infinite loop space of the sphere spectrum the marked
point and the base point become the collapse of the cube onto the sphere and the constant loop,
which are not homotopic, so the level `0` of the stabilised sphere spectrum has two components at
least.

## Main results

* `FurtherTheory.exists_map_π₀_mk_eq`: components of a sequential colimit are seen at a stage.
* `FurtherTheory.not_subsingleton_π₀_stabilised_sphereSpectrum`: the level `0` is not connected.
-/

open CategoryTheory Limits Simplicial Opposite
open CobordismProgram
open scoped unitInterval Topology

noncomputable section

namespace FurtherTheory

/-- **Components of a sequential colimit.** Two vertices of one stage with the same component in
the colimit have the same component at a later stage. -/
theorem exists_map_π₀_mk_eq {K : ℕ ⥤ SSet.{0}} {q : ℕ} {x y : (K.obj q) _⦋0⦌}
    (h : SSet.π₀.mk ((colimit.ι K q).app _ x) = SSet.π₀.mk ((colimit.ι K q).app _ y)) :
    ∃ (r : ℕ) (hr : q ≤ r),
      SSet.π₀.mk ((K.map (homOfLE hr)).app _ x) = SSet.π₀.mk ((K.map (homOfLE hr)).app _ y) := by
  let P := colimit (K ⋙ SSet.π₀Functor)
  let hK := fun k : SimplexCategoryᵒᵖ =>
    isColimitOfPreserves ((evaluation _ _).obj k) (colimit.isColimit K)
  let c : Cocone (K ⋙ (evaluation _ _).obj (op ⦋0⦌)) :=
    { pt := P
      ι :=
        { app := fun r => ↾fun v => colimit.ι (K ⋙ SSet.π₀Functor) r (SSet.π₀.mk v)
          naturality := fun r r' g => ConcreteCategory.hom_ext _ _ fun v =>
            (ConcreteCategory.congr_hom (colimit.w (K ⋙ SSet.π₀Functor) g) (SSet.π₀.mk v)) } }
  let f : (colimit K) _⦋0⦌ → P := (hK (op ⦋0⦌)).desc c
  have hf : ∀ r v, f ((colimit.ι K r).app _ v) =
      colimit.ι (K ⋙ SSet.π₀Functor) r (SSet.π₀.mk v) :=
    fun r v => ConcreteCategory.congr_hom ((hK (op ⦋0⦌)).fac c r) v
  have hedge : ∀ (a b : (colimit K) _⦋0⦌) (_ : SSet.Edge a b), f a = f b := by
    intro a b e
    obtain ⟨t, z, hz⟩ := Types.jointly_surjective_of_isColimit (hK (op ⦋1⦌)) e.edge
    have ha : (colimit.ι K t).app _ ((K.obj t).δ 1 z) = a :=
      ((NatTrans.naturality_apply (colimit.ι K t) _ z).trans (congrArg _ hz)).trans e.src_eq
    have hb : (colimit.ι K t).app _ ((K.obj t).δ 0 z) = b :=
      ((NatTrans.naturality_apply (colimit.ι K t) _ z).trans (congrArg _ hz)).trans e.tgt_eq
    rw [← ha, ← hb, hf, hf]
    exact congrArg _ (SSet.π₀.sound (SSet.Edge.mk' z))
  have e := congrArg (SSet.π₀.lift f hedge) h
  rw [SSet.π₀.lift_mk, SSet.π₀.lift_mk, hf, hf] at e
  obtain ⟨r, a, b, e'⟩ := (Types.FilteredColimit.colimit_eq_iff _).1 e
  obtain rfl := Subsingleton.elim a b
  exact ⟨r, leOfHom a, e'⟩

/-- Homotopy of loops, from their components in the singular complex of the loop space. -/
theorem homotopic_of_π₀_mk_eq {E : SequentialSpectrum.{0}} {q : ℕ} {γ δ : loopStage E q}
    (h : SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm γ) =
      SSet.π₀.mk (X := TopCat.toSSet.obj (loopStage E q)) (TopCat.toSSetObj₀Equiv.symm δ)) :
    GenLoop.Homotopic γ δ := by
  obtain ⟨p⟩ : Joined γ δ :=
    Quotient.exact ((TopCat.zerothHomotopyEquiv (X := loopStage E q)).injective
      (a₁ := .mk γ) (a₂ := .mk δ) h)
  exact ⟨{
    toFun := fun sy => (p sy.1).1 sy.2
    continuous_toFun := continuous_eval.comp
      ((continuous_subtype_val.comp (p.continuous.comp continuous_fst)).prodMk continuous_snd)
    map_zero_left := fun y => congrArg (fun w => w.1 y) p.source
    map_one_left := fun y => congrArg (fun w => w.1 y) p.target
    prop' := fun s y hy => ((p s).2 y hy).trans (γ.2 y hy).symm }⟩

/-- A sequence of loops, each the suspension of the one before, as vertices of the stages. -/
theorem loopSystem_map_symm {E : SequentialSpectrum.{0}} (γ : ∀ q, loopStage E q)
    (hγ : ∀ q, E.suspendLoop q q (γ q) = γ (q + 1)) (r : ℕ) :
    ((loopSystem E).map (homOfLE r.zero_le)).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm (γ 0)) =
      TopCat.toSSetObj₀Equiv.symm (γ r) := by
  induction r with
  | zero =>
    have h : (loopSystem E).map (homOfLE (Nat.zero_le 0)) = 𝟙 _ :=
      (congrArg (loopSystem E).map (Subsingleton.elim _ _)).trans ((loopSystem E).map_id 0)
    exact congrArg (fun φ => φ.app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm (γ 0))) h
  | succ r ih =>
    have h : ((loopSystem E).map (homOfLE (r + 1).zero_le)).app (op ⦋0⦌)
          (TopCat.toSSetObj₀Equiv.symm (γ 0)) =
        ((loopSystem E).map (homOfLE r.le_succ)).app (op ⦋0⦌)
          (((loopSystem E).map (homOfLE r.zero_le)).app (op ⦋0⦌)
            (TopCat.toSSetObj₀Equiv.symm (γ 0))) := by
      rw [← homOfLE_comp r.zero_le r.le_succ, Functor.map_comp]
      rfl
    rw [h, ih, SphereGamma.loopSystem_map_succ]
    exact TopCat.toSSetObj₀Equiv.injective
      ((hγ r).trans (Equiv.apply_symm_apply _ _).symm)

/-- The map from the shift by zero of the sphere spectrum to the sphere spectrum. -/
def sphereShiftZero :
    spectrumShift SequentialSpectrum.sphereSpectrum.{0} ((0 : ℕ) : ℤ) ⟶
      SequentialSpectrum.sphereSpectrum.{0} where
  app q := stabilisation.castSpace SequentialSpectrum.sphereSpectrum.{0} (Nat.zero_add q)
  app_base q := stabilisation.castSpace_base SequentialSpectrum.sphereSpectrum.{0} (Nat.zero_add q)
  app_structMap q t x := (stabilisation.structMap_castSpace SequentialSpectrum.sphereSpectrum.{0}
    (Nat.zero_add q) (congrArg (· + 1) (Nat.zero_add q)) t x).symm

/-- **The level `0` of the stabilised sphere spectrum is not connected.** -/
theorem not_subsingleton_π₀_stabilised_sphereSpectrum :
    ¬ Subsingleton
      ((simplicialStabilisation.obj SequentialSpectrum.sphereSpectrum.{0}).X 0).π₀ := by
  let S := SequentialSpectrum.sphereSpectrum.{0}
  intro h
  have := isIso_stabilisationBridge_app S 0
  have h' : Subsingleton (infiniteLoop.obj (spectrumShift S ((0 : ℕ) : ℤ))).π₀ :=
    @Equiv.subsingleton _ _
      (SSet.π₀Functor.mapIso (asIso ((stabilisationBridge.app S).app 0))).toEquiv h
  let pt : S.space 0 → (infiniteLoop.obj (spectrumShift S ((0 : ℕ) : ℤ))) _⦋0⦌ := fun x =>
    (colimit.ι (loopSystem (spectrumShift S ((0 : ℕ) : ℤ))) 0).app _
      (TopCat.toSSetObj₀Equiv.symm
        (⟨ContinuousMap.const _ x, fun _ ⟨i, _⟩ => i.elim0⟩ : loopStage _ 0))
  have hpt : ∀ β : loopStage S 0, (infiniteLoop.map sphereShiftZero).app _ (pt (β Fin.elim0)) =
      (colimit.ι (loopSystem S) 0).app _ (TopCat.toSSetObj₀Equiv.symm β) := fun β => by
    refine (infiniteLoop_map_ι sphereShiftZero _).trans (congrArg _ ?_)
    have hmap : ∀ {A B : TopCat.{0}} (φ : A ⟶ B) (z : A),
        (TopCat.toSSet.map φ).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm z) =
          TopCat.toSSetObj₀Equiv.symm (φ z) := fun φ z => rfl
    refine (hmap (loopStageMap sphereShiftZero 0) _).trans
      (congrArg TopCat.toSSetObj₀Equiv.symm (GenLoop.ext _ _ fun v => ?_))
    rw [Subsingleton.elim v Fin.elim0]
    rfl
  have e := congrArg (SSet.mapπ₀ (infiniteLoop.map sphereShiftZero))
    (h'.elim (SSet.π₀.mk (pt (SequentialSpectrum.sphereLoop.{0} 0 Fin.elim0)))
      (SSet.π₀.mk (pt ((GenLoop.const : loopStage S 0) Fin.elim0))))
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hpt, hpt] at e
  obtain ⟨r, hr, e'⟩ := exists_map_π₀_mk_eq e
  rw [loopSystem_map_symm SequentialSpectrum.sphereLoop
      SequentialSpectrum.sphereFundamentalLoops.suspendLoop_loop,
    loopSystem_map_symm (fun q => (GenLoop.const : loopStage S q))
      (fun q => S.suspendLoop_const q q)] at e'
  have step : ∀ (γ : loopStage S r) (δ : loopStage S (r + 1)), S.suspendLoop r r γ = δ →
      ((loopSystem S).map (homOfLE r.le_succ)).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm γ) =
        TopCat.toSSetObj₀Equiv.symm δ := fun γ δ hδ => by
    rw [SphereGamma.loopSystem_map_succ]
    exact TopCat.toSSetObj₀Equiv.injective (hδ.trans (Equiv.apply_symm_apply _ _).symm)
  have e'' : SSet.π₀.mk (TopCat.toSSetObj₀Equiv.symm (SequentialSpectrum.sphereLoop.{0} (r + 1))) =
      SSet.π₀.mk (X := TopCat.toSSet.obj (loopStage S (r + 1)))
        (TopCat.toSSetObj₀Equiv.symm GenLoop.const) :=
    (congrArg SSet.π₀.mk (step _ _
        (SequentialSpectrum.sphereFundamentalLoops.suspendLoop_loop r)).symm).trans
      ((congrArg (SSet.mapπ₀ ((loopSystem S).map (homOfLE r.le_succ))) e').trans
        (congrArg SSet.π₀.mk (step _ GenLoop.const (S.suspendLoop_const r r))))
  exact SequentialSpectrum.sphereLoop_not_homotopic_const r.succ_pos
    (homotopic_of_π₀_mk_eq e'')

end FurtherTheory
