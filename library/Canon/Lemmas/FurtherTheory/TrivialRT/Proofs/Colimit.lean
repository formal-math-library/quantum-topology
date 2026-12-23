import Canon.DefectTQFT.TuraevViroOrbifold.Proofs.Theory
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerTheory.Unique
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerValue
import Canon.Lemmas.FurtherTheory.TrivialRT.PointedTheory.WithoutPoints

/-!
# The spaces of the trivial theory are colimits

The values of the cylinders on a surface form a system of maps between the spaces of its
ribbonisations.  The space of the surface is the colimit of this system, and the values of the
ribbonisations of a bordism induce its map.

## Main results

* `DefectTQFT.Ribbonisation.value_eq_comp`: composites have composite values.
* `DefectTQFT.IsTrivialRTTheory.exists_colimit`: the spaces and maps of the trivial theory.
-/

universe u

open CategoryTheory FurtherTheory FurtherTheory.EulerRT

noncomputable section

namespace DefectTQFT

variable {k : Type u} [Field k]

namespace Ribbonisation

/-- The value of the ribbonisation of a composite is the composite of the values. -/
theorem value_eq_comp {X Y T : DefectObj (eulerRTData k)} {W : DefectBordism X Y}
    {V : DefectBordism Y T} {U : DefectBordism X T} (h : U.toHom = W.toHom ≫ V.toHom)
    {μ : EndFraming X.complex} {ν : EndFraming Y.complex} {π : EndFraming T.complex}
    (d : Framing W.complex W.inMap W.outMap μ ν) (d' : Framing V.complex V.inMap V.outMap ν π)
    (dU : Framing U.complex U.inMap U.outMap μ π) : value dU = value d' ∘ₗ value d := by
  obtain ⟨K, hK⟩ := exists_isStateSumTransfer (k := k)
  let h' := TrivialRT.toPointed k
  have hv {X Y : DefectObj (eulerRTData k)} {W : DefectBordism X Y} {μ : EndFraming X.complex}
      {ν : EndFraming Y.complex} (d : Framing W.complex W.inMap W.outMap μ ν) (g) :
      value d (g ∘ endColouring fixesStrata_higherLabel X.complex) =
        K _ _ (h'.functor.map W.toHom) (endFraming fixesStrata_higherLabel X.complex μ)
          (endFraming fixesStrata_higherLabel Y.complex ν) g ∘
            endColouring fixesStrata_higherLabel Y.complex :=
    let D := decoration (h'.bordism W).isDecorated (framing fixesStrata_higherLabel d)
    (value_comp d D g).trans (congrArg
      (fun F => F g ∘ endColouring fixesStrata_higherLabel Y.complex)
      (hK.map_eq _ _ _ _ (h'.bordism W) D).symm)
  refine LinearMap.ext fun g => ?_
  obtain ⟨g, rfl⟩ := (Equiv.arrowCongr (endColouring fixesStrata_higherLabel X.complex)
    (Equiv.refl k)).symm.surjective g
  have hc := (congrArg (fun φ => K _ _ φ (endFraming fixesStrata_higherLabel X.complex μ)
    (endFraming fixesStrata_higherLabel T.complex π))
      ((congrArg h'.functor.map h).trans (h'.functor.map_comp _ _))).trans
        (hK.map_comp _ _ _ _ _ _ (endFraming fixesStrata_higherLabel Y.complex ν) _)
  exact (hv dU g).trans ((congrArg (fun F => F g ∘ endColouring fixesStrata_higherLabel T.complex)
    hc).trans ((hv d' _).symm.trans (congrArg (value d') (hv d g).symm)))

variable {S T : DefectObj (eulerRTData k)} {μ μ' : EndFraming S.complex}
  {ν ν' : EndFraming T.complex} {W : DefectBordism S T}

/-- A cylinder on the first end does not change a value. -/
theorem value_value_of_eq_id_left {C : DefectBordism S S} (hC : C.toHom = 𝟙 S)
    (c : Framing C.complex C.inMap C.outMap μ' μ) (d : Framing W.complex W.inMap W.outMap μ ν)
    (d' : Framing W.complex W.inMap W.outMap μ' ν) (v) : value d (value c v) = value d' v :=
  (LinearMap.congr_fun (value_eq_comp (by rw [hC, Category.id_comp]) c d d') v).symm

/-- A cylinder on the second end does not change a value. -/
theorem value_value_of_eq_id_right {C : DefectBordism T T} (hC : C.toHom = 𝟙 T)
    (c : Framing C.complex C.inMap C.outMap ν ν') (d : Framing W.complex W.inMap W.outMap μ ν)
    (d' : Framing W.complex W.inMap W.outMap μ ν') (v) : value c (value d v) = value d' v :=
  (LinearMap.congr_fun (value_eq_comp (by rw [hC, Category.comp_id]) d c d') v).symm

end Ribbonisation

open Ribbonisation

/-- **The spaces and maps of the trivial theory.**  The space of a surface is the colimit of the
spaces of its ribbonisations along the values of the cylinders on it: a family of maps from these
spaces factors through it, in a unique way, exactly if it is compatible with those values.  The map
of a bordism without points is the one that the values of its ribbonisations induce. -/
theorem IsTrivialRTTheory.exists_colimit {Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{u} k}
    [Z.Braided] (hZ : IsTrivialRTTheory Z) :
    ∃ π : ∀ S : DefectObj (eulerRTData k), EndFraming S.complex →
        (EndColouring S.complex → k) →ₗ[k] Z.obj ((addPoints k).obj S),
      (∀ S (V : Type u) [AddCommGroup V] [Module k V]
          (φ : EndFraming S.complex → (EndColouring S.complex → k) →ₗ[k] V),
        (∃! f : Z.obj ((addPoints k).obj S) →ₗ[k] V, ∀ μ, f ∘ₗ π S μ = φ μ) ↔
          ∀ μ ν (W : DefectBordism S S) (d : Framing W.complex W.inMap W.outMap μ ν),
            W.toHom = 𝟙 S → φ ν ∘ₗ value d = φ μ) ∧
      ∀ S T μ ν (W : DefectBordism S T) (d : Framing W.complex W.inMap W.outMap μ ν),
        (Z.map ((addPoints k).bordism W).toHom).hom ∘ₗ π S μ = π T ν ∘ₗ value d := by
  obtain ⟨ι, ⟨hinj, hrange, hmap, -⟩, -⟩ := hZ.exists_isEulerRTTheory
  have hC (S : DefectObj (eulerRTData k)) := DefectBordism.toHom_cylinder S
  let c (S : DefectObj (eulerRTData k)) (μ : EndFraming S.complex) :=
    (nonempty_eulerFraming (DefectBordism.cylinder S) μ μ).some
  let π (S : DefectObj (eulerRTData k)) (μ : EndFraming S.complex) :
      (EndColouring S.complex → k) →ₗ[k] Z.obj ((addPoints k).obj S) :=
    (LinearEquiv.ofInjective (ι S μ) (hinj S μ)).symm.toLinearMap ∘ₗ
      (LinearEquiv.ofEq _ _ (hrange S μ _ (c S μ) (hC S))).symm.toLinearMap ∘ₗ
        (value (c S μ)).rangeRestrict
  have hπ S μ v : ι S μ (π S μ v) = value (c S μ) v := congrArg Subtype.val
    (LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective (ι S μ) (hinj S μ)) _)
  have hW S T μ ν (W : DefectBordism S T) (d : Framing W.complex W.inMap W.outMap μ ν) :
      (Z.map ((addPoints k).bordism W).toHom).hom ∘ₗ π S μ = π T ν ∘ₗ value d :=
    LinearMap.ext fun v => hinj T ν ((hmap S T μ ν W d (π S μ v)).trans
      ((congrArg (value d) (hπ S μ v)).trans ((value_value_of_eq_id_left (hC S) (c S μ) d d v).trans
        ((value_value_of_eq_id_right (hC T) (c T ν) d d v).symm.trans
          (hπ T ν (value d v)).symm))))
  have hid {S} {C : DefectBordism S S} (h : C.toHom = 𝟙 S) (z : Z.obj ((addPoints k).obj S)) :
      (Z.map ((addPoints k).bordism C).toHom).hom z = z :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((congrArg ((addPoints k).functor ⋙ Z).map
      h).trans (((addPoints k).functor ⋙ Z).map_id S))) z
  refine ⟨π, fun S V _ _ φ => ⟨fun ⟨f, hf, _⟩ μ ν C d h => ?_, fun h => ?_⟩, hW⟩
  · rw [← hf μ, ← hf ν, LinearMap.comp_assoc, ← hW S S μ ν C d]
    exact LinearMap.ext fun v => congrArg f (hid h (π S μ v))
  · obtain ⟨m⟩ := nonempty_endFraming S
    have hι μ (d : Framing (DefectBordism.cylinder S).complex (DefectBordism.cylinder S).inMap
        (DefectBordism.cylinder S).outMap μ m) (z) : value d (ι S μ z) = ι S m z :=
      (hmap S S μ m _ d z).symm.trans (congrArg (ι S m) (hid (hC S) z))
    refine ⟨φ m ∘ₗ ι S m, fun μ => LinearMap.ext fun v => ?_, fun f hf => LinearMap.ext fun z => ?_⟩
    · obtain ⟨d⟩ := nonempty_eulerFraming (DefectBordism.cylinder S) μ m
      refine (congrArg (φ m) ?_).trans (LinearMap.congr_fun (h μ m _ d (hC S)) v)
      exact (hι μ d _).symm.trans ((congrArg (value d) (hπ S μ v)).trans
        (value_value_of_eq_id_left (hC S) (c S μ) d d v))
    · have hz : π S m (ι S m z) = z := hinj S m ((hπ S m _).trans (hι m (c S m) z))
      exact (congrArg f hz).symm.trans (LinearMap.congr_fun (hf m) _)

end DefectTQFT
