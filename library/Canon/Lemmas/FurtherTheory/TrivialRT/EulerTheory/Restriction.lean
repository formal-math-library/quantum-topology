import Canon.DefectTQFT.Bord.Points
import Canon.DefectTQFT.TrivialRT
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerDataMap
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerTheory
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerValue

/-!
# The theory without points as part of the theory by state sums

## Main results

* `FurtherTheory.EulerRT.exists_isEulerRTTheory`: the theory by state sums, read on the labels of
  the theory without points, is the latter.
-/

universe u

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
  DefectTQFT.Ribbonisation
open scoped TensorProduct

noncomputable section

namespace FurtherTheory.EulerRT

variable {k : Type u} [Field k]

/-- Framings and basis indices agree along a map of vertices if they do with the labels of the
theory by state sums. -/
theorem agreeAlong_higherLabel {M N : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) 1}
    {f : ℕ → ℕ} {μ : EndFraming M} {a : EndColouring M} {ν : EndFraming N} {b : EndColouring N}
    (h : Ribbonisation.AgreeAlong f μ a ν b) :
    DefectTQFT.AgreeAlong f (endFraming fixesStrata_higherLabel M μ)
      (endColouring fixesStrata_higherLabel M a) (endFraming fixesStrata_higherLabel N ν)
      (endColouring fixesStrata_higherLabel N b) :=
  let hf := fixesStrata_higherLabel (k := k)
  ⟨fun s s' => h.1 ((surfaceCell hf M).symm s) ((surfaceCell hf N).symm s'), fun q q' hq =>
    ⟨(h.2 ((lineCell hf M).symm q) ((lineCell hf N).symm q') hq).1, fun t t' =>
      (h.2 ((lineCell hf M).symm q) ((lineCell hf N).symm q') hq).2
        ((sheets hf ((lineCell hf M).symm q)).symm t)
        ((sheets hf ((lineCell hf N).symm q')).symm t')⟩⟩

/-- Coordinates of objects with the same complex. -/
theorem exists_coordinates_eq (Z : DefectObj (_root_.trivialRTData k) ⥤ ModuleCat.{u} k)
    (ι : ∀ X : DefectObj (_root_.trivialRTData k),
      ObjectMarking X.complex → (Z.obj X →ₗ[k] (ObjectColouring X.complex → k)))
    {A B : DefectObj (_root_.trivialRTData k)} (e : B.complex = A.complex)
    (m : ObjectMarking B.complex) (c : ObjectColouring B.complex) :
    ∃ (m' : ObjectMarking A.complex) (c' : ObjectColouring A.complex),
      (∀ v, ι B m ((Z.map (DefectMap.objIso e).hom).hom v) c = ι A m' v c') ∧
      ∀ {M : StratifiedComplex (trivialRTLabel k) 1} {f : ℕ → ℕ} {μ : ObjectMarking M}
        {a : ObjectColouring M},
        DefectTQFT.AgreeAlong f μ a m c → DefectTQFT.AgreeAlong f μ a m' c' := by
  obtain ⟨K, hK⟩ := A
  obtain ⟨L, hL⟩ := B
  obtain rfl : L = K := e
  refine ⟨m, c, fun v => ?_, fun h => h⟩
  have h := congrArg (fun g => (Z.map g).hom v) (DefectMap.objIso_self_hom (A := ⟨L, hK⟩) rfl)
  exact congrArg (fun v => ι _ m v c) (h.trans (congrArg (fun g => g.hom v) (Z.map_id _)))

/-- The theory by state sums, read on the labels of the theory without points, is the latter, and
the coordinates of a state are its state sum. -/
theorem exists_isEulerRTTheory {Z : DefectObj (_root_.trivialRTData k) ⥤ ModuleCat.{u} k}
    [Z.Braided] (hZ : Prebordism.IsTrivialRTTheory Z) :
    ∃ ι, IsEulerRTTheory ((TrivialRT.toPointed k).functor ⋙ Z) ι ∧
      ∀ (X : DefectObj (eulerRTData k)) (μ : EndFraming X.complex)
        (W : DefectBordism (DefectObj.empty (_root_.trivialRTData k))
          ((TrivialRT.toPointed k).obj X))
        (m : ObjectMarking (DefectObj.empty (_root_.trivialRTData k)).complex)
        (d : Decoration W.complex W.inMap W.outMap m
          (endFraming fixesStrata_higherLabel X.complex μ))
        (i : ObjectColouring (DefectObj.empty (_root_.trivialRTData k)).complex)
        (a : EndColouring X.complex),
        ι X μ (stateOf Z W) a = d.1.stateSum W.inMap W.outMap i
          (endColouring fixesStrata_higherLabel X.complex a) := by
  obtain ⟨ι, hinj, hrange, hmap, hunit, htensor⟩ := hZ
  let h := TrivialRT.toPointed k
  let hf := fixesStrata_higherLabel (k := k)
  let r (X : DefectObj (eulerRTData k)) :
      (ObjectColouring (h.obj X).complex → k) →ₗ[k] (EndColouring X.complex → k) :=
    LinearMap.funLeft k k (endColouring hf X.complex)
  have hr : ∀ X, Function.Bijective (r X) := fun X =>
    ⟨LinearMap.funLeft_injective_of_surjective _ _ _ (endColouring hf X.complex).surjective,
      LinearMap.funLeft_surjective_of_injective _ _ _ (endColouring hf X.complex).injective⟩
  have hval : ∀ {X Y : DefectObj (eulerRTData k)} {μ ν} {W : DefectBordism X Y}
      (d : Framing W.complex W.inMap W.outMap μ ν)
      (D : Decoration (h.bordism W).complex W.inMap W.outMap (endFraming hf X.complex μ)
        (endFraming hf Y.complex ν)) g, value d (r X g) = r Y (D.stateSumMap g) := value_comp
  refine ⟨fun X μ => r X ∘ₗ ι (h.obj X) (endFraming hf X.complex μ), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun X μ => (hr X).1.comp (hinj _ _)
  · intro X μ W d hW
    have hW' : (h.bordism W).toHom = 𝟙 (h.obj X) :=
      (congrArg h.functor.map hW).trans (h.functor.map_id X)
    let D := decoration (h.bordism W).isDecorated (framing hf d)
    have h := hrange (h.obj X) (endFraming hf X.complex μ) (h.bordism W) D hW'
    ext v
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨g, hg⟩ := h.le ⟨z, rfl⟩
      exact ⟨r X g, (hval d D g).trans (congrArg (r X) hg)⟩
    · rintro ⟨g, rfl⟩
      obtain ⟨g, rfl⟩ := (hr X).2 g
      obtain ⟨z, hz⟩ := h.ge ⟨g, rfl⟩
      exact ⟨z, (congrArg (r X) hz).trans (hval d D g).symm⟩
  · intro X Y μ ν W d z
    let D := decoration (h.bordism W).isDecorated (framing hf d)
    exact (congrArg (r Y) (hmap _ _ _ _ (h.bordism W) D z)).trans (hval d D _).symm
  · intro X Y μ ν ρ a b c h₁ h₂ y z
    obtain ⟨m, c', hc, hm⟩ := exists_coordinates_eq Z ι (h.complex_tensor X Y)
      (endFraming hf _ ρ) (endColouring hf _ c)
    exact (hc _).trans (htensor _ _ _ _ m _ _ c' ⟨hm (agreeAlong_higherLabel h₁),
      hm (agreeAlong_higherLabel h₂)⟩ y z)
  · intro X μ W m d i a
    have hempty {s y} : (DefectObj.empty (_root_.trivialRTData k)).complex.label s ≠ some y := nofun
    have : Subsingleton (ObjectColouring (DefectObj.empty (_root_.trivialRTData k)).complex) :=
      ⟨fun a b => Prod.ext (funext fun s => absurd s.label_eq hempty)
        (funext fun s => absurd s.label_eq hempty)⟩
    refine (congrFun (hmap _ _ m _ W d _) _).trans ((finsum_eq_single _ i fun j hj =>
      absurd (Subsingleton.elim j i) hj).trans ?_)
    exact (congrArg _ (hunit m i)).trans (mul_one _)

end FurtherTheory.EulerRT
