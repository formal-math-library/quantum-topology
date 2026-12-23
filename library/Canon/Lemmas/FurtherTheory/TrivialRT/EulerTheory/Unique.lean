import Canon.Lemmas.DefectTQFT.TrivialRT.Gluing.TensorEndParts
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerTheory
import Canon.Lemmas.FurtherTheory.TrivialRT.EulerValue.Framings
import Canon.Lemmas.FurtherTheory.TrivialRT.Unit

/-!
# The theory without points is unique

## Main results

* `FurtherTheory.EulerRT.nonempty_endFraming`, `FurtherTheory.EulerRT.nonempty_eulerFraming`: ends
  and bordisms have framings.
* `FurtherTheory.EulerRT.exists_iso`: two theories without points are isomorphic, with the same
  coordinates.
-/

universe u

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
  Functor.LaxMonoidal
open scoped TensorProduct

noncomputable section

namespace FurtherTheory.EulerRT

open Ribbonisation

variable {k : Type u} [Field k]

/-- Ends have framings. -/
theorem nonempty_endFraming (X : DefectObj (eulerRTData k)) : Nonempty (EndFraming X.complex) :=
  (nonempty_objectMarking ((TrivialRT.toPointed k).obj X)).map
    (endFraming fixesStrata_higherLabel X.complex).symm

/-- Bordisms have framings that continue those of their ends. -/
theorem nonempty_eulerFraming {X Y : DefectObj (eulerRTData k)} (W : DefectBordism X Y)
    (μ : EndFraming X.complex) (ν : EndFraming Y.complex) :
    Nonempty (Framing W.complex W.inMap W.outMap μ ν) :=
  (nonempty_framing ((TrivialRT.toPointed k).bordism W).isDecorated _ _).map
    (framing fixesStrata_higherLabel).symm

/-- Framings and basis indices agree along a map of vertices if they do with the labels of the
theory by state sums. -/
theorem agreeAlong_of_higherLabel {M N : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) 1}
    {f : ℕ → ℕ} {μ : EndFraming M} {a : EndColouring (M.mapLabel higherLabel)}
    {ν : EndFraming (N.mapLabel higherLabel)} {b : EndColouring N}
    (h : DefectTQFT.AgreeAlong f (endFraming fixesStrata_higherLabel M μ) a ν
      (endColouring fixesStrata_higherLabel N b)) :
    AgreeAlong f μ ((endColouring fixesStrata_higherLabel M).symm a)
      ((endFraming fixesStrata_higherLabel N).symm ν) b :=
  let hf := fixesStrata_higherLabel (k := k)
  ⟨fun s s' => h.1 (surfaceCell hf M s) (surfaceCell hf N s'), fun q q' hq =>
    ⟨(h.2 (lineCell hf M q) (lineCell hf N q') hq).1, fun t t' =>
      (h.2 (lineCell hf M q) (lineCell hf N q') hq).2 (sheets hf q t) (sheets hf q' t')⟩⟩

/-- Framings of two surfaces give one of their disjoint union, whose basis indices are pairs. -/
theorem exists_agreeAlong {X Y : DefectObj (eulerRTData k)} (μ : EndFraming X.complex)
    (ν : EndFraming Y.complex) : ∃ ρ : EndFraming (X.tensor Y).complex, ∀ c, ∃ a b,
      AgreeAlong (Nat.bit false) μ a ρ c ∧ AgreeAlong (Nat.bit true) ν b ρ c := by
  let h := TrivialRT.toPointed k
  let hf := fixesStrata_higherLabel (k := k)
  obtain ⟨ρ, e, he⟩ := exists_restrictsToParts (M := h.obj X) (M' := h.obj Y)
    (endFraming hf X.complex μ) (endFraming hf Y.complex ν)
  have key : ∀ L, L = ((h.obj X).tensor (h.obj Y)).complex → ∃ ρ : ObjectMarking L,
      ∀ c : ObjectColouring L, ∃ a b,
        DefectTQFT.AgreeAlong (2 * ·) (endFraming hf X.complex μ) a ρ c ∧
          DefectTQFT.AgreeAlong (2 * · + 1) (endFraming hf Y.complex ν) b ρ c := by
    rintro _ rfl
    exact ⟨ρ, fun c => ⟨_, _, (he _ _ _).2 (e.apply_symm_apply c)⟩⟩
  obtain ⟨ρ, hρ⟩ := key ((X.tensor Y).complex.mapLabel higherLabel) (h.complex_tensor X Y)
  refine ⟨(endFraming hf _).symm ρ, fun c => ?_⟩
  obtain ⟨a, b, h₁, h₂⟩ := hρ (endColouring hf _ c)
  exact ⟨_, _, agreeAlong_of_higherLabel h₁, agreeAlong_of_higherLabel h₂⟩

/-- The unit goes to the function one. -/
theorem unit_apply {Z : DefectObj (eulerRTData k) ⥤ ModuleCat.{u} k} [Z.Braided]
    {ι : ∀ X : DefectObj (eulerRTData k), EndFraming X.complex →
      Z.obj X →ₗ[k] (EndColouring X.complex → k)} (h : IsEulerRTTheory Z ι)
    (μ : EndFraming (DefectObj.empty (eulerRTData k)).complex) (c) :
    ι _ μ ((ε Z).hom (1 : k)) c = 1 :=
  have : IsEmpty (SurfaceCell (DefectObj.empty (eulerRTData k)).complex) :=
    ⟨fun t => nomatch t.label_eq⟩
  have : IsEmpty (LineCell (DefectObj.empty (eulerRTData k)).complex) :=
    ⟨fun t => nomatch t.label_eq⟩
  TrivialRT.coordinate_unit (C := fun X => EndFraming X.complex × EndColouring X.complex)
    (fun X p => LinearMap.proj p.2 ∘ₗ ι X p.1) (c := (μ, c))
    (fun _ _ h₀ => h.1 _ μ (funext fun c' => Subsingleton.elim c c' ▸ h₀))
    fun p => h.2.2.2 _ _ μ μ p.1 c c p.2 ⟨isEmptyElim, isEmptyElim⟩ ⟨isEmptyElim, isEmptyElim⟩

/-- **Uniqueness.**  Two theories without points are isomorphic as monoidal functors, by an
isomorphism that keeps the coordinates. -/
theorem exists_iso {Z Z' : DefectObj (eulerRTData k) ⥤ ModuleCat.{u} k} [Z.Braided] [Z'.Braided]
    {ι : ∀ X : DefectObj (eulerRTData k), EndFraming X.complex →
      Z.obj X →ₗ[k] (EndColouring X.complex → k)}
    {ι' : ∀ X : DefectObj (eulerRTData k), EndFraming X.complex →
      Z'.obj X →ₗ[k] (EndColouring X.complex → k)}
    (h : IsEulerRTTheory Z ι) (h' : IsEulerRTTheory Z' ι') :
    ∃ e : Z ≅ Z', NatTrans.IsMonoidal e.hom ∧ ∀ X μ z, ι' X μ ((e.hom.app X).hom z) = ι X μ z := by
  have hunit := unit_apply h
  have hunit' := unit_apply h'
  obtain ⟨hι, hrange, hmap, hprod⟩ := h
  obtain ⟨hι', hrange', hmap', hprod'⟩ := h'
  let m := fun X : DefectObj (eulerRTData k) => (nonempty_endFraming X).some
  have he : ∀ X, ∃ e : Z.obj X ≅ Z'.obj X, ∀ μ z, ι' X μ (e.hom.hom z) = ι X μ z := fun X => by
    obtain ⟨d⟩ := nonempty_eulerFraming (DefectBordism.cylinder X) (m X) (m X)
    have hC := DefectBordism.toHom_cylinder X
    let e : Z.obj X ≃ₗ[k] Z'.obj X :=
      ((LinearEquiv.ofInjective (ι X (m X)) (hι X _)).trans (LinearEquiv.ofEq _ _
        ((hrange X _ _ d hC).trans (hrange' X _ _ d hC).symm))).trans
          (LinearEquiv.ofInjective (ι' X (m X)) (hι' X _)).symm
    have h₀ : ∀ z, ι' X (m X) (e z) = ι X (m X) z := fun z =>
      congrArg Subtype.val ((LinearEquiv.ofInjective (ι' X (m X)) (hι' X _)).apply_symm_apply _)
    refine ⟨e.toModuleIso, fun μ z => ?_⟩
    obtain ⟨d'⟩ := nonempty_eulerFraming (DefectBordism.cylinder X) (m X) μ
    have h₁ := hmap X X _ _ _ d' z
    have h₂ := hmap' X X _ _ _ d' (e z)
    rw [hC, Z.map_id] at h₁
    rw [hC, Z'.map_id, h₀] at h₂
    exact h₂.trans h₁.symm
  choose e he using he
  have hnat : ∀ {X Y : DefectObj (eulerRTData k)} (φ : X ⟶ Y),
      Z.map φ ≫ (e Y).hom = (e X).hom ≫ Z'.map φ := fun {X Y} φ => by
    refine Quotient.inductionOn φ fun W => ?_
    obtain ⟨d⟩ := nonempty_eulerFraming W (m X) (m Y)
    ext z
    refine hι' Y (m Y) ?_
    refine (he Y (m Y) _).trans ((hmap X Y _ _ W d z).trans ?_)
    exact ((hmap' X Y _ _ W d _).trans (congrArg _ (he X (m X) z))).symm
  refine ⟨NatIso.ofComponents e hnat, ⟨?_, fun X Y => ?_⟩, he⟩
  · refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    refine hι' _ (m _) (funext fun c => ?_)
    exact ((congrFun (he _ _ _) c).trans (hunit _ c)).trans (hunit' _ c).symm
  · refine ModuleCat.hom_ext (TensorProduct.ext' fun y z => ?_)
    obtain ⟨ρ, hρ⟩ := exists_agreeAlong (m X) (m Y)
    refine hι' _ ρ (funext fun c => ?_)
    obtain ⟨a, b, h₁, h₂⟩ := hρ c
    refine (congrFun (he _ ρ _) _).trans ((hprod X Y _ _ ρ a b _ h₁ h₂ y z).trans ?_)
    exact ((hprod' X Y _ _ ρ a b _ h₁ h₂ _ _).trans
      (congrArg₂ (· * ·) (congrFun (he X _ y) a) (congrFun (he Y _ z) b))).symm

end FurtherTheory.EulerRT
