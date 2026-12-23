/-
Simple arcs of marked surfaces, their changes of parameter and their motions.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.ParamChange
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Naturality
import Canon.Other.Proofs.Lemmas.Skein.Positivity.NullChains

/-!
# Simple arcs

A simple arc of a marked surface is a smooth curve between marked points which alone makes a diagram
without crossings.  Its class in the skein algebra does not change when it is run through with
another parameter, or backwards, or when it is carried along by a smooth isotopy of the surface that
fixes the marked points.

## Main definitions and results

* `Published2.Links.ArcIsotopy.SimpleArc`: simple arcs.
* `Published2.Links.ArcIsotopy.SimpleArc.comp`: changes of parameter.
* `Published2.Links.ArcIsotopy.IsMotion`: smooth isotopies of the surface.
* `Published2.Links.ArcIsotopy.SimpleArc.isIsotopic_move`: a motion carries an arc to an isotopic
  one.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Published2.Links.ArcIsotopy

open Canon.MarkedSurface
open Published2.Links.MarkedSurface (IsParamChange isParamChange_turn isTransverseMulticurve_comp)

/-- A **simple arc** of a marked surface: a smooth curve between marked points which alone makes a
diagram without crossings. -/
structure SimpleArc (S : Canon.MarkedSurface) where
  /-- The curve, of which the part over the unit interval matters. -/
  curve : ℝ → S.carrier
  isTransverse : IsTransverseMulticurve S (fun _ : Fin 1 => true) fun _ => curve
  injOn : InjOn curve (Ioo 0 1)

/-- A **motion** of a marked surface: a smooth family of diffeomorphisms that starts at the identity
and fixes the marked points. -/
structure IsMotion {S : Canon.MarkedSurface}
    (Ξ : ℝ → S.carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : ℝ × S.carrier => Ξ p.1 p.2
  zero : ∀ x, Ξ 0 x = x
  fix : ∀ s, ∀ x ∈ S.marked, Ξ s x = x

variable {S : Canon.MarkedSurface}

/-- The stages of a motion keep the set of marked points. -/
theorem IsMotion.image_marked {Ξ : ℝ → S.carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier} (h : IsMotion Ξ)
    (s : ℝ) : Ξ s '' S.marked = S.marked := by
  rw [image_congr (h.fix s), image_id']

namespace SimpleArc

variable (A : SimpleArc S)

/-- The diagram of a simple arc. -/
def diagram : CurveDiagram S := ⟨1, fun _ => true, fun _ => A.curve, A.isTransverse⟩

/-- The points of the diagram are those of the arc. -/
theorem image_diagram : A.diagram.image = A.curve '' Icc 0 1 := by
  show ⋃ _ : Fin 1, A.curve '' Icc 0 1 = _
  exact iUnion_const _

/-- The diagram has no crossings. -/
theorem isCrossingless_diagram : A.diagram.IsCrossingless := fun _ _ _ hs _ ht e =>
  ⟨Subsingleton.elim (α := Fin 1) _ _, 0, by
    rw [Int.cast_zero, add_zero]
    exact (A.injOn hs ht e).symm⟩

/-- The arc is continuous. -/
theorem continuousOn : ContinuousOn A.curve (Icc 0 1) := A.isTransverse.continuousOn 0

/-- The arc is smooth. -/
theorem contMDiffOn : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ A.curve (Icc 0 1) :=
  A.isTransverse.contMDiffOn 0

/-- The points between the ends are inner points of the surface without the marked points. -/
theorem mem_freePoints {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : A.curve t ∈ S.freePoints :=
  A.isTransverse.mem_freePoints (i := 0) ht

/-- The arc begins at a marked point. -/
theorem curve_zero_mem : A.curve 0 ∈ S.marked := A.isTransverse.end_mem_marked (i := 0) rfl false

/-- The arc ends at a marked point. -/
theorem curve_one_mem : A.curve 1 ∈ S.marked := A.isTransverse.end_mem_marked (i := 0) rfl true

variable {A}

/-- The arcs of a diagram that alone have no crossings are simple arcs. -/
def ofSingle (D : CurveDiagram S) (i : Fin D.numCurves) (hi : D.isArc i = true)
    (hD : (D.single i).IsCrossingless) : SimpleArc S where
  curve := D.curve i
  isTransverse := by
    have h := (D.single i).isTransverse
    have e : (D.single i).isArc = fun _ => true := funext fun _ => hi
    rw [e] at h
    exact h
  injOn := fun s hs t ht e => by
    have hin : ∀ u ∈ Ioo (0 : ℝ) 1, u ∈ innerDomain ((D.single i).isArc (0 : Fin 1)) :=
      fun u hu => by
        rw [show (D.single i).isArc (0 : Fin 1) = true from hi]
        exact hu
    obtain ⟨-, k, rfl⟩ := hD (0 : Fin 1) (0 : Fin 1) s (hin s hs) t (hin t ht) e
    have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.1, ht.2]
    have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hs.2, ht.1]
    rw [Int.cast_lt] at h1 h2
    obtain rfl : k = 0 := by omega
    simp

/-- The class of a curve of a diagram is that of the simple arc. -/
theorem mk_diagram_ofSingle (D : CurveDiagram S) (i : Fin D.numCurves) (hi : D.isArc i = true)
    (hD : (D.single i).IsCrossingless) :
    ClassicalSkeinAlgebra.mk (ofSingle D i hi hD).diagram = ClassicalSkeinAlgebra.mk (D.single i) :=
  ClassicalSkeinAlgebra.mk_eq_of_image_eq <| by
    show ⋃ _ : Fin 1, D.curve i '' paramDomain true =
      ⋃ _ : Fin 1, D.curve i '' paramDomain (D.isArc i)
    rw [hi]

section Comp

variable {r : Bool} {w : ℝ → ℝ} (hw : IsParamChange true r w)

variable (A) in
/-- A simple arc run through with another parameter. -/
def comp : SimpleArc S where
  curve t := A.curve (w t)
  isTransverse := isTransverseMulticurve_comp A.isTransverse fun _ => hw
  injOn := fun _ hs _ ht e => hw.injOn (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht)
    (A.injOn (hw.mapsTo_innerDomain hs) (hw.mapsTo_innerDomain ht) e)

include hw in
/-- A change of parameter maps the unit interval onto itself. -/
theorem image_paramChange : w '' Icc 0 1 = Icc 0 1 := by
  refine Subset.antisymm (image_subset_iff.2 hw.mapsTo_paramDomain) ?_
  have hc : ContinuousOn w (Icc 0 1) := hw.contDiffOn.continuousOn
  have e0 := hw.apply_endParam rfl false
  have e1 := hw.apply_endParam rfl true
  cases r
  · have h := intermediate_value_Icc zero_le_one hc
    simp only [endParam, cond_false, cond_true, Bool.xor_false] at e0 e1
    rwa [e0, e1] at h
  · have h := intermediate_value_Icc' zero_le_one hc
    simp only [endParam, cond_false, cond_true, Bool.xor_true, Bool.not_false, Bool.not_true]
      at e0 e1
    rwa [e0, e1] at h

/-- The points of the arc do not change. -/
theorem image_diagram_comp : (A.comp hw).diagram.image = A.diagram.image := by
  rw [image_diagram, image_diagram]
  show (A.curve ∘ w) '' Icc 0 1 = _
  rw [image_comp, image_paramChange hw]

/-- The class of the arc does not change. -/
theorem mk_diagram_comp :
    ClassicalSkeinAlgebra.mk (A.comp hw).diagram = ClassicalSkeinAlgebra.mk A.diagram :=
  ClassicalSkeinAlgebra.mk_eq_of_image_eq (image_diagram_comp hw)

end Comp

variable (A) in
/-- A simple arc run backwards. -/
def reverse : SimpleArc S := A.comp (isParamChange_turn true true)

@[simp] theorem reverse_curve (t : ℝ) : A.reverse.curve t = A.curve (1 - t) := rfl

section Move

variable {Ξ : ℝ → S.carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier} (hΞ : IsMotion Ξ)

variable (A) in
/-- A simple arc carried along by a motion. -/
def move : SimpleArc S where
  curve := Ξ 1 ∘ A.curve
  isTransverse := Transport.isTransverseMulticurve_comp (Ξ 1) (hΞ.image_marked 1) A.isTransverse
  injOn := (Ξ 1).injective.comp_injOn A.injOn

/-- **A motion carries a simple arc to an isotopic one.** -/
theorem isIsotopic_move : A.diagram.IsIsotopic (A.move hΞ).diagram :=
  .rel _ _ ⟨fun _ s t => Ξ s (A.curve t),
    ⟨fun _ => hΞ.contMDiff.comp_contMDiffOn (contMDiffOn_fst.prodMk
        (A.contMDiffOn.comp contMDiffOn_snd fun _ hp => hp.2)),
      fun s => Transport.isTransverseMulticurve_comp (Ξ s) (hΞ.image_marked s) A.isTransverse,
      fun _ _ _ => hΞ.zero _⟩, rfl⟩

end Move

end SimpleArc

end Published2.Links.ArcIsotopy

end
