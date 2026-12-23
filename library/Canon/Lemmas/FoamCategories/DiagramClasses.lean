/-
The 2-morphisms of categorified quantum groups as classes of diagrams.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.SkewHoweUniqueness
import Canon.Lemmas.FoamCategories.Foamation.Matrices

/-!
# Diagrams modulo relations

In the categorified quantum groups of `gl_m` and `sl_m` the 2-morphisms between two words in `E_i`
and `F_i` are the combinations of diagrams modulo the relations.  Those from `x 1_λ{s}` to
`y 1_λ{t}` are given by the combinations of degree `s - t`.

## Main results

* `PresentedBicategory.exists_linearMap_cell`: 2-morphisms of a 2-category given by a presentation.
* `FoamCat.exists_linearMap_glDiagram`, `FoamCat.Sl2.SlDiagrams.exists_linearMap_diagram`: the
  2-morphisms between words.
* `FoamCat.exists_eq_glMatrix`, `FoamCat.glMatrix_eq_glMatrix_iff`: those between shifted words for
  `gl_m`.
* `FoamCat.exists_iso_biproduct_glWord`: the 1-morphisms are the direct sums of shifted words.
* `FoamCat.Sl2.UdotSl.exists_eq_diagram`, `FoamCat.Sl2.UdotSl.diagram_eq_diagram_iff`: the same for
  `sl_m`.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup

noncomputable section

namespace PresentedBicategory

variable {X L G k : Type*} [CommRing k] {act : L → X → X} {reg : G → X} {dom cod : G → List L}
  {R : X → List L → List L → Set (PreCell k L G)} {a b : PresentedBicategory k act reg dom cod R}

/-- The 2-morphisms between two words are the combinations of diagrams modulo the relations. -/
theorem exists_linearMap_cell (f g : a ⟶ b) :
    ∃ q : cells k act reg dom cod a.as f.1 g.1 →ₗ[k] (f ⟶ g), Function.Surjective q ∧
      (∀ γ, q γ = cell f g γ γ.2) ∧
      ∀ γ, q γ = 0 ↔ (γ : PreCell k L G) ∈ ideal k act reg dom cod R a.as f.1 g.1 := by
  refine ⟨⟨⟨fun γ => cell f g γ γ.2, fun γ δ => cell_add γ.2 δ.2⟩, fun r γ => cell_smul r γ.2⟩,
    fun η => ?_, fun _ => rfl, fun γ => ?_⟩
  · obtain ⟨γ, hγ, h⟩ := exists_cell η
    exact ⟨⟨γ, hγ⟩, h.symm⟩
  · have h := cell_eq_cell_iff (f := f) (g := g) (hm := γ.2) (hn := zero_mem _)
    rwa [sub_zero, cell_zero] at h

end PresentedBicategory

namespace FoamCat

section GeneralLinear

variable {k : Type u} [CommRing k] {m : ℕ}

/-- The combinations of diagrams between two words that vanish by the relations of the categorified
quantum group of `gl_m`. -/
abbrev glRelations (k : Type u) [CommRing k] {m : ℕ} (lam : Fin m → ℤ)
    (x y : List (Letter (Fin (m - 1)))) : Submodule k (GlCell k m) :=
  ideal k (act (glRoot m)) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
    (fun lam x y => coreRel k (glRoot m) (glQ k m) lam x y ∪
      extendedRel k (glRoot m) (ReductiveDatum.gl m).coroot (glBubble k m) lam x y) lam x y

/-- The 2-morphisms between two words are the combinations of diagrams modulo the relations. -/
theorem exists_linearMap_glDiagram {a b : CategorifiedGl.Diagrams k m} (f g : a ⟶ b) :
    ∃ q : glCells k a.as f.1 g.1 →ₗ[k] (f ⟶ g), Function.Surjective q ∧
      (∀ γ, q γ = glDiagram f g γ) ∧
      ∀ γ, q γ = 0 ↔ (γ : GlCell k m) ∈ glRelations k a.as f.1 g.1 :=
  Exists.imp (fun _ h => ⟨h.1, fun γ => (h.2.1 γ).trans (dif_pos γ.2).symm, h.2.2⟩)
    (exists_linearMap_cell f g)

variable {lam mu : Fin m → ℤ} {x y : List (Letter (Fin (m - 1)))}
  (hx : wordAct (act (glRoot m)) x lam = mu) (hy : wordAct (act (glRoot m)) y lam = mu)
  {s t : ℤ} {γ δ : GlCell k m}

/-- Every 2-morphism from `x 1_λ{s}` to `y 1_λ{t}` is a combination of diagrams of degree
`s - t`. -/
theorem exists_eq_glMatrix (η : glWord k x lam mu hx s ⟶ glWord k y lam mu hy t) :
    ∃ γ ∈ glCells k lam x y, γ ∈ PreCell.homogeneousPart k (glDegree m) (s - t) ∧
      η = glMatrix γ _ _ := by
  obtain ⟨γ, hγ, hd, h⟩ := Hom₂.mem_degree_iff.1 (η PUnit.unit PUnit.unit).2
  exact ⟨γ, hγ, hd, Mat_.hom_ext _ _ fun i j => Subtype.ext
    (h.symm.trans (glMatrix_glWord_apply hx hy hγ hd i j).symm)⟩

/-- Two combinations of diagrams of degree `s - t` give the same 2-morphism from `x 1_λ{s}` to
`y 1_λ{t}` exactly when they differ by the relations. -/
theorem glMatrix_eq_glMatrix_iff (hγ : γ ∈ glCells k lam x y)
    (hγd : γ ∈ PreCell.homogeneousPart k (glDegree m) (s - t)) (hδ : δ ∈ glCells k lam x y)
    (hδd : δ ∈ PreCell.homogeneousPart k (glDegree m) (s - t)) :
    glMatrix γ (glWord k x lam mu hx s) (glWord k y lam mu hy t) = glMatrix δ _ _ ↔
      γ - δ ∈ glRelations k lam x y := by
  have e {γ} (hγ : γ ∈ glCells k lam x y)
      (hd : γ ∈ PreCell.homogeneousPart k (glDegree m) (s - t)) :=
    glMatrix_glWord_apply hx hy hγ hd
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (cell_eq_cell_iff (f := glHom k x lam mu hx)
    (g := glHom k y lam mu hy) (hm := hγ) (hn := hδ))
  · exact (e hγ hγd PUnit.unit PUnit.unit).symm.trans
      ((congrArg (fun η => (η PUnit.unit PUnit.unit).1) h).trans (e hδ hδd _ _))
  · exact Mat_.hom_ext _ _ fun i j => Subtype.ext
      ((e hγ hγd i j).trans (h.trans (e hδ hδd i j).symm))

open Limits in
/-- Every 1-morphism from `λ` to `μ` is a finite direct sum of 1-morphisms `w 1_λ{t}`. -/
theorem exists_iso_biproduct_glWord (F : glWeight k lam ⟶ glWeight k mu) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → List (Letter (Fin (m - 1)))) (t : ι → ℤ)
      (h : ∀ p, wordAct (act (glRoot m)) (w p) lam = mu),
      Nonempty (F ≅ ⨁ fun p => glWord k (w p) lam mu (h p) (t p)) :=
  ⟨F.ι, F.fintype, fun p => (F.X p).1.1, fun p => (F.X p).2, fun p => (F.X p).1.2,
    ⟨Mat_.isoBiproductEmbedding F⟩⟩

end GeneralLinear

namespace Sl2

open FurtherTheory.SkewHowe

variable {m : ℕ}

/-- The combinations of diagrams between two words that vanish by the relations of the categorified
quantum group of `sl_m`. -/
abbrev slRelations (lam : Fin (m - 1) → ℤ) (x y : List (Letter (Fin (m - 1)))) :
    Submodule ℤ (SlCell m) :=
  ideal ℤ (act (slRoot m)) (KacMoody.Gen.reg leftReg) (KacMoody.Gen.dom leftDom)
    (KacMoody.Gen.cod leftCod) (fun lam x y => coreRel ℤ (slRoot m) (slQ ℤ m) lam x y ∪
      extendedRel ℤ (slRoot m) (slCoroot m) (slBubble ℤ m) lam x y) lam x y

/-- The 2-morphisms between two words are the combinations of diagrams modulo the relations. -/
theorem SlDiagrams.exists_linearMap_diagram {a b : SlDiagrams ℤ m} (f g : a ⟶ b) :
    ∃ q : uCells a.as f.1 g.1 →ₗ[ℤ] (f ⟶ g), Function.Surjective q ∧
      (∀ γ, q γ = SlDiagrams.diagram f g γ) ∧
      ∀ γ, q γ = 0 ↔ (γ : SlCell m) ∈ slRelations a.as f.1 g.1 :=
  Exists.imp (fun _ h => ⟨h.1, fun γ => (h.2.1 γ).trans (dif_pos γ.2).symm, h.2.2⟩)
    (exists_linearMap_cell f g)

variable {lam mu : Fin (m - 1) → ℤ} {x y : List (Letter (Fin (m - 1)))}
  (hx : wordAct (act (slRoot m)) x lam = mu) (hy : wordAct (act (slRoot m)) y lam = mu)
  {s t : ℤ} {γ δ : SlCell m}

/-- Every 2-morphism from `x 1_λ{s}` to `y 1_λ{t}` is a combination of diagrams of degree
`s - t`. -/
theorem UdotSl.exists_eq_diagram (η : UdotSl.word x lam mu hx s ⟶ UdotSl.word y lam mu hy t) :
    ∃ γ ∈ uCells lam x y, γ ∈ PreCell.homogeneousPart ℤ (uDeg m) (s - t) ∧
      η = UdotSl.diagram γ _ _ :=
  Exists.imp (fun _ h => ⟨h.1, h.2.1, eq_of_rep h.2.2 (rep_wordDiagram h.1 h.2.1)⟩)
    (exists_rep_word η)

/-- Two combinations of diagrams of degree `s - t` give the same 2-morphism from `x 1_λ{s}` to
`y 1_λ{t}` exactly when they differ by the relations. -/
theorem UdotSl.diagram_eq_diagram_iff (hγ : γ ∈ uCells lam x y)
    (hγd : γ ∈ PreCell.homogeneousPart ℤ (uDeg m) (s - t)) (hδ : δ ∈ uCells lam x y)
    (hδd : δ ∈ PreCell.homogeneousPart ℤ (uDeg m) (s - t)) :
    UdotSl.diagram γ (UdotSl.word x lam mu hx s) (UdotSl.word y lam mu hy t) =
      UdotSl.diagram δ _ _ ↔ γ - δ ∈ slRelations lam x y := by
  obtain ⟨h₁, e₁⟩ := rep_wordDiagram (hx := hx) (hy := hy) hγ hγd PUnit.unit PUnit.unit
  obtain ⟨h₂, e₂⟩ := rep_wordDiagram (hx := hx) (hy := hy) hδ hδd PUnit.unit PUnit.unit
  refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (cell_eq_cell_iff (hm := h₁) (hn := h₂))
  · exact e₁.symm.trans ((congrArg (fun η => (η.f PUnit.unit PUnit.unit).1) h).trans e₂)
  · exact Idempotents.Karoubi.hom_ext _ _
      (Mat_.hom_ext _ _ fun _ _ => Subtype.ext (e₁.trans (h.trans e₂.symm)))

end Sl2

end FoamCat
