/-
The images of diagrams under a foamation are their foams.
-/
import Canon.Lemmas.FoamCategories.Foamation.GeneratorDegrees
import Canon.Lemmas.FoamCategories.Foamation.Images

/-!
# The images of diagrams are their foams

A foamation is fixed on the generators, hence on all diagrams: the image of a homogeneous
combination of diagrams is its foam.

* `FoamCat.isImage_of_not_bounded`: at an unbounded word the zero foam is an image.
* `FoamCat.isImage_diagramFoam`: the foam of a combination of diagrams is its image.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {k : Type u} [CommRing k] {n m : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)} {ι : FoamationIso Φ}
  {lam mu : Fin m → ℤ} {x y : List (Letter (Fin (m - 1)))} {γ : GlCell k m}

/-- A ladder through an unbounded weight leads nowhere from the image of its weight. -/
theorem IsCoherent.not_leadsTo (hι : IsCoherent ι) {w : List (Letter (Fin (m - 1)))}
    (h : ¬ WordBounded n w lam) :
    ¬ LeadsTo (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) (rungWord n w lam) := by
  rw [LeadsTo, hι.obj_weight, hι.obj_weight, eraseObject_foamObj]
  intro hl
  exact hl.2 (hl.1.symm.trans (wordAct_rungWord_of_not h))

/-- The erased image of a weight. -/
theorem IsCoherent.eraseObject_obj (hι : IsCoherent ι) :
    eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k lam)))) =
      weightLabels n lam := by
  rw [hι.obj_weight, eraseObject_foamObj]

/-- At an unbounded word every combination has the image zero. -/
theorem isImage_of_not_bounded (hι : IsCoherent ι) (hx : wordAct (act (glRoot m)) x lam = mu)
    (hy : wordAct (act (glRoot m)) y lam = mu)
    (h : ¬ WordBounded n x lam ∨ ¬ WordBounded n y lam) (s s' : ℤ) :
    IsImage ι lam mu x y hx hy s s' γ 0 := by
  refine ⟨zero_mem _, zero_mem _, matrix_ext_of_index fun p q => ?_⟩
  rcases h with h | h
  · exact absurd (leadsTo_of_index p) (hι.not_leadsTo h)
  · exact absurd (leadsTo_of_index q) (hι.not_leadsTo h)

/-- The foam of a layer is its image. -/
theorem isImage_diagramFoam_layer (hι : IsCoherent ι) {p q : List (Letter (Fin (m - 1)))}
    {g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ))}
    (hreg : g.reg leftReg = wordAct (act (glRoot m)) q lam)
    (hx : wordAct (act (glRoot m)) (p ++ g.dom leftDom ++ q) lam = mu)
    (hy : wordAct (act (glRoot m)) (p ++ g.cod leftCod ++ q) lam = mu) {s s' : ℤ}
    (hs : s - s' = glDegree m g) :
    IsImage ι lam mu _ _ hx hy s s' (FreeAlgebra.ι k (p, g, q))
      (diagramFoam n k lam (FreeAlgebra.ι k (p, g, q))) := by
  rw [diagramFoam_ι]
  split_ifs with h
  swap
  · refine isImage_of_not_bounded hι hx hy ?_ s s'
    rcases not_and_or.1 h with h' | h'
    · exact Or.inl fun hb => h' ((Translation.good_append _ _).1
        (show WordBounded n (p ++ (g.dom leftDom ++ q)) lam by rwa [← List.append_assoc])).1
    · exact Or.inr fun hb => h' ((Translation.good_append _ _).1
        (show WordBounded n (p ++ (g.cod leftCod ++ q)) lam by rwa [← List.append_assoc])).1
  obtain ⟨hq, hd⟩ := (Translation.good_append _ _).1 h.1
  obtain ⟨-, hc⟩ := (Translation.good_append _ _).1 h.2
  rw [← hreg] at hd hc
  let nu := g.reg leftReg
  let nu₁ := wordAct (act (glRoot m)) (g.dom leftDom) nu
  have hC : wordAct (act (glRoot m)) (g.cod leftCod) nu = nu₁ := (wordAct_dom_eq_cod g nu).symm
  have hσd : generatorFoam k g ∈ PreCell.homogeneousPart k FoamGen.degree (s - s') :=
    hs ▸ (isDeg_foamationImage g hd hc).mem
  have h₀ : IsImage ι nu nu₁ _ _ rfl hC s s' (FreeAlgebra.ι k ([], g, [])) (generatorFoam k g) :=
    isImage_gen hι rfl rfl rfl
      (by rw [imageCells, hι.eraseObject_obj]; exact foamationImage_mem g hd hc) hσd rfl
  have hg : FreeAlgebra.ι k ([], g, []) ∈ glCells k nu (g.dom leftDom) (g.cod leftCod) :=
    ι_mem_cells ⟨rfl, hC.symm, by simp, by simp [isDiag_nil_iff]⟩
  have hgd : FreeAlgebra.ι k ([], g, []) ∈ PreCell.homogeneousPart k (glDegree m) (s - s') :=
    hs ▸ ι_mem_homogeneousPart (gdeg := glDegree m)
      (([], g, []) : Layer (Letter (Fin (m - 1))) _)
  have h₁ := h₀.whiskLeft hι hreg.symm hg hgd (t := 0)
  rw [if_pos (by
    rw [hι.eraseObject_obj, hι.eraseObject_obj, wordAct_rungWord_of_bounded hq]
    exact congrArg (weightLabels n) hreg.symm)] at h₁
  have hg₁ : whisk k [] q (FreeAlgebra.ι k ([], g, [])) ∈
      glCells k lam (g.dom leftDom ++ q) (g.cod leftCod ++ q) :=
    whisk_right_mem_cells q hreg.symm hg
  have hgd₁ : whisk k [] q (FreeAlgebra.ι k ([], g, [])) ∈
      PreCell.homogeneousPart k (glDegree m) (0 + s - (0 + s')) := by
    simpa using whisk_mem_homogeneousPart [] q hgd
  have hP : wordAct (act (glRoot m)) p nu₁ = mu := by
    simp only [nu₁, nu, ← hx, hreg, List.append_assoc, wordAct_append]
  have h₂ := h₁.whiskRight hι hP hg₁ hgd₁ (t := 0)
  simp only [zero_add, add_zero, whisk_ι, List.nil_append, List.append_nil, whisk_whisk] at h₂
  rw [show wordAct (act (glRoot m)) (g.dom leftDom ++ q) lam = nu₁ by
    simp only [nu₁, nu, hreg, wordAct_append]]
  simpa only [List.append_assoc] using h₂

/-- **The foam of a homogeneous combination of diagrams is its image.** -/
theorem isImage_diagramFoam (hι : IsCoherent ι) (hx : wordAct (act (glRoot m)) x lam = mu)
    (hy : wordAct (act (glRoot m)) y lam = mu) (hγ : γ ∈ glCells k lam x y) {s s' : ℤ}
    (hd : γ ∈ PreCell.homogeneousPart k (glDegree m) (s - s')) :
    IsImage ι lam mu x y hx hy s s' γ (diagramFoam n k lam γ) := by
  suffices key : IsImage ι lam mu x y hx hy s s' (proj k (glDegree m) (s - s') γ)
      (diagramFoam n k lam (proj k (glDegree m) (s - s') γ)) ∧
      proj k (glDegree m) (s - s') γ ∈ glCells k lam x y ∧
      proj k (glDegree m) (s - s') γ ∈ PreCell.homogeneousPart k (glDegree m) (s - s') by
    rw [proj_of_mem hd, if_pos rfl] at key
    exact key.1
  refine ⟨?_, proj_mem_cells _ hγ _, proj_mem_homogeneousPart hγ _⟩
  clear hd
  induction hγ using Submodule.span_induction with
  | mem γ hγ =>
    obtain ⟨d, hd, rfl⟩ := hγ
    rw [proj_of_mem (prod_mem_homogeneousPart d)]
    split_ifs with h
    swap
    · simpa using isImage_zero hι hx hy s s'
    induction d generalizing x s with
    | nil =>
      obtain rfl : x = y := hd
      obtain rfl : s = s' := by simpa [sub_eq_zero] using h
      simpa using isImage_one ι hx s
    | cons l d ih =>
      obtain ⟨p, g, q⟩ := l
      obtain ⟨hreg, hdc, rfl, hd⟩ := hd
      dsimp only at hreg hdc hd h ⊢
      have hz : wordAct (act (glRoot m)) (p ++ g.cod leftCod ++ q) lam = mu :=
        hd.wordAct_eq.trans hy
      rw [layersDeg_cons] at h
      rw [List.map_cons, List.prod_cons, map_mul]
      refine (isImage_diagramFoam_layer hι hreg hx hz (s' := s - glDegree m g) (by ring)).mul
        (ih hz hd (s := s - glDegree m g) (by linarith)) ?_ ?_ (prod_mem_cells hd) ?_
      · exact ι_mem_cells ⟨hreg, hdc, rfl, by simp [isDiag_nil_iff]⟩
      · rw [sub_sub_cancel]
        exact ι_mem_homogeneousPart (gdeg := glDegree m) (p, g, q)
      · rw [show s - glDegree m g - s' = layersDeg (glDegree m) d by linarith]
        exact prod_mem_homogeneousPart d
  | zero => simpa using isImage_zero hι hx hy s s'
  | add γ δ hγ hδ ih ih' =>
    rw [map_add, map_add]
    simpa using ih.smul_add hι 1 ih' (proj_mem_cells _ hγ _) (proj_mem_homogeneousPart hγ _)
      (proj_mem_cells _ hδ _) (proj_mem_homogeneousPart hδ _)
  | smul r γ hγ ih =>
    rw [map_smul, map_smul]
    simpa using ih.smul_add hι r (isImage_zero hι hx hy s s') (proj_mem_cells _ hγ _)
      (proj_mem_homogeneousPart hγ _) (zero_mem _) (zero_mem _)

end FoamCat

end
