/-
The relations of Cautis and Lauda in the categorified quantum group of `gl_m`.
-/
import Canon.Lemmas.FoamCategories.CautisLauda.GeneralLinear

/-!
# The relations of Cautis and Lauda in the categorified quantum group of `gl_m`

Every diagram of Cautis and Lauda stands for a 2-morphism of `FoamCat.CategorifiedGl.Diagrams`. In
the presentation of the library bubbles of degree zero are the signs `FoamCat.glBubble`, crossings
are cyclic, and mixed double crossings are identities. With the cups and caps of Cautis and Lauda
these relations take the form that the sources give them, with the scalars `t i j` of
`FoamCat.glScalar`.

* `FoamCat.CategorifiedGl.ofCautisLauda`: the 2-morphism of a combination of diagrams.
* `FoamCat.CategorifiedGl.cautisLauda_pieces`: the dots, crossings, cups and caps.
* `FoamCat.CategorifiedGl.cautisLauda_bubbles`: bubbles of degree zero are identities.
* `FoamCat.CategorifiedGl.cautisLauda_cyclic`: crossings are cyclic up to `t i j`.
* `FoamCat.CategorifiedGl.cautisLauda_mixed`: mixed double crossings are `t j i`.
-/

universe w

open CategoryTheory Bicategory PresentedBicategory KacMoody QuantumGroup

noncomputable section

namespace FoamCat.CategorifiedGl

open CautisLauda

variable {k : Type w} [CommRing k] {m : ℕ}

/-- The 2-morphism of `CategorifiedGl.Diagrams k m` that a combination `γ` of diagrams of Cautis and
Lauda stands for: their cup from `1` to `E_i F_i` is `η'` divided by `glBubble`, their cap from
`F_i E_i` to `1` is `ε'` times `glBubble`, and the other pieces are those of the library. -/
def ofCautisLauda {a b : CategorifiedGl.Diagrams k m} (f g : a ⟶ b)
    (γ : PreCell k (Letter (Fin (m - 1))) (Piece (Fin (m - 1)) × (Fin m → ℤ))) : f ⟶ g :=
  Presented.cellOf f g
    (subst (undraw (ReductiveDatum.gl m).root (glScalar k m) (glBubble k m)) γ)

/-- The piece `p` of a diagram over the weight `a`, with the strands `u` on its left and the strands
`v` on its right. -/
abbrev piece (a : CategorifiedGl.Diagrams k m) (u : List (Letter (Fin (m - 1))))
    (p : Piece (Fin (m - 1))) (v : List (Letter (Fin (m - 1)))) :
    PreCell k (Letter (Fin (m - 1))) (Piece (Fin (m - 1)) × (Fin m → ℤ)) :=
  layer k (ReductiveDatum.gl m).root a.as u p v

section

/-- The class of a multiple of a combination of diagrams. -/
theorem cellOf_smul {I X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
    {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ} [Fact (IsBubbleCompatible α h Q c)]
    {a b : U k α h Q c} {f g : a ⟶ b} (r : kˣ) {γ : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    {hγ : γ ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as f.1 g.1}
    {η : f ⟶ g} (hη : η = cell f g γ hγ) : Presented.cellOf f g (r • γ) = r • η := by
  subst hη
  exact Presented.cellOf_eq_cell (Submodule.smul_mem _ (r : k) hγ)

/-- A piece is read between its two words. -/
theorem undraw_mem_cells (x : Piece (Fin (m - 1)) × (Fin m → ℤ)) :
    undraw (ReductiveDatum.gl m).root (glScalar k m) (glBubble k m) x ∈
      cells k (act (ReductiveDatum.gl m).root) (Gen.reg leftReg) (Gen.dom leftDom)
        (Gen.cod leftCod) x.2 x.1.dom x.1.cod :=
  subst_mem_cells (Checks.CautisLauda.scaled_mem_cells _) (back_mem_cells x)

variable {a b : CategorifiedGl.Diagrams k m} {f g : a ⟶ b}
  {γ δ : PreCell k (Letter (Fin (m - 1))) (Piece (Fin (m - 1)) × (Fin m → ℤ))}

/-- Multiples of a combination of diagrams stand for the multiples of its 2-morphism. -/
theorem ofCautisLauda_smul (r : k) (hγ : γ ∈ cells k (act (ReductiveDatum.gl m).root) Prod.snd
      (fun g => g.1.dom) (fun g => g.1.cod) a.as f.1 g.1) :
    ofCautisLauda f g (r • γ) = r • ofCautisLauda f g γ := by
  refine (Presented.cellOf_eq_cell
    (subst_mem_cells undraw_mem_cells (Submodule.smul_mem _ r hγ))).trans (Eq.trans ?_ (congrArg
      (r • ·) (Presented.cellOf_eq_cell (subst_mem_cells undraw_mem_cells hγ)).symm))
  exact cell_congr (map_smul _ r γ)

/-- The combination zero stands for the 2-morphism zero. -/
theorem ofCautisLauda_zero : ofCautisLauda f g 0 = 0 :=
  (Presented.cellOf_eq_cell (subst_mem_cells undraw_mem_cells (zero_mem _))).trans
    (cell_eq_zero_iff.2 (by rw [map_zero]; exact zero_mem _))

/-- The strands without pieces stand for the identity. -/
theorem ofCautisLauda_one : ofCautisLauda f f 1 = 𝟙 f :=
  (Presented.cellOf_eq_cell (subst_mem_cells undraw_mem_cells (one_mem_cells _ _))).trans
    (cell_congr (map_one _))

/-- The relations of Cautis and Lauda between diagrams from the word `x` to the word `y` are
equations between 2-morphisms. -/
theorem ofCautisLauda_eq {x y : List (Letter (Fin (m - 1)))}
    (hγ : γ ∈ cells k (act (ReductiveDatum.gl m).root) Prod.snd (fun g => g.1.dom)
      (fun g => g.1.cod) a.as x y)
    (hδ : δ ∈ cells k (act (ReductiveDatum.gl m).root) Prod.snd (fun g => g.1.dom)
      (fun g => g.1.cod) a.as x y)
    (h : Rel k (ReductiveDatum.gl m).root (ReductiveDatum.gl m).coroot (glScalar k m) a.as x y γ δ)
    (hf : f.1 = x) (hg : g.1 = y) : ofCautisLauda f g γ = ofCautisLauda f g δ := by
  subst hf hg
  refine (Presented.cellOf_eq_cell (subst_mem_cells undraw_mem_cells hγ)).trans
    ((cell_eq_cell_iff.2 ?_).trans
      (Presented.cellOf_eq_cell (subst_mem_cells undraw_mem_cells hδ)).symm)
  rw [← map_sub]
  exact subst_undraw_mem fits_gl (fun i j hij => by
    rw [(ReductiveDatum.gl m).coroot_root]
    exact coeff_glQ k hij) a.as f.1 g.1 _ ⟨_, _, h, rfl⟩ (sub_mem hγ hδ)

end

/-- **The pieces of the diagrams of Cautis and Lauda.** Dots, crossings and the cup and cap of the
first duality are those of the library; in the second duality the cup is divided and the cap is
multiplied by the sign `glBubble`. -/
theorem cautisLauda_pieces (a : Fin m → ℤ) (i j : Fin (m - 1)) :
    ofCautisLauda _ _ (piece (mk a) [] (.dotE i) []) = U.dot k _ _ _ _ i a ∧
    ofCautisLauda _ _ (piece (mk a) [] (.crossE i j) []) = U.cross k _ _ _ _ i j a ∧
    ofCautisLauda _ _ (piece (mk a) [] (.cupFE i) []) = U.unit k _ _ _ _ i a ∧
    ofCautisLauda _ _ (piece (mk a) [] (.capEF i) []) = U.counit k _ _ _ _ i a ∧
    ofCautisLauda _ _ (piece (mk a) [] (.cupEF i) []) =
      (glBubble k m a i)⁻¹ • U.lunit k _ _ _ _ i a ∧
    ofCautisLauda _ _ (piece (mk a) [] (.capFE i) []) =
      glBubble k m a i • U.lcounit k _ _ _ _ i a := by
  have h0 : ∀ p, subst (undraw (ReductiveDatum.gl m).root (glScalar k m) (glBubble k m))
      (piece (mk a) [] p []) = rescale (fun g => (bubbleScale (glBubble k m) 1 g)⁻¹)
        (back (ReductiveDatum.gl m).root (glScalar k m) (p, a)) := fun p => by
    simp [layer, undraw, Checks.CautisLauda.subst_scaled]
  refine ⟨congrArg _ ((h0 _).trans ?_), congrArg _ ((h0 _).trans ?_), congrArg _ ((h0 _).trans ?_),
    congrArg _ ((h0 _).trans ?_), ?_, ?_⟩
  · simp [back, bubbleScale, gen, Gen.dot]
  · simp [back, bubbleScale, gen, Gen.cross]
  · simp [back, bubbleScale, gen, Gen.unit]
  · simp [back, bubbleScale, gen, Gen.counit]
  · refine (congrArg _ ((h0 _).trans ?_)).trans
      (cellOf_smul (glBubble k m a i)⁻¹ (U.lunit_eq_cell k _ _ _ _ i a))
    simp [back, bubbleScale, gen, Gen.lunit, Gen.extra, Units.smul_def]
  · refine (congrArg _ ((h0 _).trans ?_)).trans
      (cellOf_smul (glBubble k m a i) (U.lcounit_eq_cell k _ _ _ _ i a))
    simp [back, bubbleScale, gen, Gen.lcounit, Gen.extra, Units.smul_def]

/-- **Bubbles** of negative degree vanish, and bubbles of degree zero are identities. -/
theorem cautisLauda_bubbles (a : CategorifiedGl.Diagrams k m) (i : Fin (m - 1)) (n : ℕ) :
    (n < (ReductiveDatum.gl m).coroot i a.as - 1 →
      ofCautisLauda (𝟙 a) (𝟙 a) (piece a [] (.cupEF i) [] *
        piece a [] (.dotE i) [(-1, i)] ^ n * piece a [] (.capEF i) []) = 0) ∧
    (n = (ReductiveDatum.gl m).coroot i a.as - 1 →
      ofCautisLauda (𝟙 a) (𝟙 a) (piece a [] (.cupEF i) [] *
        piece a [] (.dotE i) [(-1, i)] ^ n * piece a [] (.capEF i) []) = 𝟙 (𝟙 a)) ∧
    (n < -(ReductiveDatum.gl m).coroot i a.as - 1 →
      ofCautisLauda (𝟙 a) (𝟙 a) (piece a [] (.cupFE i) [] *
        piece a [(-1, i)] (.dotE i) [] ^ n * piece a [] (.capFE i) []) = 0) ∧
    (n = -(ReductiveDatum.gl m).coroot i a.as - 1 →
      ofCautisLauda (𝟙 a) (𝟙 a) (piece a [] (.cupFE i) [] *
        piece a [(-1, i)] (.dotE i) [] ^ n * piece a [] (.capFE i) []) = 𝟙 (𝟙 a)) := by
  have h := layer_mem_cells (k := k) (α := (ReductiveDatum.gl m).root) a.as
  have h1 := mul_mem_cells (mul_mem_cells (h [] (.cupEF i) [])
    (pow_mem_cells (h [] (.dotE i) [(-1, i)]) n)) (h [] (.capEF i) [])
  have h2 := mul_mem_cells (mul_mem_cells (h [] (.cupFE i) [])
    (pow_mem_cells (h [(-1, i)] (.dotE i) []) n)) (h [] (.capFE i) [])
  exact ⟨fun hn => (ofCautisLauda_eq h1 (zero_mem _) (.cw_neg i n hn) rfl rfl).trans
      ofCautisLauda_zero,
    fun hn => (ofCautisLauda_eq h1 (one_mem_cells _ _) (.cw_zero i n hn) rfl rfl).trans
      ofCautisLauda_one,
    fun hn => (ofCautisLauda_eq h2 (zero_mem _) (.ccw_neg i n hn) rfl rfl).trans
      ofCautisLauda_zero,
    fun hn => (ofCautisLauda_eq h2 (one_mem_cells _ _) (.ccw_zero i n hn) rfl rfl).trans
      ofCautisLauda_one⟩

/-- **The mixed relation**: strands `E_i` and `F_j` of different colours that cross twice are
`t j i` times the strands without crossings. -/
theorem cautisLauda_mixed {a b : CategorifiedGl.Diagrams k m} {f : a ⟶ b} {i j : Fin (m - 1)}
    (hij : i ≠ j) (hf : f.1 = [(1, i), (-1, j)]) :
    ofCautisLauda f f (piece a [] (.cupFE j) [(1, i), (-1, j)] *
        piece a [(-1, j)] (.crossE j i) [(-1, j)] * piece a [(-1, j), (1, i)] (.capEF j) [] *
        (piece a [(-1, j), (1, i)] (.cupEF j) [] * piece a [(-1, j)] (.crossE i j) [(-1, j)] *
          piece a [] (.capFE j) [(1, i), (-1, j)])) = (glScalar k m j i : k) • 𝟙 f := by
  have h := layer_mem_cells (k := k) (α := (ReductiveDatum.gl m).root) a.as
  have e := mul_mem_cells (mul_mem_cells (mul_mem_cells (h [] (.cupFE j) [(1, i), (-1, j)])
    (h [(-1, j)] (.crossE j i) [(-1, j)])) (h [(-1, j), (1, i)] (.capEF j) []))
    (mul_mem_cells (mul_mem_cells (h [(-1, j), (1, i)] (.cupEF j) [])
      (h [(-1, j)] (.crossE i j) [(-1, j)])) (h [] (.capFE j) [(1, i), (-1, j)]))
  refine (ofCautisLauda_eq e (algebraMap_mem_cells _ _ _) (.mixedEF i j hij) hf hf).trans ?_
  rw [Algebra.algebraMap_eq_smul_one, ofCautisLauda_smul _ (one_mem_cells _ _), ofCautisLauda_one]

/-- **Crossings are cyclic up to the scalars**: the crossing of `E_i` and `E_j` rotated in one
direction and divided by `t i j` is the same crossing rotated in the other direction and divided by
`t j i`. -/
theorem cautisLauda_cyclic {a b : CategorifiedGl.Diagrams k m} {f g : a ⟶ b} {i j : Fin (m - 1)}
    (hf : f.1 = [(-1, i), (-1, j)]) (hg : g.1 = [(-1, j), (-1, i)]) :
    ofCautisLauda f g ((glScalar k m i j)⁻¹ • (piece a [] (.cupFE j) [(-1, i), (-1, j)] *
        piece a [(-1, j)] (.cupFE i) [(1, j), (-1, i), (-1, j)] *
        piece a [(-1, j), (-1, i)] (.crossE i j) [(-1, i), (-1, j)] *
        piece a [(-1, j), (-1, i), (1, j)] (.capEF i) [(-1, j)] *
        piece a [(-1, j), (-1, i)] (.capEF j) [])) =
      ofCautisLauda f g ((glScalar k m j i)⁻¹ • (piece a [(-1, i), (-1, j)] (.cupEF i) [] *
        piece a [(-1, i), (-1, j), (1, i)] (.cupEF j) [(-1, i)] *
        piece a [(-1, i), (-1, j)] (.crossE i j) [(-1, j), (-1, i)] *
        piece a [(-1, i)] (.capFE j) [(1, i), (-1, j), (-1, i)] *
        piece a [] (.capFE i) [(-1, j), (-1, i)])) := by
  have h := layer_mem_cells (k := k) (α := (ReductiveDatum.gl m).root) a.as
  have e := h [] (.crossF i j) []
  refine (ofCautisLauda_eq e (Submodule.smul_mem _ _ (mul_mem_cells (mul_mem_cells (mul_mem_cells
    (mul_mem_cells (h [] (.cupFE j) [(-1, i), (-1, j)])
      (h [(-1, j)] (.cupFE i) [(1, j), (-1, i), (-1, j)]))
      (h [(-1, j), (-1, i)] (.crossE i j) [(-1, i), (-1, j)]))
      (h [(-1, j), (-1, i), (1, j)] (.capEF i) [(-1, j)]))
      (h [(-1, j), (-1, i)] (.capEF j) []))) (.crossF_left i j) hf hg).symm.trans
    (ofCautisLauda_eq e (Submodule.smul_mem _ _ (mul_mem_cells (mul_mem_cells (mul_mem_cells
    (mul_mem_cells (h [(-1, i), (-1, j)] (.cupEF i) [])
      (h [(-1, i), (-1, j), (1, i)] (.cupEF j) [(-1, i)]))
      (h [(-1, i), (-1, j)] (.crossE i j) [(-1, j), (-1, i)]))
      (h [(-1, i)] (.capFE j) [(1, i), (-1, j), (-1, i)]))
      (h [] (.capFE i) [(-1, j), (-1, i)]))) (.crossF_right i j) hf hg)

end FoamCat.CategorifiedGl
