/-
The generators of Queffelec and Rose are those of Cautis and Lauda.
-/
import Canon.Lemmas.FoamCategories.CautisLauda.GeneralLinear
import Canon.Lemmas.FoamCategories.Foamation.Matrices

/-!
# The generators of the categorified quantum group of `gl_m`

Queffelec and Rose take the generators of `U_Q(sl_m)` from Cautis and Lauda.

* `FoamCat.CautisLauda.exists_isIsomorphism_sourceGenerator`: the isomorphism of
  `FoamCat.CategorifiedGl` with the sum over `N` of copies of `U_Q(sl_m)` takes
  `FurtherTheory.Foamation.sourceGenerator` to the generating diagram of the same shape.
-/

universe w

open CategoryTheory Bicategory PresentedBicategory KacMoody QuantumGroup FurtherTheory Foamation

noncomputable section

namespace FoamCat.CautisLauda

variable {k : Type w} [CommRing k] {m : ℕ}

/-- The unit in the diagram of a generator of Queffelec and Rose cancels the scalar with which the
generating diagram is redrawn. -/
theorem map_sourceDiagram {a : Fin m → ℤ} {b : Fin (m - 1) → ℤ}
    {θ : GlCell k m →ₐ[k]
      PreCell k (Letter (Fin (m - 1))) (Piece (Fin (m - 1)) × (Fin (m - 1) → ℤ))}
    (hθ : ∀ i j, ∀ x ∈ [(Gen.dot i a, Piece.dotE i, (1 : kˣ)), (Gen.cross i j a, .crossE i j, 1),
      (Gen.unit i a, .cupFE i, 1), (Gen.counit i a, .capEF i, 1),
      (Gen.lunit i a, .cupEF i, glBubble k m a i),
      (Gen.lcounit i a, .capFE i, (glBubble k m a i)⁻¹)],
        θ (FreeAlgebra.ι k ([], x.1, [])) = x.2.2 • FreeAlgebra.ι k ([], (x.2.1, b), []))
    {g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ))}
    (hg : g.reg leftReg = a) :
    θ (sourceDiagram k g) = FreeAlgebra.ι k ([], ((ofGen g).1, b), []) := by
  subst hg
  rw [sourceDiagram, map_smul]
  simp only [List.forall_mem_cons] at hθ
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩
  · exact (congrArg _ (hθ i i).1).trans (by simp [sourceScalar, ofGen])
  · exact (congrArg _ (hθ i j).2.1).trans (by simp [sourceScalar, ofGen])
  · exact (congrArg _ (hθ i i).2.2.1).trans (by simp [sourceScalar, ofGen])
  · exact (congrArg _ (hθ i i).2.2.2.1).trans (by simp [sourceScalar, ofGen])
  · exact (congrArg _ (hθ i i).2.2.2.2.1).trans
      ((smul_smul _ _ _).trans (by simp [sourceScalar, ofGen, Gen.reg, leftReg]))
  · exact (congrArg _ (hθ i i).2.2.2.2.2.1).trans
      ((smul_smul _ _ _).trans (by simp [sourceScalar, ofGen, Gen.reg, leftReg]))

/-- The 2-morphism `sourceGenerator k g` is the class of its diagram when the shifts differ by the
degree of the generator. -/
theorem exists_sourceGenerator_eq_cell
    (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ))) (mu : Fin m → ℤ)
    (hd : wordAct (act (glRoot m)) (g.dom leftDom) (g.reg leftReg) = mu)
    (hc : wordAct (act (glRoot m)) (g.cod leftCod) (g.reg leftReg) = mu) (s t : ℤ)
    (hst : s - t = glDegree m g) (i j) :
    ∃ h, (sourceGenerator k g mu hd hc s t i j).1 =
      cell ((glWord k _ _ mu hd s).X i).1 ((glWord k _ _ mu hc t).X j).1 (sourceDiagram k g) h := by
  have hm : sourceDiagram k g ∈ glCells k (g.reg leftReg) (g.dom leftDom) (g.cod leftCod) :=
    Submodule.smul_mem _ _ (ι_mem_cells
      ⟨rfl, hd.trans hc.symm, by simp, isDiag_nil_iff.2 (by simp)⟩)
  have hh : sourceDiagram k g ∈ PreCell.homogeneousPart k (glDegree m) (s - t) := by
    rw [hst]
    exact Submodule.smul_mem _ _ (ι_mem_homogeneousPart
      (([] : List (Letter (Fin (m - 1)))), g, ([] : List (Letter (Fin (m - 1))))))
  exact ⟨hm, glMatrix_oneSum_apply (a := glWeight k (g.reg leftReg)) (b := glWeight k mu)
    (f := glHom k (g.dom leftDom) _ mu hd) (g := glHom k (g.cod leftCod) _ mu hc) hm hh i j⟩

variable (k m) in
/-- **The generators of Queffelec and Rose are those of `U_Q(sl_m)`.** The isomorphism of the
categorified quantum group of `gl_m` with the sum over `N` of copies of the 2-category `U_Q(sl_m)`
of Cautis and Lauda is the identity on tuples, words and shifts, and it takes the 2-morphism
`sourceGenerator k g` to their generating diagram of the same shape, with coefficient one. -/
theorem exists_isIsomorphism_sourceGenerator :
    ∃ (Φ : StrictPseudofunctor (CategorifiedGl k m) (FormalSums (Shifted (Copies
        (fun a : Fin m → ℤ => ∑ i, a i) fun a => (mk fun i => (ReductiveDatum.gl m).coroot i a :
          CautisLauda.Diagrams k (fun j i => (glCartan m).cartan i j)
            (Pi.evalAddMonoidHom fun _ => ℤ) (glScalar k m))))))
      (e : ∀ {a b} (f : a ⟶ b), (Φ.map f).ι ≃ f.ι),
    Φ.IsIsomorphism ∧ (∀ a, Φ.obj (glWeight k a) = FormalSums.of ⟨⟨a⟩⟩) ∧
      (∀ {a b} (f : a ⟶ b) i, ((Φ.map f).X i).hom.hom.1 = (f.X (e f i)).hom.1 ∧
        ((Φ.map f).X i).shift = (f.X (e f i)).shift) ∧
      ∀ g mu hd hc s t, s - t = glDegree m g → ∀ i j, ∃ h,
        (Φ.map₂ (sourceGenerator k g mu hd hc s t) i j).1 = cell ((Φ.map _).X i).hom.hom
          ((Φ.map _).X j).hom.hom (FreeAlgebra.ι k ([], ((ofGen g).1, fun i =>
            (ReductiveDatum.gl m).coroot i (g.reg leftReg)), [])) h := by
  refine Exists.imp (fun Φ => Exists.imp fun e => fun H => ?_) (exists_isIsomorphism_copies k m)
  refine Exists.elim H fun θ H => ⟨H.1, H.2.1, H.2.2.1, fun g mu hd hc s t hst i j => ?_⟩
  refine Exists.elim (exists_sourceGenerator_eq_cell g mu hd hc s t hst (e _ i) (e _ j))
    fun h h' => ?_
  have hθ : θ (glWeight k (g.reg leftReg)) (sourceDiagram k g) = FreeAlgebra.ι k
      ([], ((ofGen g).1, fun i => (ReductiveDatum.gl m).coroot i (g.reg leftReg)), []) :=
    map_sourceDiagram (H.2.2.2.2.2 _ _ fun _ => rfl) rfl
  refine Exists.elim (H.2.2.2.2.1 (sourceGenerator k g mu hd hc s t) i j _ h h')
    fun h₁ h₂ => ⟨hθ ▸ h₁, h₂.trans ?_⟩
  congr 1

end FoamCat.CautisLauda
