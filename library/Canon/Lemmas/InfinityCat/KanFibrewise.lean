import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Lifting along a fibrewise homotopy equivalence of Kan fibrations

Let `pA : EA ⟶ BA` and `pB : EB ⟶ BB` be Kan fibrations, and let `ΦE`, `ΦB` be a map from the
first to the second that has an inverse `ΨE`, `ΨB` up to homotopies that are compatible with
the fibrations.  Then `ΦE` induces a surjection on the path components of the homotopy fibres:
a vertex `b₀` of `EB` whose image is joined by an edge `β` to the image under `ΦB` of a vertex
`a` of `BA` is joined, by an edge over `β`, to the image under `ΦE` of a vertex over `a`
(`InfinityCat.exists_lift_of_fibrewise_homotopyEquiv`).

The homotopies enter only through their values: an edge from each vertex to its image under the
composite, and, on the base `BB`, a square for each edge, cut into two triangles.
-/

universe u

open CategoryTheory SSet Simplicial HomotopicalAlgebra SSet.modelCategoryQuillen

namespace InfinityCat

/-- A Kan fibration has the path lifting property: an edge of the base whose origin is the
image of a vertex lifts to an edge with this vertex as its origin. -/
theorem exists_edge_of_fibration {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] (c : E _⦋0⦌)
    (w : B _⦋1⦌) (hw : B.δ 1 w = p.app _ c) :
    ∃ W : E _⦋1⦌, E.δ 1 W = c ∧ p.app _ W = w := by
  let f : ∀ (j : Fin 2) (_ : j ≠ 0), Δ[0] ⟶ E := fun _ _ => yonedaEquiv.symm c
  have hf : horn.IsCompatible f := trivial
  obtain ⟨φ, hφ, hφp⟩ := hf.exists_lift p (yonedaEquiv.symm w) (by
    intro j hj
    obtain rfl : j = 1 := by
      fin_cases j
      · exact absurd rfl hj
      · rfl
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, hw]
    exact (yonedaEquiv_symm_comp _ _))
  refine ⟨yonedaEquiv φ, ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, hφ 1 (by decide)]
    exact Equiv.apply_symm_apply _ _
  · rw [← yonedaEquiv_comp, hφp, Equiv.apply_symm_apply]

/-- A Kan fibration has the horn filling property in dimension two, over a given `2`-simplex
of the base: two edges, given as the faces other than the face of index `i` of a family of
three edges, that agree on their common vertex and lie over the corresponding faces of the
`2`-simplex are faces of a `2`-simplex over it. -/
theorem exists_two_simplex_of_fibration {E B : SSet.{u}} (p : E ⟶ B) [Fibration p] (i : Fin 3)
    (g : Fin 3 → E _⦋1⦌)
    (hg : ∀ (j k : Fin 3) (_ : j ≠ i) (_ : k ≠ i) (hjk : j < k),
      E.δ (k.pred (Fin.ne_zero_of_lt hjk)) (g j) =
        E.δ (j.castPred (Fin.ne_last_of_lt hjk)) (g k))
    (T : B _⦋2⦌) (hT : ∀ j, j ≠ i → B.δ j T = p.app _ (g j)) :
    ∃ R : E _⦋2⦌, (∀ j, j ≠ i → E.δ j R = g j) ∧ p.app _ R = T := by
  let f : ∀ (j : Fin 3) (_ : j ≠ i), Δ[1] ⟶ E := fun j _ => yonedaEquiv.symm (g j)
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    change stdSimplex.δ _ ≫ yonedaEquiv.symm (g j) = stdSimplex.δ _ ≫ yonedaEquiv.symm (g k)
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm,
      hg j k hj hk hjk]
  obtain ⟨φ, hφ, hφp⟩ := hf.exists_lift p (yonedaEquiv.symm T) (by
    intro j hj
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, hT j hj]
    exact (yonedaEquiv_symm_comp _ _))
  refine ⟨yonedaEquiv φ, fun j hj => ?_, ?_⟩
  · rw [← stdSimplex.yonedaEquiv_δ_comp, hφ j hj]
    exact Equiv.apply_symm_apply _ _
  · rw [← yonedaEquiv_comp, hφp, Equiv.apply_symm_apply]

/-- A Kan complex has the horn filling property in dimension two for the horn `Λ[2, 2]`: two
edges with the same end are the faces opposite to the vertices `1` and `0` of a
`2`-simplex. -/
theorem exists_two_simplex_of_kanComplex {X : SSet.{u}} [KanComplex X] (e₁ e₀ : X _⦋1⦌)
    (h : X.δ 0 e₁ = X.δ 0 e₀) : ∃ R : X _⦋2⦌, X.δ 1 R = e₁ ∧ X.δ 0 R = e₀ := by
  let g : Fin 3 → X _⦋1⦌ := ![e₀, e₁, e₁]
  let f : ∀ (j : Fin 3) (_ : j ≠ 2), Δ[1] ⟶ X := fun j _ => yonedaEquiv.symm (g j)
  have hf : horn.IsCompatible f := by
    rw [horn.isCompatible_iff]
    intro j k hj hk hjk
    change stdSimplex.δ _ ≫ yonedaEquiv.symm (g j) = stdSimplex.δ _ ≫ yonedaEquiv.symm (g k)
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, stdSimplex.δ_comp_yonedaEquiv_symm]
    fin_cases j <;> fin_cases k <;>
      first
        | exact absurd rfl hj
        | exact absurd rfl hk
        | exact absurd hjk (by decide)
        | skip
    exact congrArg _ h.symm
  obtain ⟨φ, hφ⟩ := hf.exists_lift_of_kanComplex
  have key : ∀ (j : Fin 3) (hj : j ≠ 2), X.δ j (yonedaEquiv φ) = g j := by
    intro j hj
    rw [← stdSimplex.yonedaEquiv_δ_comp, hφ j hj]
    exact Equiv.apply_symm_apply _ _
  exact ⟨yonedaEquiv φ, key 1 (by decide), key 0 (by decide)⟩

/-- Horn filling for `Λ[2, 1]` along a Kan fibration: two composable edges over the faces
opposite to the vertices `2` and `0` of a `2`-simplex of the base are the corresponding faces
of a `2`-simplex over it. -/
theorem exists_two_simplex_of_fibration_inner {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    (e₂ e₀ : E _⦋1⦌) (h : E.δ 0 e₂ = E.δ 1 e₀) (T : B _⦋2⦌) (h₂ : B.δ 2 T = p.app _ e₂)
    (h₀ : B.δ 0 T = p.app _ e₀) :
    ∃ R : E _⦋2⦌, E.δ 2 R = e₂ ∧ E.δ 0 R = e₀ ∧ p.app _ R = T := by
  obtain ⟨R, hR, hRp⟩ := exists_two_simplex_of_fibration p 1 ![e₀, e₀, e₂] (by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;>
      first
        | exact absurd rfl hj
        | exact absurd rfl hk
        | exact absurd hjk (by decide)
        | skip
    exact h.symm) T (by
    intro j hj
    fin_cases j
    · exact h₀
    · exact absurd rfl hj
    · exact h₂)
  exact ⟨R, hR 2 (by decide), hR 0 (by decide), hRp⟩

/-- Horn filling for `Λ[2, 2]` along a Kan fibration: two edges with the same end over the
faces opposite to the vertices `1` and `0` of a `2`-simplex of the base are the corresponding
faces of a `2`-simplex over it. -/
theorem exists_two_simplex_of_fibration_outer {E B : SSet.{u}} (p : E ⟶ B) [Fibration p]
    (e₁ e₀ : E _⦋1⦌) (h : E.δ 0 e₁ = E.δ 0 e₀) (T : B _⦋2⦌) (h₁ : B.δ 1 T = p.app _ e₁)
    (h₀ : B.δ 0 T = p.app _ e₀) :
    ∃ R : E _⦋2⦌, E.δ 1 R = e₁ ∧ E.δ 0 R = e₀ ∧ p.app _ R = T := by
  obtain ⟨R, hR, hRp⟩ := exists_two_simplex_of_fibration p 2 ![e₀, e₁, e₁] (by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;>
      first
        | exact absurd rfl hj
        | exact absurd rfl hk
        | exact absurd hjk (by decide)
        | skip
    exact h.symm) T (by
    intro j hj
    fin_cases j
    · exact h₀
    · exact h₁
    · exact absurd rfl hj)
  exact ⟨R, hR 1 (by decide), hR 0 (by decide), hRp⟩

/-- In a `2`-simplex, the origin of the first edge is the origin of the long edge. -/
theorem δ_one_comp_δ_two {X : SSet.{u}} (x : X _⦋2⦌) : X.δ 1 (X.δ 2 x) = X.δ 1 (X.δ 1 x) :=
  δ_comp_δ_apply (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl x

/-- In a `2`-simplex, the end of the first edge is the origin of the last edge. -/
theorem δ_zero_comp_δ_two {X : SSet.{u}} (x : X _⦋2⦌) : X.δ 0 (X.δ 2 x) = X.δ 1 (X.δ 0 x) :=
  δ_comp_δ_apply (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide) x

/-- In a `2`-simplex, the end of the long edge is the end of the last edge. -/
theorem δ_zero_comp_δ_one {X : SSet.{u}} (x : X _⦋2⦌) : X.δ 0 (X.δ 1 x) = X.δ 0 (X.δ 0 x) :=
  δ_comp_δ_apply (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl x

/-- Let `pA : EA ⟶ BA` and `pB : EB ⟶ BB` be Kan fibrations, with `BA` a Kan complex, and let
`(ΦE, ΦB)` and `(ΨE, ΨB)` be maps between them in the two directions.  Suppose given

* for every vertex `a` of `BA` an edge `ηB a` from `a` to `ΨB (ΦB a)`, and for every vertex `y`
  of `EA` an edge `ηE y` from `y` to `ΨE (ΦE y)` that lies over `ηB (pA y)`;
* for every vertex `u` of `EB` an edge `κE u` from `u` to `ΦE (ΨE u)` that lies over an edge
  `κB (pB u)` depending only on the image of `u`, and for every edge `h` of `BB` a square with
  sides `h`, `κB` of its two ends and `ΦB (ΨB h)`, cut into two triangles `T₁` and `T₂` along
  its diagonal.

Then for a vertex `a` of `BA`, a vertex `b₀` of `EB` and an edge `β` of `BB` from the image of
`b₀` to `ΦB a`, there are a vertex `y` of `EA` over `a` and an edge of `EB` over `β` from `b₀`
to `ΦE y`. -/
theorem exists_lift_of_fibrewise_homotopyEquiv {EA BA EB BB : SSet.{u}}
    (pA : EA ⟶ BA) (pB : EB ⟶ BB) [Fibration pA] [Fibration pB] [KanComplex BA]
    (ΦE : EA ⟶ EB) (ΦB : BA ⟶ BB) (hΦ : ΦE ≫ pB = pA ≫ ΦB)
    (ΨE : EB ⟶ EA) (ΨB : BB ⟶ BA) (hΨ : ΨE ≫ pA = pB ≫ ΨB)
    (ηB : BA _⦋0⦌ → BA _⦋1⦌) (hηB₁ : ∀ a, BA.δ 1 (ηB a) = a)
    (hηB₀ : ∀ a, BA.δ 0 (ηB a) = ΨB.app _ (ΦB.app _ a))
    (ηE : EA _⦋0⦌ → EA _⦋1⦌) (hηE₁ : ∀ y, EA.δ 1 (ηE y) = y)
    (hηE₀ : ∀ y, EA.δ 0 (ηE y) = ΨE.app _ (ΦE.app _ y))
    (hη : ∀ y, pA.app _ (ηE y) = ηB (pA.app _ y))
    (κE : EB _⦋0⦌ → EB _⦋1⦌) (hκE₁ : ∀ u, EB.δ 1 (κE u) = u)
    (hκE₀ : ∀ u, EB.δ 0 (κE u) = ΦE.app _ (ΨE.app _ u))
    (κB : BB _⦋0⦌ → BB _⦋1⦌) (hκ : ∀ u, pB.app _ (κE u) = κB (pB.app _ u))
    (hsq : ∀ h : BB _⦋1⦌, ∃ T₁ T₂ : BB _⦋2⦌, BB.δ 2 T₁ = κB (BB.δ 1 h) ∧
      BB.δ 0 T₁ = ΦB.app _ (ΨB.app _ h) ∧ BB.δ 1 T₁ = BB.δ 1 T₂ ∧ BB.δ 2 T₂ = h ∧
      BB.δ 0 T₂ = κB (BB.δ 0 h))
    (a : BA _⦋0⦌) (b₀ : EB _⦋0⦌) (β : BB _⦋1⦌) (hβ₁ : BB.δ 1 β = pB.app _ b₀)
    (hβ₀ : BB.δ 0 β = ΦB.app _ a) :
    ∃ (y : EA _⦋0⦌) (b : EB _⦋1⦌), pA.app _ y = a ∧ EB.δ 1 b = b₀ ∧ EB.δ 0 b = ΦE.app _ y ∧
      pB.app _ b = β := by
  have cΦ : ∀ (d : SimplexCategoryᵒᵖ) (x : EA.obj d),
      pB.app d (ΦE.app d x) = ΦB.app d (pA.app d x) :=
    fun d x => congrArg (fun φ : EA ⟶ BB => φ.app d x) hΦ
  have cΨ : ∀ (d : SimplexCategoryᵒᵖ) (x : EB.obj d),
      pA.app d (ΨE.app d x) = ΨB.app d (pB.app d x) :=
    fun d x => congrArg (fun φ : EB ⟶ BA => φ.app d x) hΨ
  -- the triangle in the base of the first fibration
  obtain ⟨S₀, hS01, hS00⟩ := exists_two_simplex_of_kanComplex (ΨB.app _ β) (ηB a)
    ((δ_naturality_apply ΨB 0 β).symm.trans ((congrArg _ hβ₀).trans (hηB₀ a).symm))
  have hw1 : BA.δ 1 (BA.δ 2 S₀) = pA.app _ (ΨE.app _ b₀) := by
    rw [δ_one_comp_δ_two, hS01, ← δ_naturality_apply, hβ₁, cΨ]
  have hw0 : BA.δ 0 (BA.δ 2 S₀) = a := by
    rw [δ_zero_comp_δ_two, hS00, hηB₁]
  obtain ⟨W, hW1, hWp⟩ := exists_edge_of_fibration pA (ΨE.app _ b₀) (BA.δ 2 S₀) hw1
  have hy : pA.app _ (EA.δ 0 W) = a := by
    rw [δ_naturality_apply, hWp, hw0]
  obtain ⟨S₁, hS12, hS10, hS1p⟩ := exists_two_simplex_of_fibration_inner pA W
    (ηE (EA.δ 0 W)) (hηE₁ _).symm S₀ hWp.symm (by rw [hS00, hη, hy])
  have hc1 : EA.δ 1 (EA.δ 1 S₁) = ΨE.app _ b₀ := by
    rw [← δ_one_comp_δ_two, hS12, hW1]
  have hc0 : EA.δ 0 (EA.δ 1 S₁) = ΨE.app _ (ΦE.app _ (EA.δ 0 W)) := by
    rw [δ_zero_comp_δ_one, hS10, hηE₀]
  have hcp : pA.app _ (EA.δ 1 S₁) = ΨB.app _ β := by
    rw [δ_naturality_apply, hS1p, hS01]
  -- the square in the base of the second fibration
  obtain ⟨T₁, T₂, t₁, t₂, t₃, t₄, t₅⟩ := hsq β
  obtain ⟨R₁, hR12, hR10, hR1p⟩ := exists_two_simplex_of_fibration_inner pB (κE b₀)
    (ΦE.app _ (EA.δ 1 S₁))
    ((hκE₀ b₀).trans ((congrArg _ hc1.symm).trans (δ_naturality_apply ΦE 1 _)))
    T₁ (by rw [t₁, hβ₁, hκ]) (by rw [t₂, cΦ, hcp])
  have hd1 : EB.δ 1 (EB.δ 1 R₁) = b₀ := by
    rw [← δ_one_comp_δ_two, hR12, hκE₁]
  have hd0 : EB.δ 0 (EB.δ 1 R₁) = ΦE.app _ (ΨE.app _ (ΦE.app _ (EA.δ 0 W))) := by
    rw [δ_zero_comp_δ_one, hR10, ← δ_naturality_apply, hc0]
  have hdp : pB.app _ (EB.δ 1 R₁) = BB.δ 1 T₂ := by
    rw [δ_naturality_apply, hR1p, t₃]
  obtain ⟨R₂, hR21, hR20, hR2p⟩ := exists_two_simplex_of_fibration_outer pB (EB.δ 1 R₁)
    (κE (ΦE.app _ (EA.δ 0 W))) (hd0.trans (hκE₀ _).symm) T₂ hdp.symm
    (by rw [t₅, hβ₀, hκ, cΦ, hy])
  refine ⟨EA.δ 0 W, EB.δ 2 R₂, hy, ?_, ?_, ?_⟩
  · rw [δ_one_comp_δ_two, hR21, hd1]
  · rw [δ_zero_comp_δ_two, hR20, hκE₁]
  · rw [δ_naturality_apply, hR2p, t₄]

end InfinityCat
