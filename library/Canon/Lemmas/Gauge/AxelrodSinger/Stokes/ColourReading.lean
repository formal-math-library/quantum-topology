/-
The form of a graph with parameter in the coordinates of a piece.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.ColourForms
import Canon.Lemmas.Gauge.GraphForm
import Canon.Lemmas.Manifold3.KKT.Stokes.GlobalSum

/-!
# The form of a graph in a piece

For an invariant inner product and an equivariant family the form of a graph with parameter does
not see the points chosen in the fibres, so at the configurations of a piece it may be read in one
section over the piece, and it is then the combination of the products of the coloured edges.
Its slices are the forms of the graph of the kernels at the values of the parameter.

## Main results

* `Gauge.AxelrodSinger.graphParameterForm_apply_congr`
* `Gauge.AxelrodSinger.isColouredReading_graphParameterForm`
* `Gauge.AxelrodSinger.densityOf_graphParameterForm`

This file contains lemmas and auxiliary definitions only.
-/

open MulOpposite Set Module Manifold Jacobi Jacobi.PointClusters
open scoped Manifold ContDiff
open Manifold3.KKT (familyModel edgeForm edgeForm_apply edgeProduct pieceBox pieceMap twoFormBilin
  twoFormBilin_apply IsColouredReading tupleTangent densityOf)

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle G M} {B : LinearMap.BilinForm ℝ E}
  {Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {m : ℕ} {D : Jacobi.Diagram (Fin m) Empty} {b : Basis (Fin (finrank ℝ E)) ℝ E}
  {q q' : M → P.E}

omit [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The tensor of the vertices does not see one adjoint at each vertex. -/
theorem vertexTensor_adjoint (hinv : IsInvariantUnderAdjointAction I G B) (a : Fin m → G)
    (u : Fin m × Fin 3 → E) :
    (vertexTensor I G m B fun s => LieGroup.adjoint I G (a s.1) (u s)) =
      vertexTensor I G m B u := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  show ∏ v : Fin m, B _ (modelBracket I G _ _) = ∏ v : Fin m, B _ (modelBracket I G _ _)
  refine Finset.prod_congr rfl fun v _ => ?_
  have h : modelBracket (E := E) I G (LieGroup.adjoint I G (a v) (u (v, 1)))
      (LieGroup.adjoint I G (a v) (u (v, 2))) =
        LieGroup.adjoint I G (a v) (modelBracket (E := E) I G (u (v, 1)) (u (v, 2))) :=
    (LieGroup.adjoint_lie I (a v) (u (v, 1)) (u (v, 2))).symm
  exact (congrArg (B _) h).trans (hinv _ _ _)

variable (Ω D) in
/-- The components on the vectors `v` of an edge as a bilinear form of the colours. -/
def colourPairing (q : M → P.E) (t : ℝ) (x : Fin m → M) (σ : Equiv.Perm (Fin m × Fin 3))
    (v : Fin m × Fin 3 → ℝ × (Fin m → E3)) (h : Fin m × Fin 3) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  (Ω t (q (x h.1)) (q (x (D.slotPair h).1))
    ![((v (σ h)).1, (v (σ h)).2 h.1, (v (σ h)).2 (D.slotPair h).1),
      ((v (σ (D.slotPair h))).1, (v (σ (D.slotPair h))).2 h.1,
        (v (σ (D.slotPair h))).2 (D.slotPair h).1)]).toLinearMap₁₂

omit [IsManifold (𝓡 3) ∞ M] [FiniteDimensional ℝ E] in
/-- The component of an edge on two vectors. -/
theorem colourSlotForm_apply {κ : Type*} (e : κ → E) (c : Fin m × Fin 3 → κ) (t : ℝ)
    (x : Fin m → M) (h : Fin m × Fin 3) (u w : ℝ × (Fin m → E3)) :
    colourSlotForm Ω e D q c t x h u w = Ω t (q (x h.1)) (q (x (D.slotPair h).1))
      ![(u.1, u.2 h.1, u.2 (D.slotPair h).1), (w.1, w.2 h.1, w.2 (D.slotPair h).1)]
      (e (c h)) (e (c (D.slotPair h))) := by
  rw [colourSlotForm]
  show twoFormBilin _ u w = _
  rw [twoFormBilin_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine (congrArg (fun p => Ω t (q (x h.1)) (q (x (D.slotPair h).1)) p (e (c h))
    (e (c (D.slotPair h)))) (funext fun i => ?_))
  fin_cases i <;> rfl

omit [IsManifold (𝓡 3) ∞ M] [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- The form of the graph on vectors is the sum over the colourings. -/
theorem graphParameterForm_apply (t : ℝ) (x : Fin m → M)
    (v : Fin m × Fin 3 → ℝ × (Fin m → E3)) :
    graphParameterForm Ω D I B b q t x v = ∑ c : Fin m × Fin 3 → Fin (finrank ℝ E),
      colouringWeight (G := G) D I B b c * edgeForm (slotPair_involutive D) (mem_tailSlots_iff D)
        (colourSlotForm Ω (⇑b) D q c t x) v :=
  let ev : ((ℝ × (Fin m → E3)) [⋀^Fin m × Fin 3]→ₗ[ℝ] ℝ) →+ ℝ :=
    { toFun := fun A => A v
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_sum ev _ _

omit [IsManifold (𝓡 3) ∞ M] in
/-- The form of the graph as a contraction of the tensor of the vertices with the products of
the components, permutation by permutation. -/
theorem graphParameterForm_eq_contraction (t : ℝ) (x : Fin m → M)
    (v : Fin m × Fin 3 → ℝ × (Fin m → E3)) :
    graphParameterForm Ω D I B b q t x v = ((2 : ℝ) ^ D.tailSlots.card)⁻¹ *
      ∑ σ : Equiv.Perm (Fin m × Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ c : Fin m × Fin 3 → Fin (finrank ℝ E), (vertexTensor I G m B fun s => b (c s)) *
          edgeProduct (slotPair_involutive D) (mem_tailSlots_iff D) (colourPairing Ω D q t x σ v)
            fun s => b (c s) := by
  rw [graphParameterForm_apply]
  simp only [edgeForm_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun c _ => ?_
  simp only [colouringWeight, colourSlotForm_apply]
  show _ * _ * (_ * ∏ h ∈ D.tailSlots, _) = _ * (_ * ((∏ u : Fin m, _) * ∏ h ∈ D.tailSlots, _))
  exact (mul_assoc _ _ _).trans (congrArg (HMul.hMul _) (mul_left_comm _ _ _))

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The form of a graph does not see the points chosen in the fibres.** -/
theorem graphParameterForm_apply_congr (hB : ∀ x y, B x y = B y x)
    (hinv : IsInvariantUnderAdjointAction I G B)
    (hΩ : ∀ (t : ℝ) (a a' : G) (p p' : P.E) (v : Fin 2 → ℝ × E3 × E3) (ξ ζ : E),
      Ω t (op a • p) (op a' • p') v ξ ζ =
        Ω t p p' v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G a' ζ))
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) {x : Fin m → M}
    (hproj : ∀ i, P.proj (q' (x i)) = P.proj (q (x i))) (t : ℝ) :
    graphParameterForm Ω D I B b q' t x = graphParameterForm Ω D I B b q t x := by
  choose a ha using fun i => P.exists_smul_eq (p := q (x i)) (q := q' (x i)) (hproj i).symm
  ext v
  let e' : Fin m × Fin 3 → Fin (finrank ℝ E) → E := fun s i => LieGroup.adjoint I G (a s.1) (b i)
  have he' : ∀ s i j, B (e' s i) (e' s j) = if i = j then 1 else 0 := fun s i j =>
    (hinv _ _ _).trans (hb i j)
  rw [graphParameterForm_eq_contraction, graphParameterForm_eq_contraction]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_)
    (sum_orthonormal_change (e := e') (e' := fun _ => ⇑b)
      (fun s => sum_smul_eq_of_orthonormal (he' s) (Fintype.card_fin _))
      (fun _ => sum_smul_eq_of_orthonormal hb (Fintype.card_fin _)) (fun _ => hb) hB _ _)
  rw [← vertexTensor_adjoint hinv a fun s => b (c s)]
  refine congrArg (HMul.hMul _) (Finset.prod_congr rfl fun h _ => ?_)
  show Ω t (q' (x h.1)) (q' (x (D.slotPair h).1)) _ _ _ = _
  rw [← ha h.1, ← ha (D.slotPair h).1]
  exact hΩ _ _ _ _ _ _ _ _

/-- **In a piece the form of a graph is read in the coloured edges.** -/
theorem isColouredReading_graphParameterForm (hB : ∀ x y, B x y = B y x)
    (hinv : IsInvariantUnderAdjointAction I G B)
    (hΩ : ∀ (t : ℝ) (a a' : G) (p p' : P.E) (v : Fin 2 → ℝ × E3 × E3) (ξ ζ : E),
      Ω t (op a • p) (op a' • p') v ξ ζ =
        Ω t p p' v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G a' ζ))
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) (hq : ∀ y, P.proj (q y) = y)
    {o : Manifold.Orientation (𝓡 3) M} {f₀ : E3 → M} {r ε : ℝ} {z : Fin m → M}
    (he : IsEndParametrisation o f₀) (hr : r ≤ 1) (hε : IsRadius f₀ r z ε) {s : M → P.E}
    (hs : ∀ w ∈ pieceBox f₀ z ε, ∀ i, P.proj (s (pieceMap f₀ z w i)) = pieceMap f₀ z w i) :
    IsColouredReading (slotPair_involutive D) (mem_tailSlots_iff D)
      (graphParameterForm Ω D I B b q) f₀ z ε (colouringWeight (G := G) D I B b)
      (pieceColourForms Ω (⇑b) D s f₀ z) := by
  intro t w hw v
  rw [← graphParameterForm_apply_congr (q := q) (q' := s) hB hinv hΩ hb
      (fun i => (hs w hw i).trans (hq _).symm) t,
    graphParameterForm_apply]
  refine Finset.sum_congr rfl fun c _ => congrArg (HMul.hMul _) ?_
  refine Manifold3.KKT.edgeForm_congr _ _ fun h _ i j => ?_
  have hball := Manifold3.KKT.mem_closedBall_of_mem_pieceBox hw
  have hd : ∀ a : Fin m, MDifferentiableAt 𝓘(ℝ, Fin m → E3) (𝓡 3)
      (fun x : Fin m → E3 => pieceMap f₀ z x a) w := fun a =>
    ((Manifold3.KKT.contMDiffAt_placeMap_ball he hr hε a (hball a)).comp w
      (contDiff_apply ℝ E3 a).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  rw [colourSlotForm_apply, Manifold3.KKT.formsAt_apply, pieceColourForms, Manifold3.KKT.pieceForms,
    twoFormBilin_apply]
  unfold Manifold3.KKT.familyPull Manifold.pullback
  erw [Manifold3.KKT.mfderiv_parameterPair (w := ((t, w) : ℝ × (Fin m → E3))) (hd h.1)
    (hd (D.slotPair h).1)]
  refine congrArg (fun p => Ω t (s (pieceMap f₀ z w h.1)) (s (pieceMap f₀ z w (D.slotPair h).1)) p
    (b (c h)) (b (c (D.slotPair h)))) (funext fun k => ?_)
  fin_cases k <;>
    exact Prod.ext rfl (Prod.ext (Manifold3.KKT.mfderiv_pieceMap_apply he hr hε hball h.1 _).symm
      (Manifold3.KKT.mfderiv_pieceMap_apply he hr hε hball (D.slotPair h).1 _).symm)

omit [IsManifold (𝓡 3) ∞ M] [FiniteDimensional ℝ E] in
/-- **The slices are the forms of the graph at the values of the parameter.** -/
theorem densityOf_graphParameterForm (t : ℝ) (x : Fin m → M) (u : Fin m × Fin 3 → E3) :
    densityOf (graphParameterForm Ω D I B b q) t x u =
      graphForm I D B b (familySlice Ω t) q x fun a s => Jacobi.Diagram.slotVector s u a := by
  have hv : ∀ (a : Fin m × Fin 3) (i : Fin m),
      (Pi.single a.1 (u a) : Fin m → E3) i = Jacobi.Diagram.slotVector i u a := fun a i => by
    by_cases h : a.1 = i
    · subst h; simp [Jacobi.Diagram.slotVector]
    · simp [Jacobi.Diagram.slotVector, h]
  rw [densityOf, graphParameterForm_apply, graphForm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [colouringWeight, edgeForm_apply,
    Jacobi.Diagram.edgeWedge, mul_assoc, mul_left_comm]
  refine congrArg (HMul.hMul _) (congrArg (HMul.hMul _) (Finset.sum_congr rfl fun σ _ =>
    congrArg (HMul.hMul _)
    (Finset.prod_congr rfl fun h _ => ?_)))
  rw [colourSlotForm_apply]
  simp only [hv, kernelComponent, familySlice]
  refine congrArg (fun p => Ω t (q (x h.1)) (q (x (D.slotPair h).1)) p (b (c h))
    (b (c (D.slotPair h)))) (funext fun k => ?_)
  fin_cases k <;> rfl

end Gauge.AxelrodSinger

end
