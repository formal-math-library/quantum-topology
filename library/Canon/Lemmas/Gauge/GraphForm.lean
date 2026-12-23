/-
The contraction of the form of a graph does not depend on the choices made.
-/
import Canon.Gauge.LoopContribution
import Canon.Lemmas.Gauge.CurvatureEquivariant
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The form of a trivalent graph as a contraction

`Gauge.graphForm` is the contraction, slot by slot, of the vertex tensor `∏_v B x_v [y_v, z_v]`
with the wedge product of the kernels on the edges, both multilinear in the vectors of the slots.
Such a contraction is the same in all orthonormal frames, one for each slot.

* `Gauge.sum_orthonormal_change`: the contraction of two multilinear forms.
* `Gauge.graphForm_eq_of_orthonormal`: the form does not depend on the orthonormal basis.
* `Gauge.graphForm_eq_of_fibre_change`: for an invariant `B` and an equivariant kernel it does
  not depend on the points chosen in the fibres.
* `Gauge.graphForm_eq_zero_of_selfLoop`: an edge from a vertex to itself with vanishing
  contraction kills the form.
* `Gauge.graphForm_eq_colourWeight_mul`: for a scalar form times `B` it is a weight times the
  density of the scalar form, and the weight is antisymmetric at each vertex.
* `Gauge.sum_structureConstant_ihx`: the Jacobi identity of the structure constants.
-/

open Module MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace Gauge

section Contraction

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {E : Type*} [AddCommGroup E] [Module ℝ E] {B : LinearMap.BilinForm ℝ E}

/-- The contraction of two multilinear forms is the same in two orthonormal frames. -/
theorem sum_orthonormal_change {e e' : ι → κ → E}
    (he : ∀ s x, ∑ i, B x (e s i) • e s i = x) (he' : ∀ s x, ∑ i, B x (e' s i) • e' s i = x)
    (horth : ∀ s i j, B (e' s i) (e' s j) = if i = j then 1 else 0)
    (hB : ∀ x y, B x y = B y x) (Φ Ψ : MultilinearMap ℝ (fun _ : ι => E) ℝ) :
    ∑ c : ι → κ, (Φ fun s => e s (c s)) * Ψ (fun s => e s (c s)) =
      ∑ c : ι → κ, (Φ fun s => e' s (c s)) * Ψ fun s => e' s (c s) := by
  have hexp : ∀ (F : MultilinearMap ℝ (fun _ : ι => E) ℝ) (c : ι → κ),
      F (fun s => e s (c s)) =
        ∑ a : ι → κ, (∏ s, B (e s (c s)) (e' s (a s))) * F fun s => e' s (a s) := fun F c => by
    conv_lhs => rw [show (fun s => e s (c s)) = fun s => ∑ a, B (e s (c s)) (e' s a) • e' s a from
      funext fun s => (he' s _).symm, F.map_sum]
    exact Finset.sum_congr rfl fun a _ => (F.map_smul_univ _ _).trans (smul_eq_mul _ _)
  have hgram : ∀ a a' : ι → κ,
      ∑ c : ι → κ, (∏ s, B (e s (c s)) (e' s (a s))) * ∏ s, B (e s (c s)) (e' s (a' s)) =
        if a = a' then 1 else 0 := fun a a' => by
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun s i => B (e s i) (e' s (a s)) * B (e s i) (e' s (a' s))]
    have h : ∀ s, ∑ i, B (e s i) (e' s (a s)) * B (e s i) (e' s (a' s)) =
        if a s = a' s then 1 else 0 := fun s => by
      conv_rhs => rw [← horth s, ← he s (e' s (a s))]
      rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => by
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hB (e' s (a s))]
    simp only [h, Finset.prod_boole]
    simp [funext_iff]
  calc ∑ c : ι → κ, (Φ fun s => e s (c s)) * Ψ (fun s => e s (c s))
      = ∑ c : ι → κ, ∑ a : ι → κ, ∑ a' : ι → κ,
          ((∏ s, B (e s (c s)) (e' s (a s))) * ∏ s, B (e s (c s)) (e' s (a' s))) *
            ((Φ fun s => e' s (a s)) * Ψ fun s => e' s (a' s)) :=
        Finset.sum_congr rfl fun c _ => by
          rw [hexp Φ c, hexp Ψ c, Finset.sum_mul_sum]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by ring
    _ = ∑ a : ι → κ, ∑ a' : ι → κ, (if a = a' then 1 else 0) *
          ((Φ fun s => e' s (a s)) * Ψ fun s => e' s (a' s)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [← Finset.sum_mul, hgram]
    _ = _ := by simp

/-- An orthonormal family of as many vectors as the dimension gives the coordinates. -/
theorem sum_smul_eq_of_orthonormal [Module.Finite ℝ E] {e : κ → E}
    (h : ∀ i j, B (e i) (e j) = if i = j then 1 else 0)
    (hc : Fintype.card κ = finrank ℝ E) (x : E) : ∑ i, B x (e i) • e i = x := by
  have hli : LinearIndependent ℝ e := Fintype.linearIndependent_iff.2 fun g hg j => by
    have := congrArg (fun y => B y (e j)) hg
    simpa [h] using this
  obtain ⟨g, hg⟩ : ∃ g : κ → ℝ, ∑ i, g i • e i = x :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 (by
      rw [hli.span_eq_top_of_card_eq_finrank' hc]
      trivial)
  conv_rhs => rw [← hg]
  refine Finset.sum_congr rfl fun i _ => congrArg (· • e i) ?_
  rw [← hg]
  simp [h]

end Contraction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle G M} {m : ℕ} {D : Jacobi.Diagram (Fin m) Empty}
  {B : LinearMap.BilinForm ℝ E}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)} {q : M → P.E}

/-- The bracket of the Lie algebra of `G`, on its model space. -/
def modelBracket (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G] [ChartedSpace H G]
    [Group G] (x y : E) : E :=
  let a : GroupLieAlgebra I G := x
  let b : GroupLieAlgebra I G := y
  let z : GroupLieAlgebra I G := ⁅a, b⁆
  z

omit [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
theorem structureConstant_eq (b : Basis (Fin (finrank ℝ E)) ℝ E) (i j k : Fin (finrank ℝ E)) :
    structureConstant I (G := G) B b i j k = B (b i) (modelBracket I G (b j) (b k)) :=
  rfl

variable (I G) in
theorem modelBracket_linear (x x' y : E) (c : ℝ) :
    modelBracket I G (x + x') y = modelBracket I G x y + modelBracket I G x' y ∧
      modelBracket I G (c • x) y = c • modelBracket I G x y ∧
      modelBracket I G y (x + x') = modelBracket I G y x + modelBracket I G y x' ∧
      modelBracket I G y (c • x) = c • modelBracket I G y x ∧
      modelBracket I G x y = -modelBracket I G y x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact ⟨add_lie (L := GroupLieAlgebra I G) (M := GroupLieAlgebra I G) x x' y,
    smul_lie c (show GroupLieAlgebra I G from x) (show GroupLieAlgebra I G from y),
    lie_add (L := GroupLieAlgebra I G) (M := GroupLieAlgebra I G) y x x',
    lie_smul c (show GroupLieAlgebra I G from y) (show GroupLieAlgebra I G from x),
    (lie_skew (show GroupLieAlgebra I G from x) (show GroupLieAlgebra I G from y)).symm⟩

/-- The tensor of the vertices, `∏_v B x_v [y_v, z_v]` on the vectors of the slots. -/
def vertexTensor (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G] [ChartedSpace H G]
    [Group G] [LieGroup I ∞ G] (m : ℕ) (B : LinearMap.BilinForm ℝ E) :
    MultilinearMap ℝ (fun _ : Fin m × Fin 3 => E) ℝ :=
  MultilinearMap.mk' (fun u => ∏ v : Fin m, B (u (v, 0)) (modelBracket I G (u (v, 1)) (u (v, 2))))
    (fun u s x y => by
      have hE : ∀ z, ∏ v ∈ Finset.univ.erase s.1, B (Function.update u s z (v, 0))
          (modelBracket I G (Function.update u s z (v, 1)) (Function.update u s z (v, 2))) =
          ∏ v ∈ Finset.univ.erase s.1, B (u (v, 0)) (modelBracket I G (u (v, 1)) (u (v, 2))) :=
        fun z => Finset.prod_congr rfl fun v hv => by
          simp [Prod.ext_iff, Finset.ne_of_mem_erase hv]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s.1),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ s.1),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ s.1), hE, hE, hE, ← add_mul]
      congr 1
      obtain ⟨v, i⟩ := s
      fin_cases i
      · simp
      · simp [(modelBracket_linear I G x y (u (v, 2)) 1).1]
      · simp [(modelBracket_linear I G x y (u (v, 1)) 1).2.2.1])
    (fun u s c x => by
      have hE : ∀ z, ∏ v ∈ Finset.univ.erase s.1, B (Function.update u s z (v, 0))
          (modelBracket I G (Function.update u s z (v, 1)) (Function.update u s z (v, 2))) =
          ∏ v ∈ Finset.univ.erase s.1, B (u (v, 0)) (modelBracket I G (u (v, 1)) (u (v, 2))) :=
        fun z => Finset.prod_congr rfl fun v hv => by
          simp [Prod.ext_iff, Finset.ne_of_mem_erase hv]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s.1),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ s.1), hE, hE, smul_eq_mul, ← mul_assoc]
      congr 1
      obtain ⟨v, i⟩ := s
      fin_cases i
      · simp
      · simp [(modelBracket_linear I G x x (u (v, 2)) c).2.1]
      · simp [(modelBracket_linear I G x x (u (v, 1)) c).2.2.2.1])

omit [IsManifold (𝓡 3) ∞ M] [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
theorem kernelComponent_apply (ξ ζ : E) (z : M × M)
    (u : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    kernelComponent L q ξ ζ z u = L (q z.1) (q z.2) u ξ ζ :=
  rfl

omit [IsManifold (𝓡 3) ∞ M] [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
theorem kernelComponent_linear (ξ ξ' ζ : E) (c : ℝ) (z : M × M)
    (u : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    kernelComponent L q (ξ + ξ') ζ z u = kernelComponent L q ξ ζ z u + kernelComponent L q ξ' ζ z u ∧
      kernelComponent L q (c • ξ) ζ z u = c * kernelComponent L q ξ ζ z u ∧
      kernelComponent L q ζ (ξ + ξ') z u =
        kernelComponent L q ζ ξ z u + kernelComponent L q ζ ξ' z u ∧
      kernelComponent L q ζ (c • ξ) z u = c * kernelComponent L q ζ ξ z u := by
  simp [kernelComponent_apply]

omit [IsManifold (𝓡 3) ∞ M] [FiniteDimensional ℝ E] [LieGroup I ∞ G] in
/-- One factor of the wedge product singled out by a slot. -/
theorem exists_tail (D : Jacobi.Diagram (Fin m) Empty) (s : Fin m × Fin 3) :
    ∃ h ∈ D.tailSlots, (s = h ∧ s ≠ D.slotPair h ∨ s ≠ h ∧ s = D.slotPair h) ∧
      ∀ h' ∈ D.tailSlots, h' ≠ h → h' ≠ s ∧ D.slotPair h' ≠ s := by
  have hpp : ∀ a, D.slotPair (D.slotPair a) = a := fun a => by
    simp [Jacobi.Diagram.slotPair, D.pair_pair]
  have hne : ∀ a, D.slotPair a ≠ a := fun a ha => by
    refine D.pair_ne (Sum.inl a) ?_
    have := congrArg (Equiv.sumEmpty (Fin m × Fin 3) Empty).symm ha
    simpa [Jacobi.Diagram.slotPair] using this
  have hmem : ∀ a, a ∈ D.tailSlots ↔ toLex a < toLex (D.slotPair a) := fun a => by
    simp [Jacobi.Diagram.tailSlots]
  have hcase : ∀ a, a ∈ D.tailSlots → D.slotPair a ∉ D.tailSlots := fun a ha h => by
    rw [hmem, hpp] at h
    exact lt_asymm ((hmem a).1 ha) h
  rcases lt_trichotomy (toLex s) (toLex (D.slotPair s)) with hs | hs | hs
  · refine ⟨s, (hmem s).2 hs, Or.inl ⟨rfl, (hne s).symm⟩, fun a ha hne' => ⟨hne', fun e => ?_⟩⟩
    exact hcase a ha (e ▸ (hmem s).2 hs)
  · exact absurd (toLex.injective hs) (hne s).symm
  · have hs' : D.slotPair s ∈ D.tailSlots := (hmem _).2 (by rwa [hpp])
    refine ⟨D.slotPair s, hs', Or.inr ⟨(hne s).symm, (hpp s).symm⟩,
      fun a ha hne' => ⟨fun e => ?_, fun e => hne' (by rw [← e, hpp])⟩⟩
    exact hcase a ha (e.symm ▸ hs')

/-- The wedge product over the edges of the components of the kernel along the vectors of the
slots. -/
def edgeTensor (D : Jacobi.Diagram (Fin m) Empty)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (q : M → P.E) (x : Fin m → M) (w : Fin m × Fin 3 → Fin m → EuclideanSpace ℝ (Fin 3)) :
    MultilinearMap ℝ (fun _ : Fin m × Fin 3 => E) ℝ :=
  MultilinearMap.mk' (fun u => D.edgeWedge (fun h => kernelComponent L q (u h) (u (D.slotPair h))) x w)
    (fun u s a b => by
      obtain ⟨h, hh, hs, hothers⟩ := exists_tail D s
      simp only [Jacobi.Diagram.edgeWedge, ← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.mul_prod_erase _ _ hh, ← Finset.mul_prod_erase _ _ hh,
        ← Finset.mul_prod_erase _ _ hh]
      have ho1 : ∀ z, ∀ h' ∈ D.tailSlots.erase h, Function.update u s z h' = u h' := fun z h' h'' =>
        Function.update_of_ne
          (hothers h' (Finset.mem_of_mem_erase h'') (Finset.ne_of_mem_erase h'')).1 _ _
      have ho2 : ∀ z, ∀ h' ∈ D.tailSlots.erase h,
          Function.update u s z (D.slotPair h') = u (D.slotPair h') := fun z h' h'' =>
        Function.update_of_ne
          (hothers h' (Finset.mem_of_mem_erase h'') (Finset.ne_of_mem_erase h'')).2 _ _
      simp +contextual only [ho1, ho2]
      rw [← add_mul]
      congr 2
      rcases hs with ⟨rfl, hne⟩ | ⟨hne, rfl⟩
      · simp only [Function.update_self, Function.update_of_ne hne.symm]
        exact (kernelComponent_linear _ _ _ 1 _ _).1
      · simp only [Function.update_self, Function.update_of_ne hne.symm]
        exact (kernelComponent_linear _ _ _ 1 _ _).2.2.1)
    (fun u s c a => by
      obtain ⟨h, hh, hs, hothers⟩ := exists_tail D s
      simp only [Jacobi.Diagram.edgeWedge, smul_eq_mul, mul_left_comm c, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.mul_prod_erase _ _ hh, ← Finset.mul_prod_erase _ _ hh, ← mul_assoc c]
      have ho1 : ∀ z, ∀ h' ∈ D.tailSlots.erase h, Function.update u s z h' = u h' := fun z h' h'' =>
        Function.update_of_ne
          (hothers h' (Finset.mem_of_mem_erase h'') (Finset.ne_of_mem_erase h'')).1 _ _
      have ho2 : ∀ z, ∀ h' ∈ D.tailSlots.erase h,
          Function.update u s z (D.slotPair h') = u (D.slotPair h') := fun z h' h'' =>
        Function.update_of_ne
          (hothers h' (Finset.mem_of_mem_erase h'') (Finset.ne_of_mem_erase h'')).2 _ _
      simp +contextual only [ho1, ho2]
      congr 3
      rcases hs with ⟨rfl, hne⟩ | ⟨hne, rfl⟩
      · simp only [Function.update_self, Function.update_of_ne hne.symm]
        exact (kernelComponent_linear _ a _ c _ _).2.1
      · simp only [Function.update_self, Function.update_of_ne hne.symm]
        exact (kernelComponent_linear _ a _ c _ _).2.2.2)

omit [IsManifold (𝓡 3) ∞ M] in
theorem graphForm_eq_contraction (b : Basis (Fin (finrank ℝ E)) ℝ E) (x : Fin m → M)
    (w : Fin m × Fin 3 → Fin m → EuclideanSpace ℝ (Fin 3)) :
    graphForm I D B b L q x w = ∑ c : Fin m × Fin 3 → Fin (finrank ℝ E),
      (vertexTensor I G m B fun s => b (c s)) * edgeTensor D L q x w fun s => b (c s) :=
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- The form of a graph is the same in all orthonormal bases. -/
theorem graphForm_eq_of_orthonormal (hB : ∀ x y, B x y = B y x)
    {b b' : Basis (Fin (finrank ℝ E)) ℝ E} (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (hb' : ∀ i j, B (b' i) (b' j) = if i = j then 1 else 0) :
    graphForm I D B b L q = graphForm I D B b' L q := by
  funext x w
  rw [graphForm_eq_contraction, graphForm_eq_contraction]
  exact sum_orthonormal_change (e := fun _ => ⇑b) (e' := fun _ => ⇑b')
    (fun _ => sum_smul_eq_of_orthonormal hb (Fintype.card_fin _))
    (fun _ => sum_smul_eq_of_orthonormal hb' (Fintype.card_fin _)) (fun _ => hb') hB _ _

omit [IsManifold (𝓡 3) ∞ M] in
/-- For an invariant `B` and an equivariant kernel the form does not depend on the points chosen
in the fibres. -/
theorem graphForm_eq_of_fibre_change (hB : ∀ x y, B x y = B y x)
    (hinv : IsInvariantUnderAdjointAction I G B)
    (hL : ∀ (a b : G) (p p' : P.E) (v : Fin 2 → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      (ξ ζ : E), L (op a • p) (op b • p') v ξ ζ =
        L p p' v (LieGroup.adjoint I G a ξ) (LieGroup.adjoint I G b ζ))
    {b : Basis (Fin (finrank ℝ E)) ℝ E} (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (a : M → G) :
    graphForm I D B b L (fun y => op (a y) • q y) = graphForm I D B b L q := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  funext x w
  let e' : Fin m × Fin 3 → Fin (finrank ℝ E) → E := fun s i =>
    LieGroup.adjoint I G (a (x s.1)) (b i)
  have hadj : ∀ (g : G) (y z : E), modelBracket (E := E) I G (LieGroup.adjoint I G g y)
      (LieGroup.adjoint I G g z) = LieGroup.adjoint I G g (modelBracket (E := E) I G y z) := fun g y z =>
    (LieGroup.adjoint_lie I g y z).symm
  have he' : ∀ s i j, B (e' s i) (e' s j) = if i = j then 1 else 0 := fun s i j =>
    (hinv _ _ _).trans (hb i j)
  have hv : ∀ c : Fin m × Fin 3 → Fin (finrank ℝ E),
      (vertexTensor I G m B fun s => e' s (c s)) = vertexTensor I G m B fun s => b (c s) := fun c => by
    show ∏ v : Fin m, B (e' (v, 0) _) (modelBracket I G (e' (v, 1) _) (e' (v, 2) _)) =
      ∏ v : Fin m, B (b _) (modelBracket I G (b _) (b _))
    exact Finset.prod_congr rfl fun v _ =>
      (congrArg (B _) (hadj (a (x v)) (b (c (v, 1))) (b (c (v, 2))))).trans
        (hinv (a (x v)) (b (c (v, 0))) (modelBracket (E := E) I G (b (c (v, 1))) (b (c (v, 2)))))
  have hw : ∀ c : Fin m × Fin 3 → Fin (finrank ℝ E),
      (edgeTensor D L (fun y => op (a y) • q y) x w fun s => b (c s)) =
        edgeTensor D L q x w fun s => e' s (c s) := fun c => by
    show D.edgeWedge _ x w = D.edgeWedge _ x w
    unfold Jacobi.Diagram.edgeWedge
    refine congrArg (HMul.hMul _) (Finset.sum_congr rfl fun σ _ => congrArg (HMul.hMul _)
      (Finset.prod_congr rfl fun h _ => ?_))
    exact hL _ _ _ _ _ _ _
  rw [graphForm_eq_contraction, graphForm_eq_contraction]
  refine Eq.trans (Finset.sum_congr rfl fun c _ => by rw [hw c, ← hv c])
    (sum_orthonormal_change (e := e') (e' := fun _ => ⇑b)
      (fun s => sum_smul_eq_of_orthonormal (he' s) (Fintype.card_fin _))
      (fun _ => sum_smul_eq_of_orthonormal hb (Fintype.card_fin _)) (fun _ => hb) hB _ _)

omit [IsManifold (𝓡 3) ∞ M] in
/-- An edge from a vertex to itself along which the contraction vanishes kills the form.  The
structure constants are cyclic, as they are for an invariant `B`. -/
theorem graphForm_eq_zero_of_selfLoop {b : Basis (Fin (finrank ℝ E)) ℝ E}
    (hcyc : ∀ i j k, structureConstant I (G := G) B b i j k =
      structureConstant I (G := G) B b j k i)
    {v : Fin m} {i j : Fin 3} (hij : D.slotPair (v, i) = (v, j)) {x : Fin m → M}
    (h0 : ∀ a u u', ∑ c, ∑ d, structureConstant I (G := G) B b a c d *
      L (q (x v)) (q (x v)) ![(u, u), (u', u')] (b c) (b d) = 0)
    (w : Fin m × Fin 3 → Fin m → EuclideanSpace ℝ (Fin 3)) :
    graphForm I D B b L q x w = 0 := by
  classical
  wlog hlt : toLex (v, i) < toLex (v, j) generalizing i j with H
  · have hji : D.slotPair (v, j) = (v, i) := by
      rw [← hij]; simp [Jacobi.Diagram.slotPair, D.pair_pair]
    refine H hji (lt_of_le_of_ne (not_lt.1 hlt) fun e => ?_)
    have e' : ((v, j) : Fin m × Fin 3) = (v, i) := toLex.injective e
    refine D.pair_ne (Sum.inl (v, i)) ?_
    have := congrArg (Equiv.sumEmpty (Fin m × Fin 3) Empty).symm (hij.trans e')
    simpa [Jacobi.Diagram.slotPair] using this
  have hne : ((v, i) : Fin m × Fin 3) ≠ (v, j) := fun e => lt_irrefl _ (e ▸ hlt)
  have hmem : (v, i) ∈ D.tailSlots := by simpa [Jacobi.Diagram.tailSlots, hij] using hlt
  have hanti : ∀ p k l, structureConstant I (G := G) B b p k l =
      -structureConstant I (G := G) B b p l k := fun p k l => by
    rw [structureConstant_eq, structureConstant_eq,
      (modelBracket_linear I G (b k) (b k) (b l) 1).2.2.2.2, map_neg]
  let e := (Equiv.piEquivPiSubtypeProd (fun s => s = (v, i) ∨ s = (v, j))
    (fun _ : Fin m × Fin 3 => Fin (finrank ℝ E))).symm
  simp only [graphForm, Jacobi.Diagram.edgeWedge, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  let f : ({s : Fin m × Fin 3 // s = (v, i) ∨ s = (v, j)} → Fin (finrank ℝ E)) ≃
      Fin (finrank ℝ E) × Fin (finrank ℝ E) :=
    { toFun := fun p => (p ⟨(v, i), Or.inl rfl⟩, p ⟨(v, j), Or.inr rfl⟩)
      invFun := fun pq s => if (s : Fin m × Fin 3) = (v, i) then pq.1 else pq.2
      left_inv := fun p => funext fun ⟨s, hs⟩ => by
        rcases hs with rfl | rfl <;> simp [hne.symm]
      right_inv := fun pq => by simp [hne.symm] }
  refine (Equiv.sum_comp f.symm _).symm.trans ?_
  rw [Fintype.sum_prod_type]
  rcases isEmpty_or_nonempty (Fin (finrank ℝ E)) with h | ⟨⟨p₀⟩⟩
  · simp
  set C : Fin (finrank ℝ E) → Fin (finrank ℝ E) → Fin m × Fin 3 → Fin (finrank ℝ E) :=
    fun p p' => e (f.symm (p, p'), r) with hC
  have hCi : ∀ p p', C p p' (v, i) = p ∧ C p p' (v, j) = p' := fun p p' => by
    simp [hC, e, f, Equiv.piEquivPiSubtypeProd, hne.symm]
  have hCo : ∀ p p' s, s ≠ (v, i) → s ≠ (v, j) → C p p' s = C p₀ p₀ s := fun p p' s h h' => by
    simp [hC, e, Equiv.piEquivPiSubtypeProd, h, h']
  obtain ⟨t, hti, htj⟩ : ∃ t : Fin 3, t ≠ i ∧ t ≠ j :=
    (by decide : ∀ i j : Fin 3, ∃ t, t ≠ i ∧ t ≠ j) i j
  set k := C p₀ p₀ (v, t)
  have ht : ∀ p p', C p p' (v, t) = k := fun p p' => hCo p p' _ (by simp [hti]) (by simp [htj])
  have hji : D.slotPair (v, j) = (v, i) := by
    rw [← hij]; simp [Jacobi.Diagram.slotPair, D.pair_pair]
  have hpp : ∀ a, D.slotPair (D.slotPair a) = a := fun a => by
    simp [Jacobi.Diagram.slotPair, D.pair_pair]
  have hrest : ∀ p p', ∀ h ∈ D.tailSlots.erase (v, i),
      C p p' h = C p₀ p₀ h ∧ C p p' (D.slotPair h) = C p₀ p₀ (D.slotPair h) := by
    intro p p' h hh
    have hhi := Finset.ne_of_mem_erase hh
    have hhj : h ≠ (v, j) := fun e' => by
      have := Finset.mem_of_mem_erase hh
      simp [Jacobi.Diagram.tailSlots, e', hji, not_lt_of_gt hlt] at this
    exact ⟨hCo p p' h hhi hhj, hCo p p' _ (fun e' => hhj (by rw [← hpp h, e', hij]))
      fun e' => hhi (by rw [← hpp h, e', hji])⟩
  have hvert : ∀ p p', ∀ u ∈ Finset.univ.erase v, ∀ l, C p p' (u, l) = C p₀ p₀ (u, l) :=
    fun p p' u hu l => hCo p p' _ (fun e' => Finset.ne_of_mem_erase hu (congrArg Prod.fst e'))
      fun e' => Finset.ne_of_mem_erase hu (congrArg Prod.fst e')
  let K := fun p p' => kernelComponent L q (b p) (b p') (x v, x v)
    ![(w (σ (v, i)) v, w (σ (v, i)) v), (w (σ (v, j)) v, w (σ (v, j)) v)]
  have hK : ∑ p, ∑ p', structureConstant I (G := G) B b (C p p' (v, 0)) (C p p' (v, 1))
      (C p p' (v, 2)) * K p p' = 0 := by
    have h0' : ∑ p, ∑ p', structureConstant I (G := G) B b k p p' * K p p' = 0 :=
      h0 k (w (σ (v, i)) v) (w (σ (v, j)) v)
    have hlt' : i < j := by simpa [Prod.Lex.toLex_lt_toLex] using hlt
    fin_cases i <;> fin_cases j <;> simp at hlt' <;> fin_cases t <;> simp at hti htj <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hCi ht ⊢
    all_goals simp only [(hCi _ _).1, (hCi _ _).2, ht]
    · simp only [fun p p' => (hcyc p p' k).trans (hcyc p' k p)]; exact h0'
    · simp only [fun p p' => (hcyc p k p').trans (hanti k p' p), neg_mul, Finset.sum_neg_distrib,
        neg_eq_zero]
      exact h0'
    · exact h0'
  refine Eq.trans (Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_)
    (show (∑ p, ∑ p', ((∏ u ∈ Finset.univ.erase v, structureConstant I (G := G) B b
        (C p₀ p₀ (u, 0)) (C p₀ p₀ (u, 1)) (C p₀ p₀ (u, 2))) *
      (((2 : ℝ) ^ D.tailSlots.card)⁻¹ * (((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ h ∈ D.tailSlots.erase (v, i), kernelComponent L q (b (C p₀ p₀ h))
          (b (C p₀ p₀ (D.slotPair h))) (x h.1, x (D.slotPair h).1)
          ![(w (σ h) h.1, w (σ h) (D.slotPair h).1),
            (w (σ (D.slotPair h)) h.1, w (σ (D.slotPair h)) (D.slotPair h).1)]))) *
      (structureConstant I (G := G) B b (C p p' (v, 0)) (C p p' (v, 1)) (C p p' (v, 2)) * K p p')) = 0
      by simp only [← Finset.mul_sum, hK, mul_zero])
  show (∏ u, structureConstant I (G := G) B b (C p p' (u, 0)) (C p p' (u, 1)) (C p p' (u, 2))) *
    (_ * (_ * ∏ h ∈ D.tailSlots, kernelComponent L q (b (C p p' h)) (b (C p p' (D.slotPair h)))
      (x h.1, x (D.slotPair h).1) _)) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v), ← Finset.mul_prod_erase _ _ hmem]
  have e1 : ∏ u ∈ Finset.univ.erase v, structureConstant I (G := G) B b (C p p' (u, 0))
      (C p p' (u, 1)) (C p p' (u, 2)) = ∏ u ∈ Finset.univ.erase v,
        structureConstant I (G := G) B b (C p₀ p₀ (u, 0)) (C p₀ p₀ (u, 1)) (C p₀ p₀ (u, 2)) :=
    Finset.prod_congr rfl fun u hu => by simp only [hvert p p' u hu]
  have e2 : ∏ h ∈ D.tailSlots.erase (v, i), kernelComponent L q (b (C p p' h))
      (b (C p p' (D.slotPair h))) (x h.1, x (D.slotPair h).1)
        ![(w (σ h) h.1, w (σ h) (D.slotPair h).1),
          (w (σ (D.slotPair h)) h.1, w (σ (D.slotPair h)) (D.slotPair h).1)] =
      ∏ h ∈ D.tailSlots.erase (v, i), kernelComponent L q (b (C p₀ p₀ h))
        (b (C p₀ p₀ (D.slotPair h))) (x h.1, x (D.slotPair h).1)
          ![(w (σ h) h.1, w (σ h) (D.slotPair h).1),
            (w (σ (D.slotPair h)) h.1, w (σ (D.slotPair h)) (D.slotPair h).1)] :=
    Finset.prod_congr rfl fun h hh => by rw [(hrest p p' h hh).1, (hrest p p' h hh).2]
  rw [e1, e2]
  have e4 : kernelComponent L q (b (C p p' (v, i))) (b (C p p' (D.slotPair (v, i))))
      (x v, x (D.slotPair (v, i)).1) ![(w (σ (v, i)) v, w (σ (v, i)) (D.slotPair (v, i)).1),
        (w (σ (D.slotPair (v, i))) v, w (σ (D.slotPair (v, i))) (D.slotPair (v, i)).1)] = K p p' := by
    generalize hs : D.slotPair (v, i) = s
    obtain rfl : s = (v, j) := hs.symm.trans hij
    simp only [(hCi p p').1, (hCi p p').2]
    rfl
  rw [e4]
  ring

/-- The weight of a colouring rule: the colours agree along the edges. -/
def colourWeight (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G] [ChartedSpace H G]
    [Group G] (D : Jacobi.Diagram (Fin m) Empty) (B : LinearMap.BilinForm ℝ E)
    (b : Basis (Fin (finrank ℝ E)) ℝ E) : ℝ :=
  ∑ c : Fin m × Fin 3 → Fin (finrank ℝ E), if ∀ s, c s = c (D.slotPair s) then
    ∏ v : Fin m, structureConstant I (G := G) B b (c (v, 0)) (c (v, 1)) (c (v, 2)) else 0

omit [IsManifold (𝓡 3) ∞ M] [FiniteDimensional ℝ E] in
/-- For a scalar form times `B` the form of a graph is the weight times the density of the scalar
form. -/
theorem graphForm_eq_colourWeight_mul {b : Basis (Fin (finrank ℝ E)) ℝ E}
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    {β : (z : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) z [⋀^Fin 2]→L[ℝ] ℝ}
    (hL : ∀ ξ ζ z u, kernelComponent L q ξ ζ z u = β z u * B ξ ζ) (x : Fin m → M)
    (w : Fin m × Fin 3 → Fin m → EuclideanSpace ℝ (Fin 3)) :
    graphForm I D B b L q x w = colourWeight I G D B b * D.edgeWedge (fun _ => β) x w := by
  have hpp : ∀ a, D.slotPair (D.slotPair a) = a := fun a => by
    simp [Jacobi.Diagram.slotPair, D.pair_pair]
  have hiff : ∀ c : Fin m × Fin 3 → Fin (finrank ℝ E),
      (∀ h ∈ D.tailSlots, c h = c (D.slotPair h)) ↔ ∀ s, c s = c (D.slotPair s) := fun c => by
    refine ⟨fun h s => ?_, fun h s _ => h s⟩
    obtain ⟨t, ht, hs, -⟩ := exists_tail D s
    rcases hs with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact h _ ht
    · rw [hpp]; exact (h t ht).symm
  rw [colourWeight, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Jacobi.Diagram.edgeWedge, hL, hb, Finset.prod_mul_distrib, Finset.prod_boole, hiff]
  split_ifs <;> simp

/-- Reversing the cyclic order at one vertex changes the sign of the weight. -/
theorem colourWeight_antisymm {b : Basis (Fin (finrank ℝ E)) ℝ E} {D' : Jacobi.Diagram (Fin m) Empty}
    (v : Fin m) (hD : ∀ s, D'.slotPair (Equiv.swap (v, 1) (v, 2) s) =
      Equiv.swap (v, 1) (v, 2) (D.slotPair s)) :
    colourWeight I G D' B b = -colourWeight I G D B b := by
  set τ := Equiv.swap ((v, 1) : Fin m × Fin 3) (v, 2) with hτ
  rw [colourWeight, colourWeight, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl _)) _ _ fun c => ?_
  have hiff : (∀ s, c s = c (D'.slotPair s)) ↔
      ∀ s, (Equiv.arrowCongr τ (Equiv.refl _) c) s =
        (Equiv.arrowCongr τ (Equiv.refl _) c) (D.slotPair s) := by
    simp only [Equiv.arrowCongr_apply, Function.comp_apply, Equiv.coe_refl,
      id_eq, hτ, Equiv.symm_swap]
    exact ⟨fun h s => (h _).trans (congrArg c (hD s)), fun h s => by
      have := h (τ s)
      rwa [← hD (τ s), hτ, Equiv.swap_apply_self] at this⟩
  simp only [hiff]
  split_ifs
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ v),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), ← neg_mul]
    congr 1
    · rw [structureConstant_eq, structureConstant_eq,
        (modelBracket_linear I G (b (c (v, 1))) (b (c (v, 1))) (b (c (v, 2))) 1).2.2.2.2, map_neg]
      simp [hτ, Equiv.swap_apply_of_ne_of_ne]
    · refine Finset.prod_congr rfl fun u hu => ?_
      have hu' := Finset.ne_of_mem_erase hu
      simp [hτ, Equiv.swap_apply_of_ne_of_ne, hu']
  · simp

/-- The Jacobi identity, as the relation of the weights of the graphs `I`, `H`, `X`. -/
theorem sum_structureConstant_ihx (hB : ∀ x y, B x y = B y x)
    {b : Basis (Fin (finrank ℝ E)) ℝ E} (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (a c d f : Fin (finrank ℝ E)) :
    ∑ e, (structureConstant I (G := G) B b a c e * structureConstant I (G := G) B b e d f +
      structureConstant I (G := G) B b a d e * structureConstant I (G := G) B b e f c +
      structureConstant I (G := G) B b a f e * structureConstant I (G := G) B b e c d) = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hexp : ∀ y z : E, ∑ e, B (b a) (modelBracket I G y (b e)) * B (b e) z =
      B (b a) (modelBracket I G y z) := fun y z => by
    conv_rhs => rw [← sum_smul_eq_of_orthonormal hb (Fintype.card_fin _) z]
    let f : E →ₗ[ℝ] ℝ :=
      { toFun := fun t => B (b a) (modelBracket I G y t)
        map_add' := fun t t' => by rw [(modelBracket_linear I G t t' y 1).2.2.1, map_add]
        map_smul' := fun r t => by
          rw [(modelBracket_linear I G t t y r).2.2.2.1, map_smul]; rfl }
    refine Eq.trans ?_ (map_sum f _ _).symm
    exact Finset.sum_congr rfl fun e _ => by rw [map_smul, smul_eq_mul, hB z, mul_comm]; rfl
  simp only [structureConstant_eq, Finset.sum_add_distrib, hexp]
  rw [← map_add, ← map_add]
  exact (congrArg (B (b a)) (lie_jacobi (show GroupLieAlgebra I G from b c)
    (show GroupLieAlgebra I G from b d) (show GroupLieAlgebra I G from b f))).trans (map_zero _)

end Gauge
