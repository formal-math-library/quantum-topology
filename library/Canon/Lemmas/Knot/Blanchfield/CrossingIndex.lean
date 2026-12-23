/-
The intersection number of a 1-chain and a 2-chain of a space over the 3-sphere.
-/
import Canon.Lemmas.Knot.Blanchfield.CrossingFrame
import Canon.Lemmas.SingularHomology.ChainIndex
import Canon.Lemmas.SingularHomology.ChainProduct
import Mathlib.Topology.SeparatedMap

/-!
# The intersection number of a 1-chain and a 2-chain over the 3-sphere

Let `π : E → S³` be continuous and locally injective and `E` Hausdorff.  Near the diagonal of
`E × E` the coordinates `Knot.frameCoord` of the two images vanish exactly on the diagonal.  The
intersection number of a 1-chain `α` and a 2-chain `c` is the index there of the product `α × c`;
it is defined when `∂α` misses `c` and `α` misses `∂c`.

## Main definitions

* `AlgebraicTopology.ChainsDisjoint a c`: the simplices of `a` miss those of `c`.
* `Knot.crossingIndex π hπ α c`: the intersection number.

## Main results

* `Knot.crossingIndex_add_left`, `Knot.crossingIndex_add_right`,
  `Knot.crossingIndex_zsmul_left`, `Knot.crossingIndex_zsmul_right`: it is bilinear.
* `Knot.crossingIndex_eq_zero_of_disjoint`: disjoint chains have intersection number zero.
* `Knot.crossingIndex_push`: it is natural in injective maps over the sphere.
* `Knot.crossingIndex_boundary_symm`: for 2-chains `γ`, `c` with disjoint boundaries the numbers
  of `(∂γ, c)` and `(∂c, γ)` agree.
-/

open CategoryTheory Simplicial Opposite Set Metric
open scoped RealInnerProductSpace

noncomputable section

namespace AlgebraicTopology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p q : ℕ}

/-- The simplices of `a` miss the simplices of `c`. -/
def ChainsDisjoint (a : singularChain X p) (c : singularChain X q) : Prop :=
  ∀ σ ∈ a.support, ∀ τ ∈ c.support,
    Disjoint (range (SingularSimplex.toMap σ)) (range (SingularSimplex.toMap τ))

namespace ChainsDisjoint

variable {a a' : singularChain X p} {c c' : singularChain X q}

/-- The relation is symmetric. -/
theorem symm (h : ChainsDisjoint a c) : ChainsDisjoint c a :=
  fun τ hτ σ hσ => (h σ hσ τ hτ).symm

/-- Chains carried by disjoint sets are disjoint. -/
theorem of_mem {S T : Set X} (ha : a ∈ singularChainsIn X S p) (hc : c ∈ singularChainsIn X T q)
    (hST : Disjoint S T) : ChainsDisjoint a c := fun σ hσ τ hτ =>
  hST.mono (range_subset_iff.2 fun t => (mem_singularChainsIn_iff a).1 ha σ hσ t)
    (range_subset_iff.2 fun t => (mem_singularChainsIn_iff c).1 hc τ hτ t)

/-- The union of the simplices of a chain carries it. -/
theorem mem_biUnion (a : singularChain X p) :
    a ∈ singularChainsIn X (⋃ σ ∈ a.support, range (SingularSimplex.toMap σ)) p :=
  (mem_singularChainsIn_iff a).2 fun σ hσ t =>
    mem_iUnion₂.2 ⟨σ, hσ, mem_range_self t⟩

/-- The simplices of disjoint chains have disjoint unions. -/
theorem disjoint_biUnion (h : ChainsDisjoint a c) :
    Disjoint (⋃ σ ∈ a.support, range (SingularSimplex.toMap σ))
      (⋃ τ ∈ c.support, range (SingularSimplex.toMap τ)) :=
  disjoint_iUnion₂_left.2 fun σ hσ => disjoint_iUnion₂_right.2 fun τ hτ => h σ hσ τ hτ

/-- A boundary is disjoint from what the chain is disjoint from. -/
theorem boundary_left (h : ChainsDisjoint a c) :
    ChainsDisjoint (singularChainBoundary X p a) c :=
  of_mem (singularChainBoundary_mem_singularChainsIn (mem_biUnion a)) (mem_biUnion c)
    h.disjoint_biUnion

/-- A boundary is disjoint from what the chain is disjoint from. -/
theorem boundary_right (h : ChainsDisjoint a c) :
    ChainsDisjoint a (singularChainBoundary X q c) :=
  h.symm.boundary_left.symm

/-- Zero is disjoint from every chain. -/
theorem zero_left : ChainsDisjoint (0 : singularChain X p) c := fun σ hσ => by simp at hσ

/-- Sums. -/
theorem add_left (h : ChainsDisjoint a c) (h' : ChainsDisjoint a' c) :
    ChainsDisjoint (a + a') c := fun σ hσ => by
  classical
  exact (Finset.mem_union.1 (Finsupp.support_add hσ)).elim (h σ) (h' σ)

/-- Sums. -/
theorem add_right (h : ChainsDisjoint a c) (h' : ChainsDisjoint a c') :
    ChainsDisjoint a (c + c') :=
  (h.symm.add_left h'.symm).symm

/-- Integer multiples. -/
theorem zsmul_left (h : ChainsDisjoint a c) (m : ℤ) : ChainsDisjoint (m • a) c :=
  fun σ hσ => h σ (Finsupp.support_smul hσ)

/-- Integer multiples. -/
theorem zsmul_right (h : ChainsDisjoint a c) (m : ℤ) : ChainsDisjoint a (m • c) :=
  (h.symm.zsmul_left m).symm

/-- Images under an injective map of disjoint chains are disjoint. -/
theorem push {f : C(X, Y)} (hf : Function.Injective f) (h : ChainsDisjoint a c) :
    ChainsDisjoint (singularChainPush p f a) (singularChainPush q f c) :=
  of_mem (singularChainPush_mem_singularChainsIn p f (fun _ hx => mem_image_of_mem f hx)
      (mem_biUnion a))
    (singularChainPush_mem_singularChainsIn q f (fun _ hx => mem_image_of_mem f hx)
      (mem_biUnion c))
    (disjoint_image_of_injective hf h.disjoint_biUnion)

end ChainsDisjoint

/-- The product of disjoint chains misses the diagonal. -/
theorem chainProduct_mem_compl_diagonal {k : ℕ}
    (Z : TupleComplex.Chain (SingularSubdivision.Splx p × SingularSubdivision.Splx q) (k + 1))
    {a : singularChain X p} {c : singularChain X q} (h : ChainsDisjoint a c) :
    chainProduct Z a c ∈ singularChainsIn (X × X) (diagonal X)ᶜ k :=
  chainProduct_mem Z fun σ hσ τ hτ x y hxy =>
    (Set.disjoint_left.1 (h σ hσ τ hτ) (mem_range_self x)) ⟨y, (hxy : _ = _).symm⟩

namespace ZeroSetChart

variable {Z : Type} [TopologicalSpace Z]

/-- Two charts with the same zero set and the same coordinates have the same index. -/
theorem chainIndex_congr (c c' : ZeroSetChart Z (Fin 3 → ℝ)) (hZ : c.zeroSet = c'.zeroSet)
    (hf : ∀ y (hy : y ∈ c.nhd) (hy' : y ∈ c'.nhd), c.toMap ⟨y, hy⟩ = c'.toMap ⟨y, hy'⟩)
    {P : singularChain Z 3}
    (hP : singularChainBoundary Z 3 P ∈ singularChainsIn Z c.zeroSetᶜ 2) :
    c.chainIndex P = c'.chainIndex P := by
  let f : C(↑(c.nhd ∩ c'.nhd), Fin 3 → ℝ) :=
    ⟨fun y => c.toMap ⟨y, y.2.1⟩, by fun_prop⟩
  have hd : Subtype.val '' (f ⁻¹' {0}) = c.zeroSet := by
    ext y
    constructor
    · rintro ⟨⟨y, hy⟩, h0, rfl⟩
      exact ⟨⟨y, hy.1⟩, h0, rfl⟩
    · intro hy
      exact ⟨⟨y, c.zeroSet_subset hy, c'.zeroSet_subset (hZ ▸ hy)⟩,
        (c.mem_zeroSet_iff (c.zeroSet_subset hy)).1 hy, rfl⟩
  let d : ZeroSetChart Z (Fin 3 → ℝ) :=
    ⟨c.nhd ∩ c'.nhd, c.isOpen_nhd.inter c'.isOpen_nhd, f, by rw [hd]; exact c.isClosed_zeroSet⟩
  have hdZ : d.zeroSet = c.zeroSet := hd
  have hid : singularChainPush 3 (ContinuousMap.id Z) P = P := by
    rw [singularChainPush, Finsupp.lmapDomain_apply, show singularSimplexMap 3
      (ContinuousMap.id Z) = id from
        funext fun s => SingularSimplex.ext_toMap fun _ => rfl, Finsupp.mapDomain_id]
  have hPd : singularChainBoundary Z 3 P ∈ singularChainsIn Z d.zeroSetᶜ 2 := by rwa [hdZ]
  have h1 := c.chainIndex_push d (ContinuousMap.id Z) (fun y hy => hy.1) (fun _ => rfl)
    (fun y hy => d.zeroSet_subset (hdZ.ge hy)) hPd
  have h2 := c'.chainIndex_push d (ContinuousMap.id Z) (fun y hy => hy.2)
    (fun y => hf y y.2.1 y.2.2) (fun y hy => d.zeroSet_subset (hdZ.ge (hZ.ge hy))) hPd
  rw [hid] at h1 h2
  rw [h1, h2]

end ZeroSetChart

end AlgebraicTopology

open AlgebraicTopology

namespace Knot

variable {E E' : Type} [TopologicalSpace E] [TopologicalSpace E'] [T2Space E] [T2Space E']

/-- The pairs of points in a common domain of injectivity, with images at acute angle. -/
def crossingNhd (π : C(E, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Set (E × E) :=
  {z | ∃ W, IsOpen W ∧ W.InjOn π ∧ z.1 ∈ W ∧ z.2 ∈ W} ∩
    {z | 0 < ⟪(π z.1 : EuclideanSpace ℝ (Fin 4)), π z.2⟫}

omit [T2Space E] in
/-- The set is open. -/
theorem isOpen_crossingNhd (π : C(E, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsOpen (crossingNhd π) := by
  refine IsOpen.inter ?_ (isOpen_lt continuous_const
    ((continuous_subtype_val.comp (π.continuous.comp continuous_fst)).inner
      (continuous_subtype_val.comp (π.continuous.comp continuous_snd))))
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro z ⟨W, hW, hi, h1, h2⟩
  exact ⟨W ×ˢ W, fun w hw => ⟨W, hW, hi, hw.1, hw.2⟩, hW.prod hW, h1, h2⟩

/-- The coordinates of a pair of points. -/
def crossingMap (π : C(E, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    C(crossingNhd π, Fin 3 → ℝ) :=
  ⟨fun z => frameCoord (π z.1.1 : EuclideanSpace ℝ (Fin 4)) (π z.1.2),
    continuous_frameCoord (f := fun z : crossingNhd π => (π z.1.1 : EuclideanSpace ℝ (Fin 4)))
      (g := fun z : crossingNhd π => (π z.1.2 : EuclideanSpace ℝ (Fin 4)))
      (continuous_subtype_val.comp (π.continuous.comp
        (continuous_fst.comp continuous_subtype_val)))
      (continuous_subtype_val.comp (π.continuous.comp
        (continuous_snd.comp continuous_subtype_val)))⟩

omit [T2Space E] in
/-- The coordinates vanish exactly on the diagonal. -/
theorem image_crossingMap_zero (π : C(E, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hπ : IsLocallyInjective π) :
    Subtype.val '' (crossingMap π ⁻¹' {0}) = diagonal E := by
  ext z
  constructor
  · rintro ⟨⟨w, ⟨W, _hW, hi, h1, h2⟩, hpos⟩, h0, rfl⟩
    exact hi h1 h2 (Subtype.ext (eq_of_frameCoord_eq_zero (norm_eq_of_mem_sphere _)
      (norm_eq_of_mem_sphere _) hpos h0))
  · intro (hz : z.1 = z.2)
    obtain ⟨W, hW, hz1, hi⟩ := hπ z.1
    refine ⟨⟨z, ⟨W, hW, hi, hz1, hz ▸ hz1⟩, ?_⟩, ?_, rfl⟩
    · show 0 < ⟪(π z.1 : EuclideanSpace ℝ (Fin 4)), π z.2⟫
      rw [← hz, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
      norm_num
    · show frameCoord (π z.1 : EuclideanSpace ℝ (Fin 4)) (π z.2) = 0
      rw [← hz]
      exact frameCoord_self _

/-- The chart of the diagonal of `E × E`. -/
def crossingChart (π : C(E, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hπ : IsLocallyInjective π) : ZeroSetChart (E × E) (Fin 3 → ℝ) where
  nhd := crossingNhd π
  isOpen_nhd := isOpen_crossingNhd π
  toMap := crossingMap π
  isClosed_zeroSet := by rw [image_crossingMap_zero π hπ]; exact isClosed_diagonal

/-- Its zero set is the diagonal. -/
theorem zeroSet_crossingChart (π : C(E, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hπ : IsLocallyInjective π) : (crossingChart π hπ).zeroSet = diagonal E :=
  image_crossingMap_zero π hπ

/-- The intersection number of a 1-chain and a 2-chain of a space over the 3-sphere, the 1-chain
first: the index at the diagonal of their product. -/
def crossingIndex (π : C(E, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hπ : IsLocallyInjective π)
    (α : singularChain E 1) (c : singularChain E 2) : ℤ :=
  (crossingChart π hπ).chainIndex (edgeTriangle α c)

variable (π : C(E, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (hπ : IsLocallyInjective π)
  {α α' : singularChain E 1} {c c' : singularChain E 2}

/-- The boundary of the product misses the diagonal. -/
theorem boundary_edgeTriangle_mem (hα : ChainsDisjoint (singularChainBoundary E 1 α) c)
    (hc : ChainsDisjoint α (singularChainBoundary E 2 c)) :
    singularChainBoundary (E × E) 3 (edgeTriangle α c) ∈
      singularChainsIn (E × E) (crossingChart π hπ).zeroSetᶜ 2 := by
  rw [singularChainBoundary_edgeTriangle, zeroSet_crossingChart]
  exact Submodule.sub_mem _ (chainProduct_mem_compl_diagonal _ hα)
    (chainProduct_mem_compl_diagonal _ hc)

/-- The intersection number is additive in the 1-chain. -/
theorem crossingIndex_add_left (h₁ : ChainsDisjoint (singularChainBoundary E 1 α) c)
    (h₂ : ChainsDisjoint α (singularChainBoundary E 2 c))
    (h₁' : ChainsDisjoint (singularChainBoundary E 1 α') c)
    (h₂' : ChainsDisjoint α' (singularChainBoundary E 2 c)) :
    crossingIndex π hπ (α + α') c = crossingIndex π hπ α c + crossingIndex π hπ α' c := by
  rw [crossingIndex, map_add, LinearMap.add_apply]
  exact ZeroSetChart.chainIndex_add _ (boundary_edgeTriangle_mem π hπ h₁ h₂)
    (boundary_edgeTriangle_mem π hπ h₁' h₂')

/-- The intersection number is additive in the 2-chain. -/
theorem crossingIndex_add_right (h₁ : ChainsDisjoint (singularChainBoundary E 1 α) c)
    (h₂ : ChainsDisjoint α (singularChainBoundary E 2 c))
    (h₁' : ChainsDisjoint (singularChainBoundary E 1 α) c')
    (h₂' : ChainsDisjoint α (singularChainBoundary E 2 c')) :
    crossingIndex π hπ α (c + c') = crossingIndex π hπ α c + crossingIndex π hπ α c' := by
  rw [crossingIndex, map_add]
  exact ZeroSetChart.chainIndex_add _ (boundary_edgeTriangle_mem π hπ h₁ h₂)
    (boundary_edgeTriangle_mem π hπ h₁' h₂')

/-- Multiples of the 1-chain. -/
theorem crossingIndex_zsmul_left (h₁ : ChainsDisjoint (singularChainBoundary E 1 α) c)
    (h₂ : ChainsDisjoint α (singularChainBoundary E 2 c)) (m : ℤ) :
    crossingIndex π hπ (m • α) c = m * crossingIndex π hπ α c := by
  rw [crossingIndex, map_zsmul, LinearMap.smul_apply]
  exact ZeroSetChart.chainIndex_zsmul _ (boundary_edgeTriangle_mem π hπ h₁ h₂) m

/-- Multiples of the 2-chain. -/
theorem crossingIndex_zsmul_right (h₁ : ChainsDisjoint (singularChainBoundary E 1 α) c)
    (h₂ : ChainsDisjoint α (singularChainBoundary E 2 c)) (m : ℤ) :
    crossingIndex π hπ α (m • c) = m * crossingIndex π hπ α c := by
  rw [crossingIndex, map_zsmul]
  exact ZeroSetChart.chainIndex_zsmul _ (boundary_edgeTriangle_mem π hπ h₁ h₂) m

/-- Disjoint chains have intersection number zero. -/
theorem crossingIndex_eq_zero_of_disjoint (h : ChainsDisjoint α c) :
    crossingIndex π hπ α c = 0 := by
  refine ZeroSetChart.chainIndex_eq_zero_of_mem _ ?_
  rw [zeroSet_crossingChart]
  exact chainProduct_mem_compl_diagonal _ h

/-- **Naturality.**  An injective map over the sphere keeps the intersection number. -/
theorem crossingIndex_push (π' : C(E', sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hπ' : IsLocallyInjective π') (j : C(E', E)) (hj : Function.Injective j)
    (hcomp : π.comp j = π') {α : singularChain E' 1} {c : singularChain E' 2}
    (h₁ : ChainsDisjoint (singularChainBoundary E' 1 α) c)
    (h₂ : ChainsDisjoint α (singularChainBoundary E' 2 c)) :
    crossingIndex π hπ (singularChainPush 1 j α) (singularChainPush 2 j c) =
      crossingIndex π' hπ' α c := by
  subst hcomp
  let jj : C(E' × E', E × E) := j.prodMap j
  let f : C(↑(jj ⁻¹' crossingNhd π), Fin 3 → ℝ) :=
    ⟨fun z => crossingMap π ⟨jj z, z.2⟩, by fun_prop⟩
  have hd : Subtype.val '' (f ⁻¹' {0}) = diagonal E' := by
    ext z
    constructor
    · rintro ⟨⟨z, hz⟩, h0, rfl⟩
      exact hj ((image_crossingMap_zero π hπ).le ⟨⟨jj z, hz⟩, h0, rfl⟩)
    · intro (hz : z.1 = z.2)
      have h : jj z ∈ Subtype.val '' (crossingMap π ⁻¹' {0}) := by
        rw [image_crossingMap_zero π hπ]
        exact congrArg j hz
      obtain ⟨⟨w, hw⟩, h0, rfl : w = jj z⟩ := h
      exact ⟨⟨z, hw⟩, h0, rfl⟩
  let d : ZeroSetChart (E' × E') (Fin 3 → ℝ) :=
    ⟨jj ⁻¹' crossingNhd π, (isOpen_crossingNhd π).preimage jj.continuous, f,
      by rw [hd]; exact isClosed_diagonal⟩
  have hdZ : d.zeroSet = (crossingChart (π.comp j) hπ').zeroSet := by
    rw [zeroSet_crossingChart]; exact hd
  have hb := boundary_edgeTriangle_mem (π.comp j) hπ' h₁ h₂
  have h3 := (crossingChart π hπ).chainIndex_push d jj (fun z hz => hz) (fun _ => rfl)
    (fun z hz => (crossingChart π hπ).zeroSet_subset hz) (P := edgeTriangle α c)
    (by rw [hdZ]; exact hb)
  rw [show singularChainPush 3 jj (edgeTriangle α c) =
    edgeTriangle (singularChainPush 1 j α) (singularChainPush 2 j c) from
      singularChainPush_chainProduct j j _ α c] at h3
  exact h3.trans (ZeroSetChart.chainIndex_congr d _ hdZ (fun _ _ _ => rfl) (by rw [hdZ]; exact hb))

/-- **Symmetry.**  For 2-chains with disjoint boundaries, the intersection number of the boundary
of the first with the second is that of the boundary of the second with the first. -/
theorem crossingIndex_boundary_symm {γ c : singularChain E 2}
    (h : ChainsDisjoint (singularChainBoundary E 2 γ) (singularChainBoundary E 2 c)) :
    crossingIndex π hπ (singularChainBoundary E 2 γ) c =
      crossingIndex π hπ (singularChainBoundary E 2 c) γ := by
  set C := crossingChart π hπ
  have h0 : ∀ d : singularChain E 2,
      singularChainBoundary E 1 (singularChainBoundary E 2 d) = 0 :=
    fun d => Manifold.singularChainBoundary_boundary_eq_zero d
  have hET : singularChainBoundary (E × E) 3 (edgeTriangle (singularChainBoundary E 2 γ) c) ∈
      singularChainsIn (E × E) C.zeroSetᶜ 2 :=
    boundary_edgeTriangle_mem π hπ (by rw [h0]; exact ChainsDisjoint.zero_left) h
  have hTE : singularChainBoundary (E × E) 3 (triangleEdge γ (singularChainBoundary E 2 c)) ∈
      singularChainsIn (E × E) C.zeroSetᶜ 2 := by
    rw [singularChainBoundary_triangleEdge, h0, map_zero, add_zero, zeroSet_crossingChart]
    exact chainProduct_mem_compl_diagonal _ h
  -- the coordinates reversed
  have hsym : ∀ z ∈ crossingNhd π, Prod.swap z ∈ crossingNhd π :=
    fun z ⟨⟨W, hW, hi, h1, h2⟩, hp⟩ =>
      ⟨⟨W, hW, hi, h2, h1⟩, by simpa [real_inner_comm] using hp⟩
  let g : C(crossingNhd π, Fin 3 → ℝ) := -crossingMap π
  have hg : Subtype.val '' (g ⁻¹' {0}) = diagonal E := by
    rw [← image_crossingMap_zero π hπ]
    congr 1
    ext z
    simp [g]
  let D : ZeroSetChart (E × E) (Fin 3 → ℝ) :=
    ⟨crossingNhd π, isOpen_crossingNhd π, g, by rw [hg]; exact isClosed_diagonal⟩
  have hDZ : D.zeroSet = C.zeroSet := hg.trans (zeroSet_crossingChart π hπ).symm
  have hneg := C.chainIndex_neg D rfl (fun _ => rfl)
    (triangleEdge γ (singularChainBoundary E 2 c))
  have hswap := C.chainIndex_push D ⟨Prod.swap, continuous_swap⟩ hsym
    (fun z => (frameCoord_swap _ _).symm) (fun z hz => hsym _ (C.zeroSet_subset hz))
    (P := triangleEdge γ (singularChainBoundary E 2 c)) (by rw [hDZ]; exact hTE)
  rw [singularChainPush_swap_triangleEdge, hneg] at hswap
  have hsum := C.chainIndex_boundary (triangleTriangle γ c)
  rw [singularChainBoundary_triangleTriangle, C.chainIndex_add hET hTE] at hsum
  show C.chainIndex _ = C.chainIndex _
  linarith

end Knot
