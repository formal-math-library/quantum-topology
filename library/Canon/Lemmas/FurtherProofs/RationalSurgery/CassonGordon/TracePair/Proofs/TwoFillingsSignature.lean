/-
The signatures of two fillings glued.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.FillingExact
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.TracePair.Proofs.TwoFillings

/-!
# Two fillings glued have no defect

Each class of one filling comes from the early part of the cover of the collar, as every cocycle
exact there is exact on the filling.  The early parts of the two fillings are copies of one
manifold, with opposite orientations and the actions differing by an automorphism of the group,
so both the signature and the invariant signature of the glued manifold vanish.

## Main results

* `Knot.CassonGordon.classesIn_eq_of_exact`.
* `Knot.CassonGordon.Collar.Matching.signatureOn_glued_eq_zero`.
-/

open Set Function Filter Topology Metric Manifold AlgebraicTopology
  FurtherProofs.RationalSurgery.AlgebraicTopology Pointwise
open LinearMap.BilinForm FurtherProofs.RationalSurgery.LinearMap.BilinForm MonoidAlgebra
  FurtherProofs.RationalSurgery.MonoidAlgebra
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon

open FurtherProofs.RationalSurgery
open FurtherProofs.RationalSurgery.CassonGordon
  (Twist firstCore secondCore seam mem_tail_iff flipLine)

/-- A set carried into itself by a group is invariant. -/
theorem smul_set_eq_self {G X : Type*} [Group G] [MulAction G X] {S : Set X}
    (h : ∀ (g : G), ∀ x ∈ S, g • x ∈ S) (g : G) : g • S = S := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact h g x hx
  · exact ⟨g⁻¹ • x, h g⁻¹ x hx, smul_inv_smul g x⟩

/-- The reflection on an invariant subspace subtracts twice the signature of the fixed part. -/
theorem signatureOn_reflection_eq_sub {G : Type} [CommGroup G] [Fintype G] (K : Subgroup G)
    [Fintype K] {H : Type*} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    {B : LinearMap.BilinForm ℚ H} {ρ : Representation ℚ G H} {A : Submodule ℚ H} (hB : B.IsSymm)
    (hρ : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (hA : ∀ g, ∀ x ∈ A, ρ g x ∈ A) :
    (B.weighted ρ (subgroupReflection K)).signatureOn A =
      B.signatureOn A - 2 * B.signatureOn (A ⊓ fixedPart K ρ) := by
  rw [signatureOn_weighted_reflection_of_invariant K hB hρ hA,
    ← signatureOn_inf_fixed_add_inf_moving K hB hρ hA]
  ring

/-- If every cocycle exact on the open `Y` is exact on the open `U ⊇ Y`, both support the same
classes. -/
theorem classesIn_eq_of_exact {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    {n k : ℕ} {O : singularChain M n → M → Prop} (hO : IsOrientation O) (hn : n ≠ 0)
    (hk : k + k = n) (he : Even k) {U Y : Set M} (hU : IsOpen U) (hY : IsOpen Y) (hYU : Y ⊆ U)
    (h : ∀ b ∈ singularCocyclesB ℚ M ℚ k, b ∈ coboundariesOn Y k → b ∈ coboundariesOn U k) :
    classesIn U k = classesIn Y k := by
  have := Oriented.finiteDimensional_middle hO hn hk
  have hs := Oriented.selfPairing_isSymm hO hk he
  refine le_antisymm (fun x hx => ?_) (classesIn_mono hYU k)
  rw [← orthogonal_orthogonal (Oriented.selfPairing_nondegenerate hO hn hk he) hs.isRefl
    (classesIn Y k)]
  intro y hy
  obtain ⟨b, hb, rfl⟩ := exists_cocycleClass_eq y
  have hbY := Oriented.mem_coboundariesOn_of_orthogonal hO hn hk hY hb fun z hz => by
    rw [hs.eq]
    exact hy z hz
  obtain ⟨φ, hφ, rfl⟩ := exists_mk_eq_of_mem_classesIn hx
  show Oriented.selfPairing hO hk _ _ = 0
  rw [Oriented.selfPairing_mk,
    ← Oriented.cupPairing_eq_of_subset hO hk hU isOpen_univ (subset_univ U)
    (by rw [cocyclesOn_univ]; exact hb) hφ]
  exact Oriented.cupPairing_eq_zero_of_mem_coboundariesOn hO hU hk (h b hb hbY) hφ

namespace Collar

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {W : Type} [TopologicalSpace W] [T2Space W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W]
  {p : ℕ} [NeZero p] {β : Belt N} (col : Collar β W) {q q' : ℤ}

omit [T2Space N] in
/-- A cocycle exact on the early part of an embedded filled cover is exact on all of it. -/
theorem mem_coboundariesOn_range_of_earlyPart {r : ℤ} {X : Type} [TopologicalSpace X]
    {f : C(col.Filled p r, X)} (hf : IsOpenEmbedding f) {b : singularCochain X ℚ 2}
    (hb : b ∈ singularCocyclesB ℚ X ℚ 2)
    (he : b ∈ coboundariesOn (f '' ((col.handle p r).inr '' col.earlyPart p)) 2) :
    b ∈ coboundariesOn (range f) 2 := by
  have hφ : singularCochainMap ℚ ℚ 2 f b ∈ singularCocyclesB ℚ (col.Filled p r) ℚ 2 :=
    (singularCocycleMap ℚ ℚ 2 f ⟨b, hb⟩).2
  have hφe : singularCochainMap ℚ ℚ 2 f b ∈
      coboundariesOn ((col.handle p r).inr '' col.earlyPart p) 2 := by
    obtain ⟨c, hc⟩ := mem_coboundariesOn_succ.1 he
    refine mem_coboundariesOn_succ.2 ⟨singularCochainMap ℚ ℚ 1 f c, ?_⟩
    rw [← singularCochainMap_singularCoboundary, ← map_sub]
    exact IsVanishingOn.mono (IsVanishingOn.singularCochainMap ℚ f hc)
      fun y hy => mem_image_of_mem _ hy
  obtain ⟨c, hc⟩ := mem_coboundariesOn_succ.1
    (col.mem_coboundariesOn_univ_of_earlyPart p r hφ hφe)
  rw [isVanishingOn_univ_iff, sub_eq_zero] at hc
  let h := hf.isEmbedding.toHomeomorph
  let i : C(col.Filled p r, ↥(range f)) := ⟨h, h.continuous⟩
  let r' : C(↥(range f), col.Filled p r) := ⟨h.symm, h.symm.continuous⟩
  have hir : i.comp r' = ContinuousMap.id _ := ContinuousMap.ext h.apply_symm_apply
  obtain ⟨a, ha⟩ := exists_primitive_of_homotopy i r' (hir ▸ ContinuousMap.Homotopic.refl _)
    (b := c) (show IsVanishingOn (singularCoboundary ℚ X ℚ 2 b) (range f) by
      rw [mem_singularCocycles_iff.1 hb]
      exact isVanishingOn_zero _ _)
    (show singularCochainMap ℚ ℚ 2 ((subsetInclusion (range f)).comp i) b = _ from hc)
  exact mem_coboundariesOn_succ.2 ⟨a, ha⟩

omit [T2Space N] in
/-- The level on the early part is less than one. -/
theorem level_lt_one_of_mem_earlyPart {r : ℤ} {y : RootSpace p col.angle}
    (hy : y ∈ col.earlyPart p) : col.level p r ((col.handle p r).inr y) < 1 := by
  rw [level_inr]
  by_cases hr : y ∈ range (col.lift p)
  · obtain ⟨⟨v, t⟩, rfl⟩ := hr
    have ht : t < -1 := not_le.1 fun h => hy ⟨(v, t), ⟨mem_univ _, h⟩, rfl⟩
    rw [collarLevel_lift]
    have h1 : Real.exp t * 2 < 1 := by
      have h2 : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp one_ne_zero
        linarith
      have h3 : Real.exp t < (Real.exp 1)⁻¹ := by
        rw [← Real.exp_neg]
        exact Real.exp_lt_exp.2 ht
      have h4 : (Real.exp 1)⁻¹ < 2⁻¹ := inv_strictAnti₀ two_pos h2
      linarith
    exact (mul_le_mul_of_nonneg_left (β.profile_le_two _) (Real.exp_pos _).le).trans_lt h1
  · rw [show col.collarLevel p y = 0 from extend_apply' _ _ _ hr]
    exact one_pos

namespace Matching

variable (μ : Matching p q q' β)

/-- The two copies of the cover in the glued manifold. -/
def coverCopy : Bool → RootSpace p col.angle → μ.Glued col
  | true => (μ.gluing col).inl ∘ (col.handle p q).inr
  | false => fun y => (μ.gluing col).inr ((col.handle p q').inr y)

/-- The copies are open embeddings. -/
theorem isOpenEmbedding_coverCopy : ∀ i, IsOpenEmbedding (μ.coverCopy col i)
  | true => (μ.gluing col).isOpenEmbedding_inl.comp (col.handle p q).isOpenEmbedding_inr
  | false => IsOpenEmbedding.comp (g := (μ.gluing col).inr)
      (μ.gluing col).isOpenEmbedding_inr (col.handle p q').isOpenEmbedding_inr

/-- The copies are local diffeomorphisms. -/
theorem isLocalDiffeomorph_coverCopy :
    ∀ i, IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (μ.coverCopy col i)
  | true => fun x => (OpenGluing.isLocalDiffeomorphAt_inr (col.isSmooth_handle p q) x).comp _ _
      (OpenGluing.isLocalDiffeomorphAt_inl (μ.isSmooth_gluing col) _)
  | false => fun x => IsLocalDiffeomorphAt.comp (𝓡 4) _ (g := (μ.gluing col).inr)
      (OpenGluing.isLocalDiffeomorphAt_inr (col.isSmooth_handle p q') x)
      (OpenGluing.isLocalDiffeomorphAt_inr (μ.isSmooth_gluing col) _)

/-- The action on the first copy. -/
theorem smul_coverCopy_true (g : Multiplicative (ZMod p)) (y : RootSpace p col.angle) :
    g • μ.coverCopy col true y = μ.coverCopy col true (g • y) :=
  congrArg (μ.gluing col).inl (col.smul_inr p q g y)

/-- The action on the second copy. -/
theorem smul_coverCopy_false (g : Multiplicative (ZMod p)) (y : RootSpace p col.angle) :
    g • μ.coverCopy col false y = μ.coverCopy col false (μ.twist g • y) :=
  (μ.smul_gluing_inr col g ((col.handle p q').inr y)).trans
    (congrArg (μ.gluing col).inr (col.smul_inr p q' (μ.twist g) y))

omit [T2Space N] in
/-- The action keeps the early part. -/
theorem smul_mem_earlyPart (g : Multiplicative (ZMod p)) {y : RootSpace p col.angle}
    (hy : y ∈ col.earlyPart p) : g • y ∈ col.earlyPart p := by
  rintro ⟨⟨v, t⟩, ht, e⟩
  refine hy ⟨(g⁻¹ • v, t), ⟨mem_univ _, ht.2⟩, ?_⟩
  have h := col.smul_lift p g⁻¹ (v, t)
  rw [← h, e, inv_smul_smul]

/-- The early parts of the two copies. -/
def earlySet (i : Bool) : TopologicalSpace.Opens (μ.Glued col) :=
  ⟨μ.coverCopy col i '' col.earlyPart p,
    (μ.isOpenEmbedding_coverCopy col i).isOpenMap _ (col.earlyPart p).isOpen⟩

/-- The early parts are invariant. -/
theorem smul_mem_earlySet : ∀ (i : Bool) (g : Multiplicative (ZMod p)),
    ∀ x ∈ μ.earlySet col i, g • x ∈ μ.earlySet col i
  | true => by
    rintro g _ ⟨y, hy, rfl⟩
    exact ⟨g • y, smul_mem_earlyPart col g hy, (μ.smul_coverCopy_true col g y).symm⟩
  | false => by
    rintro g _ ⟨y, hy, rfl⟩
    exact ⟨μ.twist g • y, smul_mem_earlyPart col _ hy, (μ.smul_coverCopy_false col g y).symm⟩

/-- The first piece of the cut. -/
def firstPiece : Set (μ.Glued col) :=
  firstCore (col.isCylinderEnd_coverEnd p q).isOpenEmbedding
    (μ.isCylinderEnd_secondEnd col).isOpenEmbedding

/-- The second piece of the cut. -/
def secondPiece : Set (μ.Glued col) :=
  secondCore (col.isCylinderEnd_coverEnd p q).isOpenEmbedding
    (μ.isCylinderEnd_secondEnd col).isOpenEmbedding univ

/-- The first piece is open. -/
theorem isOpen_firstPiece : IsOpen (μ.firstPiece col) :=
  (μ.gluing col).isOpenEmbedding_inl.isOpenMap _
    ((col.isCylinderEnd_coverEnd p q).isClosed_tail 0).isOpen_compl

/-- The second piece is open. -/
theorem isOpen_secondPiece : IsOpen (μ.secondPiece col) :=
  (μ.gluing col).isOpenEmbedding_inr.isOpenMap _
    (isOpen_univ.sdiff ((μ.isCylinderEnd_secondEnd col).isClosed_tail 0))

/-- The first piece is invariant. -/
theorem smul_firstPiece (g : Multiplicative (ZMod p)) :
    g • μ.firstPiece col = μ.firstPiece col := by
  refine smul_set_eq_self (fun g => ?_) g
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨g • x, ?_, rfl⟩
  rintro ⟨z, hz, e⟩
  refine hx ⟨(g⁻¹ • z.1, z.2), ⟨mem_univ _, hz.2⟩, ?_⟩
  rw [← col.smul_coverEnd p q g⁻¹ z, e, inv_smul_smul]

/-- The second piece is invariant. -/
theorem smul_secondPiece (g : Multiplicative (ZMod p)) :
    g • μ.secondPiece col = μ.secondPiece col := by
  refine smul_set_eq_self (fun g => ?_) g
  rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
  refine ⟨g • x, ⟨mem_univ _, ?_⟩, (μ.smul_gluing_inr col g x).symm⟩
  rintro ⟨z, hz, e⟩
  refine hx ⟨(g⁻¹ • z.1, z.2), ⟨mem_univ _, hz.2⟩, ?_⟩
  rw [← μ.smul_secondEnd col g⁻¹ z, e, inv_smul_smul]

/-- The early part of the first copy lies in the first piece. -/
theorem earlySet_true_subset : (μ.earlySet col true : Set (μ.Glued col)) ⊆ μ.firstPiece col := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨(col.handle p q).inr y, ?_, rfl⟩
  rintro ⟨z, ⟨-, hz⟩, e⟩
  have h := col.level_lt_one_of_mem_earlyPart (r := q) hy
  rw [← e, level_coverEnd] at h
  exact h.not_ge (Real.one_le_exp hz)

/-- The early part of the second copy lies in the second piece. -/
theorem earlySet_false_subset : (μ.earlySet col false : Set (μ.Glued col)) ⊆ μ.secondPiece col := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨(col.handle p q').inr y, ⟨mem_univ _, ?_⟩, rfl⟩
  rintro ⟨z, ⟨-, hz⟩, e⟩
  have h := col.level_lt_one_of_mem_earlyPart (r := q') hy
  rw [← (show col.coverEnd p q' (μ.homeo z.1, z.2) = (col.handle p q').inr y from e),
    level_coverEnd] at h
  exact h.not_ge (Real.one_le_exp hz)

variable {o : Manifold.Orientation (𝓡 4) (μ.Glued col)}
  (hO : IsOrientation fun (z : singularChain (μ.Glued col) 4) x => IsLocalCycleAt o z x)

include hO

/-- The classes of the first piece are those of the early part. -/
theorem classesIn_firstPiece :
    classesIn (μ.firstPiece col) 2 = classesIn (μ.earlySet col true : Set (μ.Glued col)) 2 := by
  refine classesIn_eq_of_exact hO (by norm_num) (k := 2) rfl even_two
    (μ.isOpen_firstPiece col) (μ.earlySet col true).isOpen (μ.earlySet_true_subset col)
    fun b hb he => ?_
  have he' : b ∈ coboundariesOn
      ((μ.gluing col).inl '' ((col.handle p q).inr '' col.earlyPart p)) 2 := by
    rw [← image_comp]
    exact he
  obtain ⟨c, hc⟩ := mem_coboundariesOn_succ.1 (col.mem_coboundariesOn_range_of_earlyPart
    (f := ⟨(μ.gluing col).inl, (μ.gluing col).continuous_inl⟩)
    (μ.gluing col).isOpenEmbedding_inl hb he')
  exact mem_coboundariesOn_succ.2 ⟨c, IsVanishingOn.mono hc (image_subset_range _ _)⟩

/-- The classes of the second piece are those of the early part. -/
theorem classesIn_secondPiece :
    classesIn (μ.secondPiece col) 2 = classesIn (μ.earlySet col false : Set (μ.Glued col)) 2 := by
  refine classesIn_eq_of_exact hO (by norm_num) (k := 2) rfl even_two
    (μ.isOpen_secondPiece col) (μ.earlySet col false).isOpen (μ.earlySet_false_subset col)
    fun b hb he => ?_
  let f : C(col.Filled p q', μ.Glued col) :=
    ⟨fun y => (μ.gluing col).inr y, (μ.gluing col).continuous_inr⟩
  have he' : b ∈ coboundariesOn (f '' ((col.handle p q').inr '' col.earlyPart p)) 2 := by
    rw [← image_comp]
    exact he
  obtain ⟨c, hc⟩ := mem_coboundariesOn_succ.1 (col.mem_coboundariesOn_range_of_earlyPart
    (f := f) (μ.gluing col).isOpenEmbedding_inr hb he')
  exact mem_coboundariesOn_succ.2 ⟨c, IsVanishingOn.mono hc (image_subset_range _ _)⟩

variable (hsmul : ∀ g : Multiplicative (ZMod p), o.Preserves o (g • · : μ.Glued col → μ.Glued col))
  {oC : Manifold.Orientation (𝓡 4) (RootSpace p col.angle)}
  (h₁ : oC.Preserves o (μ.coverCopy col true)) (h₂ : oC.Preserves (-o) (μ.coverCopy col false))

include hsmul h₁ h₂

/-- The early parts have opposite signatures. -/
theorem signatureOn_earlySet_false [Fintype (⊤ : Subgroup (Multiplicative (ZMod p)))] :
    (Oriented.selfPairing hO (k := 2) rfl).signatureOn
        (classesIn (μ.earlySet col false : Set (μ.Glued col)) 2) =
      -(Oriented.selfPairing hO (k := 2) rfl).signatureOn
        (classesIn (μ.earlySet col true : Set (μ.Glued col)) 2) ∧
    (Oriented.selfPairing hO (k := 2) rfl).signatureOn
        (classesIn (μ.earlySet col false : Set (μ.Glued col)) 2 ⊓
          fixedPart ⊤ (cohomologyRep (Multiplicative (ZMod p)) (μ.Glued col) 2)) =
      -(Oriented.selfPairing hO (k := 2) rfl).signatureOn
        (classesIn (μ.earlySet col true : Set (μ.Glued col)) 2 ⊓
          fixedPart ⊤ (cohomologyRep (Multiplicative (ZMod p)) (μ.Glued col) 2)) := by
  let G := Multiplicative (ZMod p)
  let X := μ.Glued col
  let P := Twist μ.twist X
  let oP : Manifold.Orientation (𝓡 4) P := o
  have hX : IsOrientation fun (z : singularChain X 4) x => IsLocalCycleAt (-o) z x :=
    Manifold.isOrientation_isLocalCycleAt _ (by simp) (by norm_num)
      fun x => BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := x)
  have hP : IsOrientation fun (z : singularChain P 4) x => IsLocalCycleAt oP z x := hO
  let U : TopologicalSpace.Opens P := μ.earlySet col true
  have hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U := fun g x hx =>
    μ.smul_mem_earlySet col true (μ.twist g) x hx
  let j₁ := μ.coverCopy col true
  let j₂ := μ.coverCopy col false
  have hj₁ := μ.isOpenEmbedding_coverCopy col true
  have hj₂ := μ.isOpenEmbedding_coverCopy col false
  obtain ⟨y₀⟩ : Nonempty (RootSpace p col.angle) :=
    ⟨col.lift p (β.lift p (0, 1), 0)⟩
  have : Nonempty (RootSpace p col.angle) := ⟨y₀⟩
  have hinv : ∀ y, invFun j₁ (j₁ y) = y := leftInverse_invFun hj₁.injective
  let f : U → X := fun x => j₂ (invFun j₁ (x.1 : X))
  let e : ↥(col.earlyPart p) → U := fun y => ⟨j₁ y.1, ⟨y.1, y.2, rfl⟩⟩
  have hfd : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f := by
    rintro ⟨_, y, hy, rfl⟩
    exact IsLocalDiffeomorphAt.comp (𝓡 4) X (g := fun z : X => j₂ (invFun j₁ z))
      (f := (Subtype.val : U → P))
      (Manifold.isLocalDiffeomorph_subtype_val U _)
      (Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := j₁)
        (μ.isLocalDiffeomorph_coverCopy col true y) (j' := j₂)
        (μ.isLocalDiffeomorph_coverCopy col false y)
        (Eventually.of_forall fun z => congrArg j₂ (hinv z)))
  have hfi : Injective f := by
    rintro ⟨_, y, hy, rfl⟩ ⟨_, y', hy', rfl⟩ h
    have h' : j₂ (invFun j₁ (j₁ y)) = j₂ (invFun j₁ (j₁ y')) := h
    rw [hinv, hinv] at h'
    exact Subtype.ext (congrArg j₁ (hj₂.injective h'))
  have hf : IsOpenEmbedding f := hfd.isLocalHomeomorph.isOpenEmbedding_of_injective hfi
  have hrange : range f = (μ.earlySet col false : Set X) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨_, y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, (congrArg j₂ (hinv y)).symm⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨e ⟨y, hy⟩, congrArg j₂ (hinv y)⟩
  have hfs : ∀ (g : G) (x : U), f ⟨g • (x : P), hU g _ x.2⟩ = g • f x := by
    rintro g ⟨_, y, hy, rfl⟩
    show j₂ (invFun j₁ (μ.twist g • j₁ y)) = g • j₂ (invFun j₁ (j₁ y))
    rw [μ.smul_coverCopy_true col, hinv, hinv, μ.smul_coverCopy_false col]
  have hfo : (oP.restrictOpens U).Preserves (-o) f := by
    rintro ⟨_, y, hy, rfl⟩
    have hd₁ := (μ.isLocalDiffeomorph_coverCopy col true y).contMDiffAt.mdifferentiableAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    have hg : MDifferentiableAt (𝓡 4) (𝓡 4) (fun z : X => j₂ (invFun j₁ z)) (j₁ y) :=
      (Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := j₁)
        (μ.isLocalDiffeomorph_coverCopy col true y) (j' := j₂)
        (μ.isLocalDiffeomorph_coverCopy col false y)
        (Eventually.of_forall fun z => congrArg j₂ (hinv z))).contMDiffAt.mdifferentiableAt
          (by simp)
    refine Orientation.PreservesAt.comp (o' := o) (g := fun z : X => j₂ (invFun j₁ z))
      (f := (Subtype.val : U → X)) ?_ (oP.restrictOpens_preserves U _) hg
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
    show o.PreservesAt (-o) (fun z : X => j₂ (invFun j₁ z)) (j₁ y)
    exact Orientation.PreservesAt.of_comp_right (j := j₁) (w := y) (h₁ y)
      ((h₂ y).congr_of_eventuallyEq
        (Eventually.of_forall fun z => (congrArg j₂ (hinv z)).symm)) hg hd₁
  have hw := fun w => CassonGordon.signatureOn_classesIn_eq_of_opens (oP := oP) (oX := -o)
    hP hX U hU hf (hfd.contMDiff.of_le (by simp)) hfo hfs w
  rw [hrange] at hw
  have hneg : Oriented.selfPairing hX (k := 2) rfl = -Oriented.selfPairing hO (k := 2) rfl :=
    CassonGordon.selfPairing_neg_orientation hO hX
  have h1 := hw 1
  rw [weighted_one, weighted_one, hneg, signatureOn_neg] at h1
  have hF1 : -(Oriented.selfPairing hO (k := 2) rfl).signatureOn
      (classesIn (μ.earlySet col false : Set X) 2) =
      (Oriented.selfPairing hO (k := 2) rfl).signatureOn
        (classesIn (μ.earlySet col true : Set X) 2) := h1
  have hgX : ∀ g : G, MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X))
      (fun (z : singularChain X 4) x => IsLocalCycleAt (-o) z x)
      fun z x => IsLocalCycleAt (-o) z x := fun g =>
    CassonGordon.mapsOrientation_smul_of_preserves g
      ((μ.contMDiff_smul_glued col g).of_le (by simp))
      (Orientation.preserves_neg_neg_iff.2 (hsmul g))
  have hgP : ∀ g : G, MapsOrientation ((Homeomorph.smul g : P ≃ₜ P) : C(P, P))
      (fun (z : singularChain P 4) x => IsLocalCycleAt oP z x)
      fun z x => IsLocalCycleAt oP z x := fun g =>
    CassonGordon.mapsOrientation_smul_of_preserves g
      ((μ.contMDiff_smul_glued col (μ.twist g)).of_le (by simp)) (hsmul (μ.twist g))
  have := Oriented.finiteDimensional_middle hX (by norm_num) (k := 2) rfl
  have : FiniteDimensional ℚ (singularCohomologyB ℚ P ℚ 2) :=
    Oriented.finiteDimensional_middle hP (by norm_num) (k := 2) rfl
  have hinvX : ∀ g : G, g • (μ.earlySet col false : Set X) = μ.earlySet col false :=
    smul_set_eq_self (μ.smul_mem_earlySet col false)
  have hinvP : ∀ g : G, g • (U : Set P) = U := smul_set_eq_self hU
  have h2 := hw (subgroupReflection ⊤)
  rw [signatureOn_reflection_eq_sub ⊤ (Oriented.selfPairing_isSymm hX rfl even_two)
      (Oriented.selfPairing_cohomologyRep hX hgX rfl)
      (fun g x hx => Oriented.cohomologyRep_mem_classesIn_self hinvX g hx),
    signatureOn_reflection_eq_sub ⊤ (Oriented.selfPairing_isSymm hP rfl even_two)
      (Oriented.selfPairing_cohomologyRep hP hgP rfl)
      (fun g x hx => Oriented.cohomologyRep_mem_classesIn_self hinvP g hx),
    hneg, signatureOn_neg, signatureOn_neg,
    CassonGordon.fixedPart_twist μ.bijective.2 X 2] at h2
  have hF2 : -(Oriented.selfPairing hO (k := 2) rfl).signatureOn
      (classesIn (μ.earlySet col false : Set X) 2) -
      2 * -(Oriented.selfPairing hO (k := 2) rfl).signatureOn
        (classesIn (μ.earlySet col false : Set X) 2 ⊓ fixedPart ⊤ (cohomologyRep G X 2)) =
      (Oriented.selfPairing hO (k := 2) rfl).signatureOn
          (classesIn (μ.earlySet col true : Set X) 2) -
        2 * (Oriented.selfPairing hO (k := 2) rfl).signatureOn
          (classesIn (μ.earlySet col true : Set X) 2 ⊓ fixedPart ⊤ (cohomologyRep G X 2)) := h2
  exact ⟨by linarith, by linarith⟩

/-- **The glued manifold has no defect.** -/
theorem signatureOn_glued_eq_zero [CompactSpace (β.Surface p q)]
    [Fintype (⊤ : Subgroup (Multiplicative (ZMod p)))] :
    (Oriented.selfPairing hO (k := 2) rfl).signatureOn ⊤ = 0 ∧
      (Oriented.selfPairing hO (k := 2) rfl).signatureOn
        (fixedPart ⊤ (cohomologyRep (Multiplicative (ZMod p)) (μ.Glued col) 2)) = 0 := by
  let G := Multiplicative (ZMod p)
  let X := μ.Glued col
  have := Oriented.finiteDimensional_middle hO (by norm_num) (k := 2) rfl
  have hg : ∀ g : G, MapsOrientation ((Homeomorph.smul g : X ≃ₜ X) : C(X, X))
      (fun (z : singularChain X 4) x => IsLocalCycleAt o z x)
      fun z x => IsLocalCycleAt o z x := fun g =>
    CassonGordon.mapsOrientation_smul_of_preserves g
      ((μ.contMDiff_smul_glued col g).of_le (by simp)) (hsmul g)
  have ha := (col.isCylinderEnd_coverEnd p q).isOpenEmbedding
  have hb := (μ.isCylinderEnd_secondEnd col).isOpenEmbedding
  have hcut : ∀ w : MonoidAlgebra ℚ G, IsUnit w → w.mapDomain (·⁻¹) = w →
      ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G X 2) w).signatureOn ⊤ =
        ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G X 2) w).signatureOn
            (classesIn (μ.firstPiece col) 2) +
          ((Oriented.selfPairing hO (k := 2) rfl).weighted (cohomologyRep G X 2) w).signatureOn
            (classesIn (μ.secondPiece col) 2) := fun w hu hw => by
    refine Oriented.signatureOn_weighted_of_cut hO hg (by norm_num) (k := 2) rfl even_two hu hw
      (μ.isOpen_firstPiece col) (μ.isOpen_secondPiece col)
      (N := seam ha hb) (CassonGordon.isOpen_seam) ?_
      (CassonGordon.disjoint_firstCore_secondCore univ) (μ.smul_firstPiece col)
      (μ.smul_secondPiece col) fun b hb' hU _ => CassonGordon.coboundariesOn_seam hb' hU
    refine eq_univ_of_forall fun x => ?_
    rcases (CassonGordon.firstCore_union_secondCore_union_seam (ha := ha) (hb := hb)
      (ι := Unit) (S := fun _ => univ) (iUnion_const univ)).ge (mem_univ x) with (h | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (mem_iUnion.1 h).choose_spec)
    · exact Or.inr h
  obtain ⟨e1, e2⟩ := μ.signatureOn_earlySet_false col hO hsmul h₁ h₂
  have hs := Oriented.selfPairing_isSymm hO (k := 2) rfl even_two
  have hρ := Oriented.selfPairing_cohomologyRep hO hg (k := 2) rfl
  have hinv : ∀ i, ∀ g : G,
      g • (μ.earlySet col i : Set X) = μ.earlySet col i := fun i =>
    smul_set_eq_self (μ.smul_mem_earlySet col i)
  have hone := hcut 1 isUnit_one (by simp [MonoidAlgebra.one_def])
  rw [weighted_one, μ.classesIn_firstPiece col hO, μ.classesIn_secondPiece col hO, e1,
    add_neg_cancel] at hone
  have href := hcut (subgroupReflection ⊤) (isUnit_subgroupReflection ⊤)
    (mapDomain_inv_subgroupReflection ⊤)
  rw [μ.classesIn_firstPiece col hO, μ.classesIn_secondPiece col hO,
    signatureOn_reflection_eq_sub ⊤ hs hρ (fun _ _ _ => Submodule.mem_top),
    signatureOn_reflection_eq_sub ⊤ hs hρ
      (fun g x hx => Oriented.cohomologyRep_mem_classesIn_self (hinv true) g hx),
    signatureOn_reflection_eq_sub ⊤ hs hρ
      (fun g x hx => Oriented.cohomologyRep_mem_classesIn_self (hinv false) g hx),
    e1, e2, top_inf_eq, hone] at href
  exact ⟨hone, by linarith⟩

end Matching

end Collar

end FurtherProofs.RationalSurgery.Knot.CassonGordon
