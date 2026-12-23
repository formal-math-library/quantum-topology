import Canon.Lemmas.Links3.Topology.PullbackBundle
import Canon.Lemmas.FurtherNotions.FilledBordism.ClassUnique.PositiveFamily
import Canon.Lemmas.FurtherNotions.FilledBordism.EmbeddedStructure
import Canon.Lemmas.Topology.PrincipalBundleInducing

/-!
# Extending maps from tangent spaces to the fibres of a classifying pair

Let the tangent spaces of an oriented manifold `M` be embedded in a Euclidean space `V`, and let `B`
be a manifold with a map to `M`.  Linear maps from the tangent spaces at the images of the points of
an open set of `B` to the fibres of a classifying pair of the rotation group that send positive
bases to positive families extend from every closed subset to `B`, as injective maps.

## Main results

* `FurtherNotions.exists_linearMap_of_equivariant`: frames and vectors that rotate together are a linear
  map.
* `FurtherNotions.exists_linearMaps_eqOn`: the extension.
-/

open Module Matrix Bundle Topology FusionFieldTheory Set FurtherNotions.SpinReduction
open scoped MatrixOrder Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {n : ℕ} {X Q : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [TopologicalSpace X] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E] in
/-- A vector of a fibre that is zero in the total space is zero. -/
theorem eq_zero_of_mk_eq {x x' : X} {u : E x} {u' : E x'}
    (h : (⟨x, u⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨x', u'⟩) (hu : u = 0) : u' = 0 := by
  cases h
  exact hu

/-- Frames of the fibres of `E` and vectors of `V` that are rotated together by the group of a
principal bundle define linear maps from `V` to the fibres: the coordinates of the value of `w` in
the frame are the inner products of `w` with the vectors. -/
theorem exists_linearMap_of_equivariant {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]
    [MulAction (rotationGroup n) P] {p : P → B}
    (hp : IsPrincipalBundle (rotationGroup n) p) {F : P → OrthonormalFrameB n E}
    (hF : Continuous F) (hFg : ∀ (g : rotationGroup n) z, F (g • z) = g.1 • F z)
    {v : P → Fin n → V} (hv : Continuous v)
    (hvg : ∀ (g : rotationGroup n) z j, v (g • z) j = ∑ i, g.1.1 j i • v z i) :
    ∃ (g : B → X) (A : ∀ y, V →ₗ[ℝ] E (g y)),
      Continuous (fun w : B × V => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g w.1) (A w.1 w.2)) ∧
      ∀ z w, (⟨g (p z), A (p z) w⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
        ⟨(F z).proj, ∑ i, inner ℝ (v z i) w • (F z).basis i⟩ := by
  let T : P → V → TotalSpace (EuclideanSpace ℝ (Fin n)) E :=
    fun z w => ⟨(F z).proj, ∑ i, inner ℝ (v z i) w • (F z).basis i⟩
  have hTinv : ∀ (g : rotationGroup n) z w, T (g • z) w = T z w := by
    intro g z w
    simp only [T, hvg]
    rw [hFg]
    exact mk_sum_inner_smul_basis_smul g.1 (F z) (v z) w
  choose s hs using hp.surjective
  have hTs : ∀ z w, T (s (p z)) w = T z w := fun z w => by
    obtain ⟨g, hg⟩ := hp.exists_smul_eq (hs (p z))
    exact (hTinv g (s (p z)) w).symm.trans (by rw [hg])
  have hA : ∀ y w, T (s y) w = ⟨(F (s y)).proj, (∑ i, ((innerSL ℝ
      (v (s y) i)).toLinearMap).smulRight ((F (s y)).basis i)) w⟩ :=
    fun y w => congrArg (TotalSpace.mk _) (by simp)
  refine ⟨fun y => (F (s y)).proj, fun y => ∑ i, ((innerSL ℝ
    (v (s y) i)).toLinearMap).smulRight ((F (s y)).basis i), ?_, fun z w =>
      (hA _ w).symm.trans (hTs z w)⟩
  refine (hp.isOpenQuotientMap.prodMap
    (IsOpenQuotientMap.id (X := V))).isQuotientMap.continuous_iff.2 ?_
  refine (continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E) Finset.univ
    (f := fun z : P × V => (F z.1).proj)
    (OrthonormalFrameB.continuous_proj.comp (hF.comp continuous_fst))
    (c := fun i z => inner ℝ (v z.1 i) z.2)
    (v := fun i z => (F z.1).basis i)
    (fun i _ => ((continuous_apply i).comp (hv.comp continuous_fst)).inner continuous_snd)
    (fun i _ => (OrthonormalFrameB.continuous_basis_apply i).comp (hF.comp continuous_fst))).congr
      fun z => ?_
  exact (hTs z.1 z.2).symm.trans (hA _ _)

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {H : Type} [TopologicalSpace H] {IM : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {o : Manifold.Orientation IM M} {L : ∀ m : M, TangentSpace IM m →ₗ[ℝ] V}

/-- The image of a tangent vector in the coordinates of a frame. -/
theorem eq_sum_inner_smul_of_isEmbeddedFrame {m : M} {v : Fin n → V}
    (h : IsEmbeddedFrame o L m v) (w : TangentSpace IM m) :
    L m w = ∑ i, inner ℝ (v i) (L m w) • v i := by
  obtain ⟨hv, b, -, hb⟩ := h
  have h1 : L m w = ∑ i, b.repr w i • v i := by
    conv_lhs => rw [← b.sum_repr w, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (congrArg _ (hb i))
  exact h1.trans (Finset.sum_congr rfl fun i _ => by rw [h1, hv.inner_right_fintype])

variable [NeZero n] [TopologicalSpace Q] [MulAction (rotationGroup n) Q] {pr : Q → X}
  {φ : Q → (orthonormalFrameBundle n E).TotalSpace}

/-- Let `A` be linear maps to the fibres of a classifying pair, over an open set `U` of a manifold
`B` with a map `β` to `M`, that send positive frames of the tangent spaces at the images under `β`
to positive families.  There are injective linear maps over the whole of `B` that agree with them
over a closed subset of `U`. -/
theorem exists_linearMaps_eqOn
    (hφ : IsClassifyingReduction (rotationGroup.inclusion n :
      rotationGroup n →* orthogonalGroup (Fin n) ℝ) pr φ)
    (hL : ∀ m, Function.Injective (L m))
    (hLc : Continuous fun ξ : TangentBundle IM M => L ξ.1 ξ.2)
    {B : Type} [TopologicalSpace B] [T2Space B] [NormalSpace B] [LocallyCompactSpace B]
    [SecondCountableTopology B] {d : ℕ}
    (hB : ∀ y : B, ∃ e : OpenPartialHomeomorph B (Fin d → ℝ), y ∈ e.source) (β : C(B, M))
    {K U : Set B} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) {g : B → X}
    {A : ∀ y, V →ₗ[ℝ] E (g y)}
    (hA : ContinuousOn (fun w : B × V =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g w.1) (A w.1 w.2)) (Prod.fst ⁻¹' U))
    (hpos : ∀ y ∈ U, ∀ z : EmbeddedFrames o L, z.proj = β y →
      IsPositiveFamily φ fun i => A y (z.vec i)) :
    ∃ (g' : B → X) (A' : ∀ y, V →ₗ[ℝ] E (g' y)),
      Continuous (fun w : B × V =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g' w.1) (A' w.1 w.2)) ∧
      (∀ y v, A' y (L (β y) v) = 0 → v = 0) ∧
      ∀ y ∈ K, ∀ v, (⟨g' y, A' y (L (β y) v)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
        ⟨g y, A y (L (β y) v)⟩ := by
  classical
  have : ContinuousSMul (rotationGroup n) Q := hφ.1.continuousSMul
  have := hφ.2.1.1
  have hP := EmbeddedFrames.isPrincipalBundle_proj (o := o) hL hLc
  let P := {z : B × EmbeddedFrames o L // z.2.proj = β z.1}
  let : MulAction (rotationGroup n) P :=
    { smul := fun h z => ⟨(z.1.1, h • z.1.2), z.2⟩
      one_smul := fun z => Subtype.ext (Prod.ext rfl (one_smul _ z.1.2))
      mul_smul := fun h k z => Subtype.ext (Prod.ext rfl (mul_smul h k z.1.2)) }
  have hp : IsPrincipalBundle (rotationGroup n) fun z : P => z.1.1 :=
    hP.pullback β fun _ _ => rfl
  let a : ∀ z : P, Fin n → E (g z.1.1) := fun z i => A z.1.1 (z.1.2.vec i)
  have ha : ∀ z : P, z.1.1 ∈ U → IsPositiveFamily φ (a z) := fun z hz => hpos _ hz _ z.2
  have hag : ∀ (h : rotationGroup n) (z : P), a (h • z) = fun j => ∑ i, h.1.1 j i • a z i :=
    fun h z => funext fun j => by
      change A z.1.1 (∑ i, h.1.1 j i • z.1.2.vec i) = _
      simp [a]
  -- over `U` the vectors, and their Gram matrix, depend continuously on the frame
  let D := {z : P // z.1.1 ∈ U}
  have hac : ∀ i, Continuous fun z : D =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g z.1.1.1) (a z.1 i) := fun i =>
    hA.comp_continuous ((continuous_fst.comp (continuous_subtype_val.comp
      continuous_subtype_val)).prodMk ((continuous_apply i).comp (EmbeddedFrames.continuous_vec.comp
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))))) fun z => z.2
  have hgc : Continuous fun z : D => g z.1.1.1 :=
    (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) E).comp (hac 0)
  have hG : Continuous fun z : D => gram ℝ (a z.1) := continuous_matrix fun i j =>
    Continuous.inner_bundle (F := EuclideanSpace ℝ (Fin n)) (E := E) (hac i) (hac j)
  have hW : Continuous fun z : D => invSqrt (gram ℝ (a z.1)) :=
    continuousOn_invSqrt.comp_continuous hG fun z =>
      posDef_gram_of_linearIndependent (ha z.1 z.2).linearIndependent
  -- the frames of the pair next to them
  choose q b hqb hb using fun z : D => (ha z.1 z.2).exists_eq_polarFamily hφ
  have hφi : IsInducing φ := hφ.1.isInducing_of_map_smul
    (orthonormalFrameBundle n E).isPrincipalBundle
    (χ := (rotationGroup.inclusion n :
      rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ)) .subtypeVal hφ.2.2.1
      hφ.2.2.2.1 hφ.2.2.2.2
  have hqc : Continuous q := by
    refine hφi.continuous_iff.2 (OrthonormalFrameB.isInducing_toProd.continuous_iff.2 ?_)
    refine (hgc.prodMk (continuous_pi fun j => continuous_totalSpace_sum_smul
      (F := EuclideanSpace ℝ (Fin n)) (E := E) Finset.univ hgc
      (c := fun i z => invSqrt (gram ℝ (a z.1)) j i) (v := fun i z => a z.1 i)
      (fun i _ => hW.matrix_elem j i) fun i _ => hac i)).congr fun z => ?_
    refine Eq.trans ?_ (congrArg (fun p : OrthonormalFrameB n E => (p.proj, fun i =>
      (⟨p.proj, p.basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E))) (hqb z)).symm
    exact Prod.ext rfl (funext fun j => congrArg (TotalSpace.mk _) (hb z j).symm)
  have hqg : ∀ (h : rotationGroup n) (z : D), q ⟨h • z.1, z.2⟩ = h • q z := by
    intro h z
    refine injective_of_isClassifyingReduction hφ ?_
    rw [hφ.2.2.2.2, hqb, hqb]
    refine congrArg (OrthonormalFrameB.mk (g z.1.1.1)) (DFunLike.ext _ _ fun j => ?_)
    refine (hb ⟨h • z.1, z.2⟩ j).trans ?_
    change polarFamily (a (h • z.1)) j = rotateBasis h.1 (b z) j
    rw [rotateBasis_apply, hag]
    exact (polarFamily_rotate (ha z.1 z.2).linearIndependent h.1.2 j).trans
      (Finset.sum_congr rfl fun i _ => congrArg _ (hb z i).symm)
  let f₀ : P → Q := fun z => if hz : z.1.1 ∈ U then q ⟨z, hz⟩ else Classical.arbitrary Q
  have hf₀ : ∀ z : D, f₀ z.1 = q z := fun z => dif_pos z.2
  obtain ⟨f, hfg, hff⟩ := exists_continuousMap_smul_eqOn_of_isClosed hp hB hφ.2.1.2 hK hU hKU
    (f₀ := f₀) (continuousOn_iff_continuous_domRestrict.2 (hqc.congr fun z => (hf₀ z).symm))
    fun z hz h => (hf₀ ⟨h • z, hz⟩).trans ((hqg h ⟨z, hz⟩).trans
      (congrArg (h • ·) (hf₀ ⟨z, hz⟩).symm))
  -- the positive matrices, deformed to the identity away from `K`
  obtain ⟨U₁, hU₁, hKU₁, hU₁U⟩ := normal_exists_closure_subset hK hU hKU
  obtain ⟨r, hr0, hr1, hr⟩ := exists_continuous_zero_one_of_isClosed hU₁.isClosed_compl hK
    (disjoint_compl_left_iff_subset.2 hKU₁)
  let N : P → Matrix (Fin n) (Fin n) ℝ := fun z =>
    r z.1.1 • polarMatrix (a z) + (1 - r z.1.1) • 1
  have hN0 : ∀ z : P, z.1.1 ∉ U₁ → N z = 1 := fun z hz => by
    simp [N, hr0 (show z.1.1 ∈ U₁ᶜ from hz)]
  have hN1 : ∀ z : P, z.1.1 ∈ K → N z = polarMatrix (a z) := fun z hz => by
    simp [N, hr1 hz]
  have hNpos : ∀ z, (N z).PosDef := by
    intro z
    by_cases hz : z.1.1 ∈ U₁
    · have h := posDef_polarMatrix (ha z (hU₁U (subset_closure hz))).linearIndependent
      rcases (hr z.1.1).2.eq_or_lt with h1 | h1
      · simpa [N, h1] using h
      · exact .posSemidef_add (h.posSemidef.smul (hr z.1.1).1) (PosDef.one.smul (sub_pos.2 h1))
    · exact (hN0 z hz).symm ▸ PosDef.one
  have hNg : ∀ (h : rotationGroup n) z, N (h • z) = h.1.1 * N z * h.1.1ᵀ := by
    intro h z
    have h1 : h.1.1 * h.1.1ᵀ = 1 := (mem_orthogonalGroup_iff (Fin n) ℝ).1 h.1.2
    by_cases hz : z.1.1 ∈ U₁
    · change r z.1.1 • polarMatrix (a (h • z)) + _ = _
      rw [hag, polarMatrix_rotate (ha z (hU₁U (subset_closure hz))).linearIndependent h.1.2]
      simp only [N, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, h1]
      rfl
    · rw [hN0 z hz, hN0 (h • z) hz, mul_one, h1]
  have hNc : Continuous N := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z.1.1 ∈ U
    · refine ContinuousOn.continuousAt (s := {z : P | z.1.1 ∈ U})
        (continuousOn_iff_continuous_domRestrict.2 ?_) ((hU.preimage hp.continuous).mem_nhds hz)
      have hr : Continuous fun z : D => r z.1.1.1 :=
        r.continuous.comp (hp.continuous.comp continuous_subtype_val)
      exact (hr.smul (hG.matrix_mul hW)).add ((continuous_const.sub hr).smul continuous_const)
    · refine (continuousAt_const (y := (1 : Matrix (Fin n) (Fin n) ℝ))).congr ?_
      filter_upwards [(isClosed_closure.isOpen_compl.preimage hp.continuous).mem_nhds
        fun h => hz (hU₁U h)] with z' hz'
      exact (hN0 z' fun h => hz' (subset_closure h)).symm
  let v : P → Fin n → V := fun z j => ∑ i, N z i j • z.1.2.vec i
  have hvc : Continuous v := continuous_pi fun j => continuous_finsetSum _ fun i _ =>
    (hNc.matrix_elem i j).smul ((continuous_apply i).comp (EmbeddedFrames.continuous_vec.comp
      (continuous_snd.comp continuous_subtype_val)))
  have hvg : ∀ (h : rotationGroup n) z j, v (h • z) j = ∑ i, h.1.1 j i • v z i := by
    intro h z j
    simp only [v, hNg]
    exact sum_conj_smul ((mem_orthogonalGroup_iff' (Fin n) ℝ).1 h.1.2) (N z) z.1.2.vec j
  have hFg : ∀ (h : rotationGroup n) z, φ (f (h • z)) = h.1 • φ (f z) := fun h z => by
    rw [hfg, hφ.2.2.2.2]
    rfl
  obtain ⟨g', A', hA', hgA⟩ := exists_linearMap_of_equivariant hp (F := fun z => φ (f z))
    (hφ.2.2.1.comp f.continuous) hFg hvc hvg
  -- a tangent vector in the coordinates of a frame
  have hco : ∀ (z : EmbeddedFrames o L) (m : M) (_ : z.proj = m) (w : TangentSpace IM m),
      L m w = ∑ i, inner ℝ (z.vec i) (L m w) • z.vec i := by
    rintro z _ rfl w
    exact eq_sum_inner_smul_of_isEmbeddedFrame z.2 w
  refine ⟨g', A', hA', fun y w hw => ?_, fun y hy w => ?_⟩
  · obtain ⟨z, rfl⟩ := hp.surjective y
    have h1 := eq_zero_of_mk_eq (hgA z (L _ w)) hw
    have h2 : ∀ i, inner ℝ (v z i) (L (β z.1.1) w) = 0 :=
      Fintype.linearIndependent_iff.1 (φ (f z)).basis.toBasis.linearIndependent _
        (by simpa using h1)
    have h3 : (fun i => inner ℝ (z.1.2.vec i) (L (β z.1.1) w)) ᵥ* N z = 0 := funext fun i => by
      refine Eq.trans ?_ (h2 i)
      simp only [v, sum_inner, real_inner_smul_left, vecMul, dotProduct]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have h4 := eq_zero_of_vecMul_eq_zero (hNpos z).det_pos.ne' h3
    refine hL _ ?_
    rw [map_zero, hco _ _ z.2 w]
    exact Finset.sum_eq_zero fun i _ => by rw [congrFun h4 i, Pi.zero_apply, zero_smul]
  · obtain ⟨z, rfl⟩ := hp.surjective y
    have hz := hKU hy
    have h1 : φ (f z) = OrthonormalFrameB.mk (g z.1.1) (b ⟨z, hz⟩) :=
      (congrArg φ ((hff hy).trans (hf₀ ⟨z, hz⟩))).trans (hqb ⟨z, hz⟩)
    refine (hgA z _).trans ((congrArg (fun p : OrthonormalFrameB n E => (⟨p.proj,
      ∑ i, inner ℝ (v z i) (L (β z.1.1) w) • p.basis i⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E)) h1).trans (congrArg (TotalSpace.mk _) ?_))
    change ∑ j, inner ℝ (v z j) (L (β z.1.1) w) • b ⟨z, hz⟩ j = _
    conv_rhs => rw [hco _ _ z.2 w, map_sum]
    simp only [v, hN1 z hy, hb, sum_inner, real_inner_smul_left, Finset.sum_smul, map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = _ • a z i
    rw [← sum_polarFamily (ha z hz).linearIndependent i, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]

end FurtherNotions
