import Canon.Lemmas.Bordism.Higher.ProductInterval
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.FurtherNotions.FilledBordism.EmbeddedStructure

/-!
# The product of a closed manifold with an interval as a structured bordism

A closed oriented manifold `N` of dimension `n`, embedded in `ℝ^r`, times an open interval in a new
direction is the manifold of a bordism of dimension `n + 1`, which has a structure for every
classifying pair of the inclusion of `SO(n + 1)` in `O(n + 1)`.

## Main definitions and results

* `FurtherNotions.slabMap n u`: the product of a map `u` to `ℝ^r` with the last direction of
  `ℝ^(n+1)`.
* `FurtherNotions.exists_strSimplex_slab`: the bordism and its structure.
-/

open Bundle Module Set Topology Filter CategoryTheory Opposite Simplicial HigherBord
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FurtherNotions

/-- The product of a bordism with the open unit interval, for any intervals in the new direction
that reach from `0` to `1`. -/
theorem exists_pBordSimplex_prodInterval {r n d l : ℕ} {k : Fin (d + 1) → ℕ}
    (σ : PBordSimplex r n d (fun i => k i.castSucc) l) (I : ∀ i, IntSimplex (k i) l)
    (hI : ∀ i : Fin d, I i.castSucc = σ.I i) (ha : ∀ s, (I (Fin.last d)).a 0 s = 0)
    (hb : ∀ s, (I (Fin.last d)).b (Fin.last _) s = 1) :
    ∃ τ : PBordSimplex r (n + 1) (d + 1) k l, τ.I = I ∧ τ.M = Total.prodInterval σ.M := by
  have hbox : boxFamily I = boxFamily (prodIntervals (k := k) σ.I) := by
    ext q
    rw [mem_boxFamily_prodIntervals]
    constructor
    · intro h
      exact ⟨fun i => hI i ▸ h i.castSucc, (ha q.2).symm.trans_lt (h (Fin.last d)).1,
        (h (Fin.last d)).2.trans_eq (hb q.2)⟩
    · rintro ⟨h1, h2⟩ i
      induction i using Fin.lastCases with
      | last => exact ⟨(ha q.2).trans_lt h2.1, h2.2.trans_eq (hb q.2).symm⟩
      | cast i => exact hI i ▸ h1 i
  let τ := σ.prodInterval (k := k)
  refine ⟨{ τ with
    I := I
    subset_box := fun x hx => hbox ▸ τ.subset_box x hx
    isClosed := fun x hx h => τ.isClosed x hx (hbox ▸ h)
    proper := fun A hA => τ.proper A (hbox ▸ hA)
    cut_submersive := fun i j x hx h1 h2 => ?_ }, rfl, rfl⟩
  induction i using Fin.lastCases with
  | last =>
    refine τ.cut_submersive (Fin.last d) j x hx ?_ ?_
    · simpa [τ, IntSimplex.unit] using hx.2.1.le
    · simpa [τ, IntSimplex.unit] using hx.2.2.le
  | cast i =>
    rw [hI] at h1 h2
    exact τ.cut_submersive i.castSucc j x hx (by simpa [τ] using h1) (by simpa [τ] using h2)

section SlabMap

variable {n r : ℕ} {E' H : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
  {IN : ModelWithCorners ℝ E' H} {N : Type} [TopologicalSpace N] [ChartedSpace H N]
  {u : N → Fin r → ℝ}

/-- The product of a map `u : N → ℝ^r` with the real line, in the last coordinate of
`ℝ^(n+1)`. -/
def slabMap (n : ℕ) (u : N → Fin r → ℝ) (z : ℝ × N) : (Fin r → ℝ) × (Fin (n + 1) → ℝ) :=
  (u z.2, Pi.single (Fin.last n) z.1)

theorem contMDiff_slabMap (hu : ContMDiff IN 𝓘(ℝ, Fin r → ℝ) ∞ u) :
    ContMDiff (𝓘(ℝ, ℝ).prod IN) 𝓘(ℝ, (Fin r → ℝ) × (Fin (n + 1) → ℝ)) ∞ (slabMap n u) :=
  (hu.comp contMDiff_snd).prodMk_space
    ((ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).contMDiff.comp
      contMDiff_fst)

theorem mfderiv_slabMap (hu : ContMDiff IN 𝓘(ℝ, Fin r → ℝ) ∞ u) (z : ℝ × N)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod IN) z) :
    mfderiv (𝓘(ℝ, ℝ).prod IN) 𝓘(ℝ, (Fin r → ℝ) × (Fin (n + 1) → ℝ)) (slabMap n u) z v =
      (mfderiv IN 𝓘(ℝ, Fin r → ℝ) u z.2 v.2, Pi.single (Fin.last n) v.1) := by
  have h1 := ((hu.mdifferentiableAt (by simp)).hasMFDerivAt (x := z.2)).comp z
    (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := IN) z)
  have h2 := (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) => ℝ)
    (Fin.last n)).hasMFDerivAt.comp z (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := IN) z)
  have h : HasMFDerivAt (𝓘(ℝ, ℝ).prod IN) 𝓘(ℝ, (Fin r → ℝ) × (Fin (n + 1) → ℝ))
      (slabMap n u) z _ := ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  rw [h.mfderiv]
  rfl

theorem isEmbedding_slabMap (hu : IsEmbedding u) : IsEmbedding (slabMap n u) := by
  have h : IsEmbedding (Pi.single (M := fun _ => ℝ) (Fin.last n)) :=
    (LinearMap.isClosedEmbedding_of_injective
      (f := LinearMap.single ℝ (fun _ : Fin (n + 1) => ℝ) (Fin.last n))
      (LinearMap.ker_eq_bot.2
        (Pi.single_injective (M := fun _ : Fin (n + 1) => ℝ) (Fin.last n)))).isEmbedding
  exact (hu.prodMap h).comp (Homeomorph.prodComm ℝ N).isEmbedding

end SlabMap

theorem finrank_real_prod_euclideanSpace (n : ℕ) :
    finrank ℝ (ℝ × EuclideanSpace ℝ (Fin n)) = n + 1 := by
  rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin, add_comm]

/-- A positive rescaling of the line does not change the orientation of a basis of its product with
a space. -/
theorem orientation_map_smul_prod {V ι : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ (ℝ × V)) {c : ℝ}
    (hc : 0 < c) : (b.map ((LinearEquiv.smulOfNeZero ℝ ℝ c hc.ne').prodCongr
      (LinearEquiv.refl ℝ V))).orientation = b.orientation := by
  rw [Basis.orientation_map, Orientation.map_eq_iff_det_pos _ _ (finrank_eq_card_basis b).symm,
    LinearEquiv.coe_prodCongr, LinearMap.det_prodMap, LinearMap.det_ring]
  exact (mul_pos hc one_pos).trans_eq (by simp)

section Structure

variable {n : ℕ} {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup (n + 1)) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (n + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (n + 1))) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1))) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle (n + 1) E).TotalSpace}
  {H : Type} [TopologicalSpace H] {IN : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {N : Type} [TopologicalSpace N] [CompactSpace N] [ChartedSpace H N] [IsManifold IN ∞ N]
  [BoundarylessManifold IN N] {r : ℕ} {u : N → Fin r → ℝ}

/-- **The product of a closed oriented manifold with an interval is a structured bordism**, whose
structure sends every positive basis with an orthonormal image to a frame of the classifying
pair. -/
theorem exists_strSimplex_slab
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion (n + 1) :
      Matrix.rotationGroup (n + 1) →* Matrix.orthogonalGroup (Fin (n + 1)) ℝ) pr φ)
    (o : Manifold.Orientation IN N)
    (hu : ContMDiff IN 𝓘(ℝ, Fin r → ℝ) ∞ u) (hinj : Function.Injective u)
    (hd : ∀ x, Function.Injective (mfderiv IN 𝓘(ℝ, Fin r → ℝ) u x))
    {K : Fin (n + 1) → ℕ} (I : ∀ i, IntSimplex (K i) 0)
    (hI : ∀ i : Fin n, (I i.castSucc).a 0 (ExtSimplex.vertex 0) < 0 ∧
      0 < (I i.castSucc).b (Fin.last _) (ExtSimplex.vertex 0))
    (hcut : ∀ (i : Fin n) t, (I i.castSucc).a t (ExtSimplex.vertex 0) ≤ 0 →
      ¬0 ≤ (I i.castSucc).b t (ExtSimplex.vertex 0))
    (ha : ∀ s, (I (Fin.last n)).a 0 s = 0) (hb : ∀ s, (I (Fin.last n)).b (Fin.last _) s = 1) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1))) E r (n + 1) (n + 1) K 0, σ.I = I ∧
      (σ.M = (fun z : ℝ × N => ((slabMap n u z).1, (slabMap n u z).2, ExtSimplex.vertex 0)) ''
        (Ioo 0 1 ×ˢ univ)) ∧
      ∀ z : ℝ × N, z.1 ∈ Ioo (0 : ℝ) 1 →
        ∀ b : Basis (Fin (n + 1)) ℝ (TangentSpace (𝓘(ℝ, ℝ).prod IN) z),
        (b.reindex (finCongr (finrank_real_prod_euclideanSpace n).symm)).orientation =
          ((-Manifold.lineOrientation).prod o).toFun z →
        Orthonormal ℝ (fun i => euclid r (n + 1)
          (mfderiv (𝓘(ℝ, ℝ).prod IN) 𝓘(ℝ, (Fin r → ℝ) × (Fin (n + 1) → ℝ))
            (slabMap n u) z (b i))) →
        ∃ q : Q, ∀ i, ((Total.toInf ((slabMap n u z).1, (slabMap n u z).2, ExtSimplex.vertex 0),
            extendZeroProd r (n + 1) (mfderiv (𝓘(ℝ, ℝ).prod IN)
              𝓘(ℝ, (Fin r → ℝ) × (Fin (n + 1) → ℝ)) (slabMap n u) z (b i))),
            (⟨(φ q).proj, (φ q).basis i⟩ :
              TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)) ∈ σ.graphInf := by
  let j : N → (Fin r → ℝ) × (Fin n → ℝ) := fun x => (u x, 0)
  have hj : ContMDiff IN 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j := hu.prodMk_space contMDiff_const
  have hjd : ∀ x v, (mfderiv IN 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x v).1 =
      mfderiv IN 𝓘(ℝ, Fin r → ℝ) u x v := fun x v => by
    have h := (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin n → ℝ)).hasMFDerivAt.comp x
      (hj.mdifferentiableAt (by simp)).hasMFDerivAt
    exact (congrArg (fun A => A v) h.mfderiv).symm
  obtain ⟨τ₀, hτ₀I, hτ₀M⟩ := FusionFieldTheory.exists_pBordSimplex_range_of_cuts hj
    (fun x y h => hinj (congrArg Prod.fst h))
    (fun x v w h => hd x (((hjd x v).symm.trans (congrArg Prod.fst h)).trans (hjd x w)))
    (fun i => I i.castSucc) (fun _ i => hI i) fun _ i t h1 h2 => absurd h2 (hcut i t h1)
  obtain ⟨τ, hτI, hτM⟩ :=
    exists_pBordSimplex_prodInterval τ₀ I (fun i => (congrFun hτ₀I i).symm) ha hb
  have hM : τ.M = (fun z : ℝ × N => ((slabMap n u z).1, (slabMap n u z).2,
      ExtSimplex.vertex 0)) '' (Ioo 0 1 ×ˢ univ) := by
    rw [hτM]
    ext y
    constructor
    · rintro ⟨hy, ht⟩
      obtain ⟨x, hx⟩ := hτ₀M.subset hy
      refine ⟨(y.2.1 (Fin.last n), x), ⟨ht, mem_univ _⟩,
        Prod.ext (congrArg (fun z : Total r n 0 => z.1) hx)
          (Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _))⟩
      induction i using Fin.lastCases with
      | last => exact Pi.single_eq_same _ _
      | cast i =>
        exact (Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne _).trans
          (congrFun (congrArg (fun z : Total r n 0 => z.2.1) hx) i)
    · rintro ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩
      refine ⟨hτ₀M.ge ⟨x, Prod.ext rfl (Prod.ext ?_ rfl)⟩, ?_⟩
      · exact funext fun i => (Pi.single_eq_of_ne (M := fun _ => ℝ) (Fin.castSucc_lt_last i).ne
          t).symm
      · have h : (slabMap n u (t, x)).2 (Fin.last n) = t := Pi.single_eq_same _ _
        change 0 < (slabMap n u (t, x)).2 (Fin.last n) ∧ (slabMap n u (t, x)).2 (Fin.last n) < 1
        rw [h]
        exact ht
  -- the open interval as an image of the real line
  let S : ℝ × N → ℝ × N := fun z => (Real.sigmoid z.1, z.2)
  have hS : ContMDiff (𝓘(ℝ, ℝ).prod IN) (𝓘(ℝ, ℝ).prod IN) ∞ S :=
    ((contDiff_sigmoid.of_le le_top).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hpos : ∀ s, 0 < deriv Real.sigmoid s := fun s => by
    rw [Real.deriv_sigmoid]
    exact mul_pos (Real.sigmoid_pos _) (sub_pos.2 (Real.sigmoid_lt_one _))
  have hSd : ∀ z v, mfderiv (𝓘(ℝ, ℝ).prod IN) (𝓘(ℝ, ℝ).prod IN) S z v =
      (deriv Real.sigmoid z.1 * v.1, v.2) := fun z v => by
    have h := ((differentiableAt_sigmoid (x := z.1)).hasDerivAt.hasFDerivAt.hasMFDerivAt.comp z
      (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := IN) z)).prodMk
        (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := IN) z)
    refine (congrArg (fun A => A v) h.mfderiv).trans ?_
    exact Prod.ext (mul_comm _ _) rfl
  have hcomp : ∀ z v, mfderiv (𝓘(ℝ, ℝ).prod IN) 𝓘(ℝ, (Fin r → ℝ) × (Fin (n + 1) → ℝ))
      (slabMap n u ∘ S) z v = mfderiv (𝓘(ℝ, ℝ).prod IN) 𝓘(ℝ, (Fin r → ℝ) × (Fin (n + 1) → ℝ))
        (slabMap n u) (S z) (deriv Real.sigmoid z.1 * v.1, v.2) := fun z v => by
    rw [mfderiv_comp z ((contMDiff_slabMap hu).mdifferentiableAt (by simp))
      (hS.mdifferentiableAt (by simp))]
    exact congrArg _ (hSd z v)
  have hinjd : ∀ z, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod IN)
      𝓘(ℝ, (Fin r → ℝ) × (Fin (n + 1) → ℝ)) (slabMap n u ∘ S) z) := fun z v w h => by
    have h' := ((mfderiv_slabMap hu (S z) _).symm.trans ((hcomp z v).symm.trans
      (h.trans (hcomp z w)))).trans (mfderiv_slabMap hu (S z) _)
    exact Prod.ext (mul_left_cancel₀ (hpos z.1).ne'
      (Pi.single_injective (M := fun _ : Fin (n + 1) => ℝ) _ (congrArg Prod.snd h')))
      (hd z.2 (congrArg Prod.fst h'))
  have hSr : ∀ z : ℝ × N, z.1 ∈ Ioo (0 : ℝ) 1 → ∃ s, S (s, z.2) = z := fun z hz => by
    obtain ⟨s, hs⟩ := Real.range_sigmoid.ge hz
    exact ⟨s, Prod.ext hs rfl⟩
  obtain ⟨σ, hσ, hfr⟩ := exists_strSimplex_of_isEmbedding
    (finrank_real_prod_euclideanSpace n) hφ ((-Manifold.lineOrientation).prod o)
    ((contMDiff_slabMap hu).comp hS)
    ((isEmbedding_slabMap (hu.continuous.isClosedEmbedding hinj).isEmbedding).comp
      ((IsEmbedding.subtypeVal.comp isEmbedding_sigmoid).prodMap IsEmbedding.id)) hinjd τ
    (hM.trans (by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨s, hs⟩ := hSr z hz.1
        exact ⟨(s, z.2), by simp only [Function.comp_apply, hs]⟩
      · rintro _ ⟨z, rfl⟩
        exact ⟨S z, ⟨⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩, mem_univ _⟩, rfl⟩))
  refine ⟨σ, (congrArg PBordSimplex.I hσ).trans hτI, (congrArg PBordSimplex.M hσ).trans hM,
    fun z hz b hb horth => ?_⟩
  obtain ⟨t, x⟩ := z
  obtain ⟨s, rfl⟩ := Real.range_sigmoid.ge hz
  let A : (ℝ × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.smulOfNeZero ℝ ℝ (deriv Real.sigmoid s)⁻¹ (inv_pos.2 (hpos s)).ne').prodCongr
      (LinearEquiv.refl ℝ _)
  let b₀ : Basis (Fin (n + 1)) ℝ (ℝ × EuclideanSpace ℝ (Fin n)) := b
  have hA : ∀ i, mfderiv (𝓘(ℝ, ℝ).prod IN) 𝓘(ℝ, (Fin r → ℝ) × (Fin (n + 1) → ℝ))
      (slabMap n u ∘ S) (s, x) (b₀.map A i) = mfderiv (𝓘(ℝ, ℝ).prod IN)
        𝓘(ℝ, (Fin r → ℝ) × (Fin (n + 1) → ℝ)) (slabMap n u) (Real.sigmoid s, x) (b i) := by
    intro i
    refine (hcomp (s, x) _).trans (congrArg _ (Prod.ext ?_ ?_))
    · exact mul_inv_cancel_left₀ (hpos s).ne' _
    · rfl
  obtain ⟨q, hq⟩ := hfr (s, x) (b₀.map A)
    ((orientation_map_smul_prod (b₀.reindex (finCongr (finrank_real_prod_euclideanSpace n).symm))
      (inv_pos.2 (hpos s))).trans hb)
    ((congrArg (Orthonormal ℝ) (funext fun i => congrArg (euclid r (n + 1)) (hA i))).mpr horth)
  exact ⟨q, fun i => (congrArg (fun w => ((Total.toInf ((slabMap n u (Real.sigmoid s, x)).1,
    (slabMap n u (Real.sigmoid s, x)).2, ExtSimplex.vertex 0), extendZeroProd r (n + 1) w),
      (⟨(φ q).proj, (φ q).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)) ∈
        σ.graphInf) (hA i)).mp (hq i)⟩

end Structure

end FurtherNotions
