import Canon.Lemmas.FurtherNotions.FilledBordism.HalfBoundary
import Canon.Lemmas.FurtherNotions.FilledBordism.HeightEdge
import Canon.Lemmas.FurtherNotions.FilledBordism.SlabTangent

/-!
# The half of a slice of a bordism as a manifold with boundary

## Main definitions and results

* `FurtherNotions.IsHalfSlice`: a manifold with boundary, embedded as the half of a slice of a bordism.
-/

open Bundle Module Set Function Topology HigherBord FusionFieldTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

section Frame

variable {X : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {n : ℕ} {F V : Type} [AddCommGroup V] [Module ℝ V] {x : X} {T : V ≃ₗ[ℝ] E x}
  {f : OrthonormalFrameB (n + 1) E} {v : Fin (n + 1) → V}
  (hv : ∀ i, (⟨x, T (v i)⟩ : TotalSpace F E) = ⟨f.proj, f.basis i⟩)

include hv

/-- Vectors that a linear isomorphism takes to a frame are independent. -/
theorem linearIndependent_of_frame : LinearIndependent ℝ v := by
  obtain ⟨x', b⟩ := f
  obtain rfl : x = x' := congrArg TotalSpace.proj (hv 0)
  have h : T.toLinearMap ∘ v = b := funext fun i => TotalSpace.mk_inj.1 (hv i)
  exact .of_comp T.toLinearMap (h ▸ b.orthonormal.linearIndependent)

/-- Every vector is a combination of vectors that a linear isomorphism takes to a frame. -/
theorem exists_sum_smul_eq (w : V) : ∃ a : Fin (n + 1) → ℝ, ∑ i, a i • v i = w := by
  obtain ⟨x', b⟩ := f
  obtain rfl : x = x' := congrArg TotalSpace.proj (hv 0)
  have hT i : T (v i) = b i := TotalSpace.mk_inj.1 (hv i)
  refine ⟨b.repr (T w), T.injective ?_⟩
  simp only [map_sum, map_smul, hT]
  exact b.sum_repr (T w)

/-- The value of a linear isomorphism at a combination of vectors that it takes to a frame. -/
theorem mk_sum_smul_eq (a : Fin (n + 1) → ℝ) :
    (⟨x, T (∑ i, a i • v i)⟩ : TotalSpace F E) = ⟨f.proj, ∑ i, a i • f.basis i⟩ := by
  obtain ⟨x', b⟩ := f
  obtain rfl : x = x' := congrArg TotalSpace.proj (hv 0)
  refine congrArg (TotalSpace.mk x) ?_
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun i _ => congrArg (a i • ·) (TotalSpace.mk_inj.1 (hv i))

end Frame

variable {m r : ℕ} [NeZero m] {X Q : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (m + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (m + 1))) E] {k : Fin (m + 1) → ℕ}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace m) W]
  [IsManifold (𝓡∂ m) ∞ W]

/-- The map `j` embeds the oriented manifold `W` as the part in the half-space of the slice of the
bordism `σ` at the height `c`: a downward vector and a positive basis of `W` are a frame. -/
structure IsHalfSlice (φ : Q → OrthonormalFrameB (m + 1) E)
    (σ : StrSimplex (EuclideanSpace ℝ (Fin (m + 1))) E r (m + 1) (m + 1) k 0) (c : ℝ)
    (o : Manifold.Orientation (𝓡∂ m) W) (j : W → (Fin r → ℝ) × (Fin (m + 1) → ℝ)) : Prop where
  contMDiff : ContMDiff (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin (m + 1) → ℝ)) ∞ j
  injective : Injective j
  range_eq : range j =
    {y | y ∈ bordismSlice σ.toPBordSimplex (Fin.last m) c ∧ 0 ≤ wallCoord r (m + 1) y}
  exists_frame x : ∃ (b : Basis (Fin m) ℝ (TangentSpace (𝓡∂ m) x))
    (ν : (ℕ → ℝ) × (Fin (m + 1) → ℝ)) (q : Q),
    (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x ∧
    ν.2 (Fin.last m) < 0 ∧ ∀ i, ((Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0),
      (Fin.cons ν fun i => extendZeroProd r (m + 1)
        (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin (m + 1) → ℝ)) j x (b i)) :
          Fin (m + 1) → (ℕ → ℝ) × (Fin (m + 1) → ℝ)) i),
      (⟨(φ q).proj, (φ q).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E)) ∈ σ.graphInf

namespace IsHalfSlice

variable {φ : Q → OrthonormalFrameB (m + 1) E}
  {σ : StrSimplex (EuclideanSpace ℝ (Fin (m + 1))) E r (m + 1) (m + 1) k 0} {c : ℝ}
  {o : Manifold.Orientation (𝓡∂ m) W} {j : W → (Fin r → ℝ) × (Fin (m + 1) → ℝ)}
  (h : IsHalfSlice φ σ c o j)

include h

theorem mem (x : W) : j x ∈ bordismPoints σ.toPBordSimplex ∧ (j x).2 (Fin.last m) = c ∧
    0 ≤ wallCoord r (m + 1) (j x) :=
  have := h.range_eq.subset ⟨x, rfl⟩
  ⟨this.1.1, this.1.2, this.2⟩

theorem mfderiv_mem (x : W) (u : TangentSpace (𝓡∂ m) x) :
    mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin (m + 1) → ℝ)) j x u ∈
      verticalSpace σ.M ((j x).1, (j x).2, ExtSimplex.vertex 0) :=
  σ.toPBordSimplex.mfderiv_mem_verticalSpace (fun w => (h.mem w).1)
    (h.contMDiff.mdifferentiableAt (by simp)) u

/-- The tangent vectors of the slice have no height. -/
theorem mfderiv_last (x : W) (u : TangentSpace (𝓡∂ m) x) :
    (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin (m + 1) → ℝ)) j x u).2 (Fin.last m) = 0 := by
  refine (mfderiv_clm_comp (heightCoord r (Fin.last m))
    (h.contMDiff.mdifferentiableAt (by simp)) u).symm.trans ?_
  rw [show (heightCoord r (Fin.last m) : _ → ℝ) ∘ j = fun _ => c from
    funext fun x => (h.mem x).2.1, mfderiv_const]
  rfl

/-- The point of the bordism under a point of the slice. -/
def point (x : W) : σ.M := ⟨((j x).1, (j x).2, ExtSimplex.vertex 0), (h.mem x).1⟩

/-- The frames along the slice, in terms of the structure of the bordism. -/
theorem exists_frame_triv (x : W) : ∃ (b : Basis (Fin m) ℝ (TangentSpace (𝓡∂ m) x))
    (v : Fin (m + 1) → verticalSpace σ.M (h.point x)) (q : Q),
    (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x ∧
    (v 0).1.2 (Fin.last m) < 0 ∧
    (∀ i, v (Fin.succ i) = ⟨_, h.mfderiv_mem x (b i)⟩) ∧
    ∀ i, (⟨σ.base (h.point x), σ.triv (h.point x) (v i)⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E) = ⟨(φ q).proj, (φ q).basis i⟩ := by
  obtain ⟨b, ν, q, hb, hν, hF⟩ := h.exists_frame x
  have key (i) : ∃ v : verticalSpace σ.M (h.point x), extendZeroProd r (m + 1) v.1 =
      (Fin.cons ν fun i => extendZeroProd r (m + 1)
        (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin (m + 1) → ℝ)) j x (b i)) :
          Fin (m + 1) → (ℕ → ℝ) × (Fin (m + 1) → ℝ)) i ∧
      (⟨σ.base (h.point x), σ.triv (h.point x) v⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E) = ⟨(φ q).proj, (φ q).basis i⟩ := by
    obtain ⟨⟨⟨y, w⟩, hy, hw⟩, e⟩ := hF i
    obtain rfl : y = ((j x).1, (j x).2, ExtSimplex.vertex 0) :=
      Total.toInf_injective (congrArg (fun z => z.1.1) e)
    exact ⟨⟨w, hw⟩, congrArg (fun z => z.1.2) e, congrArg Prod.snd e⟩
  choose v hv hvq using key
  refine ⟨b, v, q, hb, ?_, fun i => Subtype.ext ?_, hvq⟩
  · exact (congrArg (fun w : (ℕ → ℝ) × (Fin (m + 1) → ℝ) => w.2 (Fin.last m)) (hv 0)).trans_lt hν
  · exact extendZeroProd_injective r (m + 1) (hv i.succ)

theorem injective_mfderiv (x : W) :
    Injective (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin (m + 1) → ℝ)) j x) := by
  obtain ⟨b, v, q, -, -, hv, hq⟩ := h.exists_frame_triv x
  let D : TangentSpace (𝓡∂ m) x →ₗ[ℝ] verticalSpace σ.M (h.point x) :=
    LinearMap.codRestrict _ (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin (m + 1) → ℝ)) j x).toLinearMap
      (h.mfderiv_mem x)
  have hD : D ∘ b = v ∘ Fin.succ := funext fun i => (hv i).symm
  have hinj : Injective D := LinearMap.injective_of_linearIndependent (f := D) b.span_eq
    (hD ▸ (linearIndependent_of_frame hq).comp _ (Fin.succ_injective m))
  exact fun u u' e => hinj (Subtype.ext e)

/-- The tangent vectors of the bordism without height are those of the slice. -/
theorem exists_mfderiv_eq (x : W) {w : (Fin r → ℝ) × (Fin (m + 1) → ℝ)}
    (hw : w ∈ verticalSpace σ.M ((j x).1, (j x).2, ExtSimplex.vertex 0))
    (hw0 : w.2 (Fin.last m) = 0) :
    ∃ u, mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin (m + 1) → ℝ)) j x u = w := by
  obtain ⟨b, v, q, -, hν, hv, hq⟩ := h.exists_frame_triv x
  obtain ⟨a, ha⟩ := exists_sum_smul_eq hq ⟨w, hw⟩
  let D : TangentSpace (𝓡∂ m) x →ₗ[ℝ] (Fin r → ℝ) × (Fin (m + 1) → ℝ) :=
    (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin r → ℝ) × (Fin (m + 1) → ℝ)) j x).toLinearMap
  have ha' : a 0 • (v 0).1 + D (∑ i, a i.succ • b i) = w := by
    refine Eq.trans ?_ (congrArg Subtype.val ha)
    rw [Fin.sum_univ_succ, map_sum, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
    rw [hv, map_smul]
    rfl
  have h₀ : a 0 = 0 := by
    have h₁ : a 0 * (v 0).1.2 (Fin.last m) + (D (∑ i, a i.succ • b i)).2 (Fin.last m) =
        w.2 (Fin.last m) := congrArg (fun w => w.2 (Fin.last m)) ha'
    rw [show (D (∑ i, a i.succ • b i)).2 (Fin.last m) = 0 from h.mfderiv_last x _, hw0,
      add_zero] at h₁
    exact (mul_eq_zero.1 h₁).resolve_right hν.ne
  exact ⟨_, by rw [← ha', h₀, zero_smul, zero_add]; rfl⟩

end IsHalfSlice

/-- A point of `ℝ^r × ℝ^(m+1)` without its height. -/
def dropHeight (r m : ℕ) : (Fin r → ℝ) × (Fin (m + 1) → ℝ) →L[ℝ] (Fin r → ℝ) × (Fin m → ℝ) :=
  (ContinuousLinearMap.id ℝ _).prodMap
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.castSucc)

omit [NeZero m] in
/-- A point is given by its height and the rest. -/
theorem addHeight_dropHeight (y : (Fin r → ℝ) × (Fin (m + 1) → ℝ)) :
    addHeight r m (dropHeight r m y, y.2 (Fin.last m)) = y :=
  Prod.ext rfl (funext fun i => by
    induction i using Fin.lastCases with
    | last => exact addHeight_last _
    | cast i => exact addHeight_castSucc _ i)

omit [NeZero m] in
/-- Points of one height are determined by the rest. -/
theorem eq_of_dropHeight_eq {y z : (Fin r → ℝ) × (Fin (m + 1) → ℝ)}
    (h : dropHeight r m y = dropHeight r m z) (h' : y.2 (Fin.last m) = z.2 (Fin.last m)) :
    y = z := by
  rw [← addHeight_dropHeight y, h, h', addHeight_dropHeight]

theorem wallCoord_succ (r d : ℕ) (y : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) :
    wallCoord (r + 1) d y = y.1 0 :=
  (firstCoord_apply _).trans (dif_pos r.succ_pos)

namespace IsHalfSlice

variable {φ : Q → OrthonormalFrameB (m + 1) E}
  {σ : StrSimplex (EuclideanSpace ℝ (Fin (m + 1))) E (r + 1) (m + 1) (m + 1) k 0} {c : ℝ}
  {o : Manifold.Orientation (𝓡∂ m) W} {j : W → (Fin (r + 1) → ℝ) × (Fin (m + 1) → ℝ)}

theorem mfderiv_dropHeight (h : IsHalfSlice φ σ c o j) (x : W) (u : TangentSpace (𝓡∂ m) x) :
    mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin m → ℝ)) (dropHeight (r + 1) m ∘ j) x u =
      dropHeight (r + 1) m
        (mfderiv (𝓡∂ m) 𝓘(ℝ, (Fin (r + 1) → ℝ) × (Fin (m + 1) → ℝ)) j x u) :=
  mfderiv_clm_comp _ (h.contMDiff.mdifferentiableAt (by simp)) u

/-- The boundary of the half of a slice lies on the hyperplane. -/
theorem isBoundaryPoint_iff [CompactSpace W] (h : IsHalfSlice φ σ c o j)
    (htr : GraphInf.IsTransverse σ.I σ.graphInf) {i : Fin (k (Fin.last m) + 1)}
    (ha : (σ.I (Fin.last m)).a i (ExtSimplex.vertex 0) ≤ c)
    (hb : c ≤ (σ.I (Fin.last m)).b i (ExtSimplex.vertex 0)) (x : W) :
    (𝓡∂ m).IsBoundaryPoint x ↔ wallCoord (r + 1) (m + 1) (j x) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  exact isBoundaryPoint_iff_of_range_eq (isSubmanifold_bordismSlice ha hb)
    (fun y hy => isSubmersiveOnAt_bordismSlice ha hb htr hy) h.contMDiff.continuous h.injective
      h.range_eq x

/-- The half of a slice, without its height, is neatly embedded. -/
theorem isNeat [CompactSpace W] (h : IsHalfSlice φ σ c o j)
    (htr : GraphInf.IsTransverse σ.I σ.graphInf) {i : Fin (k (Fin.last m) + 1)}
    (ha : (σ.I (Fin.last m)).a i (ExtSimplex.vertex 0) ≤ c)
    (hb : c ≤ (σ.I (Fin.last m)).b i (ExtSimplex.vertex 0)) :
    IsNeat (n := m) (dropHeight (r + 1) m ∘ j) where
  contMDiff := (dropHeight (r + 1) m).contMDiff.comp h.contMDiff
  injective x y hxy := h.injective
    (eq_of_dropHeight_eq hxy ((h.mem x).2.1.trans (h.mem y).2.1.symm))
  injective_mfderiv x u v huv := h.injective_mfderiv x (eq_of_dropHeight_eq
    ((h.mfderiv_dropHeight x u).symm.trans (huv.trans (h.mfderiv_dropHeight x v)))
      ((h.mfderiv_last x u).trans (h.mfderiv_last x v).symm))
  nonneg x := (h.mem x).2.2.trans_eq (wallCoord_succ _ _ _)
  isBoundaryPoint_iff x := (h.isBoundaryPoint_iff htr ha hb x).trans
    (iff_of_eq (congrArg (· = 0) (wallCoord_succ _ _ _)))
  exists_mfderiv_ne_zero x hx := by
    obtain ⟨v, hv, hv₁, hv₀⟩ := exists_wallCoord_eq_one htr (h.mem x).1
      ((h.isBoundaryPoint_iff htr ha hb x).1 hx) i (ha.trans_eq (h.mem x).2.1.symm)
        ((h.mem x).2.1.trans_le hb)
    obtain ⟨u, rfl⟩ := h.exists_mfderiv_eq x (σ.toPBordSimplex.verticalSpace_eq_tangentSpace
      (eq_setOf_bordismPoints _) (h.point x).2 |>.ge hv) hv₀
    refine ⟨u, fun hu => one_ne_zero (hv₁.symm.trans ((wallCoord_succ _ _ _).trans ?_))⟩
    rw [h.mfderiv_dropHeight] at hu
    exact hu

end IsHalfSlice

end FurtherNotions
