import Canon.Lemmas.MatrixFactorization.CoordinateRing
import Canon.OblomkovRozansky.FreeHilbert
import Canon.OblomkovRozansky.Space

/-!
# The slice of the action of `G`

The group `G = GL_n` acts freely on the space `𝒳_(ℓ+1) = 𝔤 × (G × 𝔫)^(ℓ+1)`, and the points with
`g₁ = 1` are a slice.  In the coordinates `(X, g₁₂, g₂₃, …, Y₁, Y₂, …)` it is the space
`𝔤 × G^ℓ × 𝔫^(ℓ+1)` with an action of `B^(ℓ+1) × T_sc`.  For `ℓ = 1` it is the space `𝒳_2°` of
Oblomkov and Rozansky, for `ℓ = 2` their `𝒳_3°`.

## Main definitions

* `FurtherTheory.GSlice.sliceSpace n ℓ`: the slice of `𝒳_(ℓ+1)`.
* `FurtherTheory.GSlice.toSlice`: the projection `p_o` of `𝒳_(ℓ+1)` to its slice.
* `FurtherTheory.GSlice.slicePotential n`: the potential of `𝒳_2°`.
-/

noncomputable section

open Matrix MatrixFactorization OblomkovRozansky
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherTheory.GSlice

/-- A point `(X, g₁₂, g₂₃, …, Y₁, Y₂, …)` of `𝔤 × G^ℓ × 𝔫^(ℓ+1)`. -/
@[ext]
structure SlicePoint (n ℓ : ℕ) where
  /-- The matrix in `𝔤`. -/
  X : Matrix (Fin n) (Fin n) ℂ
  /-- The group elements between neighbouring copies. -/
  g : Fin ℓ → GL (Fin n) ℂ
  /-- The strictly upper triangular matrix of each copy. -/
  Y : Fin (ℓ + 1) → Matrix (Fin n) (Fin n) ℂ
  Y_strict : ∀ k i j, j ≤ i → Y k i j = 0

variable {n ℓ : ℕ}

/-! ### The group -/

/-- The projection of `G × B^ℓ × T_sc` to `B^ℓ × T_sc`. -/
def forgetG (n ℓ : ℕ) : EquivGroup (GL (Fin n) ℂ) n ℓ →* EquivGroup Unit n ℓ where
  toFun h := ((), h.2)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The embedding `(b₁, b₂, …, λ, μ) ↦ (b₁, b₁, b₂, …, λ, μ)` of `B^(ℓ+1) × T_sc` in
`G × B^(ℓ+1) × T_sc`, which preserves the points with `g₁ = 1`. -/
def stabilize (n ℓ : ℕ) : EquivGroup Unit n (ℓ + 1) →* EquivGroup (GL (Fin n) ℂ) n (ℓ + 1) where
  toFun h := (h.2.1 0, h.2)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A regular function on `B^ℓ × T_sc` is one on `G × B^ℓ × T_sc`. -/
theorem comp_forgetG_mem {a : EquivGroup Unit n ℓ → ℂ} (ha : a ∈ equivGroupRing unitFunctions n ℓ) :
    (fun h => a (forgetG n ℓ h)) ∈ equivGroupRing (regularFunctions (Fin n) ℂ) n ℓ := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ((⟨c, -, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hy
    · exact Subalgebra.algebraMap_mem _ (c ())
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨p, rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨p, rfl⟩))
    · refine Algebra.subset_adjoin (Or.inr ?_)
      rcases hy with rfl | rfl | rfl | rfl <;> simp [forgetG]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- A regular function on `G × B^(ℓ+1) × T_sc` restricts to one on the stabilizer. -/
theorem comp_stabilize_mem {a : EquivGroup (GL (Fin n) ℂ) n (ℓ + 1) → ℂ}
    (ha : a ∈ equivGroupRing (regularFunctions (Fin n) ℂ) n (ℓ + 1)) :
    (fun h => a (stabilize n ℓ h)) ∈ equivGroupRing unitFunctions n (ℓ + 1) := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ((⟨c, hc, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hy
    · induction hc using Algebra.adjoin_induction with
      | mem u hu =>
        rcases hu with ⟨p, rfl⟩ | rfl
        · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(0, p), rfl⟩)))
        · convert Subalgebra.prod_mem (equivGroupRing unitFunctions n (ℓ + 1))
            (t := Finset.univ) fun (i : Fin n) _ =>
              (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(0, i), rfl⟩)) :
                (fun h : EquivGroup Unit n (ℓ + 1) => ((h.2.1 0 : GL (Fin n) ℂ).val i i)⁻¹) ∈
                  equivGroupRing unitFunctions n (ℓ + 1)) using 1
          funext h
          simp [stabilize, Matrix.det_of_isUpperTriangular (h.2.1 0).2, Finset.prod_inv_distrib]
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨p, rfl⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨p, rfl⟩))
    · refine Algebra.subset_adjoin (Or.inr ?_)
      rcases hy with rfl | rfl | rfl | rfl <;> simp [stabilize]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

namespace SlicePoint

/-- The point `(X, 1, Y₁, g₁₂, Y₂, g₁₂ g₂₃, Y₃, …)` of `𝒳_(ℓ+1)`. -/
def toConfig (p : SlicePoint n ℓ) : ConfigPoint n (ℓ + 1) where
  X := p.X
  g := Fin.partialProd p.g
  Y := p.Y
  Y_strict := p.Y_strict

/-- The point `(Ad g₁⁻¹ X, g₁⁻¹ g₂, g₂⁻¹ g₃, …, Y₁, Y₂, …)` of the slice. -/
def ofConfig (z : ConfigPoint n (ℓ + 1)) : SlicePoint n ℓ where
  X := ((z.g 0)⁻¹).val * z.X * (z.g 0).val
  g k := (z.g k.castSucc)⁻¹ * z.g k.succ
  Y := z.Y
  Y_strict := z.Y_strict

/-- The projection to the slice is the identity on the slice. -/
theorem ofConfig_toConfig (p : SlicePoint n ℓ) : ofConfig p.toConfig = p :=
  SlicePoint.ext (by simp [toConfig, ofConfig]) (funext fun k => Fin.partialProd_right_inv p.g k)
    rfl

/-- The action of `B^(ℓ+1) × T_sc`: each copy of `B` acts on the group element before it on the
right, on the one after it on the left and on its `Y_k` by conjugation, the first one also by
conjugation on `X`, and `(λ, μ)` scales `X` by `λ⁻²` and every `Y_k` by `λ² μ²`. -/
instance : SMul (EquivGroup Unit n (ℓ + 1)) (SlicePoint n ℓ) where
  smul h p :=
    let q := torusScaling h.2.2
      ((h.2.1 0 : GL (Fin n) ℂ).val * p.X * ((h.2.1 0 : GL (Fin n) ℂ)⁻¹).val, fun k =>
        (h.2.1 k : GL (Fin n) ℂ).val * p.Y k * ((h.2.1 k : GL (Fin n) ℂ)⁻¹).val)
    { X := q.1
      g := fun k => (h.2.1 k.castSucc : GL (Fin n) ℂ) * p.g k * (h.2.1 k.succ : GL (Fin n) ℂ)⁻¹
      Y := q.2
      Y_strict := (stabilize n ℓ h • p.toConfig).Y_strict }

/-- The action on the group elements. -/
theorem smul_g (h : EquivGroup Unit n (ℓ + 1)) (p : SlicePoint n ℓ) (k : Fin ℓ) :
    (h • p).g k = (h.2.1 k.castSucc : GL (Fin n) ℂ) * p.g k * (h.2.1 k.succ : GL (Fin n) ℂ)⁻¹ :=
  rfl

/-- The embedding of the slice is equivariant. -/
theorem toConfig_smul (h : EquivGroup Unit n (ℓ + 1)) (p : SlicePoint n ℓ) :
    (h • p).toConfig = stabilize n ℓ h • p.toConfig := by
  refine ConfigPoint.ext rfl (funext fun k => ?_) rfl
  show Fin.partialProd (h • p).g k =
    (h.2.1 0 : GL (Fin n) ℂ) * Fin.partialProd p.g k * (h.2.1 k : GL (Fin n) ℂ)⁻¹
  induction k using Fin.induction with
  | zero => simp
  | succ k ih => rw [Fin.partialProd_succ, Fin.partialProd_succ, ih, smul_g]; group

instance : MulAction (EquivGroup Unit n (ℓ + 1)) (SlicePoint n ℓ) :=
  letI := MulAction.compHom (ConfigPoint n (ℓ + 1)) (stabilize n ℓ)
  (Function.LeftInverse.injective ofConfig_toConfig).mulAction toConfig toConfig_smul

/-- The regular functions: the polynomials in the entries of `X`, of the group elements, of the
`Y_k` and in the inverse determinants of the group elements. -/
def functions (n ℓ : ℕ) : Subalgebra ℂ (SlicePoint n ℓ → ℂ) :=
  Algebra.adjoin ℂ (Set.range (fun p : Fin n × Fin n => fun z => z.X p.1 p.2) ∪
    Set.range (fun p : Fin ℓ × Fin n × Fin n => fun z => (z.g p.1).val p.2.1 p.2.2) ∪
    Set.range (fun k : Fin ℓ => fun z => ((z.g k).val.det)⁻¹) ∪
    Set.range (fun p : Fin (ℓ + 1) × Fin n × Fin n => fun z => z.Y p.1 p.2.1 p.2.2))

/-- The entries of `X` are regular. -/
theorem X_mem (i j : Fin n) : (fun z : SlicePoint n ℓ => z.X i j) ∈ functions n ℓ :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨(i, j), rfl⟩)))

/-- The entries of the group elements are regular. -/
theorem g_mem (k : Fin ℓ) (i j : Fin n) :
    (fun z : SlicePoint n ℓ => (z.g k).val i j) ∈ functions n ℓ :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(k, i, j), rfl⟩)))

/-- The inverse determinants of the group elements are regular. -/
theorem detInv_mem (k : Fin ℓ) :
    (fun z : SlicePoint n ℓ => ((z.g k).val.det)⁻¹) ∈ functions n ℓ :=
  Algebra.subset_adjoin (Or.inl (Or.inr ⟨k, rfl⟩))

/-- The entries of the `Y_k` are regular. -/
theorem Y_mem (k : Fin (ℓ + 1)) (i j : Fin n) :
    (fun z : SlicePoint n ℓ => z.Y k i j) ∈ functions n ℓ :=
  Algebra.subset_adjoin (Or.inr ⟨(k, i, j), rfl⟩)

/-- A regular function on the slice pulls back to one on `𝒳_(ℓ+1)`. -/
theorem comp_ofConfig_mem {a : SlicePoint n ℓ → ℂ} (ha : a ∈ functions n ℓ) :
    (fun z => a (ofConfig z)) ∈ configRing n (ℓ + 1) := by
  have hg : ∀ k i j, (fun z : ConfigPoint n (ℓ + 1) => ((z.g k)⁻¹).val i j) ∈
      configRing n (ℓ + 1) := fun k i j => by
    simpa [Matrix.coe_units_inv] using
      matrixInv_mem (g_mem_configRing k) (detInv_mem_configRing k) i j
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨p, rfl⟩ | ⟨⟨k, p⟩, rfl⟩) | ⟨k, rfl⟩) | ⟨p, rfl⟩
    · exact matrixMul_mem (matrixMul_mem (hg 0) X_mem_configRing) (g_mem_configRing 0) p.1 p.2
    · exact matrixMul_mem (hg k.castSucc) (g_mem_configRing k.succ) p.1 p.2
    · convert mul_mem (matrixDet_mem (g_mem_configRing (n := n) k.castSucc))
        (detInv_mem_configRing k.succ) using 1
      funext z
      simp [ofConfig, Matrix.coe_units_inv, Matrix.det_nonsing_inv, mul_comm]
    · exact Y_mem_configRing p.1 p.2.1 p.2.2
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The entries of the products `g₁₂ g₂₃ ⋯` are regular. -/
theorem partialProd_mem (k : Fin (ℓ + 1)) (i j : Fin n) :
    (fun p : SlicePoint n ℓ => (Fin.partialProd p.g k).val i j) ∈ functions n ℓ := by
  induction k using Fin.induction generalizing i j with
  | zero =>
    simp only [Fin.partialProd_zero]
    exact Subalgebra.algebraMap_mem _ ((1 : GL (Fin n) ℂ).val i j)
  | succ k ih =>
    simp only [Fin.partialProd_succ]
    exact matrixMul_mem ih (g_mem k) i j

/-- The inverse determinants of the products `g₁₂ g₂₃ ⋯` are regular. -/
theorem partialProd_detInv_mem (k : Fin (ℓ + 1)) :
    (fun p : SlicePoint n ℓ => ((Fin.partialProd p.g k).val.det)⁻¹) ∈ functions n ℓ := by
  induction k using Fin.induction with
  | zero =>
    simp only [Fin.partialProd_zero]
    exact Subalgebra.algebraMap_mem _ (((1 : GL (Fin n) ℂ).val).det)⁻¹
  | succ k ih =>
    simp only [Fin.partialProd_succ, Units.val_mul, Matrix.det_mul, mul_inv]
    exact mul_mem ih (detInv_mem k)

/-- A regular function on `𝒳_(ℓ+1)` restricts to one on the slice. -/
theorem comp_toConfig_mem {a : ConfigPoint n (ℓ + 1) → ℂ} (ha : a ∈ configRing n (ℓ + 1)) :
    (fun p : SlicePoint n ℓ => a p.toConfig) ∈ functions n ℓ := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨k, rfl⟩) | ⟨p, rfl⟩
    · exact X_mem p.1 p.2
    · exact partialProd_mem p.1 p.2.1 p.2.2
    · exact partialProd_detInv_mem k
    · exact Y_mem p.1 p.2.1 p.2.2
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The action on the slice is regular. -/
theorem functions_smul {a : SlicePoint n ℓ → ℂ} (ha : a ∈ functions n ℓ) :
    (fun q : EquivGroup Unit n (ℓ + 1) × SlicePoint n ℓ => a (q.1 • q.2)) ∈
      prodRing (equivGroupRing unitFunctions n (ℓ + 1)) (functions n ℓ) := by
  suffices ∀ f ∈ prodRing (equivGroupRing (regularFunctions (Fin n) ℂ) n (ℓ + 1))
      (configRing n (ℓ + 1)), (fun q : EquivGroup Unit n (ℓ + 1) × SlicePoint n ℓ =>
        f (stabilize n ℓ q.1, q.2.toConfig)) ∈
          prodRing (equivGroupRing unitFunctions n (ℓ + 1)) (functions n ℓ) by
    convert this _ (configRing_smul (comp_ofConfig_mem ha)) using 1
    funext q
    rw [← toConfig_smul, ofConfig_toConfig]
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · exact fst_mem_prodRing (comp_stabilize_mem hc)
    · exact snd_mem_prodRing (comp_toConfig_mem hc)
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

end SlicePoint

/-! ### The slice and its projection -/

/-- The slice `𝔤 × G^ℓ × 𝔫^(ℓ+1)` of the action of `G` on `𝒳_(ℓ+1)`, with the action of
`B^(ℓ+1) × T_sc`. -/
def sliceSpace (n ℓ : ℕ) : BorelSpace Unit unitFunctions n (ℓ + 1) where
  Point := SlicePoint n ℓ
  ring := SlicePoint.functions n ℓ
  variety := isCoordinateRing_configRing.retract (fun _ => SlicePoint.comp_toConfig_mem)
    (fun _ => SlicePoint.comp_ofConfig_mem) SlicePoint.ofConfig_toConfig
  regular_inv _ _ := Algebra.mem_top
  regular_smul _ := SlicePoint.functions_smul

/-- The projection `p_o` of `𝒳_(ℓ+1)` to its slice: it carries `(X, g₁, Y₁, g₂, Y₂, …)` to
`(Ad g₁⁻¹ X, g₁⁻¹ g₂, g₂⁻¹ g₃, …, Y₁, Y₂, …)`. -/
def toSlice : (configurationSpace n (ℓ + 1)).Point → (sliceSpace n ℓ).Point :=
  SlicePoint.ofConfig

/-- The embedding of the slice in `𝒳_(ℓ+1)` as the set of the points with `g₁ = 1`. -/
def ofSlice : (sliceSpace n ℓ).Point → (configurationSpace n (ℓ + 1)).Point :=
  SlicePoint.toConfig

/-- The group element `g₁` of a point of `𝒳_(ℓ+1)`, as an element of `G × B^(ℓ+1) × T_sc`. -/
def frame (z : (configurationSpace n (ℓ + 1)).Point) : EquivGroup (GL (Fin n) ℂ) n (ℓ + 1) :=
  (ConfigPoint.g z 0, 1)

/-- The projection to the slice is the identity on the slice. -/
@[simp] theorem toSlice_ofSlice (p : (sliceSpace n ℓ).Point) : toSlice (ofSlice p) = p :=
  SlicePoint.ofConfig_toConfig p

/-- The element `g₁` is trivial on the slice. -/
@[simp] theorem frame_ofSlice (p : (sliceSpace n ℓ).Point) : frame (ofSlice p) = 1 :=
  Prod.ext (Fin.partialProd_zero (SlicePoint.g p)) rfl

/-- Every point is the translate by `g₁` of the point of the slice below it. -/
theorem frame_smul_ofSlice (z : (configurationSpace n (ℓ + 1)).Point) :
    frame z • ofSlice (toSlice z) = z := by
  suffices ∀ z : ConfigPoint n (ℓ + 1), ((z.g 0, 1) : EquivGroup (GL (Fin n) ℂ) n (ℓ + 1)) •
      (SlicePoint.ofConfig z).toConfig = z from this z
  intro z
  refine ConfigPoint.ext ?_ (funext fun k => ?_) (funext fun k => ?_)
  · simp [smul_X, SlicePoint.toConfig, SlicePoint.ofConfig, Matrix.mul_assoc]
  · simpa [smul_g, SlicePoint.toConfig, SlicePoint.ofConfig] using
      congrFun (Fin.partialProd_left_inv z.g) k
  · simp [smul_Y, SlicePoint.toConfig, SlicePoint.ofConfig]

/-- The embedding of the slice is equivariant. -/
theorem ofSlice_smul (h : EquivGroup Unit n (ℓ + 1)) (p : (sliceSpace n ℓ).Point) :
    ofSlice (h • p) = stabilize n ℓ h • ofSlice p :=
  SlicePoint.toConfig_smul h p

/-- How `g₁` changes under the action. -/
theorem mul_frame (h : EquivGroup (GL (Fin n) ℂ) n (ℓ + 1))
    (z : (configurationSpace n (ℓ + 1)).Point) :
    h * frame z = frame (h • z) * stabilize n ℓ (forgetG n (ℓ + 1) h) := by
  refine Prod.ext ?_ ((mul_one h.2).trans (one_mul h.2).symm)
  show h.1 * ConfigPoint.g z 0 = h.1 * ConfigPoint.g z 0 * (h.2.1 0 : GL (Fin n) ℂ)⁻¹ *
    (h.2.1 0 : GL (Fin n) ℂ)
  rw [inv_mul_cancel_right]

/-- The projection to the slice is equivariant, with the trivial action of `G` on the slice. -/
theorem toSlice_smul (h : EquivGroup (GL (Fin n) ℂ) n (ℓ + 1))
    (z : (configurationSpace n (ℓ + 1)).Point) :
    toSlice (h • z) = forgetG n (ℓ + 1) h • toSlice z := by
  have e : frame (h • z) • ofSlice (toSlice (h • z)) =
      frame (h • z) • ofSlice (forgetG n (ℓ + 1) h • toSlice z) := by
    rw [frame_smul_ofSlice, ofSlice_smul, ← SemigroupAction.mul_smul, ← mul_frame,
      SemigroupAction.mul_smul, frame_smul_ofSlice]
  rw [← toSlice_ofSlice (toSlice (h • z)), (MulAction.injective _) e, toSlice_ofSlice]

/-- A regular function on the slice pulls back to one on `𝒳_(ℓ+1)`. -/
theorem comp_toSlice_mem {a : (sliceSpace n ℓ).Point → ℂ} (ha : a ∈ (sliceSpace n ℓ).ring) :
    (fun z => a (toSlice z)) ∈ (configurationSpace n (ℓ + 1)).ring :=
  SlicePoint.comp_ofConfig_mem ha

/-- A regular function on `𝒳_(ℓ+1)` restricts to one on the slice. -/
theorem comp_ofSlice_mem {a : (configurationSpace n (ℓ + 1)).Point → ℂ}
    (ha : a ∈ (configurationSpace n (ℓ + 1)).ring) :
    (fun p => a (ofSlice p)) ∈ (sliceSpace n ℓ).ring :=
  SlicePoint.comp_toConfig_mem ha

/-- The map `g₁` to the group is regular. -/
theorem comp_frame_mem {a : EquivGroup (GL (Fin n) ℂ) n (ℓ + 1) → ℂ}
    (ha : a ∈ equivGroupRing (regularFunctions (Fin n) ℂ) n (ℓ + 1)) :
    (fun z => a (frame z)) ∈ (configurationSpace n (ℓ + 1)).ring := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ((⟨c, hc, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hy
    · induction hc using Algebra.adjoin_induction with
      | mem u hu =>
        rcases hu with ⟨p, rfl⟩ | rfl
        · exact g_mem_configRing 0 p.1 p.2
        · exact detInv_mem_configRing 0
      | algebraMap c => exact Subalgebra.algebraMap_mem _ c
      | add x y _ _ hx hy => exact add_mem hx hy
      | mul x y _ _ hx hy => exact mul_mem hx hy
    · exact Subalgebra.algebraMap_mem _ ((1 : Matrix (Fin n) (Fin n) ℂ) p.2.1 p.2.2)
    · exact Subalgebra.algebraMap_mem _ ((1 : Matrix (Fin n) (Fin n) ℂ) p.2 p.2)⁻¹
    · rcases hy with rfl | rfl | rfl | rfl <;> simp [frame, ← Pi.one_def]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- The map `g₁⁻¹` to the group is regular. -/
theorem comp_frame_inv_mem {a : EquivGroup (GL (Fin n) ℂ) n (ℓ + 1) → ℂ}
    (ha : a ∈ equivGroupRing (regularFunctions (Fin n) ℂ) n (ℓ + 1)) :
    (fun z => a (frame z)⁻¹) ∈ (configurationSpace n (ℓ + 1)).ring := by
  induction ha using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ((⟨c, hc, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hy
    · exact comp_frame_mem (a := fun h => c h.1⁻¹)
        (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨_, regularFunctions_inv_mem hc, rfl⟩))))
    · exact Subalgebra.algebraMap_mem _ ((1⁻¹ : GL (Fin n) ℂ).val p.2.1 p.2.2)
    · exact Subalgebra.algebraMap_mem _ ((1⁻¹ : GL (Fin n) ℂ).val p.2 p.2)⁻¹
    · rcases hy with rfl | rfl | rfl | rfl <;> simp [frame, ← Pi.one_def]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-! ### The potential -/

/-- The potential `Tr (X (Y₁ - Ad g Y₂))` of the slice `𝒳_2°` of `𝒳_2`. -/
def slicePotential (n : ℕ) : (sliceSpace n 1).Point → ℂ := fun (p : SlicePoint n 1) =>
  (p.X * (p.Y 0 - (p.g 0).val * p.Y 1 * ((p.g 0)⁻¹).val)).trace

/-- The potential of `𝒳_2` is that of its slice, pulled back. -/
theorem slicePotential_toSlice (z : (configurationSpace n 2).Point) :
    slicePotential n (toSlice z) = potential n z := by
  suffices ∀ z : ConfigPoint n 2, ((z.g 0)⁻¹).val * z.X * (z.g 0).val * (z.Y 0 -
      ((z.g 0)⁻¹ * z.g 1).val * z.Y 1 * (((z.g 0)⁻¹ * z.g 1)⁻¹).val) =
        ((z.g 0)⁻¹).val * (z.X * ((z.g 0).val * z.Y 0 * ((z.g 0)⁻¹).val -
          (z.g 1).val * z.Y 1 * ((z.g 1)⁻¹).val)) * (z.g 0).val from
    (congrArg Matrix.trace (this z)).trans (Matrix.trace_units_conj' _ _)
  intro z
  simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc, Units.mul_inv_cancel_left, Units.inv_mul, Matrix.mul_one]

end FurtherTheory.GSlice
