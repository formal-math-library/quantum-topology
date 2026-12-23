import Canon.Lemmas.CombinatorialMap.Contraction
import Canon.Lemmas.FusionTheory.WalkerWang.LocalConfig
import Canon.Lemmas.LatticeConjectures.Basic
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VertexFamily
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Networks of vertex kernels on a trivalent ribbon graph

Each dart carries an object, the strings on its end of the edge, and each root a kernel. A
junction on a dart records the new and the old label of the edge and a basis vector of the strings
beside the old label. The contraction sums over a junction at each dart, with a matrix at each edge
between the junctions of the tail and of the head. When the objects are those of edge bundles and
the matrices are identities this is the operator of the bundles.

## Main definitions

* `LatticeConjectures.Junction`, `LatticeConjectures.kernelEntry`.
* `LatticeConjectures.linkedOperator`: the contraction with a matrix at each edge.
* `LatticeConjectures.networkOperator`: the operator of edge bundles.

## Main results

* `LatticeConjectures.linkedOperator_gauge`: a change of junctions at every dart may be moved
  from the kernels into the matrices of the edges.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M]

/-- A junction of strings with total object `X` on an edge: the new label, the old one and a basis
vector of `X` beside the old label. -/
abbrev Junction (T : FusionTheory M) (X : T.Obj) : Type u :=
  Σ a' a : M, (X ⊗ simpleObj T a).carrier a'

variable {T : FusionTheory M} {Zr Z₁ Z₂ : T.Obj}

/-- The index of a kernel at a vertex with old state `y`: the new total label, a row and a
column. -/
abbrev KernelIndex (Zr Z₁ Z₂ : T.Obj) (y : Σ a b c, T.V a b c) : Type u :=
  Σ u : M, (Zr ⊗ simpleObj T y.2.2.1).carrier u ×
    ((Z₁ ⊗ simpleObj T y.1) ⊗ (Z₂ ⊗ simpleObj T y.2.1)).carrier u

/-- The new state and the junctions at the root and the two legs of an index. -/
def kernelTarget {y : Σ a b c, T.V a b c} (w : KernelIndex Zr Z₁ Z₂ y) :
    (Σ a b c, T.V a b c) × Junction T Zr × Junction T Z₁ × Junction T Z₂ :=
  (⟨w.2.2.1.1, w.2.2.1.2, w.1, w.2.2.2.2⟩, ⟨w.1, y.2.2.1, w.2.1⟩, ⟨w.2.2.1.1, y.1, w.2.2.2.1.1⟩,
    ⟨w.2.2.1.2, y.2.1, w.2.2.2.1.2⟩)

/-- The entry of a kernel at the old state `y`, the new state and the junctions at the root and at
the two legs. -/
noncomputable def kernelEntry (K : VertexKernel T Zr Z₁ Z₂) (y : Σ a b c, T.V a b c)
    (z : (Σ a b c, T.V a b c) × Junction T Zr × Junction T Z₁ × Junction T Z₂) : ℂ :=
  ∑ w : KernelIndex Zr Z₁ Z₂ y,
    if kernelTarget w = z then K y.1 y.2.1 y.2.2.1 y.2.2.2 w.1 w.2.1 w.2.2 else 0

/-- A sum against the entries of a kernel is a sum against its matrices. -/
theorem sum_mul_kernelEntry (K : VertexKernel T Zr Z₁ Z₂) (y : Σ a b c, T.V a b c)
    (φ : (Σ a b c, T.V a b c) × Junction T Zr × Junction T Z₁ × Junction T Z₂ → ℂ) :
    ∑ z, φ z * kernelEntry K y z =
      ∑ w : KernelIndex Zr Z₁ Z₂ y,
        φ (kernelTarget w) * K y.1 y.2.1 y.2.2.1 y.2.2.2 w.1 w.2.1 w.2.2 := by
  simp only [kernelEntry, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp

/-- The labels of a non-zero entry: the junctions go from the labels of the old state to those of
the new one. -/
theorem labels_of_kernelEntry_ne_zero {K : VertexKernel T Zr Z₁ Z₂} {y : Σ a b c, T.V a b c}
    {z : (Σ a b c, T.V a b c) × Junction T Zr × Junction T Z₁ × Junction T Z₂}
    (h : kernelEntry K y z ≠ 0) :
    (z.2.1.1 = z.1.2.2.1 ∧ z.2.2.1.1 = z.1.1 ∧ z.2.2.2.1 = z.1.2.1) ∧
      z.2.1.2.1 = y.2.2.1 ∧ z.2.2.1.2.1 = y.1 ∧ z.2.2.2.2.1 = y.2.1 := by
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨rfl, -⟩ := ite_ne_right_iff.1 hw
  exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] (Γ : CombinatorialMapB D V E F)
  (b : {dir : E → D // Γ.IsBranching dir})

/-- The roots at a vertex; in a branched trivalent graph there is one. -/
def rootsAt (v : V) : Finset D :=
  Finset.univ.filter fun r => Γ.vert r = v ∧ Γ.IsRoot b.1 r

/-- The factor of the root `r` at the local configurations `ℓ'` and `ℓ` of its vertex. -/
noncomputable def rootFactor {Z : D → T.Obj} (v : V)
    (K : ∀ r, VertexKernel T (Z r) (Z (Γ.firstLeg b.1 r)) (Z (Γ.secondLeg b.1 r)))
    (ℓ' ℓ : T.LocalConfig Γ v) (J : ∀ d, Junction T (Z d)) : ℂ :=
  ∑ r ∈ rootsAt Γ b v, ∑ y' : Σ a b c, T.V a b c, ∑ y : Σ a b c, T.V a b c,
    if stateConfig Γ b.1 v y' = ℓ' ∧ stateConfig Γ b.1 v y = ℓ then
      kernelEntry (K r) y (y', J r, J (Γ.firstLeg b.1 r), J (Γ.secondLeg b.1 r))
    else 0

/-- The contraction of kernels along the edges by the matrices `H`, from the tail to the head. -/
noncomputable def linkedOperator (Z : D → T.Obj)
    (K : ∀ r, VertexKernel T (Z r) (Z (Γ.firstLeg b.1 r)) (Z (Γ.secondLeg b.1 r)))
    (H : ∀ e, Junction T (Z (b.1 e)) → Junction T (Z (Γ.flip (b.1 e))) → ℂ) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun c' c => ∑ J : ∀ d, Junction T (Z d),
    (∏ e, H e (J (b.1 e)) (J (Γ.flip (b.1 e)))) *
      ∏ v, rootFactor Γ b v K (localConfig Γ b.1 c' v) (localConfig Γ b.1 c v) J)

/-- The identity matrix between the junctions at the two ends of an edge with one bundle. -/
noncomputable def bundleLink (X : E → T.Obj) (e : E)
    (j : Junction T (X (Γ.edge (b.1 e)))) (j' : Junction T (X (Γ.edge (Γ.flip (b.1 e))))) : ℂ :=
  if (⟨_, j⟩ : Σ e : E, Junction T (X e)) = ⟨_, j'⟩ then 1 else 0

/-- The kernels of edge bundles. -/
abbrev BundleKernels (X : E → T.Obj) : Type u :=
  ∀ r, VertexKernel T (X (Γ.edge r)) (X (Γ.edge (Γ.firstLeg b.1 r)))
    (X (Γ.edge (Γ.secondLeg b.1 r)))

/-- The operator of bundles of strings on the edges with kernels at the roots. -/
noncomputable def networkOperator (X : E → T.Obj) (K : BundleKernels Γ b X) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  linkedOperator Γ b (fun d => X (Γ.edge d)) K (bundleLink Γ b X)

variable {Γ b}

variable (hΓ : Γ.IsTrivalent)
include hΓ

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- A sum over families on the darts of a vertex is a sum over a root and its two legs. -/
theorem sum_dartsAt {β : D → Type*} [∀ d, Fintype (β d)] {r : D} {v : V} (hrv : Γ.vert r = v)
    (hr : Γ.IsRoot b.1 r)
    (φ : β r → β (Γ.firstLeg b.1 r) → β (Γ.secondLeg b.1 r) → ℂ)
    (N : ∀ d : {d // Γ.vert d = v}, β d.1 → ℂ) :
    ∑ x : ∀ d : {d // Γ.vert d = v}, β d.1,
        (∏ d, N d (x d)) * φ (x ⟨r, hrv⟩) (x ⟨_, (vert_legs r).1.trans hrv⟩)
          (x ⟨_, (vert_legs r).2.trans hrv⟩) =
      ∑ a, ∑ a₁, ∑ a₂, N ⟨r, hrv⟩ a * N ⟨_, (vert_legs r).1.trans hrv⟩ a₁ *
        N ⟨_, (vert_legs r).2.trans hrv⟩ a₂ * φ a a₁ a₂ := by
  classical
  subst hrv
  have hcases : ∀ d, Γ.vert d = Γ.vert r →
      d = r ∨ d = Γ.firstLeg b.1 r ∨ d = Γ.secondLeg b.1 r := by
    intro d hd
    unfold firstLeg secondLeg
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hd with h | h | h <;> split_ifs <;> simp [h]
  have hne : Γ.firstLeg b.1 r ≠ r ∧ Γ.secondLeg b.1 r ≠ r ∧
      Γ.secondLeg b.1 r ≠ Γ.firstLeg b.1 r := by
    unfold firstLeg secondLeg
    split_ifs <;>
      simp [hΓ.rot_ne, hΓ.rot_rot_ne, (hΓ.rot_ne _).symm]
  have hu : (Finset.univ : Finset {d // Γ.vert d = Γ.vert r}) =
      {⟨r, rfl⟩, ⟨_, (vert_legs (dir := b.1) r).1⟩, ⟨_, (vert_legs (dir := b.1) r).2⟩} := by
    ext ⟨d, hd⟩
    simpa using hcases d hd
  have h0 : ∀ (x : ∀ d : {d // Γ.vert d = Γ.vert r}, β d.1), (∏ d, N d (x d)) =
      N ⟨r, rfl⟩ (x ⟨r, rfl⟩) *
        N ⟨_, (vert_legs (dir := b.1) r).1⟩ (x ⟨_, (vert_legs (dir := b.1) r).1⟩) *
        N ⟨_, (vert_legs (dir := b.1) r).2⟩ (x ⟨_, (vert_legs (dir := b.1) r).2⟩) := by
    intro x
    rw [hu, Finset.prod_insert (by simp [hne.1.symm, hne.2.1.symm]),
      Finset.prod_insert (by simp [hne.2.2.symm]), Finset.prod_singleton, mul_assoc]
  simp only [h0, ← Fintype.sum_prod_type']
  refine Fintype.sum_bijective
    (fun x : ∀ d : {d // Γ.vert d = Γ.vert r}, β d.1 =>
      ((x ⟨r, rfl⟩, x ⟨_, (vert_legs r).1⟩, x ⟨_, (vert_legs r).2⟩) :
      β r × β (Γ.firstLeg b.1 r) × β (Γ.secondLeg b.1 r)))
    ⟨fun x x' h => ?_, fun a => ?_⟩ _
    (fun a => N ⟨r, rfl⟩ a.1 * N ⟨_, (vert_legs r).1⟩ a.2.1 * N ⟨_, (vert_legs r).2⟩ a.2.2 *
      φ a.1 a.2.1 a.2.2) (fun _ => rfl)
  · simp only [Prod.mk.injEq] at h
    funext ⟨d, hd⟩
    rcases hcases d hd with rfl | rfl | rfl
    exacts [h.1, h.2.1, h.2.2]
  · obtain ⟨a, a₁, a₂⟩ := a
    refine ⟨fun d => if h : d.1 = r then cast (congrArg β h.symm) a
      else if h₁ : d.1 = Γ.firstLeg b.1 r then cast (congrArg β h₁.symm) a₁
      else cast (congrArg β (((hcases d.1 d.2).resolve_left h).resolve_left h₁).symm) a₂, ?_⟩
    simp [hne]

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- At a vertex of a branched trivalent graph the factor has one root. -/
theorem rootFactor_eq {Z : D → T.Obj} {v : V} {r : D} (hrv : Γ.vert r = v)
    (hr : Γ.IsRoot b.1 r)
    (K : ∀ r, VertexKernel T (Z r) (Z (Γ.firstLeg b.1 r)) (Z (Γ.secondLeg b.1 r)))
    (ℓ' ℓ : T.LocalConfig Γ v) (J : ∀ d, Junction T (Z d)) :
    rootFactor Γ b v K ℓ' ℓ J = ∑ y' : Σ a b c, T.V a b c, ∑ y : Σ a b c, T.V a b c,
      if stateConfig Γ b.1 v y' = ℓ' ∧ stateConfig Γ b.1 v y = ℓ then
        kernelEntry (K r) y (y', J r, J (Γ.firstLeg b.1 r), J (Γ.secondLeg b.1 r))
      else 0 := by
  have h : rootsAt Γ b v = {r} := by
    ext d
    simp only [rootsAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hd => b.2.isRoot_unique hΓ (hd.1.trans hrv.symm) hd.2 hr,
      fun hd => hd ▸ ⟨hrv, hr⟩⟩
  rw [rootFactor, h, Finset.sum_singleton]

omit [Fintype V] [DecidableEq V] [DecidableEq E] hΓ in
/-- A sum over families on the darts of a product over the edges is the product of the sums over
the two ends of each edge. -/
theorem sum_tailsHeads {β : D → Type*} [∀ d, Fintype (β d)]
    (φ : ∀ e, β (b.1 e) → β (Γ.flip (b.1 e)) → ℂ) :
    ∑ J : ∀ d, β d, ∏ e, φ e (J (b.1 e)) (J (Γ.flip (b.1 e))) = ∏ e, ∑ j, ∑ j', φ e j j' := by
  classical
  have hsplit : ∀ d, d = b.1 (Γ.edge d) ∨ d = Γ.flip (b.1 (Γ.edge d)) :=
    fun d => (Γ.edge_eq_iff (b.1 (Γ.edge d)) d).1 (b.2.1 _)
  have hf : ∀ e, Γ.edge (Γ.flip (b.1 e)) = e :=
    fun e => (Γ.edge_flip_apply _).trans (b.2.1 e)
  have hbij : Function.Bijective fun (J : ∀ d, β d) e =>
      ((J (b.1 e), J (Γ.flip (b.1 e))) : β (b.1 e) × β (Γ.flip (b.1 e))) := by
    refine ⟨fun J J' h => funext fun d => ?_, fun p => ⟨fun d => if h : d = b.1 (Γ.edge d)
      then cast (congrArg β h.symm) (p (Γ.edge d)).1
      else cast (congrArg β ((hsplit d).resolve_left h).symm) (p (Γ.edge d)).2,
        funext fun e => ?_⟩⟩
    · rcases hsplit d with hd' | hd'
      · rw [hd']
        exact congrArg Prod.fst (congrFun h (Γ.edge d))
      · rw [hd']
        exact congrArg Prod.snd (congrFun h (Γ.edge d))
    · have key₁ : ∀ d e', e' = e → ∀ h : d = b.1 e',
          cast (congrArg β h.symm) (p e').1 ≍ (p e).1 := by
        rintro d _ rfl h
        exact cast_heq _ _
      have key₂ : ∀ d e', e' = e → ∀ h : d = Γ.flip (b.1 e'),
          cast (congrArg β h.symm) (p e').2 ≍ (p e).2 := by
        rintro d _ rfl h
        exact cast_heq _ _
      refine Prod.ext ?_ ?_
      · simp only
        rw [dif_pos (congrArg b.1 (b.2.1 e)).symm]
        exact eq_of_heq (key₁ _ _ (b.2.1 e) (congrArg b.1 (b.2.1 e)).symm)
      · simp only
        rw [dif_neg (by rw [hf e]; exact Γ.flip_ne _)]
        exact eq_of_heq (key₂ _ _ (hf e) (congrArg (fun e => Γ.flip (b.1 e)) (hf e)).symm)
  rw [Fintype.sum_bijective _ hbij _ (fun p => ∏ e, φ e (p e).1 (p e).2) fun J => rfl]
  refine (Fintype.prod_sum fun e (p : β (b.1 e) × β (Γ.flip (b.1 e))) => φ e p.1 p.2).symm.trans ?_
  simp only [Fintype.sum_prod_type]

omit hΓ [DecidableEq D] in
/-- The product over the vertices of a product over their darts is a product over the edges. -/
theorem prod_dartsAt {R : Type*} [CommSemiring R] [DecidableEq D] (φ : D → R) :
    (∏ v, ∏ d : {d // Γ.vert d = v}, φ d.1) = ∏ e, φ (b.1 e) * φ (Γ.flip (b.1 e)) :=
  (Fintype.prod_fiberwise Γ.vert φ).trans (Γ.prod_darts_eq_prod_edges b.2.1 φ)

omit hΓ in
/-- **Change of variables at the darts.** If at each vertex the tensor `f` is obtained from `f'`
by a matrix at each dart, these matrices may be moved into the matrices of the edges. -/
theorem contraction_gauge {β β' : D → Type*} [∀ d, Fintype (β d)] [∀ d, Fintype (β' d)]
    (f : ∀ v, (∀ d : {d // Γ.vert d = v}, β d.1) → ℂ)
    (f' : ∀ v, (∀ d : {d // Γ.vert d = v}, β' d.1) → ℂ) (N : ∀ d, β' d → β d → ℂ)
    (H : ∀ e, β (b.1 e) → β (Γ.flip (b.1 e)) → ℂ)
    (H' : ∀ e, β' (b.1 e) → β' (Γ.flip (b.1 e)) → ℂ)
    (hf : ∀ v j, f v j = ∑ x, (∏ d, N d.1 (x d) (j d)) * f' v x)
    (hH : ∀ e x x', H' e x x' =
      ∑ j, ∑ j', H e j j' * (N (b.1 e) x j * N (Γ.flip (b.1 e)) x' j')) :
    ∑ J : ∀ d, β d, (∏ e, H e (J (b.1 e)) (J (Γ.flip (b.1 e)))) * ∏ v, f v (fun d => J d.1) =
      ∑ Y : ∀ d, β' d, (∏ e, H' e (Y (b.1 e)) (Y (Γ.flip (b.1 e)))) *
        ∏ v, f' v (fun d => Y d.1) := by
  let Φ : (∀ d, β' d) ≃ (∀ v, ∀ d : {d // Γ.vert d = v}, β' d.1) :=
    { toFun := fun Y v d => Y d.1
      invFun := fun Y d => Y (Γ.vert d) ⟨d, rfl⟩
      left_inv := fun _ => rfl
      right_inv := fun Y => by
        funext v ⟨d, hd⟩
        subst hd
        rfl }
  simp only [hf, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm, ← Φ.sum_comp]
  refine Finset.sum_congr rfl fun Y _ => ?_
  simp only [Finset.prod_mul_distrib]
  have hd : ∀ J : ∀ d, β d, (∏ v, ∏ d : {d // Γ.vert d = v}, N d.1 (Φ Y v d) (J d.1)) =
      ∏ e, N (b.1 e) (Y (b.1 e)) (J (b.1 e)) *
        N (Γ.flip (b.1 e)) (Y (Γ.flip (b.1 e))) (J (Γ.flip (b.1 e))) :=
    fun J => prod_dartsAt fun d => N d (Y d) (J d)
  simp only [hd, ← mul_assoc, ← Finset.sum_mul, ← Finset.prod_mul_distrib]
  refine congrArg₂ (· * ·) ?_ rfl
  refine (sum_tailsHeads (Γ := Γ) (b := b) (β := β)
    fun e j j' => H e j j' * N (b.1 e) (Y (b.1 e)) j *
      N (Γ.flip (b.1 e)) (Y (Γ.flip (b.1 e))) j').trans (Finset.prod_congr rfl fun e _ => ?_)
  rw [hH]
  simp only [mul_assoc]

/-- The factor of a vertex as a function of the junctions at its darts alone. -/
noncomputable def rootTensor {Z : D → T.Obj} (v : V)
    (K : ∀ r, VertexKernel T (Z r) (Z (Γ.firstLeg b.1 r)) (Z (Γ.secondLeg b.1 r)))
    (ℓ' ℓ : T.LocalConfig Γ v) (x : ∀ d : {d // Γ.vert d = v}, Junction T (Z d.1)) : ℂ :=
  ∑ r : {d // Γ.vert d = v}, if Γ.IsRoot b.1 r.1 then
    ∑ y' : Σ a b c, T.V a b c, ∑ y : Σ a b c, T.V a b c,
      if stateConfig Γ b.1 v y' = ℓ' ∧ stateConfig Γ b.1 v y = ℓ then
        kernelEntry (K r.1) y (y', x r, x ⟨_, (vert_legs r.1).1.trans r.2⟩,
          x ⟨_, (vert_legs r.1).2.trans r.2⟩)
      else 0
    else 0

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The tensor of a vertex at the family of a root and its legs. -/
theorem rootTensor_eq {Z : D → T.Obj} {v : V} {r : D} (hrv : Γ.vert r = v)
    (hr : Γ.IsRoot b.1 r)
    (K : ∀ r, VertexKernel T (Z r) (Z (Γ.firstLeg b.1 r)) (Z (Γ.secondLeg b.1 r)))
    (ℓ' ℓ : T.LocalConfig Γ v) (x : ∀ d : {d // Γ.vert d = v}, Junction T (Z d.1)) :
    rootTensor v K ℓ' ℓ x = ∑ y' : Σ a b c, T.V a b c, ∑ y : Σ a b c, T.V a b c,
      if stateConfig Γ b.1 v y' = ℓ' ∧ stateConfig Γ b.1 v y = ℓ then
        kernelEntry (K r) y (y', x ⟨r, hrv⟩, x ⟨_, (vert_legs r).1.trans hrv⟩,
          x ⟨_, (vert_legs r).2.trans hrv⟩)
      else 0 := by
  rw [rootTensor, Finset.sum_eq_single (⟨r, hrv⟩ : {d // Γ.vert d = v})]
  · rw [if_pos hr]
  · rintro ⟨d, hd⟩ _ hne
    exact if_neg fun h => hne (Subtype.ext (b.2.isRoot_unique hΓ (hd.trans hrv.symm) h hr))
  · simp

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The factor of a vertex is its tensor at the junctions of its darts. -/
theorem rootFactor_eq_rootTensor {Z : D → T.Obj} (v : V)
    (K : ∀ r, VertexKernel T (Z r) (Z (Γ.firstLeg b.1 r)) (Z (Γ.secondLeg b.1 r)))
    (ℓ' ℓ : T.LocalConfig Γ v) (J : ∀ d, Junction T (Z d)) :
    rootFactor Γ b v K ℓ' ℓ J = rootTensor v K ℓ' ℓ fun d => J d.1 := by
  obtain ⟨r, ⟨hrv, hr⟩, -⟩ := b.2.existsUnique_isRoot hΓ v
  rw [rootFactor_eq hΓ hrv hr, rootTensor_eq hΓ hrv hr]

/-- **Change of junctions.** If the kernels `K` are obtained from `K'` by a matrix `N` at each
dart, and the matrices of the edges are carried by `N` to `H'`, the contractions agree. -/
theorem linkedOperator_gauge {Z Z' : D → T.Obj}
    {K : ∀ r, VertexKernel T (Z r) (Z (Γ.firstLeg b.1 r)) (Z (Γ.secondLeg b.1 r))}
    {K' : ∀ r, VertexKernel T (Z' r) (Z' (Γ.firstLeg b.1 r)) (Z' (Γ.secondLeg b.1 r))}
    {H : ∀ e, Junction T (Z (b.1 e)) → Junction T (Z (Γ.flip (b.1 e))) → ℂ}
    {H' : ∀ e, Junction T (Z' (b.1 e)) → Junction T (Z' (Γ.flip (b.1 e))) → ℂ}
    (N : ∀ d, Junction T (Z' d) → Junction T (Z d) → ℂ)
    (hK : ∀ r, Γ.IsRoot b.1 r → ∀ y y' jr j₁ j₂,
      kernelEntry (K r) y (y', jr, j₁, j₂) = ∑ xr, ∑ x₁, ∑ x₂,
        N r xr jr * N _ x₁ j₁ * N _ x₂ j₂ * kernelEntry (K' r) y (y', xr, x₁, x₂))
    (hH : ∀ e x x', H' e x x' =
      ∑ j, ∑ j', H e j j' * (N (b.1 e) x j * N (Γ.flip (b.1 e)) x' j')) :
    linkedOperator Γ b Z K H = linkedOperator Γ b Z' K' H' := by
  classical
  unfold linkedOperator
  congr 1
  ext c' c
  simp only [Matrix.of_apply, rootFactor_eq_rootTensor hΓ]
  refine contraction_gauge _ _ N H H' (fun v j => ?_) hH
  obtain ⟨r, ⟨hrv, hr⟩, -⟩ := b.2.existsUnique_isRoot hΓ v
  rw [rootTensor_eq hΓ hrv hr]
  simp only [rootTensor_eq hΓ hrv hr, Finset.mul_sum]
  refine Eq.symm ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs
  · rw [hK _ hr]
    subst hrv
    exact sum_dartsAt (β := fun d => Junction T (Z' d)) hΓ rfl hr
      (fun xr x₁ x₂ => kernelEntry (K' r) y (y', xr, x₁, x₂))
      fun d x => N d.1 x (j d)
  · simp

end LatticeConjectures
