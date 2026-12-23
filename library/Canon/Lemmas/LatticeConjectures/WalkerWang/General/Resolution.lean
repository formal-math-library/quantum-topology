import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Product

/-!
# Decompositions of the bundles of a network

If on each edge the identity of the bundle is a sum `∑ k, p k ≫ q k` through objects `Y k`, the
operator of a network is the sum, over a choice of `k` at each edge, of the operators with bundles
`Y k`, each kernel having `q` absorbed at the heads and `p` at the tails of its edges. With one
summand this is the sliding of an isomorphism along the edges.

## Main definitions

* `LatticeConjectures.junctionMap`: a morphism of bundles between their junctions.
* `LatticeConjectures.SplitFamily.restrict`: a family after morphisms of the bundles.

## Main results

* `LatticeConjectures.networkOperator_eq_sum`: the decomposition.
* `LatticeConjectures.networkOperator_smul`, `LatticeConjectures.networkOperator_congr`.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {Zr Z₁ Z₂ Yr Y₁ Y₂ X Y Z : T.Obj}

/-- The matrix of a morphism between junctions with the same labels, from source to target. -/
noncomputable def junctionMap (f : X ⟶ Y) : Junction T X → Junction T Y → ℂ
  | ⟨a', a, x⟩, ⟨b', b, y⟩ =>
    if h : b' = a' ∧ b = a then (f ▷ simpleObj T a) a' x (h.2 ▸ h.1 ▸ y) else 0

/-- The matrix of a morphism at given labels. -/
theorem junctionMap_mk (f : X ⟶ Y) {a' a : M} (x : (X ⊗ simpleObj T a).carrier a')
    (y : (Y ⊗ simpleObj T a).carrier a') :
    junctionMap f ⟨a', a, x⟩ ⟨a', a, y⟩ = (f ▷ simpleObj T a) a' x y :=
  dif_pos ⟨rfl, rfl⟩

/-- The labels of a non-zero entry of the matrix of a morphism. -/
theorem labels_of_junctionMap_ne_zero {f : X ⟶ Y} {j : Junction T X} {j' : Junction T Y}
    (h : junctionMap f j j' ≠ 0) : j'.1 = j.1 ∧ j'.2.1 = j.2.1 := by
  obtain ⟨a', a, x⟩ := j
  obtain ⟨b', b, y⟩ := j'
  exact by_contra fun hl => h (dif_neg hl)

/-- A sum over junctions of a function supported at given labels. -/
theorem sum_junction_eq {φ : Junction T X → ℂ} {a' a : M}
    (h : ∀ x, φ x ≠ 0 → x.1 = a' ∧ x.2.1 = a) :
    ∑ x, φ x = ∑ k : (X ⊗ simpleObj T a).carrier a', φ ⟨a', a, k⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single a' (fun b _ hb => Finset.sum_eq_zero fun k _ =>
    by_contra fun h0 => hb (h ⟨b, k⟩ h0).1) (by simp), Fintype.sum_sigma,
    Finset.sum_eq_single a (fun b _ hb => Finset.sum_eq_zero fun k _ =>
    by_contra fun h0 => hb (h ⟨a', b, k⟩ h0).2) (by simp)]

/-- The matrix of a composite. -/
theorem sum_junctionMap_mul_junctionMap (f : X ⟶ Y) (g : Y ⟶ Z) (j : Junction T X)
    (j'' : Junction T Z) :
    ∑ j', junctionMap f j j' * junctionMap g j' j'' = junctionMap (f ≫ g) j j'' := by
  obtain ⟨a', a, x⟩ := j
  obtain ⟨c', c, z⟩ := j''
  rw [sum_junction_eq fun _ h => labels_of_junctionMap_ne_zero (left_ne_zero_of_mul h)]
  by_cases h : c' = a' ∧ c = a
  · obtain ⟨rfl, rfl⟩ := h
    simp only [junctionMap_mk, comp_whiskerRight]
    exact Matrix.mul_apply.symm
  · rw [show junctionMap (f ≫ g) ⟨a', a, x⟩ ⟨c', c, z⟩ = 0 from dif_neg h]
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (dif_neg h)

/-- The matrix of a sum. -/
theorem sum_junctionMap {ι : Type*} [Fintype ι] (f : ι → (X ⟶ Y)) (j : Junction T X)
    (j' : Junction T Y) :
    ∑ k, junctionMap (f k) j j' = junctionMap (∑ k, f k) j j' := by
  obtain ⟨a', a, x⟩ := j
  obtain ⟨b', b, y⟩ := j'
  by_cases h : b' = a' ∧ b = a
  · obtain ⟨rfl, rfl⟩ := h
    simp only [junctionMap_mk, sum_whiskerRight]
    exact (hom_sum_apply _ _ _ _ _).symm
  · simp [show ∀ g : X ⟶ Y, junctionMap g ⟨a', a, x⟩ ⟨b', b, y⟩ = 0 from fun g => dif_neg h]

/-- The matrix of the identity. -/
theorem junctionMap_id (j j' : Junction T X) :
    junctionMap (𝟙 X) j j' = if j = j' then 1 else 0 := by
  obtain ⟨a', a, x⟩ := j
  obtain ⟨b', b, y⟩ := j'
  by_cases h : b' = a' ∧ b = a
  · obtain ⟨rfl, rfl⟩ := h
    simp only [junctionMap_mk, id_whiskerRight, Sigma.mk.inj_iff, heq_eq_eq, true_and]
    exact Matrix.one_apply
  · rw [if_neg fun e => h ⟨(congrArg (·.1) e).symm, (congrArg (·.2.1) e).symm⟩]
    exact dif_neg h

/-- Kernels that differ by matrices at the junctions have entries that differ by them. -/
theorem kernelEntry_eq_sum {K : VertexKernel T Zr Z₁ Z₂} {K' : VertexKernel T Yr Y₁ Y₂}
    (Nr : Junction T Zr → Junction T Yr → ℂ) (N₁ : Junction T Z₁ → Junction T Y₁ → ℂ)
    (N₂ : Junction T Z₂ → Junction T Y₂ → ℂ)
    (hr : ∀ x j, Nr x j ≠ 0 → j.1 = x.1 ∧ j.2.1 = x.2.1)
    (h₁ : ∀ x j, N₁ x j ≠ 0 → j.1 = x.1 ∧ j.2.1 = x.2.1)
    (h₂ : ∀ x j, N₂ x j ≠ 0 → j.1 = x.1 ∧ j.2.1 = x.2.1)
    (hK : ∀ a b c ψ u (kr : (Yr ⊗ simpleObj T c).carrier u) a'' b''
      (k₁ : (Y₁ ⊗ simpleObj T a).carrier a'') (k₂ : (Y₂ ⊗ simpleObj T b).carrier b'')
      (ψ'' : T.V a'' b'' u), K' a b c ψ u kr ⟨(a'', b''), (k₁, k₂), ψ''⟩ =
        ∑ xr, ∑ x₁, ∑ x₂, Nr ⟨u, c, xr⟩ ⟨u, c, kr⟩ * N₁ ⟨a'', a, x₁⟩ ⟨a'', a, k₁⟩ *
          N₂ ⟨b'', b, x₂⟩ ⟨b'', b, k₂⟩ * K a b c ψ u xr ⟨(a'', b''), (x₁, x₂), ψ''⟩)
    (y y' : Σ a b c, T.V a b c) (jr : Junction T Yr) (j₁ : Junction T Y₁) (j₂ : Junction T Y₂) :
    kernelEntry K' y (y', jr, j₁, j₂) = ∑ xr, ∑ x₁, ∑ x₂,
      Nr xr jr * N₁ x₁ j₁ * N₂ x₂ j₂ * kernelEntry K y (y', xr, x₁, x₂) := by
  by_cases h : (jr.1 = y'.2.2.1 ∧ j₁.1 = y'.1 ∧ j₂.1 = y'.2.1) ∧
      jr.2.1 = y.2.2.1 ∧ j₁.2.1 = y.1 ∧ j₂.2.1 = y.2.1
  · obtain ⟨⟨u, kr, ⟨a'', b''⟩, ⟨k₁, k₂⟩, ψ''⟩, hw⟩ :=
      exists_kernelTarget_eq (y := y) (y', jr, j₁, j₂) h
    simp only [kernelTarget, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
    refine (kernelEntry_kernelTarget K'
      (⟨u, kr, (a'', b''), (k₁, k₂), ψ''⟩ : KernelIndex Yr Y₁ Y₂ y)).trans ((hK ..).trans ?_)
    rw [sum_junction_eq (a' := u) (a := y.2.2.1) fun x hx => ?_]
    · refine Finset.sum_congr rfl fun xr _ => ?_
      rw [sum_junction_eq (a' := a'') (a := y.1) fun x hx => ?_]
      · refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [sum_junction_eq (a' := b'') (a := y.2.1) fun x hx => ?_]
        · refine Finset.sum_congr rfl fun x₂ _ => ?_
          have hx := kernelEntry_kernelTarget K
            (⟨u, xr, (a'', b''), (x₁, x₂), ψ''⟩ : KernelIndex Zr Z₁ Z₂ y)
          simp only [kernelTarget] at hx
          rw [hx]
        · exact (h₂ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul hx))).imp Eq.symm Eq.symm
      · obtain ⟨x₂, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
        exact (h₁ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)))).imp
          Eq.symm Eq.symm
    · obtain ⟨x₁, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      obtain ⟨x₂, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      exact (hr _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx)))).imp
        Eq.symm Eq.symm
  · refine Eq.trans (by_contra fun h0 => h (labels_of_kernelEntry_ne_zero h0))
      (Finset.sum_eq_zero fun xr _ => Finset.sum_eq_zero fun x₁ _ =>
        Finset.sum_eq_zero fun x₂ _ => by_contra fun h0 => h ?_).symm
    obtain ⟨a₀, b₀⟩ := hr _ _ (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h0)))
    obtain ⟨a₁, b₁⟩ := h₁ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h0)))
    obtain ⟨a₂, b₂⟩ := h₂ _ _ (right_ne_zero_of_mul (left_ne_zero_of_mul h0))
    obtain ⟨⟨e₀, e₁, e₂⟩, f₀, f₁, f₂⟩ :=
      labels_of_kernelEntry_ne_zero (right_ne_zero_of_mul h0)
    exact ⟨⟨a₀.trans e₀, a₁.trans e₁, a₂.trans e₂⟩, b₀.trans f₀, b₁.trans f₁, b₂.trans f₂⟩

/-- A sum against a column of a product of morphisms. -/
theorem sum_mul_tensorHom_apply {X₁ X₂ W₁ W₂ : T.Obj} (f : X₁ ⟶ W₁) (g : X₂ ⟶ W₂) {a b u : M}
    (x : W₁.carrier a) (y : W₂.carrier b) (i : T.V a b u) (φ : (X₁ ⊗ X₂).carrier u → ℂ) :
    ∑ t, φ t * (f ⊗ₘ g) u t ⟨(a, b), (x, y), i⟩ =
      ∑ x', ∑ y', f a x' x * g b y' y * φ ⟨(a, b), (x', y'), i⟩ := by
  refine (Fintype.sum_sigma _).trans ((Finset.sum_eq_single (a, b) (fun t _ ht =>
    Finset.sum_eq_zero fun p _ => mul_eq_zero_of_right _
      (tensorMap_apply_ne f g ht p _)) (by simp)).trans ?_)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
  refine (Finset.sum_eq_single i (fun i' _ hi => mul_eq_zero_of_right _
    ((tensorMap_apply_self f g x' y' i' x y i).trans (if_neg hi))) (by simp)).trans ?_
  exact (congrArg (_ * ·) ((tensorMap_apply_self f g x' y' i x y i).trans (if_pos rfl))).trans
    (mul_comm _ _)

/-- A family at a splitting vertex after morphisms of the bundles. -/
noncomputable def SplitFamily.restrict (ν : SplitFamily Zr Z₁ Z₂) (q : Yr ⟶ Zr) (p₁ : Z₁ ⟶ Y₁)
    (p₂ : Z₂ ⟶ Y₂) : SplitFamily Yr Y₁ Y₂ where
  app A B := q ▷ (A ⊗ B) ≫ ν.app A B ≫ (p₁ ▷ A ⊗ₘ p₂ ▷ B)
  naturality {A A' B B'} f g := by
    rw [whisker_exchange_assoc, reassoc_of% ν.naturality f g]
    simp only [Category.assoc, tensorHom_comp_tensorHom, whisker_exchange]

/-- The entries of a family at a splitting vertex after morphisms of the bundles. -/
theorem SplitFamily.kernelEntry_restrict (ν : SplitFamily Zr Z₁ Z₂) (q : Yr ⟶ Zr)
    (p₁ : Z₁ ⟶ Y₁) (p₂ : Z₂ ⟶ Y₂) (y y' : Σ a b c, T.V a b c) (jr : Junction T Yr)
    (j₁ : Junction T Y₁) (j₂ : Junction T Y₂) :
    kernelEntry (ν.restrict q p₁ p₂).kernel y (y', jr, j₁, j₂) =
      ∑ xr, ∑ x₁, ∑ x₂, junctionMap q jr xr * junctionMap p₁ x₁ j₁ * junctionMap p₂ x₂ j₂ *
        kernelEntry ν.kernel y (y', xr, x₁, x₂) := by
  refine kernelEntry_eq_sum (fun x j => junctionMap q j x) (junctionMap p₁) (junctionMap p₂)
    (fun x j h => (labels_of_junctionMap_ne_zero h).imp Eq.symm Eq.symm)
    (fun x j h => labels_of_junctionMap_ne_zero h) (fun x j h => labels_of_junctionMap_ne_zero h)
    (fun a b c ψ u kr a'' b'' k₁ k₂ ψ'' => ?_) y y' jr j₁ j₂
  have h : Yr ◁ splitting ψ ≫ (ν.restrict q p₁ p₂).app (simpleObj T a) (simpleObj T b) =
      q ▷ simpleObj T c ≫ (Zr ◁ splitting ψ ≫ ν.app (simpleObj T a) (simpleObj T b)) ≫
        (p₁ ▷ simpleObj T a ⊗ₘ p₂ ▷ simpleObj T b) := by
    simp only [SplitFamily.restrict, whisker_exchange_assoc, Category.assoc]
  simp only [SplitFamily.kernel, h, junctionMap_mk]
  refine (Matrix.mul_apply).trans (Finset.sum_congr rfl fun xr _ => ?_)
  refine (congrArg (_ * ·) (Matrix.mul_apply.trans
    (sum_mul_tensorHom_apply _ _ k₁ k₂ ψ'' _))).trans ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}}

/-- The morphism at a dart between the junctions of a bundle and of a summand: `p` at a tail,
`q` read backwards at a head. -/
noncomputable def dartMap (b : {dir : E → D // Γ.IsBranching dir}) (d : D) (p : X ⟶ Y) (q : Y ⟶ X)
    (x : Junction T X) (j : Junction T Y) : ℂ :=
  if b.1 (Γ.edge d) = d then junctionMap p x j else junctionMap q j x

variable (hΓ : Γ.IsTrivalent)
include hΓ

omit hΓ in
/-- The contraction is multilinear in the matrices of the edges. -/
theorem sum_linkedOperator {Z : D → T.Obj}
    (K : ∀ r, VertexKernel T (Z r) (Z (Γ.firstLeg b.1 r)) (Z (Γ.secondLeg b.1 r)))
    {ι : E → Type*} [∀ e, Fintype (ι e)]
    (H : ∀ e, ι e → Junction T (Z (b.1 e)) → Junction T (Z (Γ.flip (b.1 e))) → ℂ) :
    (∑ σ : ∀ e, ι e, linkedOperator Γ b Z K fun e => H e (σ e)) =
      linkedOperator Γ b Z K fun e j j' => ∑ k, H e k j j' := by
  classical
  simp only [linkedOperator, ← map_sum]
  congr 1
  ext c' c
  simp only [Matrix.sum_apply, Matrix.of_apply, Fintype.prod_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- **Decomposition of the bundles.** If `∑ k, p e k ≫ q e k` is the identity at every edge, the
operator is the sum over the choices of summands of those whose kernels arise by absorbing `q` at
the heads and `p` at the tails. -/
theorem networkOperator_eq_sum {X : E → T.Obj} (K : BundleKernels Γ b X) {ι : E → Type*}
    [∀ e, Fintype (ι e)] (W : ∀ e, ι e → T.Obj) (p : ∀ e k, X e ⟶ W e k)
    (q : ∀ e k, W e k ⟶ X e) (hpq : ∀ e, ∑ k, p e k ≫ q e k = 𝟙 (X e))
    (K' : ∀ σ : ∀ e, ι e, BundleKernels Γ b fun e => W e (σ e))
    (hK : ∀ σ r, Γ.IsRoot b.1 r → ∀ y y' jr j₁ j₂,
      kernelEntry (K' σ r) y (y', jr, j₁, j₂) = ∑ xr, ∑ x₁, ∑ x₂,
        dartMap b r (p _ _) (q _ _) xr jr *
          dartMap b (Γ.firstLeg b.1 r) (p _ _) (q _ _) x₁ j₁ *
          dartMap b (Γ.secondLeg b.1 r) (p _ _) (q _ _) x₂ j₂ *
          kernelEntry (K r) y (y', xr, x₁, x₂)) :
    networkOperator Γ b X K = ∑ σ : ∀ e, ι e, networkOperator Γ b (fun e => W e (σ e)) (K' σ) := by
  classical
  have h₁ : ∀ e, Γ.edge (b.1 e) = e := b.2.1
  have h₂ : ∀ e, Γ.edge (Γ.flip (b.1 e)) = e := fun e => (Γ.edge_flip_apply _).trans (h₁ e)
  -- the matrix of an edge whose bundle has gone through the summand `k`
  let H : ∀ e, ι e → Junction T (X (Γ.edge (b.1 e))) →
      Junction T (X (Γ.edge (Γ.flip (b.1 e)))) → ℂ := fun e k x x' =>
    junctionMap (p e k ≫ q e k) (h₁ e ▸ x) (h₂ e ▸ x')
  have hσ : ∀ σ : ∀ e, ι e, networkOperator Γ b (fun e => W e (σ e)) (K' σ) =
      linkedOperator Γ b (fun d => X (Γ.edge d)) K fun e => H e (σ e) := by
    intro σ
    refine linkedOperator_gauge (Z' := fun d => X (Γ.edge d)) hΓ
      (fun d => dartMap b d (p _ (σ (Γ.edge d))) (q _ _)) (hK σ) fun e x x' => ?_
    have key : ∀ (e₁ e₂ e₀ : E) (g₁ : e₁ = e₀) (g₂ : e₂ = e₀) (x : Junction T (X e₁))
        (x' : Junction T (X e₂)),
        junctionMap (p e₀ (σ e₀) ≫ q e₀ (σ e₀)) (g₁ ▸ x) (g₂ ▸ x') =
          ∑ j : Junction T (W e₁ (σ e₁)), ∑ j' : Junction T (W e₂ (σ e₂)),
            (if (⟨e₁, j⟩ : Σ e, Junction T (W e (σ e))) = ⟨e₂, j'⟩ then (1 : ℂ) else 0) *
              (junctionMap (p _ _) x j * junctionMap (q _ _) j' x') := by
      rintro e₁ e₂ e₀ rfl rfl x x'
      simp [sum_junctionMap_mul_junctionMap]
    have hf : b.1 (Γ.edge (Γ.flip (b.1 e))) ≠ Γ.flip (b.1 e) := by
      rw [h₂]
      exact (Γ.flip_ne _).symm
    simp only [dartMap, if_pos (congrArg b.1 (h₁ e)), if_neg hf, bundleLink]
    exact key _ _ e (h₁ e) (h₂ e) x x'
  rw [Finset.sum_congr rfl fun σ _ => hσ σ, sum_linkedOperator]
  refine congrArg (linkedOperator Γ b _ K) (funext fun e => funext fun x => funext fun x' => ?_)
  have key : ∀ (e₁ e₂ e₀ : E) (g₁ : e₁ = e₀) (g₂ : e₂ = e₀) (x : Junction T (X e₁))
      (x' : Junction T (X e₂)), (if (⟨e₁, x⟩ : Σ e, Junction T (X e)) = ⟨e₂, x'⟩ then 1 else 0) =
        ∑ k, junctionMap (p e₀ k ≫ q e₀ k) (g₁ ▸ x) (g₂ ▸ x') := by
    rintro e₁ e₂ e₀ rfl rfl x x'
    simp [sum_junctionMap, hpq, junctionMap_id]
  exact key _ _ e (h₁ e) (h₂ e) x x'

omit [DecidableEq E] in
/-- The kernels matter at the roots alone. -/
theorem networkOperator_congr [DecidableEq E] {X : E → T.Obj} {K K' : BundleKernels Γ b X}
    (h : ∀ r, Γ.IsRoot b.1 r → K r = K' r) :
    networkOperator Γ b X K = networkOperator Γ b X K' := by
  refine congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) (Matrix.ext fun c' c => ?_)
  refine Finset.sum_congr rfl fun J _ => congrArg (_ * ·) (Finset.prod_congr rfl fun v _ => ?_)
  obtain ⟨r, ⟨hrv, hr⟩, -⟩ := b.2.existsUnique_isRoot hΓ v
  simp only [rootFactor_eq hΓ hrv hr, h r hr]

/-- A scalar at each vertex is a scalar for the operator. -/
theorem networkOperator_smul {X : E → T.Obj} (w : V → ℂ) (K : BundleKernels Γ b X) :
    networkOperator Γ b X (fun r a b' c ψ u => w (Γ.vert r) • K r a b' c ψ u) =
      (∏ v, w v) • networkOperator Γ b X K := by
  classical
  unfold networkOperator linkedOperator
  rw [← map_smul]
  congr 1
  ext c' c
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun v _ => ?_)
  obtain ⟨r, ⟨hrv, hr⟩, -⟩ := b.2.existsUnique_isRoot hΓ v
  simp only [rootFactor_eq hΓ hrv hr, kernelEntry, Matrix.smul_apply, smul_eq_mul, hrv,
    Finset.mul_sum, mul_ite, mul_zero]

end LatticeConjectures
