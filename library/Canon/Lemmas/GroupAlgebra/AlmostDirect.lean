import Mathlib
import Canon.Lemmas.GroupAlgebra.FreeGroupMagnus

/-!
# Almost direct products: augmentation ideal powers and dimension separation

The powers of the augmentation ideal of the group ring of an almost direct product
(`GroupAlgebra.augPow_le_fil`, `GroupAlgebra.leftRetraction_mem_augPow`), and the permanence of
dimension separation under injective homomorphisms and almost direct products
(`GroupAlgebra.DimSeparated.of_injective`, `GroupAlgebra.DimSeparated.semidirectProduct`).
-/

/-!
## Augmentation ideal powers of an almost direct product

Let `Q` act on `N` by automorphisms in such a way that `q • n - n` lies in the square of the
augmentation ideal of `k[N]` for all `q`, `n` (the action is trivial on the abelianisation: the
semidirect product is *almost direct*).  Then the `m`-th power of the augmentation ideal of
`k[N ⋊ Q]` is contained in the sum of the products `I_N ^ a * I_Q ^ b` with `a + b ≥ m`
(`augPow_le_fil`), and the linear retraction `k[N ⋊ Q] → k[N]`, `(n, q) ↦ n`, maps it into the
`m`-th power of the augmentation ideal of `k[N]` (`leftRetraction_mem_augPow`).
-/

open MonoidAlgebra

namespace GroupAlgebra

variable {k : Type*} [CommRing k] {N Q : Type*} [Group N] [Group Q] (φ : Q →* MulAut N)

/-- The algebra map `k[N] → k[N ⋊ Q]` induced by the inclusion of the normal factor. -/
noncomputable def inlAlg : MonoidAlgebra k N →ₐ[k] MonoidAlgebra k (N ⋊[φ] Q) :=
  mapDomainAlgHom k k (SemidirectProduct.inl : N →* N ⋊[φ] Q)

/-- The algebra map `k[Q] → k[N ⋊ Q]` induced by the inclusion of the acting factor. -/
noncomputable def inrAlg : MonoidAlgebra k Q →ₐ[k] MonoidAlgebra k (N ⋊[φ] Q) :=
  mapDomainAlgHom k k (SemidirectProduct.inr : Q →* N ⋊[φ] Q)

/-- The algebra automorphism of `k[N]` induced by the action of `q`, as an algebra map. -/
noncomputable def actAlg (q : Q) : MonoidAlgebra k N →ₐ[k] MonoidAlgebra k N :=
  mapDomainAlgHom k k (φ q).toMonoidHom

/-- `inlAlg` on a basis element. -/
@[simp]
lemma inlAlg_single (n : N) (a : k) :
    inlAlg (k := k) φ (single n a) = single (SemidirectProduct.inl n : N ⋊[φ] Q) a := by
  simp [inlAlg, mapDomainAlgHom_apply]

/-- `inrAlg` on a basis element. -/
@[simp]
lemma inrAlg_single (q : Q) (a : k) :
    inrAlg (k := k) φ (single q a) = single (SemidirectProduct.inr q : N ⋊[φ] Q) a := by
  simp [inrAlg, mapDomainAlgHom_apply]

/-- `actAlg` on a basis element. -/
@[simp]
lemma actAlg_single (q : Q) (n : N) (a : k) :
    actAlg (k := k) φ q (single n a) = single (φ q n) a := by
  simp [actAlg, mapDomainAlgHom_apply]

/-- Moving a group element of `Q` to the right of an element of `k[N]` twists it by the action. -/
lemma inrAlg_single_mul_inlAlg (q : Q) (x : MonoidAlgebra k N) :
    inrAlg φ (single q (1 : k)) * inlAlg φ x = inlAlg φ (actAlg φ q x) * inrAlg φ (single q 1) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => simp only [map_add, mul_add, add_mul, hy, hz]
  | single n a =>
    simp only [inrAlg_single, inlAlg_single, actAlg_single, single_mul_single, one_mul, mul_one]
    congr 1
    rw [SemidirectProduct.inl_aut, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

variable {φ}

/-- If the action moves every group element by an element of the square of the augmentation ideal,
it moves every element of the group algebra by such an element. -/
lemma actAlg_sub_mem_two (hφ : ∀ (q : Q) (n : N), single (φ q n) (1 : k) - single n 1 ∈ augPow k N 2)
    (q : Q) (y : MonoidAlgebra k N) : actAlg φ q y - y ∈ augPow k N 2 := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz =>
    have : actAlg φ q (y + z) - (y + z) = (actAlg φ q y - y) + (actAlg φ q z - z) := by
      rw [map_add]; abel
    rw [this]
    exact add_mem hy hz
  | single n a =>
    have : actAlg φ q (single n a) - single n a = a • (single (φ q n) (1 : k) - single n 1) := by
      rw [actAlg_single, smul_sub, MonoidAlgebra.smul_single, MonoidAlgebra.smul_single,
        smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (hφ q n)

/-- For an almost direct action, the action is trivial on each quotient
`I ^ c / I ^ (c + 1)` of the augmentation ideal powers. -/
lemma actAlg_sub_mem (hφ : ∀ (q : Q) (n : N), single (φ q n) (1 : k) - single n 1 ∈ augPow k N 2)
    (q : Q) {c : ℕ} {x : MonoidAlgebra k N} (hx : x ∈ augPow k N c) :
    actAlg φ q x - x ∈ augPow k N (c + 1) := by
  induction c generalizing x with
  | zero => exact augPow_antitone k N (by norm_num) (actAlg_sub_mem_two hφ q x)
  | succ c ih =>
    rw [augPow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have : actAlg φ q (a * b) - a * b =
          (actAlg φ q a - a) * actAlg φ q b + a * (actAlg φ q b - b) := by
        rw [map_mul]; noncomm_ring
      rw [this]
      refine add_mem ?_ (mul_mem_augPow_succ ha (ih hb))
      have h2 := mul_mem_augPow_add (actAlg_sub_mem_two hφ q a)
        (mapDomain_mem_augPow (φ q).toMonoidHom hb)
      rw [Nat.add_comm 2 c] at h2
      exact h2
    · intro a b ha hb
      have : actAlg φ q (a + b) - (a + b) = (actAlg φ q a - a) + (actAlg φ q b - b) := by
        rw [map_add]; abel
      rw [this]
      exact add_mem ha hb

variable (k φ)

/-- The filtration of `k[N ⋊ Q]` spanned by the products `x * y` with `x` in the `a`-th power of
the augmentation ideal of `k[N]`, `y` in the `b`-th power of that of `k[Q]`, and `a + b ≥ m`. -/
noncomputable def fil (m : ℕ) : Submodule k (MonoidAlgebra k (N ⋊[φ] Q)) :=
  Submodule.span k {z | ∃ a b : ℕ, m ≤ a + b ∧ ∃ x ∈ augPow k N a, ∃ y ∈ augPow k Q b,
    z = inlAlg φ x * inrAlg φ y}

variable {k φ}

/-- The generators of the filtration `fil`. -/
lemma mul_mem_fil {m a b : ℕ} (h : m ≤ a + b) {x : MonoidAlgebra k N} (hx : x ∈ augPow k N a)
    {y : MonoidAlgebra k Q} (hy : y ∈ augPow k Q b) : inlAlg φ x * inrAlg φ y ∈ fil k φ m :=
  Submodule.subset_span ⟨a, b, h, x, hx, y, hy, rfl⟩

/-- Induction principle for the filtration `fil`. -/
lemma fil_induction {m : ℕ} {C : MonoidAlgebra k (N ⋊[φ] Q) → Prop}
    (hgen : ∀ a b : ℕ, m ≤ a + b → ∀ x ∈ augPow k N a, ∀ y ∈ augPow k Q b,
      C (inlAlg φ x * inrAlg φ y))
    (hzero : C 0) (hadd : ∀ z w, C z → C w → C (z + w)) (hsmul : ∀ (c : k) z, C z → C (c • z))
    {z : MonoidAlgebra k (N ⋊[φ] Q)} (hz : z ∈ fil k φ m) : C z := by
  refine Submodule.span_induction (p := fun z _ => C z) ?_ hzero ?_ ?_ hz
  · rintro z ⟨a, b, h, x, hx, y, hy, rfl⟩
    exact hgen a b h x hx y hy
  · intro z w _ _ hz hw
    exact hadd z w hz hw
  · intro c z _ hz
    exact hsmul c z hz

/-- Left multiplication by an element of the augmentation ideal of `k[N]` raises the
filtration degree. -/
lemma inlAlg_augSub_mul_mem_fil {m : ℕ} {w : MonoidAlgebra k N} (hw : w ∈ augSub k N)
    {z : MonoidAlgebra k (N ⋊[φ] Q)} (hz : z ∈ fil k φ m) : inlAlg φ w * z ∈ fil k φ (m + 1) := by
  refine fil_induction (C := fun z => inlAlg φ w * z ∈ fil k φ (m + 1)) ?_ ?_ ?_ ?_ hz
  · intro a b h x hx y hy
    rw [← mul_assoc, ← map_mul]
    exact mul_mem_fil (a := a + 1) (by omega) (mul_mem_augPow_succ hw hx) hy
  · simp
  · intro z w hz hw
    rw [mul_add]
    exact add_mem hz hw
  · intro c z hz
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hz

/-- Left multiplication by a group element of `Q` preserves the filtration. -/
lemma inrAlg_single_mul_mem_fil {m : ℕ} (q : Q) {z : MonoidAlgebra k (N ⋊[φ] Q)}
    (hz : z ∈ fil k φ m) : inrAlg φ (single q (1 : k)) * z ∈ fil k φ m := by
  refine fil_induction (C := fun z => inrAlg φ (single q (1 : k)) * z ∈ fil k φ m) ?_ ?_ ?_ ?_ hz
  · intro a b h x hx y hy
    rw [← mul_assoc, inrAlg_single_mul_inlAlg, mul_assoc, ← map_mul]
    exact mul_mem_fil h (mapDomain_mem_augPow (φ q).toMonoidHom hx) (mul_mem_augPow_left _ hy)
  · simp
  · intro z w hz hw
    rw [mul_add]
    exact add_mem hz hw
  · intro c z hz
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hz

/-- For an almost direct action, left multiplication by `q - 1`, `q ∈ Q`, raises the
filtration degree. -/
lemma inrAlg_sub_one_mul_mem_fil
    (hφ : ∀ (q : Q) (n : N), single (φ q n) (1 : k) - single n 1 ∈ augPow k N 2) {m : ℕ} (q : Q)
    {z : MonoidAlgebra k (N ⋊[φ] Q)} (hz : z ∈ fil k φ m) :
    inrAlg φ (single q (1 : k) - 1) * z ∈ fil k φ (m + 1) := by
  refine fil_induction (C := fun z => inrAlg φ (single q (1 : k) - 1) * z ∈ fil k φ (m + 1))
    ?_ ?_ ?_ ?_ hz
  · intro a b h x hx y hy
    have key : inrAlg φ (single q (1 : k) - 1) * (inlAlg φ x * inrAlg φ y) =
        inlAlg φ (actAlg φ q x) * inrAlg φ ((single q (1 : k) - 1) * y) +
          inlAlg φ (actAlg φ q x - x) * inrAlg φ y := by
      have h1 := inrAlg_single_mul_inlAlg φ q x
      rw [map_sub, map_one, sub_mul, one_mul, ← mul_assoc, h1, map_mul, map_sub, map_one, map_sub]
      noncomm_ring
    rw [key]
    refine add_mem ?_ ?_
    · exact mul_mem_fil (b := b + 1) (by omega) (mapDomain_mem_augPow (φ q).toMonoidHom hx)
        (mul_mem_augPow_succ (single_sub_one_mem q) hy)
    · exact mul_mem_fil (a := a + 1) (by omega) (actAlg_sub_mem hφ q hx) hy
  · simp
  · intro z w hz hw
    rw [mul_add]
    exact add_mem hz hw
  · intro c z hz
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _ hz

/-- For an almost direct action, left multiplication by `g - 1`, `g ∈ N ⋊ Q`, raises the
filtration degree. -/
lemma single_sub_one_mul_mem_fil
    (hφ : ∀ (q : Q) (n : N), single (φ q n) (1 : k) - single n 1 ∈ augPow k N 2) {m : ℕ}
    (g : N ⋊[φ] Q) {z : MonoidAlgebra k (N ⋊[φ] Q)} (hz : z ∈ fil k φ m) :
    (single g (1 : k) - 1) * z ∈ fil k φ (m + 1) := by
  have key : (single g (1 : k) - 1) =
      inlAlg φ (single g.left (1 : k) - 1) * inrAlg φ (single g.right (1 : k)) +
        inrAlg φ (single g.right (1 : k) - 1) := by
    simp only [map_sub, map_one, inlAlg_single, inrAlg_single, sub_mul, one_mul,
      single_mul_single, mul_one, SemidirectProduct.inl_left_mul_inr_right]
    abel
  rw [key, add_mul, mul_assoc]
  exact add_mem (inlAlg_augSub_mul_mem_fil (single_sub_one_mem _) (inrAlg_single_mul_mem_fil _ hz))
    (inrAlg_sub_one_mul_mem_fil hφ _ hz)

/-- **Augmentation ideal powers of an almost direct product.**  If `Q` acts on `N` so that
`q • n - n` lies in the square of the augmentation ideal for all `q` and `n`, then the `m`-th
power of the augmentation ideal of `k[N ⋊ Q]` lies in the span of the products
`I_N ^ a * I_Q ^ b` with `a + b ≥ m`. -/
theorem augPow_le_fil
    (hφ : ∀ (q : Q) (n : N), single (φ q n) (1 : k) - single n 1 ∈ augPow k N 2) (m : ℕ) :
    augPow k (N ⋊[φ] Q) m ≤ fil k φ m := by
  induction m with
  | zero =>
    intro x _
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz => exact add_mem (hy Submodule.mem_top) (hz Submodule.mem_top)
    | single g a =>
      have : single g a = a • (inlAlg φ (single g.left (1 : k)) * inrAlg φ (single g.right 1)) := by
        simp only [inlAlg_single, inrAlg_single, single_mul_single, mul_one,
          SemidirectProduct.inl_left_mul_inr_right, MonoidAlgebra.smul_single, smul_eq_mul]
      rw [this]
      exact Submodule.smul_mem _ _
        (mul_mem_fil (a := 0) (b := 0) le_rfl Submodule.mem_top Submodule.mem_top)
  | succ m ih =>
    rw [augPow_succ, Submodule.mul_le]
    intro y hy z hz
    have hz' := ih hz
    rw [augSub_eq_span] at hy
    refine Submodule.span_induction (p := fun y _ => y * z ∈ fil k φ (m + 1)) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨g, rfl⟩
      exact single_sub_one_mul_mem_fil hφ g hz'
    · simp
    · intro u v _ _ hu hv
      rw [add_mul]
      exact add_mem hu hv
    · intro c u _ hu
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ _ hu

variable (k φ)

/-- The `k`-linear retraction `k[N ⋊ Q] → k[N]` sending the group element `(n, q)` to `n`. -/
noncomputable def leftRetraction : MonoidAlgebra k (N ⋊[φ] Q) →ₗ[k] MonoidAlgebra k N :=
  mapDomainLinearMap k k (fun g : N ⋊[φ] Q => g.left)

variable {k φ}

/-- The retraction on a basis element. -/
@[simp]
lemma leftRetraction_single (g : N ⋊[φ] Q) (a : k) :
    leftRetraction k φ (single g a) = single g.left a := by
  simp [leftRetraction, mapDomainLinearMap_single]

/-- The retraction of a product `x * y`, `x ∈ k[N]`, `y ∈ k[Q]`, is the augmentation of `y`
times `x`. -/
lemma leftRetraction_mul (x : MonoidAlgebra k N) (y : MonoidAlgebra k Q) :
    leftRetraction k φ (inlAlg φ x * inrAlg φ y) = aug k Q y • x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, add_mul, hx, hx', smul_add]
  | single n a =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, mul_add, hy, hy', add_smul]
    | single q b =>
      simp [single_mul_single, MonoidAlgebra.smul_single, mul_comm]

/-- The retraction maps the filtration `fil` into the powers of the augmentation ideal
of `k[N]`. -/
lemma leftRetraction_mem_of_mem_fil {m : ℕ} {z : MonoidAlgebra k (N ⋊[φ] Q)}
    (hz : z ∈ fil k φ m) : leftRetraction k φ z ∈ augPow k N m := by
  refine fil_induction (C := fun z => leftRetraction k φ z ∈ augPow k N m) ?_ ?_ ?_ ?_ hz
  · intro a b h x hx y hy
    rw [leftRetraction_mul]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact Submodule.smul_mem _ _ (augPow_antitone k N (by omega) hx)
    · have : aug k Q y = 0 := augPow_le_augSub k Q (by omega) hy
      rw [this, zero_smul]
      exact zero_mem _
  · simp
  · intro z w hz hw
    rw [map_add]
    exact add_mem hz hw
  · intro c z hz
    rw [map_smul]
    exact Submodule.smul_mem _ _ hz

/-- For an almost direct action, the retraction `k[N ⋊ Q] → k[N]` maps the `m`-th power of the
augmentation ideal into the `m`-th power of the augmentation ideal. -/
theorem leftRetraction_mem_augPow
    (hφ : ∀ (q : Q) (n : N), single (φ q n) (1 : k) - single n 1 ∈ augPow k N 2) {m : ℕ}
    {z : MonoidAlgebra k (N ⋊[φ] Q)} (hz : z ∈ augPow k (N ⋊[φ] Q) m) :
    leftRetraction k φ z ∈ augPow k N m :=
  leftRetraction_mem_of_mem_fil (augPow_le_fil hφ m hz)

end GroupAlgebra

/-!
## Dimension separated groups: permanence properties

A group is dimension separated (`GroupAlgebra.DimSeparated`) when each of its non-trivial
elements is told apart from `1` by an integer-valued function of finite type.  The property
passes to subgroups (more generally along injective homomorphisms) and to almost direct
products.  Together with the case of free groups this gives it for iterated almost direct
products of free groups, such as the pure braid groups.
-/

open MonoidAlgebra

namespace GroupAlgebra

/-- The linear extension of a composite `v ∘ f` with a group homomorphism is the linear extension
of `v` after the induced map of group rings. -/
lemma linExt_comp_mapDomain {G H A : Type*} [Group G] [Group H] [AddCommGroup A] (f : G →* H)
    (v : H → A) (x : MonoidAlgebra ℤ G) :
    linExt (v ∘ f) x = linExt v (mapDomainAlgHom ℤ ℤ f x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | single g c => simp [mapDomainAlgHom_apply]

/-- A group that embeds in a dimension separated group is dimension separated. -/
theorem DimSeparated.of_injective {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Injective f) (hH : DimSeparated H) : DimSeparated G := by
  intro g hg
  have hfg : f g ≠ 1 := by
    rwa [ne_eq, map_eq_one_iff f hf]
  obtain ⟨m, v, hv, hne⟩ := hH (f g) hfg
  refine ⟨m, v ∘ f, ?_, ?_⟩
  · intro x hx
    rw [linExt_comp_mapDomain]
    exact hv _ (mapDomain_mem_augPow f hx)
  · simpa using hne

/-- Dimension separation is invariant under isomorphism. -/
theorem DimSeparated.of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hH : DimSeparated H) : DimSeparated G :=
  DimSeparated.of_injective e.toMonoidHom e.injective hH

/-- A trivial group is dimension separated. -/
theorem DimSeparated.of_subsingleton (G : Type*) [Group G] [Subsingleton G] : DimSeparated G :=
  fun g hg => absurd (Subsingleton.elim g 1) hg

section Semidirect

variable {N Q : Type*} [Group N] [Group Q] (φ : Q →* MulAut N)

/-- The linear extension of a function of the left coordinate of a semidirect product factors
through the linear retraction onto the group ring of the normal factor. -/
lemma linExt_left {A : Type*} [AddCommGroup A] (v : N → A) (x : MonoidAlgebra ℤ (N ⋊[φ] Q)) :
    linExt (fun g : N ⋊[φ] Q => v g.left) x = linExt v (leftRetraction ℤ φ x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | single g c => simp

/-- An almost direct product of dimension separated groups is dimension separated. -/
theorem DimSeparated.semidirectProduct
    (hφ : ∀ (q : Q) (n : N), single (φ q n) (1 : ℤ) - single n 1 ∈ augPow ℤ N 2)
    (hN : DimSeparated N) (hQ : DimSeparated Q) : DimSeparated (N ⋊[φ] Q) := by
  intro g hg
  by_cases hq : g.right = 1
  · have hl : g.left ≠ 1 := by
      intro hl
      apply hg
      ext
      · simpa using hl
      · simpa using hq
    obtain ⟨m, v, hv, hne⟩ := hN g.left hl
    refine ⟨m, fun g => v g.left, ?_, by simpa using hne⟩
    intro x hx
    rw [linExt_left]
    exact hv _ (leftRetraction_mem_augPow hφ hx)
  · obtain ⟨m, v, hv, hne⟩ := hQ g.right hq
    refine ⟨m, v ∘ (SemidirectProduct.rightHom : N ⋊[φ] Q →* Q), ?_, by simpa using hne⟩
    intro x hx
    rw [linExt_comp_mapDomain]
    exact hv _ (mapDomain_mem_augPow _ hx)

end Semidirect

/-- If an automorphism of a group sends each element of a generating set to a conjugate of
itself, then it moves every group element by an element of the square of the augmentation ideal
(it acts trivially on the abelianisation). -/
lemma single_apply_sub_single_mem_augPow_two (k : Type*) [CommRing k] {N : Type*} [Group N]
    (θ : N ≃* N) (S : Set N) (hS : Subgroup.closure S = ⊤)
    (hθ : ∀ s ∈ S, ∃ w : N, θ s = w * s * w⁻¹) (n : N) :
    single (θ n) (1 : k) - single n 1 ∈ augPow k N 2 := by
  have hn : n ∈ Subgroup.closure S := by rw [hS]; exact Subgroup.mem_top n
  refine Subgroup.closure_induction
    (p := fun n _ => single (θ n) (1 : k) - single n 1 ∈ augPow k N 2) ?_ ?_ ?_ ?_ hn
  · intro s hs
    obtain ⟨w, hw⟩ := hθ s hs
    have h1 : (single w (1 : k) - 1) * (single s (1 : k) - 1) ∈ augPow k N 2 :=
      mul_mem_augPow_succ (single_sub_one_mem w)
        (by rw [augPow_one]; exact single_sub_one_mem s)
    have h2 : (single s (1 : k) - 1) * (single w (1 : k) - 1) ∈ augPow k N 2 :=
      mul_mem_augPow_succ (single_sub_one_mem s)
        (by rw [augPow_one]; exact single_sub_one_mem w)
    have hWW : single w (1 : k) * single w⁻¹ (1 : k) = 1 := by
      rw [single_mul_single, mul_inv_cancel, mul_one, MonoidAlgebra.one_def]
    have e1 : single (θ s) (1 : k) = single w (1 : k) * single s 1 * single w⁻¹ 1 := by
      rw [hw, single_mul_single, single_mul_single, mul_one, mul_one]
    have key : single (θ s) (1 : k) - single s 1 =
        ((single w (1 : k) - 1) * (single s (1 : k) - 1) -
          (single s (1 : k) - 1) * (single w (1 : k) - 1)) * single w⁻¹ (1 : k) := by
      calc single (θ s) (1 : k) - single s 1
          = single w (1 : k) * single s 1 * single w⁻¹ 1 -
              single s (1 : k) * (single w (1 : k) * single w⁻¹ (1 : k)) := by
            rw [e1, hWW, mul_one]
        _ = _ := by noncomm_ring
    rw [key]
    exact mul_mem_augPow_right (sub_mem h1 h2) _
  · simp
  · intro a b _ _ ha hb
    have key : single (θ (a * b)) (1 : k) - single (a * b) 1 =
        (single (θ a) (1 : k) - single a 1) * single (θ b) 1 +
          single a (1 : k) * (single (θ b) (1 : k) - single b 1) := by
      rw [map_mul, sub_mul, mul_sub, single_mul_single, single_mul_single, single_mul_single,
        mul_one]
      abel
    rw [key]
    exact add_mem (mul_mem_augPow_right ha _) (mul_mem_augPow_left _ hb)
  · intro a _ ha
    have h1 : single (θ a)⁻¹ (1 : k) * single (θ a) (1 : k) = 1 := by
      rw [single_mul_single, inv_mul_cancel, mul_one, MonoidAlgebra.one_def]
    have h2 : single a (1 : k) * single a⁻¹ (1 : k) = 1 := by
      rw [single_mul_single, mul_inv_cancel, mul_one, MonoidAlgebra.one_def]
    have key : single (θ a⁻¹) (1 : k) - single a⁻¹ 1 =
        -(single (θ a)⁻¹ (1 : k) * ((single (θ a) (1 : k) - single a 1) * single a⁻¹ 1)) := by
      symm
      calc -(single (θ a)⁻¹ (1 : k) * ((single (θ a) (1 : k) - single a 1) * single a⁻¹ 1))
          = -((single (θ a)⁻¹ (1 : k) * single (θ a) (1 : k)) * single a⁻¹ 1 -
              single (θ a)⁻¹ (1 : k) * (single a (1 : k) * single a⁻¹ (1 : k))) := by
            noncomm_ring
        _ = -(single a⁻¹ (1 : k) - single (θ a)⁻¹ (1 : k)) := by rw [h1, h2, one_mul, mul_one]
        _ = single (θ a⁻¹) (1 : k) - single a⁻¹ 1 := by rw [map_inv]; abel
    rw [key]
    exact neg_mem (mul_mem_augPow_left _ (mul_mem_augPow_right ha _))

end GroupAlgebra
