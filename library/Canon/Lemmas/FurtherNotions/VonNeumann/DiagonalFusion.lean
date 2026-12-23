/-
Connes fusion over the bounded functions on a set.
-/
import Canon.Lemmas.ConformalNet.SubsetNet
import Canon.Lemmas.VonNeumann.EllTwoStandardForm

/-!
# Fusion over the bounded functions on a set

The bounded functions on `ι` are in standard form on `ℓ²(ι)`. When they act on `ℓ²(κ)` and `ℓ²(μ)`
through maps `p : κ → ι` and `q : μ → ι`, the fusion of the two spaces is `ℓ²` of the fibre
product of `p` and `q`.

## Main definitions

* `FurtherNotions.Diagonal.standard`: the standard form.
* `FurtherNotions.Diagonal.fusion`: the fusion.
-/

open VonNeumannAlgebra ConformalNet ConformalNet.SubsetNet Filter Topology
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace FurtherNotions.Diagonal

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

/-- A coordinate is an inner product with a coordinate vector. -/
theorem apply_eq_inner (v : lp (fun _ : ι => ℂ) 2) (k : ι) :
    v k = ⟪(lp.single 2 k (1 : ℂ) : lp (fun _ : ι => ℂ) 2), v⟫_ℂ := by
  rw [lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]

/-- The coordinate vectors span a dense subspace. -/
theorem dense_span_single : Dense (Submodule.span ℂ (Set.range fun k : ι =>
    (lp.single 2 k (1 : ℂ) : lp (fun _ : ι => ℂ) 2)) : Set (lp (fun _ : ι => ℂ) 2)) := fun v => by
  refine mem_closure_of_tendsto (lp.hasSum_single (p := 2) (by norm_num) v)
    (Eventually.of_forall fun s => Submodule.sum_mem _ fun k _ => ?_)
  have h : (lp.single 2 k (v k) : lp (fun _ : ι => ℂ) 2) = v k • lp.single 2 k (1 : ℂ) := by
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  exact h ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- A function multiplies the coordinates by its values. -/
theorem toOp_apply (x : (alg ι).Elements) (v : lp (fun _ : ι => ℂ) 2) (k : ι) :
    toOp x v k = entry x k * v k := by
  have hs : ContinuousLinearMap.adjoint (toOp x) = toOp (star x) := rfl
  rw [apply_eq_inner, ← ContinuousLinearMap.adjoint_inner_left, hs, toOp_single, inner_smul_left,
    ← apply_eq_inner]
  exact congrArg (· * v k) ((congrArg (starRingEnd ℂ) (map_star (value k) x)).trans
    (Complex.conj_conj _))

variable (ι) in
/-- The bounded functions acting from the right. -/
def right : (alg ι).alg.toStarSubalgebra →⋆ₐ[ℂ]
    (lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2)ᵐᵒᵖ where
  toFun x := MulOpposite.op x.1
  map_one' := rfl
  map_mul' x y := congrArg MulOpposite.op (DiagonalOperators.mul_comm_of_mem_diagonal x.2 y.2)
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

variable (ι) in
/-- The bounded functions on a set are in standard form on its `ℓ²`. -/
@[reducible] def standard : StandardForm (alg ι).alg where
  space := lp (fun _ : ι => ℂ) 2
  rep := (alg ι).alg.toStarSubalgebra.subtype
  rep_injective := Subtype.coe_injective
  rep_normal := VonNeumannAlgebra.isNormalMap_subtype _
  mem_range_rep z hz := by
    have h : z ∈ Set.centralizer (DiagonalOperators.diagonal ι : Set _) := fun g hg =>
      hz g (by
        rintro _ ⟨x, rfl⟩
        exact DiagonalOperators.mul_comm_of_mem_diagonal x.2 hg)
    rw [DiagonalOperators.centralizer_diagonal] at h
    exact ⟨⟨z, h⟩, rfl⟩
  J := EllTwo.conj ι
  J_J := EllTwo.conj_conj
  cone := {v | ∀ k, (0 : ℂ) ≤ v k}
  cone_eq := by
    refine Set.ext fun v => ⟨fun hv w hw => ?_, fun h k => ?_⟩
    · refine (lp.hasSum_inner (𝕜 := ℂ) v w).nonneg fun k => ?_
      rw [RCLike.inner_apply']
      exact mul_nonneg (star_nonneg_iff.2 (hv k)) (hw k)
    · have h1 := h (lp.single 2 k (1 : ℂ)) fun j => by
        rcases eq_or_ne j k with rfl | hj
        · rw [lp.single_apply_self]
          exact zero_le_one
        · rw [lp.single_apply_ne _ _ _ hj]
      rw [lp.inner_single_right, RCLike.inner_apply', mul_one] at h1
      exact star_nonneg_iff.1 h1
  right := right ι
  right_apply y v := lp.ext (funext fun k => by
    show toOp y v k = starRingEnd ℂ (toOp (star y) (EllTwo.conj ι v) k)
    rw [toOp_apply, toOp_apply, map_mul, EllTwo.conj_apply, Complex.conj_conj]
    exact congrArg (· * v k) ((congrArg (starRingEnd ℂ) (map_star (value k) y)).trans
      (Complex.conj_conj _)).symm)
  right_normal := VonNeumannAlgebra.isNormalMap_subtype _
  mem_commutant z := by
    refine ⟨fun hz => ?_, ?_⟩
    · have h : z ∈ Set.centralizer (DiagonalOperators.diagonal ι : Set _) :=
        fun g hg => hz g ⟨⟨g, hg⟩, rfl⟩
      rw [DiagonalOperators.centralizer_diagonal] at h
      exact ⟨⟨z, h⟩, rfl⟩
    · rintro ⟨y, rfl⟩ _ ⟨x, rfl⟩
      exact DiagonalOperators.mul_comm_of_mem_diagonal x.2 y.2
  right_of_mem_center _ _ := rfl
  J_of_mem_cone v hv := lp.ext (funext fun k => Complex.conj_eq_iff_im.2
    (Complex.nonneg_iff.1 (hv k)).2.symm)
  mul_right_mem_cone a v hv k := by
    show (0 : ℂ) ≤ toOp a (toOp (star a) v) k
    rw [toOp_apply, toOp_apply, ← mul_assoc]
    refine mul_nonneg ?_ (hv k)
    exact (mul_star_self_nonneg (entry a k)).trans_eq
      (congrArg (entry a k * ·) (map_star (value k) a).symm)

/-- The fibre product of two maps. -/
abbrev Fibre (p : κ → ι) (q : μ → ι) : Type := {c : κ × μ // p c.1 = q c.2}

section Pair

variable (p : κ → ι) (q : μ → ι)

/-- The products of the coordinates of two vectors are square-summable over the fibre product. -/
theorem sum_pair_le (ξ : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : κ => ℂ) 2)
    (η : lp (fun _ : μ => ℂ) 2) (s : Finset (Fibre p q)) :
    ∑ c ∈ s, ‖ξ (lp.single 2 (q c.1.2) (1 : ℂ)) c.1.1 * η c.1.2‖ ^ 2 ≤ (‖ξ‖ * ‖η‖) ^ 2 := by
  have h2 : ∀ {α : Type} (v : lp (fun _ : α => ℂ) 2) (t : Finset α), ∑ a ∈ t, ‖v a‖ ^ 2 ≤ ‖v‖ ^ 2 :=
    fun v t => by simpa using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) v t
  calc ∑ c ∈ s, ‖ξ (lp.single 2 (q c.1.2) (1 : ℂ)) c.1.1 * η c.1.2‖ ^ 2
      = ∑ c ∈ s.map ⟨Subtype.val, Subtype.val_injective⟩,
          ‖ξ (lp.single 2 (q c.2) (1 : ℂ)) c.1 * η c.2‖ ^ 2 := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ c ∈ (s.image fun c => c.1.1) ×ˢ (s.image fun c => c.1.2),
          ‖ξ (lp.single 2 (q c.2) (1 : ℂ)) c.1 * η c.2‖ ^ 2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => ?_) fun _ _ _ => by positivity
        obtain ⟨d, hd, rfl⟩ := Finset.mem_map.1 hc
        exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem (fun c => c.1.1) hd,
          Finset.mem_image_of_mem (fun c => c.1.2) hd⟩
    _ = ∑ b ∈ s.image fun c => c.1.2, (∑ a ∈ s.image fun c => c.1.1,
          ‖ξ (lp.single 2 (q b) (1 : ℂ)) a‖ ^ 2) * ‖η b‖ ^ 2 := by
        rw [Finset.sum_product_right]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by rw [norm_mul, mul_pow]
    _ ≤ ∑ b ∈ s.image fun c => c.1.2, ‖ξ‖ ^ 2 * ‖η b‖ ^ 2 := by
        refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right ((h2 _ _).trans ?_)
          (by positivity)
        refine pow_le_pow_left₀ (norm_nonneg _) ((ξ.le_opNorm _).trans_eq ?_) 2
        rw [lp.norm_single (by norm_num), norm_one, mul_one]
    _ ≤ (‖ξ‖ * ‖η‖) ^ 2 := by
        rw [← Finset.mul_sum, mul_pow]
        exact mul_le_mul_of_nonneg_left (h2 _ _) (by positivity)

/-- The elementary tensors of a map `ξ` into the first space with the vectors of the second. -/
def pair (ξ : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : κ => ℂ) 2) :
    lp (fun _ : μ => ℂ) 2 →L[ℂ] lp (fun _ : Fibre p q => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun η => ⟨fun c => ξ (lp.single 2 (q c.1.2) (1 : ℂ)) c.1.1 * η c.1.2,
        memℓp_gen' fun s => by simpa using sum_pair_le p q ξ η s⟩
      map_add' := fun η η' => lp.ext (funext fun c => mul_add _ _ _)
      map_smul' := fun a η => lp.ext (funext fun c => mul_left_comm _ _ _) } ‖ξ‖ fun η =>
    lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun s => by
      simpa using sum_pair_le p q ξ η s

/-- The coordinates of an elementary tensor. -/
theorem pair_apply (ξ : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : κ => ℂ) 2)
    (η : lp (fun _ : μ => ℂ) 2) (c : Fibre p q) :
    pair p q ξ η c = ξ (lp.single 2 (q c.1.2) (1 : ℂ)) c.1.1 * η c.1.2 := rfl

variable {p q}

/-- The inner product of two elementary tensors with coordinate vectors. -/
theorem inner_pair_single {ξ ξ' : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : κ => ℂ) 2}
    (hξ : ∀ i a, ξ' (lp.single 2 i (1 : ℂ)) a ≠ 0 → p a = i) (b b' : μ) :
    ⟪pair p q ξ (lp.single 2 b (1 : ℂ)), pair p q ξ' (lp.single 2 b' (1 : ℂ))⟫_ℂ =
      if b = b' then ⟪ξ (lp.single 2 (q b) (1 : ℂ)), ξ' (lp.single 2 (q b) (1 : ℂ))⟫_ℂ else 0 := by
  refine (lp.hasSum_inner (𝕜 := ℂ) _ _).unique ?_
  have h0 : ∀ (x : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : κ => ℂ) 2) (b : μ) (c : Fibre p q),
      c.1.2 ≠ b → pair p q x (lp.single 2 b (1 : ℂ)) c = 0 := fun x b c h => by
    rw [pair_apply, lp.single_apply_ne _ _ _ h, mul_zero]
  split_ifs with h
  · subst h
    let g : {a : κ // p a = q b} → Fibre p q := fun a => ⟨(a.1, b), a.2⟩
    have hg : Function.Injective g := fun a a' h => Subtype.ext
      (congrArg (fun c : Fibre p q => c.1.1) h)
    have h1 := lp.hasSum_inner (𝕜 := ℂ) (ξ (lp.single 2 (q b) (1 : ℂ)))
      (ξ' (lp.single 2 (q b) (1 : ℂ)))
    rw [← (Subtype.val_injective (p := fun a => p a = q b)).hasSum_iff fun a ha => ?_] at h1
    · rw [← hg.hasSum_iff fun c hc => ?_]
      · refine (congrArg (fun f => HasSum f _) (funext fun a => ?_)).mpr h1
        show ⟪pair p q ξ _ (g a), pair p q ξ' _ (g a)⟫_ℂ = _
        rw [pair_apply, pair_apply, lp.single_apply_self, mul_one, mul_one]
        rfl
      · rw [h0 ξ b c fun e => hc ⟨⟨c.1.1, c.2.trans (congrArg q e)⟩, Subtype.ext
          (Prod.ext rfl e.symm)⟩, inner_zero_left]
    · by_contra hne
      exact ha ⟨⟨a, hξ _ a fun e => hne (by rw [e, inner_zero_right])⟩, rfl⟩
  · refine (congrArg (fun f => HasSum f _) (funext fun c => ?_)).mpr hasSum_zero
    rcases eq_or_ne c.1.2 b with e | e
    · rw [h0 ξ' b' c fun e' => h (e.symm.trans e'), inner_zero_right]
    · rw [h0 ξ b c e, inner_zero_left]

end Pair

/-- Functions pulled back along a map, a normal homomorphism. -/
def pullHom (r : κ → ι) : NormalStarAlgHom (alg ι).alg (alg κ).alg where
  toStarAlgHom :=
    { toFun := pullback r
      map_one' := pullback_one r
      map_mul' := pullback_mul r
      map_zero' := map_zero _
      map_add' := map_add _
      commutes' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact (map_smul (pullback r) c 1).trans (congrArg (c • ·) (pullback_one r))
      map_star' := pullback_star r }
  isNormal := isNormalMap_pullback r

/-- The values of a pulled back function. -/
theorem entry_pullHom (r : κ → ι) (x : (alg ι).Elements) (k : κ) :
    entry ((pullHom r).toStarAlgHom x : (alg κ).Elements) k = entry x (r k) :=
  value_pullback r x k

/-- The indicator function of a point. -/
theorem exists_indicator (i : ι) :
    ∃ x : (alg ι).Elements, ∀ j, entry x j = if j = i then 1 else 0 := by
  obtain ⟨x, hx, -⟩ := exists_element (fun j => if j = i then (1 : ℂ) else 0) 1 fun j => by
    split_ifs <;> simp
  exact ⟨x, hx⟩

section Fusion

variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L] {M : VonNeumannAlgebra H}
  {P : VonNeumannAlgebra L}

/-- The space `ℓ²(κ)` with functions on `κ` acting from both sides. -/
def bimodule (l : NormalStarAlgHom M (alg κ).alg) (r : NormalStarAlgHom P (alg κ).alg) :
    Bimodule M P where
  space := lp (fun _ : κ => ℂ) 2
  left := (alg κ).alg.toStarSubalgebra.subtype.comp l.toStarAlgHom
  right := (right κ).comp r.toStarAlgHom
  left_normal := l.isNormal
  right_normal := r.isNormal
  left_right_comm x y := DiagonalOperators.mul_comm_of_mem_diagonal (l x).2 (r y).2

variable {X : Bimodule M (alg ι).alg} {Y : Bimodule (alg ι).alg P} {p : κ → ι} {q : μ → ι}
  {l : NormalStarAlgHom M (alg κ).alg} {r : NormalStarAlgHom P (alg μ).alg}

/-- The coordinate vector of a point in the standard form. -/
def delta (i : ι) : (standard ι).space := (lp.single 2 i (1 : ℂ) : lp (fun _ : ι => ℂ) 2)

/-- A bounded vector sends the coordinate vector of a point to vectors over the point. -/
theorem support_of_boundedVector {e : X.space ≃ₗᵢ[ℂ] lp (fun _ : κ => ℂ) 2}
    (hX : ∀ y v, e ((X.right y).unop v) = toOp (pullHom p y) (e v))
    (ξ : (standard ι).boundedVectors X) (i : ι) (a : κ) (h : e (ξ.1 (delta i)) a ≠ 0) :
    p a = i := by
  obtain ⟨x, hx⟩ := exists_indicator i
  have h1 : e (ξ.1 (toOp x (lp.single 2 i (1 : ℂ)))) = toOp (pullHom p x) (e (ξ.1 (delta i))) :=
    (congrArg e (DFunLike.congr_fun (StandardForm.mem_boundedVectors.1 ξ.2 x) _)).trans (hX _ _)
  rw [toOp_single, hx, if_pos rfl, one_smul] at h1
  by_contra hne
  refine h ((congrArg (fun v : lp (fun _ : κ => ℂ) 2 => v a) h1).trans ?_)
  show toOp (pullHom p x) _ a = 0
  rw [toOp_apply, entry_pullHom, hx, if_neg hne, zero_mul]

omit [DecidableEq κ] in
/-- The values of the inner product of two bounded vectors. -/
theorem entry_innerN (e : X.space ≃ₗᵢ[ℂ] lp (fun _ : κ => ℂ) 2)
    (ξ ξ' : (standard ι).boundedVectors X) (i : ι) :
    entry (StandardForm.innerN ξ ξ' : (alg ι).Elements) i =
      ⟪e (ξ.1 (delta i)), e (ξ'.1 (delta i))⟫_ℂ := by
  have h : ⟪ξ.1 (delta i), ξ'.1 (delta i)⟫_ℂ =
      ⟪delta i, toOp (StandardForm.innerN ξ ξ') (delta i)⟫_ℂ :=
    (ContinuousLinearMap.adjoint_inner_right ξ.1 _ _).symm.trans (congrArg (fun T :
      (standard ι).space →L[ℂ] (standard ι).space => ⟪delta i, T (delta i)⟫_ℂ)
        (StandardForm.rep_innerN ξ ξ').symm)
  rw [e.inner_map_map, h]
  exact (DiagonalOperators.inner_single_apply _ i).symm

/-- The bounded vector that sends the coordinate vector of `p a` to that of `a`. -/
theorem exists_boundedVector {e : X.space ≃ₗᵢ[ℂ] lp (fun _ : κ => ℂ) 2}
    (hX : ∀ y v, e ((X.right y).unop v) = toOp (pullHom p y) (e v)) (a : κ) :
    ∃ ξ : (standard ι).boundedVectors X, ∀ v : lp (fun _ : ι => ℂ) 2,
      e (ξ.1 v) = v (p a) • lp.single 2 a (1 : ℂ) := by
  let T : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : κ => ℂ) 2 :=
    InnerProductSpace.rankOne ℂ (lp.single 2 a (1 : ℂ)) (lp.single 2 (p a) (1 : ℂ))
  have hT : ∀ v, T v = v (p a) • lp.single 2 a (1 : ℂ) := fun v => by
    rw [apply_eq_inner v]
    rfl
  let ξ : lp (fun _ : ι => ℂ) 2 →L[ℂ] X.space :=
    (e.symm.toContinuousLinearEquiv : _ →L[ℂ] X.space) ∘L T
  have hξ : ∀ v, e (ξ v) = T v := fun v => e.apply_symm_apply _
  refine ⟨⟨ξ, StandardForm.mem_boundedVectors.2 fun y => ContinuousLinearMap.ext fun v =>
    e.injective ?_⟩, fun v => (hξ v).trans (hT v)⟩
  refine (hξ (toOp y v)).trans (Eq.trans ?_ (hX y (ξ v)).symm)
  rw [hξ, hT, hT, map_smul, toOp_single, entry_pullHom, smul_smul, toOp_apply, mul_comm]

/-- A bounded vector as a map between spaces of functions. -/
def coords (e : X.space ≃ₗᵢ[ℂ] lp (fun _ : κ => ℂ) 2) (ξ : (standard ι).boundedVectors X) :
    lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : κ => ℂ) 2 :=
  (e.toContinuousLinearEquiv : X.space →L[ℂ] _) ∘L ξ.1

/-- The product of two elementary tensors. -/
theorem adjoint_pair_comp_pair {e : X.space ≃ₗᵢ[ℂ] lp (fun _ : κ => ℂ) 2}
    (hX : ∀ y v, e ((X.right y).unop v) = toOp (pullHom p y) (e v)) (q : μ → ι)
    (ξ ξ' : (standard ι).boundedVectors X) :
    ContinuousLinearMap.adjoint (pair p q (coords e ξ)) ∘L pair p q (coords e ξ') =
      toOp (pullHom q (StandardForm.innerN ξ ξ')) := by
  refine DiagonalOperators.ext_single fun b' => lp.ext (funext fun b => ?_)
  rw [toOp_apply, entry_pullHom, entry_innerN e, apply_eq_inner, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right,
    inner_pair_single (fun i a => support_of_boundedVector hX ξ' i a) b b']
  split_ifs with hb
  · subst hb
    rw [lp.single_apply_self, mul_one]
    rfl
  · rw [lp.single_apply_ne _ _ _ hb, mul_zero]

/-- The elementary tensors span a dense subspace. -/
theorem dense_span_pair {e : X.space ≃ₗᵢ[ℂ] lp (fun _ : κ => ℂ) 2}
    (hX : ∀ y v, e ((X.right y).unop v) = toOp (pullHom p y) (e v)) (q : μ → ι) :
    Dense (Submodule.span ℂ (Set.range fun c : (standard ι).boundedVectors X ×
      lp (fun _ : μ => ℂ) 2 => pair p q (coords e c.1) c.2) :
      Set (lp (fun _ : Fibre p q => ℂ) 2)) := by
  refine dense_span_single.mono (Submodule.span_mono ?_)
  rintro _ ⟨c, rfl⟩
  obtain ⟨ξ, hξ⟩ := exists_boundedVector hX c.1.1
  refine ⟨(ξ, lp.single 2 c.1.2 (1 : ℂ)), lp.ext (funext fun d => ?_)⟩
  show pair p q (coords e ξ) (lp.single 2 c.1.2 (1 : ℂ)) d = _
  rw [pair_apply, show coords e ξ _ = _ from hξ _]
  show (lp.single 2 (q d.1.2) (1 : ℂ) : lp (fun _ : ι => ℂ) 2) (p c.1.1) *
    (lp.single 2 c.1.1 (1 : ℂ) : lp (fun _ : κ => ℂ) 2) d.1.1 *
      (lp.single 2 c.1.2 (1 : ℂ) : lp (fun _ : μ => ℂ) 2) d.1.2 = _
  rcases eq_or_ne d c with rfl | hd
  · rw [d.2]
    simp only [lp.single_apply_self, mul_one]
  · rw [lp.single_apply_ne _ _ _ hd]
    rcases eq_or_ne d.1.1 c.1.1 with h₁ | h₁
    · rw [lp.single_apply_ne _ _ _ fun h₂ : d.1.2 = c.1.2 => hd (Subtype.ext (Prod.ext h₁ h₂)),
        mul_zero]
    · rw [lp.single_apply_ne _ _ _ h₁, mul_zero, zero_mul]

/-- Functions on the second space act on elementary tensors in the second place. -/
theorem toOp_pullHom_pair (z : (alg μ).Elements)
    (ξ : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : κ => ℂ) 2) (η : lp (fun _ : μ => ℂ) 2) :
    toOp (pullHom (fun c : Fibre p q => c.1.2) z) (pair p q ξ η) = pair p q ξ (toOp z η) :=
  lp.ext (funext fun c => by
    rw [toOp_apply, entry_pullHom, pair_apply, pair_apply, toOp_apply, mul_left_comm])

/-- **The fusion of two spaces of functions over the bounded functions on `ι`** is a space of
functions on the fibre product. -/
def fusion (e : X.space ≃ₗᵢ[ℂ] lp (fun _ : κ => ℂ) 2) (e' : Y.space ≃ₗᵢ[ℂ] lp (fun _ : μ => ℂ) 2)
    (hl : ∀ m v, e (X.left m v) = toOp (l m) (e v))
    (hX : ∀ y v, e ((X.right y).unop v) = toOp (pullHom p y) (e v))
    (hY : ∀ y v, e' (Y.left y v) = toOp (pullHom q y) (e' v))
    (hr : ∀ z v, e' ((Y.right z).unop v) = toOp (r z) (e' v)) :
    RelativeTensorProduct (standard ι) X Y where
  toBimodule := bimodule (κ := Fibre p q) ((pullHom fun c => c.1.1).comp l)
    ((pullHom fun c => c.1.2).comp r)
  tmul ξ η := pair p q (coords e ξ) (e' η)
  inner_tmul ξ ξ' η η' := by
    rw [← e'.inner_map_map, hY, ← adjoint_pair_comp_pair hX]
    exact (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
  dense_span := by
    refine (dense_span_pair hX q).mono (Submodule.span_mono ?_)
    rintro _ ⟨c, rfl⟩
    exact ⟨(c.1, e'.symm c.2), congrArg (pair p q (coords e c.1)) (e'.apply_symm_apply _)⟩
  left_tmul x ξ ξ' η h := lp.ext (funext fun c => by
    show toOp (pullHom (fun c : Fibre p q => c.1.1) (l x)) (pair p q (coords e ξ) (e' η)) c =
      pair p q (coords e ξ') (e' η) c
    rw [toOp_apply, entry_pullHom, pair_apply, pair_apply, ← mul_assoc, ← toOp_apply]
    refine congrArg (· * e' η c.1.2) ?_
    refine congrArg (fun v : lp (fun _ : κ => ℂ) 2 => v c.1.1) ((hl x _).symm.trans (congrArg e ?_))
    exact (DFunLike.congr_fun h _).symm)
  tmul_right z ξ η := by
    rw [hr]
    exact toOp_pullHom_pair (r z) _ _

end Fusion

end FurtherNotions.Diagonal

end
