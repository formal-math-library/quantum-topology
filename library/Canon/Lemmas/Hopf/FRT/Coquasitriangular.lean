/-
The pairing of the bialgebra of an invertible solution of the Yang–Baxter equation is invertible
and intertwines the two products.
-/
import Canon.Lemmas.Hopf.FRT.Pairing
import Mathlib.RingTheory.Coalgebra.TensorProduct

/-!
# Coquasitriangularity of the bialgebra of an invertible solution

Let `R` be an invertible solution of the quantum Yang–Baxter equation and `A` the bialgebra of
`R T₁ T₂ = T₂ T₁ R`. Its pairing is invertible for the convolution, with inverse the reversed
pairing of the solution `(R⁻¹)₂₁`, and satisfies `∑ r x₁ y₁ • x₂ y₂ = ∑ r x₂ y₂ • y₁ x₁`.

## Main results

* `Bialgebra.FRT.exists_coquasitriangular`: existence of the form with all four properties.
* `Bialgebra.FRT.coquasitriangular_unique`: uniqueness.
-/

open scoped TensorProduct

open Matrix Coalgebra WithConv TensorProduct

universe u

namespace Bialgebra

variable {k : Type u} [CommRing k] {A : Type u} [Ring A] [Bialgebra k A]

section Convolution

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The convolution of two matrix-valued functionals. -/
private noncomputable def convMat (F G : A →ₗ[k] Matrix κ κ k) : A →ₗ[k] Matrix κ κ k :=
  LinearMap.mul' k (Matrix κ κ k) ∘ₗ TensorProduct.map F G ∘ₗ comul

/-- If one of `F`, `G` is multiplicative and the other reverses products, the points where their
convolution is the counit are closed under products. -/
private theorem convMat_mul {F G : A →ₗ[k] Matrix κ κ k} (hF : ∀ x y, F (x * y) = F x * F y)
    (hG : ∀ x y, G (x * y) = G y * G x) {x y : A} (hx : convMat F G x = counit (R := k) x • 1)
    (hy : convMat F G y = counit (R := k) y • 1) :
    convMat F G (x * y) = counit (R := k) (x * y) • 1 := by
  simp only [convMat, LinearMap.comp_apply] at hx hy ⊢
  have key : ∀ (s t : A ⊗[k] A) (c : k),
      LinearMap.mul' k _ (TensorProduct.map F G t) = c • 1 →
      LinearMap.mul' k _ (TensorProduct.map F G (s * t)) =
        c • LinearMap.mul' k _ (TensorProduct.map F G s) := by
    intro s t c ht
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have e : ∀ t : A ⊗[k] A, LinearMap.mul' k _ (TensorProduct.map F G ((a ⊗ₜ[k] b) * t)) =
          F a * LinearMap.mul' k _ (TensorProduct.map F G t) * G b := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul c d => simp [hF, hG, mul_assoc]
        | add u v hu hv => simp only [mul_add, map_add, hu, hv, add_mul]
      rw [e, ht]
      simp
    | add u v hu hv => simp only [add_mul, map_add, hu, hv, smul_add]
  rw [comul_mul, key _ _ _ hy, hx, smul_smul, counit_mul, mul_comm]

/-- The variant of `convMat_mul` in which the first functional reverses products. -/
private theorem convMat_mul' {F G : A →ₗ[k] Matrix κ κ k} (hF : ∀ x y, F (x * y) = F y * F x)
    (hG : ∀ x y, G (x * y) = G x * G y) {x y : A} (hx : convMat F G x = counit (R := k) x • 1)
    (hy : convMat F G y = counit (R := k) y • 1) :
    convMat F G (x * y) = counit (R := k) (x * y) • 1 := by
  simp only [convMat, LinearMap.comp_apply] at hx hy ⊢
  have key : ∀ (s t : A ⊗[k] A) (c : k),
      LinearMap.mul' k _ (TensorProduct.map F G s) = c • 1 →
      LinearMap.mul' k _ (TensorProduct.map F G (s * t)) =
        c • LinearMap.mul' k _ (TensorProduct.map F G t) := by
    intro s t c hs
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      have e : ∀ s : A ⊗[k] A, LinearMap.mul' k _ (TensorProduct.map F G (s * (a ⊗ₜ[k] b))) =
          F a * LinearMap.mul' k _ (TensorProduct.map F G s) * G b := by
        intro s
        induction s using TensorProduct.induction_on with
        | zero => simp
        | tmul c d => simp [hF, hG, mul_assoc]
        | add u v hu hv => simp only [add_mul, map_add, hu, hv, mul_add]
      rw [e, hs]
      simp
    | add u v hu hv => simp only [mul_add, map_add, hu, hv, smul_add]
  rw [comul_mul, key _ _ _ hx, hy, smul_smul, counit_mul]

/-- The convolution of unital maps is unital. -/
private theorem convMat_one {F G : A →ₗ[k] Matrix κ κ k} (hF : F 1 = 1) (hG : G 1 = 1) :
    convMat F G 1 = counit (R := k) (1 : A) • 1 := by
  simp [convMat, Algebra.TensorProduct.one_def, hF, hG]

/-- A convolution identity on generators of `A` holds everywhere. -/
private theorem convMat_eq {s : Set A} (hs : Algebra.adjoin k s = ⊤)
    {F G : A →ₗ[k] Matrix κ κ k} (one : convMat F G 1 = counit (R := k) (1 : A) • 1)
    (gen : ∀ x ∈ s, convMat F G x = counit (R := k) x • 1)
    (mul : ∀ x y, convMat F G x = counit (R := k) x • 1 →
      convMat F G y = counit (R := k) y • 1 → convMat F G (x * y) = counit (R := k) (x * y) • 1)
    (x : A) : convMat F G x = counit (R := k) x • 1 := by
  have hx : x ∈ Algebra.adjoin k s := hs ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact gen x hx
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, map_smul, one, map_smul, smul_assoc]
  | add x y _ _ hx hy => rw [map_add, hx, hy, map_add, add_smul]
  | mul x y _ _ hx hy => exact mul x y hx hy

end Convolution

/-- The two multiplicativity conditions and invertibility for the convolution give the values at
`1`. -/
theorem IsPairing.of_isUnit {r : A →ₗ[k] A →ₗ[k] k} (hu : IsUnit (toConv (TensorProduct.lift r)))
    (mul_right : ∀ h g l,
      r h (l * g) = LinearMap.mul' k k (TensorProduct.map (r.flip g) (r.flip l) (comul h)))
    (mul_left : ∀ g h l,
      r (g * h) l = LinearMap.mul' k k (TensorProduct.map (r g) (r h) (comul l))) :
    IsPairing r := by
  obtain ⟨u, hu⟩ := hu
  have key : ∀ (j : A →ₗc[k] A ⊗[k] A) (f : WithConv (A →ₗ[k] k)),
      f = toConv (TensorProduct.lift r ∘ₗ j.toLinearMap) → f = f * f → f = 1 := by
    intro j f hf hidem
    let g : WithConv (A →ₗ[k] k) := toConv ((u⁻¹ : _ˣ).val.ofConv ∘ₗ j.toLinearMap)
    have hgf : g * f = 1 := by
      apply WithConv.ofConv_injective
      have e := congrArg (fun w : WithConv (A ⊗[k] A →ₗ[k] k) => w.ofConv ∘ₗ j.toLinearMap)
        u.inv_mul
      simp only [LinearMap.convMul_comp_coalgHom_distrib, hu] at e
      rw [hf]
      refine e.trans ?_
      simp [LinearMap.convOne_def]
    calc f = g * f * f := by rw [hgf, one_mul]
      _ = g * (f * f) := mul_assoc _ _ _
      _ = 1 := by rw [← hidem, hgf]
  let jl : A →ₗc[k] A ⊗[k] A :=
    { toLinearMap := TensorProduct.mk k A A 1
      counit_comp := by ext x; simp [TensorProduct.counit_def]
      map_comp_comul := by
        ext x
        simp only [LinearMap.comp_apply, TensorProduct.mk_apply, TensorProduct.comul_tmul,
          comul_one, Algebra.TensorProduct.one_def]
        induction comul (R := k) x using TensorProduct.induction_on with
        | zero => simp
        | tmul s t => simp
        | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht] }
  let jr : A →ₗc[k] A ⊗[k] A :=
    { toLinearMap := (TensorProduct.mk k A A).flip 1
      counit_comp := by ext x; simp [TensorProduct.counit_def]
      map_comp_comul := by
        ext x
        simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
          TensorProduct.comul_tmul, comul_one, Algebra.TensorProduct.one_def]
        induction comul (R := k) x using TensorProduct.induction_on with
        | zero => simp
        | tmul s t => simp
        | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, hs, ht] }
  have hl : toConv (r 1) = 1 := key jl _ (congrArg toConv (by ext x; simp [jl])) (by
    apply WithConv.ofConv_injective
    ext l
    simpa [LinearMap.convMul_def] using mul_left 1 1 l)
  have hr : toConv (r.flip 1) = 1 := key jr _ (congrArg toConv (by ext x; simp [jr])) (by
    apply WithConv.ofConv_injective
    ext l
    simpa [LinearMap.convMul_def] using mul_right l 1 1)
  exact ⟨fun l => by simpa using DFunLike.congr_fun (congrArg WithConv.ofConv hl) l,
    fun h => by simpa using DFunLike.congr_fun (congrArg WithConv.ofConv hr) h,
    mul_left, mul_right⟩

namespace FRT

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Matrix (ι × ι) (ι × ι) k} {T : Matrix ι ι A}

/-- The universal property passes to the inverse solution with exchanged indices. -/
private theorem IsUniversal.swap_inverse (h : IsUniversal R T)
    {S : Matrix (ι × ι) (ι × ι) k} (hRS : R * S = 1) (hSR : S * R = 1) :
    IsUniversal (Matrix.reindex (Equiv.prodComm ι ι) (Equiv.prodComm ι ι) S) T where
  rel := h.rel.swap_inverse hRS hSR
  exists_hom X hX := h.exists_hom X (by
    let e := Matrix.reindexAlgEquiv k k (Equiv.prodComm ι ι)
    have := hX.swap_inverse (S := e R) (show e S * e R = 1 by rw [← map_mul, hSR, map_one])
      (show e R * e S = 1 by rw [← map_mul, hRS, map_one])
    convert this using 1
    ext p q
    simp [e])
  adjoin_eq_top := h.adjoin_eq_top

/-- The value on a tensor of the map built from `comul h ⊗ comul g`, for an entry `g` of a
comatrix. -/
private theorem ttc_comatrix {κ : Type} [Fintype κ] [DecidableEq κ] {X : Matrix κ κ A}
    (hX : IsComatrix (k := k) X) (h : A) (a b : κ) :
    tensorTensorTensorComm k A A A A (comul (R := k) h ⊗ₜ comul (R := k) (X a b)) =
      ∑ c, TensorProduct.map ((TensorProduct.mk k A A).flip (X a c))
        ((TensorProduct.mk k A A).flip (X c b)) (comul (R := k) h) := by
  rw [hX.comul_apply, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  induction comul (R := k) h using TensorProduct.induction_on with
  | zero => simp
  | tmul s t => simp
  | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]

/-- An invertible solution of the quantum Yang–Baxter equation gives a form on the bialgebra of
`R T₁ T₂ = T₂ T₁ R` with all the properties of a coquasitriangular structure. -/
theorem exists_coquasitriangular (h : IsUniversal R T) (hT : IsComatrix (k := k) T)
    (hR : IsQYBE R) (hinv : IsUnit R) :
    ∃ r : A →ₗ[k] A →ₗ[k] k, IsPairing r ∧ IsUnit (toConv (TensorProduct.lift r)) ∧
      (∀ h g : A, TensorProduct.lid k A (TensorProduct.map (TensorProduct.lift r)
          (LinearMap.mul' k A) (tensorTensorTensorComm k A A A A (comul h ⊗ₜ comul g))) =
        TensorProduct.rid k A (TensorProduct.map
          (LinearMap.mul' k A ∘ₗ (TensorProduct.comm k A A).toLinearMap) (TensorProduct.lift r)
          (tensorTensorTensorComm k A A A A (comul h ⊗ₜ comul g)))) ∧
      ∀ i j c d, r (T i j) (T c d) = R (i, c) (j, d) := by
  obtain ⟨r, hr, hrT⟩ := exists_pairing h hT hR
  obtain ⟨u, hu⟩ := hinv
  set S : Matrix (ι × ι) (ι × ι) k := ↑u⁻¹
  have hRS : R * S = 1 := by rw [← hu]; exact u.mul_inv
  have hSR : S * R = 1 := by rw [← hu]; exact u.inv_mul
  obtain ⟨s, hs, hsT⟩ :=
    exists_pairing (h.swap_inverse hRS hSR) hT (hR.swap_inverse hRS hSR)
  let r' := s.flip
  have hr'T : ∀ i j c d, r' (T i j) (T c d) = S (i, c) (j, d) := fun i j c d => by
    simp [r', hsT]
  have r'_mul_left : ∀ x y z, r' (x * y) z =
      LinearMap.mul' k k (TensorProduct.map (r' y) (r' x) (comul z)) := fun x y z => by
    simp only [r', LinearMap.flip_apply, hs.mul_right]
  have r'_mul_right : ∀ x y z, r' x (y * z) =
      LinearMap.mul' k k (TensorProduct.map (r'.flip y) (r'.flip z) (comul x)) := fun x y z => by
    simp only [r', LinearMap.flip_apply, hs.mul_left, LinearMap.flip_flip]
  let ρ' : ∀ {κ : Type} [Fintype κ] [DecidableEq κ], Matrix κ κ A → A →ₗ[k] Matrix κ κ k :=
    fun {κ} _ _ X =>
      { toFun := fun x => Matrix.of fun a b => r' x (X a b)
        map_add' := fun x y => by ext a b; simp
        map_smul' := fun c x => by ext a b; simp }
  let ρ : ∀ {κ : Type} [Fintype κ] [DecidableEq κ], Matrix κ κ A → A →ₗ[k] Matrix κ κ k :=
    fun {κ} _ _ X =>
      { toFun := fun x => Matrix.of fun a b => r x (X a b)
        map_add' := fun x y => by ext a b; simp
        map_smul' := fun c x => by ext a b; simp }
  have hρ : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {X : Matrix κ κ A},
      IsComatrix (k := k) X → ρ X 1 = 1 ∧ ∀ x y, ρ X (x * y) = ρ X x * ρ X y := fun hX =>
    ⟨map_one (hr.rep hX), map_mul (hr.rep hX)⟩
  have hρ' : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {X : Matrix κ κ A},
      IsComatrix (k := k) X → ρ' X 1 = 1 ∧ ∀ x y, ρ' X (x * y) = ρ' X y * ρ' X x := by
    intro κ _ _ X hX
    refine ⟨?_, fun x y => ?_⟩
    · ext a b
      simp [ρ', r', hs.one_right, hX.counit_apply, Matrix.one_apply]
    · ext a b
      simp [ρ', r'_mul_left, hX.mul'_map_comul, Matrix.mul_apply]
  let Q : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Matrix κ κ A → Prop := fun κ _ _ X =>
    ∀ i j a b,
      (∑ l, ∑ c, r (T i l) (X a c) * r' (T l j) (X c b) =
        if i = j ∧ a = b then 1 else 0) ∧
      (∑ l, ∑ c, r' (T i l) (X a c) * r (T l j) (X c b) =
        if i = j ∧ a = b then 1 else 0) ∧
      ∑ l, ∑ c, r (T i l) (X a c) • (T l j * X c b) =
        ∑ l, ∑ c, r (T l j) (X c b) • (X a c * T i l)
  have Qone : Q Unit 1 := by
    intro i j a b
    simp [hr.one_right, r', hs.one_left, hT.counit_apply, ite_smul]
  have Qgen : Q ι T := by
    intro i j a b
    refine ⟨?_, ?_, ?_⟩
    · simpa [hrT, hr'T, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using
        congrFun (congrFun hRS (i, a)) (j, b)
    · simpa [hrT, hr'T, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] using
        congrFun (congrFun hSR (i, a)) (j, b)
    · simpa [hrT] using h.rel i a j b
  have Qmul : ∀ (κ κ' : Type) [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
      (X : Matrix κ κ A) (Y : Matrix κ' κ' A), IsComatrix (k := k) X → IsComatrix (k := k) Y →
        Q κ X → Q κ' Y → Q (κ × κ') (mulKron X Y) := by
    intro κ κ' _ _ _ _ X Y _ _ qX qY i j ⟨a, a'⟩ ⟨b, b'⟩
    simp only [mulKron_apply, hr.mul_right, r'_mul_right, hT.mul'_map_comul,
      LinearMap.flip_apply, Fintype.sum_prod_type]
    refine ⟨?_, ?_, ?_⟩
    · calc ∑ l, ∑ c, ∑ c', (∑ p, r (T i p) (Y a' c') * r (T p l) (X a c)) *
              (∑ p, r' (T l p) (X c b) * r' (T p j) (Y c' b'))
          = ∑ p, ∑ q, ∑ c', r (T i p) (Y a' c') *
              (∑ l, ∑ c, r (T p l) (X a c) * r' (T l q) (X c b)) * r' (T q j) (Y c' b') := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            simp only [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv
              ⟨fun x => (x.2.2.2.2, x.2.2.2.1, x.2.2.1, x.1, x.2.1),
                fun y => (y.2.2.2.1, y.2.2.2.2, y.2.2.1, y.2.1, y.1), fun _ => rfl, fun _ => rfl⟩
              _ _ fun _ => rfl
        _ = ∑ p, ∑ q, if p = q ∧ a = b then
              ∑ c', r (T i p) (Y a' c') * r' (T q j) (Y c' b') else 0 := by
            simp only [(qX _ _ _ _).1]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            split_ifs <;> simp
        _ = if a = b then ∑ p, ∑ c', r (T i p) (Y a' c') * r' (T p j) (Y c' b') else 0 := by
            by_cases hab : a = b <;> simp [hab]
        _ = _ := by
            simp only [(qY _ _ _ _).1, Prod.mk.injEq]
            split_ifs <;> simp_all
    · calc ∑ l, ∑ c, ∑ c', (∑ p, r' (T i p) (X a c) * r' (T p l) (Y a' c')) *
              (∑ p, r (T l p) (Y c' b') * r (T p j) (X c b))
          = ∑ p, ∑ q, ∑ c, r' (T i p) (X a c) *
              (∑ l, ∑ c', r' (T p l) (Y a' c') * r (T l q) (Y c' b')) * r (T q j) (X c b) := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            simp only [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv
              ⟨fun x => (x.2.2.2.2, x.2.2.2.1, x.2.1, x.1, x.2.2.1),
                fun y => (y.2.2.2.1, y.2.2.1, y.2.2.2.2, y.2.1, y.1), fun _ => rfl, fun _ => rfl⟩
              _ _ fun _ => rfl
        _ = ∑ p, ∑ q, if p = q ∧ a' = b' then
              ∑ c, r' (T i p) (X a c) * r (T q j) (X c b) else 0 := by
            simp only [(qY _ _ _ _).2.1]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            split_ifs <;> simp
        _ = if a' = b' then ∑ p, ∑ c, r' (T i p) (X a c) * r (T p j) (X c b) else 0 := by
            by_cases hab : a' = b' <;> simp [hab]
        _ = _ := by
            simp only [(qX _ _ _ _).2.1, Prod.mk.injEq]
            split_ifs <;> simp_all
    · calc ∑ l, ∑ c, ∑ c', (∑ p, r (T i p) (Y a' c') * r (T p l) (X a c)) •
              (T l j * (X c b * Y c' b'))
          = ∑ p, ∑ c', r (T i p) (Y a' c') •
              ((∑ l, ∑ c, r (T p l) (X a c) • (T l j * X c b)) * Y c' b') := by
            simp only [Finset.sum_smul, Finset.sum_mul, Finset.smul_sum, smul_mul_assoc,
              smul_smul, mul_assoc]
            simp only [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv
              ⟨fun x => (x.2.2.2, x.2.2.1, x.1, x.2.1),
                fun y => (y.2.2.1, y.2.2.2, y.2.1, y.1), fun _ => rfl, fun _ => rfl⟩
              _ _ fun _ => rfl
        _ = ∑ p, ∑ c', r (T i p) (Y a' c') •
              ((∑ l, ∑ c, r (T l j) (X c b) • (X a c * T p l)) * Y c' b') := by
            simp only [(qX _ _ _ _).2.2]
        _ = ∑ l, ∑ c, r (T l j) (X c b) •
              (X a c * ∑ p, ∑ c', r (T i p) (Y a' c') • (T p l * Y c' b')) := by
            simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, smul_mul_assoc,
              mul_smul_comm, smul_smul, mul_assoc]
            simp only [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv
              ⟨fun x => (x.2.2.1, x.2.2.2, x.1, x.2.1),
                fun y => (y.2.2.1, y.2.2.2, y.1, y.2.1), fun _ => rfl, fun _ => rfl⟩
              _ _ fun _ => by
                rw [mul_comm (r (T i _) _)]
                rfl
        _ = ∑ l, ∑ c, r (T l j) (X c b) •
              (X a c * ∑ p, ∑ c', r (T p l) (Y c' b') • (Y a' c' * T i p)) := by
            simp only [(qY _ _ _ _).2.2]
        _ = _ := by
            simp only [Finset.mul_sum, Finset.smul_sum, Finset.sum_smul, mul_smul_comm,
              smul_smul, mul_assoc]
            simp only [← Fintype.sum_prod_type']
            exact Fintype.sum_equiv
              ⟨fun x => (x.2.2.1, x.2.1, x.2.2.2, x.1),
                fun y => (y.2.2.2, y.2.1, y.1, y.2.2.1), fun _ => rfl, fun _ => rfl⟩
              _ _ fun _ => by
                rw [mul_comm (r (T _ j) _)]
                rfl
  have span := span_comatrix_eq_top hT h.adjoin_eq_top Q Qone Qgen Qmul
  refine ⟨r, hr, ?_, ?_, hrT⟩
  · have key : ∀ (F G : A →ₗ[k] A →ₗ[k] k)
        (hC : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {X : Matrix κ κ A},
          IsComatrix (k := k) X → Q κ X → ∀ x a b,
            LinearMap.mul' k k (TensorProduct.map (TensorProduct.lift F) (TensorProduct.lift G)
              (tensorTensorTensorComm k A A A A (comul x ⊗ₜ comul (X a b)))) =
            counit x * counit (X a b)),
        toConv (TensorProduct.lift F) * toConv (TensorProduct.lift G) = 1 := by
      intro F G hC
      apply WithConv.ofConv_injective
      refine TensorProduct.ext (LinearMap.ext fun x => LinearMap.ext_on span ?_)
      rintro _ ⟨κ, _, _, X, hX, qX, a, b, rfl⟩
      simpa [LinearMap.convMul_def, LinearMap.convOne_def, TensorProduct.comul_tmul, mul_comm,
        TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_eq]
        using hC hX qX x a b
    refine ⟨⟨toConv (TensorProduct.lift r), toConv (TensorProduct.lift r'),
      key r r' ?_, key r' r ?_⟩, rfl⟩
    · intro κ _ _ X hX qX x a b
      have e := congrFun (congrFun (convMat_eq h.adjoin_eq_top (F := ρ X) (G := ρ' X)
        (convMat_one (hρ hX).1 (hρ' hX).1)
        (by
          rintro _ ⟨⟨i, j⟩, rfl⟩
          ext a b
          simp [convMat, hT.comul_apply, hT.counit_apply, Matrix.sum_apply, Matrix.mul_apply,
            ρ, ρ', (qX i j a b).1, Matrix.one_apply, ← ite_and, and_comm])
        (fun x y => convMat_mul (hρ hX).2 (hρ' hX).2) x) a) b
      rw [ttc_comatrix hX, map_sum, map_sum]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ← hX.counit_apply] at e
      rw [← e, convMat]
      simp only [LinearMap.comp_apply]
      induction comul (R := k) x using TensorProduct.induction_on with
      | zero => simp
      | tmul s t => simp [ρ, ρ', Matrix.mul_apply]
      | add s t hs ht => simp only [map_add, Finset.sum_add_distrib, Matrix.add_apply, hs, ht]
    · intro κ _ _ X hX qX x a b
      have e := congrFun (congrFun (convMat_eq h.adjoin_eq_top (F := ρ' X) (G := ρ X)
        (convMat_one (hρ' hX).1 (hρ hX).1)
        (by
          rintro _ ⟨⟨i, j⟩, rfl⟩
          ext a b
          simp [convMat, hT.comul_apply, hT.counit_apply, Matrix.sum_apply, Matrix.mul_apply,
            ρ, ρ', (qX i j a b).2.1, Matrix.one_apply, ← ite_and, and_comm])
        (fun x y => convMat_mul' (hρ' hX).2 (hρ hX).2) x) a) b
      rw [ttc_comatrix hX, map_sum, map_sum]
      simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ← hX.counit_apply] at e
      rw [← e, convMat]
      simp only [LinearMap.comp_apply]
      induction comul (R := k) x using TensorProduct.induction_on with
      | zero => simp
      | tmul s t => simp [ρ, ρ', Matrix.mul_apply]
      | add s t hs ht => simp only [map_add, Finset.sum_add_distrib, Matrix.add_apply, hs, ht]
  · intro x g
    refine LinearMap.congr_fun (LinearMap.ext_on
      (f := (TensorProduct.lid k A).toLinearMap ∘ₗ TensorProduct.map (TensorProduct.lift r)
          (LinearMap.mul' k A) ∘ₗ (tensorTensorTensorComm k A A A A).toLinearMap ∘ₗ
          TensorProduct.mk k (A ⊗[k] A) (A ⊗[k] A) (comul x) ∘ₗ comul)
      (g := (TensorProduct.rid k A).toLinearMap ∘ₗ TensorProduct.map
          (LinearMap.mul' k A ∘ₗ (TensorProduct.comm k A A).toLinearMap) (TensorProduct.lift r) ∘ₗ
          (tensorTensorTensorComm k A A A A).toLinearMap ∘ₗ
          TensorProduct.mk k (A ⊗[k] A) (A ⊗[k] A) (comul x) ∘ₗ comul) span ?_) g
    rintro _ ⟨κ, _, _, X, hX, qX, a, b, rfl⟩
    let ι₀ : A →ₐ[k] Matrix κ κ A := (Matrix.diagonalAlgHom k).comp (Pi.constAlgHom k κ A)
    let cρ : A →ₐ[k] Matrix κ κ A := (Algebra.ofId k A).mapMatrix.comp (hr.rep hX)
    have hc : ∀ u v, Commute (cρ u) (ι₀ v) := fun u v => by
      ext c d
      simp [cρ, ι₀, Algebra.ofId_apply, Algebra.commutes]
    let M : A →ₐ[k] Matrix κ κ A :=
      (Algebra.TensorProduct.lift cρ ι₀ hc).comp (comulAlgHom k A)
    let N : A →ₐ[k] Matrix κ κ A :=
      (Algebra.TensorProduct.lift ι₀ cρ fun u v => (hc v u).symm).comp (comulAlgHom k A)
    have hcomm : ∀ (u v : A) (c : k),
        u * (v * algebraMap k A c) = algebraMap k A c * (u * v) := fun u v c => by
      rw [← mul_assoc, ← Algebra.commutes]
    have hMN : M x * X = X * N x := by
      have hx : x ∈ Algebra.adjoin k (Set.range fun p : ι × ι => T p.1 p.2) :=
        h.adjoin_eq_top ▸ Algebra.mem_top
      induction hx using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨⟨i, j⟩, rfl⟩ := hx
        ext a b
        simp [M, N, cρ, ι₀, hT.comul_apply, Matrix.mul_apply, Matrix.sum_apply,
          Algebra.ofId_apply, Matrix.diagonal_apply, hcomm, mul_assoc, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm, Finset.sum_comm (γ := κ)]
        simpa only [Algebra.smul_def] using (qX i j a b).2.2
      | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
      | add u v _ _ hu hv => rw [map_add, map_add, add_mul, mul_add, hu, hv]
      | mul u v _ _ hu hv =>
        rw [map_mul, map_mul, mul_assoc, hv, ← mul_assoc, hu, mul_assoc]
    have e := congrFun (congrFun hMN a) b
    simp only [M, N, AlgHom.comp_apply, comulAlgHom_apply] at e
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.mk_apply,
      ttc_comatrix hX, map_sum]
    refine Eq.trans ?_ (e.trans ?_)
    · induction comul (R := k) x using TensorProduct.induction_on with
      | zero => simp
      | tmul s t => simp [cρ, ι₀, Matrix.mul_apply, Algebra.smul_def,
          Algebra.ofId_apply, Matrix.diagonal_apply, mul_assoc]
      | add s t hs ht =>
        simp only [map_add, Finset.sum_add_distrib, add_mul, Matrix.add_apply, hs, ht]
    · induction comul (R := k) x using TensorProduct.induction_on with
      | zero => simp
      | tmul s t => simp [cρ, ι₀, Matrix.mul_apply, Algebra.smul_def,
          Algebra.ofId_apply, Matrix.diagonal_apply, hcomm]
      | add s t hs ht =>
        simp only [map_add, Finset.sum_add_distrib, mul_add, Matrix.add_apply, hs, ht]

/-- There is at most one coquasitriangular form with given values on the generators. -/
theorem coquasitriangular_unique (h : IsUniversal R T) (hT : IsComatrix (k := k) T)
    {r r' : A →ₗ[k] A →ₗ[k] k}
    (hu : IsUnit (toConv (TensorProduct.lift r))) (hu' : IsUnit (toConv (TensorProduct.lift r')))
    (mul_right : ∀ h g l,
      r h (l * g) = LinearMap.mul' k k (TensorProduct.map (r.flip g) (r.flip l) (comul h)))
    (mul_left : ∀ g h l,
      r (g * h) l = LinearMap.mul' k k (TensorProduct.map (r g) (r h) (comul l)))
    (mul_right' : ∀ h g l,
      r' h (l * g) = LinearMap.mul' k k (TensorProduct.map (r'.flip g) (r'.flip l) (comul h)))
    (mul_left' : ∀ g h l,
      r' (g * h) l = LinearMap.mul' k k (TensorProduct.map (r' g) (r' h) (comul l)))
    (hrr' : ∀ i j c d, r (T i j) (T c d) = r' (T i j) (T c d)) : r = r' :=
  (IsPairing.of_isUnit hu mul_right mul_left).ext
    (IsPairing.of_isUnit hu' mul_right' mul_left') hT h.adjoin_eq_top hrr'

end FRT

end Bialgebra
