import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.CocycleKilling
import Mathlib.Algebra.Group.Shrink
import Mathlib.Algebra.Module.Shrink
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# Cocycles with divisible coefficients on finite groups

The order of a finite group `G` kills its cocycles of positive degree up to coboundaries, by
summing over the last variable. With divisible coefficients a cocycle hence differs by a
coboundary from one with values of torsion dividing the order, and if that torsion is finite it
becomes a coboundary along a finite surjection onto `G`. This applies to the units of an
algebraically closed field, whose torsion of each order consists of finitely many roots of unity.

* `HigherFusion.Reduction.exists_d_eq_card_nsmul`: the order of the group kills cocycles.
* `HigherFusion.Reduction.exists_surjective_comp_eq_d_of_divisible`: divisible coefficients.
* `HigherFusion.Reduction.exists_surjective_comp_eq_d_units`: units of a field.
-/

universe v w

open CategoryTheory

namespace HigherFusion.Reduction

open inhomogeneousCochains

variable {G : Type} [Group G]

omit [Group G] in
/-- A contraction away from an appended last entry commutes with appending it. -/
theorem contractNth_castSucc_snoc [Mul G] {m : ℕ} (i : Fin (m + 1)) (g : Fin (m + 1) → G)
    (y : G) (hi : (i : ℕ) < m) :
    Fin.contractNth i.castSucc (· * ·) (Fin.snoc (α := fun _ ↦ G) g y) =
      Fin.snoc (α := fun _ ↦ G) (Fin.contractNth i (· * ·) g) y := by
  funext j
  cases j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using hi), Fin.succ_last,
      Fin.snoc_last]
  | cast j =>
    rw [Fin.snoc_castSucc]
    rcases lt_trichotomy (j : ℕ) i with h | h | h
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using h),
        Fin.contractNth_apply_of_lt _ _ _ _ h, Fin.snoc_castSucc]
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using h),
        Fin.contractNth_apply_of_eq _ _ _ _ h, Fin.snoc_castSucc, Fin.succ_castSucc,
        Fin.snoc_castSucc]
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using h),
        Fin.contractNth_apply_of_gt _ _ _ _ h, Fin.succ_castSucc, Fin.snoc_castSucc]

omit [Group G] in
/-- The contraction at an appended last entry multiplies it with the one before. -/
theorem contractNth_last_castSucc_snoc [Mul G] {m : ℕ} (g : Fin (m + 1) → G) (y : G) :
    Fin.contractNth (Fin.last m).castSucc (· * ·) (Fin.snoc (α := fun _ ↦ G) g y) =
      Fin.snoc (α := fun _ ↦ G) (Fin.init g) (g (Fin.last m) * y) := by
  funext j
  cases j using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, Fin.contractNth_apply_of_eq _ _ _ _ (by simp), Fin.succ_last,
      Fin.snoc_last, Fin.snoc_castSucc]
  | cast j =>
    rw [Fin.snoc_castSucc, Fin.contractNth_apply_of_lt _ _ _ _ (by simp), Fin.snoc_castSucc]
    rfl

omit [Group G] in
/-- The contraction past the end drops the last entry. -/
theorem contractNth_last [Mul G] {m : ℕ} (g : Fin (m + 1) → G) :
    Fin.contractNth (Fin.last m) (· * ·) g = Fin.init g :=
  funext fun j ↦ Fin.contractNth_apply_of_lt _ _ _ _ (by simp)

/-- The scalar multiplication of a representation over the integers is the one of its group. -/
theorem rep_smul_eq_zsmul (A : Rep.{v} ℤ G) (n : ℤ) (a : A) :
    @HSMul.hSMul ℤ A A (@instHSMul ℤ A A.hV2.toDistribMulAction.toDistribSMul.toSMul) n a =
      n • a :=
  int_smul_eq_zsmul A.hV2 n a

/-- Cochains push forward along intertwiners compatibly with the differential. -/
theorem d_comp_intertwiner {A : Rep.{v} ℤ G} {B : Rep.{w} ℤ G} (φ : A →+ B)
    (hφ : ∀ g a, φ (A.ρ g a) = B.ρ g (φ a)) {n : ℕ} (c : (Fin n → G) → A) :
    d B n (fun x ↦ φ (c x)) = fun g ↦ φ (d A n c g) :=
  funext fun g ↦ by
    simp [d_hom_apply, map_sum, map_zsmul, rep_smul_eq_zsmul, hφ]

/-- The differential squares to zero for coefficients of any universe. -/
theorem d_d_eq_zero [Finite G] (A : Rep.{v} ℤ G) {n : ℕ} (c : (Fin n → G) → A) :
    d A (n + 1) (d A n c) = 0 := by
  classical
  have := Fintype.ofFinite G
  let φ : A → (Rep.leftRegular ℤ G →ₗ[ℤ] A) := fun a ↦
    Finsupp.lift A ℤ G (fun h ↦ A.ρ h a) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap
  have hφ : ∀ a g x, φ a ((Rep.leftRegular ℤ G).ρ g x) = A.ρ g (φ a x) := fun a g x ↦
    LinearMap.congr_fun (f := φ a ∘ₗ (Rep.leftRegular ℤ G).ρ g) (g := A.ρ g ∘ₗ φ a)
      (by ext h; simp [φ]) x
  let δ : (Fin n → G) → (Fin n → G) → Rep.leftRegular ℤ G := fun t x ↦
    if x = t then MonoidAlgebra.single 1 1 else 0
  have hc : c = ∑ t, fun x ↦ φ (c t) (δ t x) := funext fun x ↦ by
    rw [Finset.sum_apply,
      Finset.sum_eq_single x (fun t _ ht ↦ by simp [δ, Ne.symm ht]) (by simp)]
    simp [δ, φ]
  rw [hc, map_sum, map_sum]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  change d A (n + 1) (d A n fun x ↦ (φ (c t)).toAddMonoidHom (δ t x)) = 0
  rw [d_comp_intertwiner _ (hφ (c t)), d_comp_intertwiner _ (hφ (c t))]
  funext g
  have h := congr($(groupCohomology.inhomogeneousCochains.d_comp_d n
    (Rep.leftRegular ℤ G)).hom (δ t))
  exact (congrArg (φ (c t)) (congrFun h g)).trans (map_zero _)

/-- **The order of a finite group kills cocycles up to coboundaries.** -/
theorem exists_d_eq_card_nsmul [Fintype G] (A : Rep.{v} ℤ G) {m : ℕ}
    (c : (Fin (m + 1) → G) → A) (hc : d A (m + 1) c = 0) :
    ∃ b : (Fin m → G) → A, d A m b = fun g ↦ Fintype.card G • c g := by
  let S : (Fin m → G) → A := fun x ↦ ∑ y, c (Fin.snoc (α := fun _ ↦ G) x y)
  refine ⟨(-1 : ℤ) ^ (m + 1) • S, funext fun g ↦ ?_⟩
  have h : ∑ y, d A (m + 1) c (Fin.snoc (α := fun _ ↦ G) g y) = 0 := 
    Finset.sum_eq_zero fun y _ ↦ congrFun hc _
  have e₀ : ∀ y, (fun i : Fin (m + 1) ↦ Fin.snoc (α := fun _ ↦ G) g y i.succ) =
      Fin.snoc (α := fun _ ↦ G) (fun i ↦ g i.succ) y := fun y ↦ funext fun i ↦ by
    cases i using Fin.lastCases with
    | last => simp [Fin.succ_last]
    | cast i => rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
  have e₁ : ∀ y : G, Fin.snoc (α := fun _ ↦ G) g y 0 = g 0 := fun y ↦
    Fin.snoc_castSucc (α := fun _ ↦ G) y g 0
  have eS : ∑ y, c (Fin.snoc (α := fun _ ↦ G) (Fin.init g) (g (Fin.last m) * y)) =
      S (Fin.init g) :=
    Equiv.sum_comp (Equiv.mulLeft (g (Fin.last m)))
      fun y ↦ c (Fin.snoc (α := fun _ ↦ G) (Fin.init g) y)
  simp only [d_hom_apply, e₀, e₁, Fin.sum_univ_castSucc (n := m + 1), Fin.val_last,
    Finset.sum_add_distrib, contractNth_last, Fin.init_snoc] at h
  rw [Finset.sum_comm] at h
  simp only [← map_sum] at h
  rw [Fin.sum_univ_castSucc] at h
  simp only [contractNth_last_castSucc_snoc, Fin.val_castSucc, Fin.val_last,
    contractNth_castSucc_snoc _ _ _ (by simp : (Fin.castSucc _ : Fin (m + 1)).val < m),
    Finset.sum_const, Finset.card_univ] at h
  have hS : d A m S g = (-1 : ℤ) ^ (m + 1) • Fintype.card G • c g := by
    rw [d_hom_apply, Fin.sum_univ_castSucc]
    simp only [contractNth_last, Fin.val_castSucc, Fin.val_last, ← eS, S, rep_smul_eq_zsmul,
      Finset.smul_sum]
    simp only [rep_smul_eq_zsmul] at h
    rw [← sub_eq_zero, ← h, smul_comm (Fintype.card G)]
    simp only [pow_succ, mul_neg, mul_one, neg_smul, neg_neg]
    abel
  rw [map_zsmul, Pi.smul_apply, hS, smul_smul, ← mul_pow]
  simp

/-- **With divisible coefficients a cocycle of positive degree differs by a coboundary from one
killed by the order of the group.** -/
theorem exists_torsion_cocycle [Fintype G] (A : Rep.{v} ℤ G)
    (hdiv : ∀ a : A, ∃ a' : A, Fintype.card G • a' = a) {m : ℕ}
    (c : (Fin (m + 1) → G) → A) (hc : d A (m + 1) c = 0) :
    ∃ b : (Fin m → G) → A, ∀ g, Fintype.card G • (c g - d A m b g) = 0 := by
  obtain ⟨b, hb⟩ := exists_d_eq_card_nsmul A c hc
  choose b' hb' using fun x ↦ hdiv (b x)
  refine ⟨b', fun g ↦ ?_⟩
  have h : d A m b = Fintype.card G • d A m b' := by
    rw [← map_nsmul]
    exact congrArg (d A m) (funext fun x ↦ (hb' x).symm)
  rw [nsmul_sub, sub_eq_zero]
  exact ((congrFun hb g).symm.trans (congrFun h g))

/-- **Cocycles with divisible coefficients of finite torsion die on finite covers.** -/
theorem exists_surjective_comp_eq_d_of_divisible [Finite G] (A : Rep.{v} ℤ G)
    (hdiv : ∀ N : ℕ, 0 < N → ∀ a : A, ∃ a' : A, N • a' = a)
    (hfin : ∀ N : ℕ, 0 < N → {a : A | N • a = 0}.Finite) {m : ℕ}
    (c : (Fin (m + 2) → G) → A) (hc : d A (m + 2) c = 0) :
    ∃ (K : Type) (_ : Group K) (_ : Finite K) (π : K →* G), Function.Surjective π ∧
      ∃ b : (Fin (m + 1) → K) → (Rep.res π A),
        d (Rep.res π A) (m + 1) b = fun x ↦ c (π ∘ x) := by
  have := Fintype.ofFinite G
  obtain ⟨b, hb⟩ := exists_torsion_cocycle A (hdiv _ Fintype.card_pos) c hc
  let T : AddSubgroup A := (nsmulAddMonoidHom (α := A) (Fintype.card G)).ker
  have hT : ∀ {a : A}, a ∈ T ↔ Fintype.card G • a = 0 := Iff.rfl
  have : Finite T := (Set.Finite.subset (hfin _ Fintype.card_pos) fun a ha ↦ hT.1 ha).to_subtype
  have hρ : ∀ g, ∀ a ∈ T, A.ρ g a ∈ T := fun g a ha ↦ by
    rw [hT, ← map_nsmul, hT.1 ha, map_zero]
  let e : Shrink.{0} T ≃+ T := Shrink.addEquiv
  let Y : Rep ℤ G := Rep.of (X := Shrink.{0} T)
    { toFun g := (e.symm.toAddMonoidHom.comp
        (((A.ρ g).toAddMonoidHom.comp (T.subtype.comp e.toAddMonoidHom)).codRestrict T
          fun a ↦ hρ g _ (e a).2)).toIntLinearMap
      map_one' := by
        refine LinearMap.ext fun x ↦ e.injective (Subtype.ext ?_)
        simp
      map_mul' g h := by
        refine LinearMap.ext fun x ↦ e.injective (Subtype.ext ?_)
        simp }
  have : Finite Y := Finite.of_equiv T e.symm.toEquiv
  let i : Y →+ A := T.subtype.comp e.toAddMonoidHom
  have hi : ∀ g a, i (Y.ρ g a) = A.ρ g (i a) := fun g a ↦
    congrArg Subtype.val (e.apply_symm_apply _)
  let c' : (Fin (m + 2) → G) → Y := fun g ↦ e.symm ⟨c g - d A (m + 1) b g, hT.2 (hb g)⟩
  have hi' : (fun g ↦ i (c' g)) = c - d A (m + 1) b :=
    funext fun g ↦ congrArg Subtype.val (e.apply_symm_apply _)
  have hc' : d Y (m + 2) c' = 0 := funext fun g ↦ e.injective (Subtype.ext (by
    have h := congrFun (d_comp_intertwiner (A := Y) (B := A) i hi c') g
    rw [hi', map_sub, hc, d_d_eq_zero] at h
    exact h.symm.trans ((congrFun (sub_self 0) g).trans (map_zero i).symm)))
  obtain ⟨K, _, _, π, hπ, b', hb'⟩ := exists_surjective_comp_eq_d Y c' hc'
  refine ⟨K, inferInstance, inferInstance, π, hπ, fun x ↦ i (b' x) + b (π ∘ x),
    funext fun g ↦ ?_⟩
  have h₁ := congrFun (d_comp_intertwiner (A := Rep.res π Y) (B := Rep.res π A) i
    (fun k a ↦ hi (π k) a) b') g
  have h₂ : d (Rep.res π A) (m + 1) (fun x ↦ b (π ∘ x)) g = d A (m + 1) b (π ∘ g) := by
    simp [d_hom_apply, Fin.comp_contractNth]
    rfl
  change d (Rep.res π A) (m + 1) ((fun x ↦ i (b' x)) + fun x ↦ b (π ∘ x)) g = _
  rw [map_add, Pi.add_apply, h₁, h₂, hb']
  exact (congrArg (· + _) (congrFun hi' _)).trans (sub_add_cancel _ _)

/-- **Cocycles with values in the units of an algebraically closed field, under any action, die
on finite covers.** -/
theorem exists_surjective_comp_eq_d_units {k : Type v} [Field k] [IsAlgClosed k] [Finite G]
    (A : Rep.{v} ℤ G) (e : A ≃+ Additive kˣ) {m : ℕ} (c : (Fin (m + 2) → G) → A)
    (hc : d A (m + 2) c = 0) :
    ∃ (K : Type) (_ : Group K) (_ : Finite K) (π : K →* G), Function.Surjective π ∧
      ∃ b : (Fin (m + 1) → K) → (Rep.res π A),
        d (Rep.res π A) (m + 1) b = fun x ↦ c (π ∘ x) := by
  refine exists_surjective_comp_eq_d_of_divisible A (fun N hN a ↦ ?_) (fun N hN ↦ ?_) c hc
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul (e a) : kˣ) : k) hN
    have hz₀ : z ≠ 0 := fun h ↦ (Additive.toMul (e a)).ne_zero
      (hz.symm.trans (by rw [h, zero_pow hN.ne']))
    refine ⟨e.symm (Additive.ofMul (Units.mk0 z hz₀)), e.injective ?_⟩
    rw [map_nsmul, AddEquiv.apply_symm_apply]
    exact Additive.toMul.injective (Units.ext ((Units.val_pow_eq_pow_val _ N).trans hz))
  · have : NeZero N := ⟨hN.ne'⟩
    refine (Set.toFinite
      ((fun x : rootsOfUnity N k ↦ e.symm (Additive.ofMul (x : kˣ))) '' Set.univ)).subset
      fun a ha ↦ ⟨⟨Additive.toMul (e a), ?_⟩, Set.mem_univ _, e.symm_apply_apply a⟩
    exact (mem_rootsOfUnity N _).2 (Additive.ofMul.injective
      ((map_nsmul e N a).symm.trans ((congrArg e (ha : N • a = 0)).trans (map_zero e))))

end HigherFusion.Reduction
