/-
Homology cylinders between two fixed classes split up to higher degree.
-/
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.Proofs.ClassesModY
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.Proofs.LinkingBlocks
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.WeightedProducts

/-!
# Splitting homology cylinders between two classes

Let `x` be a class from the disc and `E` a class to the disc, modulo `Y_{n+1}`-equivalence.  A
diagonal for `x` splits the homology cylinders between them, up to higher degree, into those which
fix `x`, those which fix `E` and those which only add a homology cube.  So the closings of the
homology cylinders between `x` and `E` vanish on products of more than `n` differences, and the
composites of a class with more than `n` juxtaposed pairs have alternating sum zero in the group of
homology cubes.

## Main definitions

* `FurtherTheorems.FiniteTypeHomologySphere.commGroup n`: the group of homology cubes modulo
  `Y_{n+1}`-equivalence.
* `FurtherTheorems.FiniteTypeHomologySphere.closing x E`: the closing of homology cylinders.

## Main results

* `FurtherTheorems.FiniteTypeHomologySphere.exists_diagonal`.
* `FurtherTheorems.FiniteTypeHomologySphere.exists_split`.
* `FurtherTheorems.FiniteTypeHomologySphere.sum_comp_idTensorPair_eq_zero`.
-/

open FiniteTypeFoundations
open scoped commutatorElement

noncomputable section

namespace FurtherTheorems.FiniteTypeHomologySphere

open ClassMod

variable {n g h f : ℕ}

/-! ### Homology cubes modulo `Y_{n+1}`-equivalence -/

/-- **Any two homology cubes are `Y₁`-equivalent.** -/
theorem ykEquivalent_one_zero (a b : LagrangianClass 0 0) : YkEquivalent 1 a.1 b.1 := by
  obtain ⟨A, B, -, ha⟩ := exists_hasBlocks a
  obtain ⟨A', B', -, hb⟩ := exists_hasBlocks b
  rw [Subsingleton.elim A' A, Subsingleton.elim B' B] at hb
  exact ha.ykEquivalent hb

/-- Any two classes between discs are near. -/
theorem near_one_zero (x y : ClassMod n 0 0) : Near 1 x y := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  obtain ⟨b, rfl⟩ := mk_surjective y
  exact .of_ykEquivalent le_rfl (ykEquivalent_one_zero a b)

/-- The disc is a unit on the left for classes between discs. -/
theorem id_zero_tensor (x : ClassMod n 0 0) : tensor (id n 0) x = x := by
  obtain ⟨a, rfl⟩ := mk_surjective x
  exact congrArg (mk n) (idClass_zero_tensor a)

/-- The classes between discs modulo `Y_{n+1}`-equivalence form a commutative group. -/
instance commGroup (n : ℕ) : CommGroup (ClassMod n 0 0) :=
  @commGroupOfIsUnit _ { monoid n 0 with
    mul_comm := fun x y => by
      have h₁ := comp_tensor x (id n 0) (id n 0) y
      have h₂ := comp_tensor (id n 0) y x (id n 0)
      rw [tensor_id_zero, id_zero_tensor, comp_id, id_comp] at h₁ h₂
      exact h₁.trans h₂.symm }
    fun x => isUnit_of_near (near_one_zero x 1)

/-! ### Transitivity and the diagonal -/

/-- A sum of classes from the disc is the first above the second. -/
theorem tensor_eq_comp_id_tensor (x : ClassMod n 0 g) (y : ClassMod n 0 h) :
    tensor x y = comp x (tensor (id n g) y) := by
  conv_rhs => rw [← tensor_id_zero x]
  rw [comp_tensor, comp_id, id_comp]

/-- **Classes from the disc which are near differ by a homology cylinder.** -/
theorem exists_comp_eq {x y : ClassMod n 0 g} (hxy : Near 1 x y) :
    ∃ u ∈ series n g 1, y = comp x (u : ClassMod n g g) := by
  obtain ⟨P, rfl⟩ := mk_surjective x
  obtain ⟨P', rfl⟩ := mk_surjective y
  obtain ⟨A₀, B, hB, hP⟩ := exists_hasBlocks P
  have hP' := hP.of_ykEquivalent (near_mk.1 hxy)
  obtain ⟨μ, hμ⟩ := exists_codiagonal hB
  obtain ⟨h₁, -⟩ := hμ P A₀ hP
  obtain ⟨-, α, hα, hX⟩ := hμ P' A₀ hP'
  have h₁' : Near 1 (comp (tensor (id n g) (mk n P)) (mk n μ)) 1 := .of_ykEquivalent le_rfl h₁
  have hα' : Near 1 (mk n α) 1 := .of_ykEquivalent le_rfl hα
  obtain ⟨v, hv⟩ := isUnit_of_near h₁'
  obtain ⟨a, ha⟩ := isUnit_of_near hα'
  have hv' : v ∈ series n g 1 := by rwa [mem_series, hv]
  have ha' : a ∈ series n g 1 := by rwa [mem_series, ha]
  refine ⟨a * v⁻¹, mul_mem ha' (inv_mem hv'), ?_⟩
  have key : comp (mk n P') (v : ClassMod n g g) = comp (mk n P) (a : ClassMod n g g) := by
    rw [hv, ← comp_assoc, ← tensor_eq_comp_id_tensor, ha]
    exact congrArg (mk n) (hX P)
  rw [Units.val_mul, mul_def, ← comp_assoc, ← key, comp_assoc, ← mul_def, Units.mul_inv, one_def,
    comp_id]

/-- **A diagonal modulo `Y_{n+1}`-equivalence**: it doubles the class `x`, and classes to the disc
in one of its places leave homology cylinders. -/
theorem exists_diagonal (x : ClassMod n 0 g) : ∃ D : ClassMod n g (g + g),
    comp x D = tensor x x ∧ ∀ E : ClassMod n g 0, Near 1 (comp D (tensor (id n g) E)) 1 ∧
      ∃ a ∈ series n g 1, ∀ X : ClassMod n g 0,
        comp D (tensor E X) = comp (a : ClassMod n g g) X := by
  obtain ⟨P, rfl⟩ := mk_surjective x
  obtain ⟨A₀, B, hB, hP⟩ := exists_hasBlocks P
  obtain ⟨Δ, hΔ⟩ := exists_isDiagonal hB
  obtain ⟨u, hu, hPu⟩ := exists_comp_eq (n := n) (x := mk n (LagrangianClass.comp P Δ))
    (y := mk n (P.tensor P)) (.of_ykEquivalent le_rfl (hΔ.comp_ykEquivalent hP))
  obtain ⟨v, hv⟩ := mk_surjective (u : ClassMod n (g + g) (g + g))
  have hv' : Near 1 (mk n (LagrangianClass.comp Δ v)) (mk n Δ) := by
    rw [mem_series, ← hv] at hu
    have := (Near.refl 1 (mk n Δ)).comp hu
    rwa [one_def, comp_id] at this
  have hΔ' : IsDiagonal B (LagrangianClass.comp Δ v) :=
    HasBlocks.of_ykEquivalent hΔ (near_mk.1 hv'.symm)
  refine ⟨mk n (LagrangianClass.comp Δ v), ?_, fun E => ?_⟩
  · rw [tensor_mk, hPu, ← hv, comp_mk, comp_mk, lagrangian_comp_assoc]
  · obtain ⟨E, rfl⟩ := mk_surjective E
    refine ⟨.of_ykEquivalent le_rfl (hΔ'.comp_id_tensor E), ?_⟩
    obtain ⟨α, hα, hX⟩ := hΔ'.exists_comp_tensor E
    have hα' : Near 1 (mk n α) 1 := .of_ykEquivalent le_rfl hα
    obtain ⟨a, ha⟩ := isUnit_of_near hα'
    refine ⟨a, by rwa [mem_series, ha], fun X => ?_⟩
    obtain ⟨X, rfl⟩ := mk_surjective X
    rw [ha]
    exact congrArg (mk n) (hX X)

/-! ### The splitting -/

/-- The identity beside classes between discs. -/
def beside (n g : ℕ) : ClassMod n 0 0 →* ClassMod n g g where
  toFun c := tensor (id n g) c
  map_one' := tensor_id_zero (id n g)
  map_mul' x y := by
    rw [mul_def, mul_def]
    exact ((comp_tensor (id n g) x (id n g) y).trans (by rw [comp_id])).symm

theorem comp_beside (x : ClassMod n h g) (c : ClassMod n 0 0) :
    comp x (beside n g c) = tensor x c := by
  have h := comp_tensor x (id n 0) (id n g) c
  rwa [tensor_id_zero, comp_id, id_comp] at h

theorem beside_comp (c : ClassMod n 0 0) (x : ClassMod n g h) :
    comp (beside n g c) x = tensor x c := by
  have h := comp_tensor (id n g) c x (id n 0)
  rwa [tensor_id_zero, comp_id, id_comp] at h

/-- A class to the disc and a class between discs compose to their sum. -/
theorem comp_eq_tensor (x : ClassMod n g 0) (c : ClassMod n 0 0) : comp x c = tensor x c := by
  have h := comp_tensor x (id n 0) (id n 0) c
  rwa [tensor_id_zero, id_zero_tensor, comp_id, id_comp] at h

theorem val_mul_comp (u v : (ClassMod n g g)ˣ) (x : ClassMod n g h) :
    comp ((u * v : (ClassMod n g g)ˣ) : ClassMod n g g) x =
      comp (u : ClassMod n g g) (comp (v : ClassMod n g g) x) :=
  comp_assoc _ _ _

theorem comp_val_mul (x : ClassMod n h g) (u v : (ClassMod n g g)ˣ) :
    comp x ((u * v : (ClassMod n g g)ˣ) : ClassMod n g g) =
      comp (comp x (u : ClassMod n g g)) (v : ClassMod n g g) :=
  (comp_assoc _ _ _).symm

/-- **Homology cylinders between two classes split**: up to higher degree, a homology cylinder is a
product of one which fixes the class above, one which only adds a class between discs, and one which
fixes the class below. -/
theorem exists_split (x : ClassMod n 0 g) (E : ClassMod n g 0) {d : ℕ} (hd : 1 ≤ d)
    {u : (ClassMod n g g)ˣ} (hu : u ∈ series n g d) :
    ∃ y ∈ series n g (d + 1), ∃ l ∈ series n g d, ∃ z ∈ series n g d, ∃ r ∈ series n g d,
      u = y * l * z * r ∧ comp x (l : ClassMod n g g) = x ∧ comp (r : ClassMod n g g) E = E ∧
        ∃ c, (z : ClassMod n g g) = beside n g c := by
  obtain ⟨D, hD, hDE⟩ := exists_diagonal x
  obtain ⟨h₁, a, ha, hX⟩ := hDE E
  obtain ⟨p, hp⟩ := isUnit_of_near h₁
  obtain ⟨q, hq⟩ := isUnit_of_near (hDE (comp (u : ClassMod n g g) E)).1
  -- the two laws of the diagonal
  have hE : ∀ Y : ClassMod n g 0, comp (comp D (tensor (id n g) Y)) E =
      comp (a : ClassMod n g g) Y := fun Y => by
    have h := comp_tensor (id n g) Y E (id n 0)
    rw [tensor_id_zero, comp_id, id_comp] at h
    rw [comp_assoc, ← hX Y]
    exact congrArg (comp D) h
  have hx : ∀ Y : ClassMod n g 0, comp x (comp D (tensor (id n g) Y)) =
      comp x (beside n g (comp x Y)) := fun Y => by
    rw [← comp_assoc, hD, comp_beside]
    exact (comp_tensor x x (id n g) Y).trans (by rw [comp_id])
  have huE : Near d (comp (u : ClassMod n g g) E) E := by
    have h := Near.comp (mem_series.1 hu) (Near.refl d E)
    rwa [one_def, id_comp] at h
  let c : ClassMod n 0 0 := (comp x E)⁻¹ * comp x (comp (u : ClassMod n g g) E)
  let z : (ClassMod n g g)ˣ := Units.map (beside n g) (toUnits c)
  have hz : z ∈ series n g d := by
    have hc : Near d c 1 := by
      have h := (Near.refl d (comp x E)⁻¹).comp ((Near.refl d x).comp huE)
      rwa [← mul_def, ← mul_def, inv_mul_cancel] at h
    have h := (Near.refl d (id n g)).tensor hc
    rwa [one_def, tensor_id_zero] at h
  have hzc : ∀ v : (ClassMod n g g)ˣ, z * v = v * z := fun v =>
    Units.ext ((beside_comp c _).trans (comp_beside _ c).symm)
  have hqp : q * p⁻¹ ∈ series n g d := by
    have h := ((Near.refl d D).comp ((Near.refl d (id n g)).tensor huE)).comp
      (Near.refl d ((p⁻¹ : (ClassMod n g g)ˣ) : ClassMod n g g))
    rw [← hp, ← hq] at h
    refine h.trans ?_
    rw [← mul_def, Units.mul_inv]
    exact Near.refl d _
  have hxq : comp x (q : ClassMod n g g) =
      comp x ((z * p : (ClassMod n g g)ˣ) : ClassMod n g g) := by
    rw [hzc, comp_val_mul, hp, hq, hx, hx, comp_assoc]
    refine congrArg (comp x) ?_
    rw [← mul_inv_cancel_left (comp x E) (comp x (comp (u : ClassMod n g g) E))]
    exact map_mul (beside n g) _ _
  have hlz : q * (z * p)⁻¹ * z = q * p⁻¹ := by
    rw [mul_inv_rev, ← mul_assoc, inv_mul_cancel_right]
  have hl : q * (z * p)⁻¹ ∈ series n g d := by
    rw [← mul_inv_cancel_right (q * (z * p)⁻¹) z, hlz]
    exact mul_mem hqp (inv_mem hz)
  refine ⟨⁅a⁻¹, q * (z * p)⁻¹⁆, ?_, q * (z * p)⁻¹, hl, z, hz, (a⁻¹ * (q * p⁻¹) * a)⁻¹ * u, ?_, ?_,
    ?_, ?_, c, rfl⟩
  · rw [add_comm]
    exact commutator_mem_series le_rfl hd (inv_mem ha) hl
  · have h := conj_mem (fun i j hi hj _ hx _ hy => commutator_mem_series hi hj hx hy)
      (fun _ _ _ h => series_anti h) hd (inv_mem ha) hqp
    rw [inv_inv] at h
    exact mul_mem (inv_mem h) hu
  · rw [commutatorElement_def, inv_inv, inv_mul_cancel_right, mul_assoc (a⁻¹ * _) a z, ← hzc a,
      ← mul_assoc (a⁻¹ * _) z a, mul_assoc a⁻¹ _ z, hlz, mul_inv_cancel_left]
  · rw [comp_val_mul, hxq, ← comp_val_mul, mul_inv_cancel]
    exact comp_id x
  · have e : (a⁻¹ * (q * p⁻¹) * a)⁻¹ * u = a⁻¹ * (p * (q⁻¹ * (a * u))) := by
      simp only [mul_inv_rev, inv_inv, mul_assoc]
    have hcancel : ∀ v : (ClassMod n g g)ˣ,
        comp ((v⁻¹ : (ClassMod n g g)ˣ) : ClassMod n g g) (comp (v : ClassMod n g g) E) = E :=
      fun v => by
        rw [← val_mul_comp, inv_mul_cancel]
        exact id_comp E
    rw [e, val_mul_comp, val_mul_comp, val_mul_comp, val_mul_comp, ← hE, ← hq, hcancel, hp, hE,
      hcancel]

/-- Classes to the disc differ by a homology cylinder. -/
theorem exists_eq_comp (E Y : ClassMod n g 0) :
    ∃ u ∈ series n g 1, Y = comp (u : ClassMod n g g) E := by
  obtain ⟨P, -⟩ := exists_of_blocks (g := 0) (f := g) 0 Matrix.isSymm_zero
  obtain ⟨D, -, hDE⟩ := exists_diagonal (mk n P)
  obtain ⟨-, a, ha, hX⟩ := hDE E
  obtain ⟨q, hq⟩ := isUnit_of_near (hDE Y).1
  refine ⟨a⁻¹ * q, mul_mem (inv_mem ha) ?_, ?_⟩
  · rw [mem_series, hq]
    exact (hDE Y).1
  have h : comp (q : ClassMod n g g) E = comp (a : ClassMod n g g) Y := by
    have h := comp_tensor (id n g) Y E (id n 0)
    rw [tensor_id_zero, comp_id, id_comp] at h
    rw [hq, comp_assoc, ← hX Y]
    exact congrArg (comp D) h
  rw [val_mul_comp, h, ← val_mul_comp, inv_mul_cancel]
  exact (id_comp Y).symm

/-- The class of a homology cylinder between two classes. -/
def closing (x : ClassMod n 0 g) (E : ClassMod n g 0) (u : (ClassMod n g g)ˣ) :
    Additive (ClassMod n 0 0) :=
  .ofMul (comp x (comp (u : ClassMod n g g) E))

/-- **Closings vanish on products of more than `n` differences.** -/
theorem lift_closing_eq_zero (x : ClassMod n 0 g) (E : ClassMod n g 0) {m N : ℕ}
    {v : FreeAbelianGroup (ClassMod n g g)ˣ} (hv : v ∈ weighted (series n g) m N)
    (hN : n + 1 ≤ N) : FreeAbelianGroup.lift (closing x E) v = 0 := by
  refine lift_eq_zero_of_mem_weighted (fun i j hi hj _ hx _ hy => commutator_mem_series hi hj hx hy)
    (fun _ _ _ h => series_anti h) (closing x E) (series_succ_eq_bot n g) n.succ_pos
    (fun d hd u hu => ?_) m N v hv hN
  obtain ⟨y, hy, l, hl, z, hz, r, hr, rfl, hxl, hrE, c, hc⟩ := exists_split x E hd hu
  refine ⟨y, hy, l, hl, z, hz, r, hr, rfl, fun v => ?_, fun v => ?_, fun v => ?_, .ofMul c,
    fun v => ?_⟩
  · rw [closing, val_mul_comp, ← comp_assoc, hxl]
    rfl
  · rw [closing, val_mul_comp, hrE]
    rfl
  · refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, hc]
    exact (comp_beside _ c).trans (beside_comp c _).symm
  · rw [closing, val_mul_comp, hc, beside_comp, ← comp_eq_tensor, ← comp_assoc, ← comp_assoc,
      comp_assoc x]
    rfl

/-! ### Juxtaposed pairs -/

/-- Invertible classes side by side. -/
def tensorUnits (n g h : ℕ) :
    (ClassMod n g g)ˣ × (ClassMod n h h)ˣ →* (ClassMod n (g + h) (g + h))ˣ :=
  (Units.map
    { toFun := fun p : ClassMod n g g × ClassMod n h h => tensor p.1 p.2
      map_one' := id_tensor_id n g h
      map_mul' := fun p q => (comp_tensor p.1 p.2 q.1 q.2).symm }).comp
    MulEquiv.prodUnits.symm.toMonoidHom

theorem val_tensorUnits (u : (ClassMod n g g)ˣ) (v : (ClassMod n h h)ˣ) :
    (tensorUnits n g h (u, v) : ClassMod n (g + h) (g + h)) = tensor u.1 v.1 := rfl

theorem tensorUnits_mem_series {d : ℕ} {u : (ClassMod n g g)ˣ} {v : (ClassMod n h h)ˣ}
    (hu : u ∈ series n g d) (hv : v ∈ series n h d) :
    tensorUnits n g h (u, v) ∈ series n (g + h) d := by
  have h := Near.tensor (mem_series.1 hu) (mem_series.1 hv)
  rw [one_def, one_def, id_tensor_id] at h
  exact h

/-- **The alternating sum of juxtaposed pairs is a product of differences** below a fixed class. -/
theorem exists_weighted_idTensorPair (n : ℕ) (E Y : LagrangianClass 3 0) (f : ℕ) : ∀ k,
    ∃ X : Finset (Fin k) → (ClassMod n (f + 3 * k) (f + 3 * k))ˣ,
      (∀ p, mk n (idTensorPair E Y f k p) =
        comp (X p : ClassMod n (f + 3 * k) (f + 3 * k)) (mk n (idTensorPair E Y f k ∅))) ∧
      ∑ p : Finset (Fin k), (-1 : ℤ) ^ p.card • FreeAbelianGroup.of (X p) ∈
        weighted (series n (f + 3 * k)) k k
  | 0 => ⟨fun _ => 1, fun p => (id_comp (mk n (idTensorPair E Y f 0 ∅))).symm, by
      rw [Fintype.sum_subsingleton _ (∅ : Finset (Fin 0)), Finset.card_empty, pow_zero, one_smul]
      exact of_mem_weighted (one_mem _)⟩
  | k + 1 => by
    obtain ⟨X, hX, hS⟩ := exists_weighted_idTensorPair n E Y f k
    obtain ⟨T, hT, hTY⟩ := exists_eq_comp (mk n E) (mk n Y)
    refine ⟨fun p => tensorUnits n (f + 3 * k) 3
      (X (Finset.univ.filter fun i => i.castSucc ∈ p), if Fin.last k ∈ p then T else 1), ?_, ?_⟩
    · intro p
      have h₁ := hX (Finset.univ.filter fun i => i.castSucc ∈ p)
      have h₂ : mk n (if Fin.last k ∈ p then Y else E) =
          comp ((if Fin.last k ∈ p then T else 1 : (ClassMod n 3 3)ˣ) : ClassMod n 3 3)
            (mk n E) := by
        split_ifs
        exacts [hTY, (id_comp _).symm]
      have h₃ : idTensorPair E Y f (k + 1) ∅ = (idTensorPair E Y f k ∅).tensor E := by
        simp [idTensorPair]
      rw [h₃, idTensorPair, ← tensor_mk, h₁, h₂, ← comp_tensor]
      rfl
    · rw [sum_finset_fin_succ]
      have h := map_mem_weighted ((tensorUnits n (f + 3 * k) 3).comp (MonoidHom.inl _ _))
        (H' := series n (f + 3 * k + 3)) (fun d u hu => tensorUnits_mem_series hu (one_mem _))
        k k _ hS
      have hT' : tensorUnits n (f + 3 * k) 3 (1, T) ∈ series n (f + 3 * k + 3) 1 :=
        tensorUnits_mem_series (one_mem _) hT
      refine (congrArg (· ∈ _) ?_).mp (mul_one_sub_mem_weighted h le_rfl hT' le_rfl)
      rw [map_sum, mul_sub, mul_one, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hl : Fin.last k ∉ q.map Fin.castSuccEmb := by simp
      have hq : (Finset.univ.filter fun i : Fin k => i.castSucc ∈ q.map Fin.castSuccEmb) = q := by
        ext i; simp
      have hq' : (Finset.univ.filter fun i : Fin k =>
          i.castSucc ∈ insert (Fin.last k) (q.map Fin.castSuccEmb)) = q := by
        ext i; simp
      have hmul : tensorUnits n (f + 3 * k) 3 (X q, 1) * tensorUnits n (f + 3 * k) 3 (1, T) =
          tensorUnits n (f + 3 * k) 3 (X q, T) := by
        rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
      simp only [hq, hq', if_neg hl, if_pos (Finset.mem_insert_self _ _),
        Finset.card_insert_of_notMem hl, Finset.card_map]
      rw [map_zsmul, FreeAbelianGroup.map_of_apply, smul_mul_assoc, pow_succ, mul_neg_one, neg_smul,
        ← sub_eq_add_neg, ← hmul, FreeAbelianGroup.of_mul]
      rfl

/-- **Composites with more than `n` juxtaposed pairs have alternating sum zero** modulo
`Y_{n+1}`-equivalence. -/
theorem sum_comp_idTensorPair_eq_zero {k : ℕ} (hk : n + 1 ≤ k) (E Y : LagrangianClass 3 0)
    (R : LagrangianClass 0 (0 + 3 * k)) :
    ∑ p : Finset (Fin k), (-1 : ℤ) ^ p.card •
      Additive.ofMul (mk n (LagrangianClass.comp R (idTensorPair E Y 0 k p))) = 0 := by
  obtain ⟨X, hX, hS⟩ := exists_weighted_idTensorPair n E Y 0 k
  have h := lift_closing_eq_zero (mk n R) (mk n (idTensorPair E Y 0 k ∅)) hS hk
  rw [map_sum] at h
  refine (Finset.sum_congr rfl fun p _ => ?_).trans h
  rw [map_zsmul, FreeAbelianGroup.lift_apply_of, closing, ← hX]
  rfl

end FurtherTheorems.FiniteTypeHomologySphere

end
