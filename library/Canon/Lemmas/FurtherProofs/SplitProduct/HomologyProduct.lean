/-
The product of homology classes of two diagrams side by side.
-/
import Canon.Lemmas.FurtherProofs.SplitProduct.SpecialProduct

/-!
# The split product

The product of chains at zero descends to homology; it is the only product that puts classes of
foams side by side, and every pair of classes of one bidegree each has such representatives.

* `FurtherProofs.SplitProduct.splitMul`: the bilinear product.
* `FurtherProofs.SplitProduct.splitMul_eq`: **split products are its values.**
* `FurtherProofs.SplitProduct.isSplitProduct_splitMul`: **its values are split products.**
* `FurtherProofs.SplitProduct.splitMul_mem_part`: it adds bidegrees.
-/

namespace FurtherProofs.SplitProduct

open GlFoam FoamCat
open scoped TensorProduct DirectSum

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {D D' D'' : DrawnDiagram} (B : Beside D D' D'') {N : ℕ} (k : Type) [CommRing k]

theorem negOnePow_zsmul_zsmul {M : Type*} [AddCommGroup M] (i : ℤ) (x : M) :
    (i.negOnePow : ℤ) • (i.negOnePow : ℤ) • x = x := by
  rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

/-- The cycles of one bidegree. -/
noncomputable abbrev cycles (D : DrawnDiagram) (N : ℕ) (i j : ℤ) :
    Submodule k (D.SpecialChain N ℤ k i) :=
  D.specialPart N ℤ k i j ⊓ LinearMap.ker (D.specialDifferential N ℤ k i (i + 1))

/-- The class of a cycle. -/
noncomputable abbrev classOf {i j : ℤ} (c : cycles k D N i j) : KhR N k D :=
  KhR.of N k D i j (Submodule.Quotient.mk c)

theorem Beside.specialDifferential_specialMul' {i i₁ i' i₁' n n₁ : ℤ} (h : i + i' = n)
    (hi : i + 1 = i₁) (hi' : i' + 1 = i₁') (hn : n + 1 = n₁) (x : D.SpecialChain N ℤ k i)
    (y : D'.SpecialChain N ℤ k i') :
    D''.specialDifferential N ℤ k n n₁ (B.specialMul N k h x y) =
      B.specialMul N k (show i₁ + i' = n₁ by omega) (D.specialDifferential N ℤ k i i₁ x) y +
        (i.negOnePow : ℤ) • B.specialMul N k (show i + i₁' = n₁ by omega) x
          (D'.specialDifferential N ℤ k i' i₁' y) := by
  subst hi hi' hn
  exact B.specialDifferential_specialMul k h x y

theorem Beside.specialMul_mem_cycles {i i' j j' : ℤ} (x : cycles k D N i j)
    (y : cycles k D' N i' j') :
    B.specialMul N k (rfl : i + i' = i + i') x.1 y.1 ∈ cycles k D'' N (i + i') (j + j') := by
  refine ⟨B.specialMul_mem k rfl x.2.1 y.2.1, LinearMap.mem_ker.2 ?_⟩
  rw [B.specialDifferential_specialMul k rfl, LinearMap.mem_ker.1 x.2.2,
    LinearMap.mem_ker.1 y.2.2, map_zero, LinearMap.zero_apply, map_zero, zsmul_zero, add_zero]

/-- The product of cycles. -/
noncomputable def Beside.cycleMul (N : ℕ) (k : Type) [CommRing k] (i j i' j' : ℤ) :
    cycles k D N i j →ₗ[k] cycles k D' N i' j' →ₗ[k] cycles k D'' N (i + i') (j + j') :=
  LinearMap.mk₂ k (fun x y => ⟨_, B.specialMul_mem_cycles k x y⟩)
    (fun _ _ _ => Subtype.ext (LinearMap.map_add₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (LinearMap.map_smul₂ _ _ _ _))
    (fun _ _ _ => Subtype.ext (map_add _ _ _))
    (fun _ _ _ => Subtype.ext (map_smul _ _ _))

theorem Beside.specialDifferential_cycle_right {i₀ i i' n₀ n : ℤ} (h₀ : i₀ + i' = n₀)
    (h : i + i' = n) (hi : i₀ + 1 = i) (w : D.SpecialChain N ℤ k i₀)
    {y : D'.SpecialChain N ℤ k i'} (hy : D'.specialDifferential N ℤ k i' (i' + 1) y = 0) :
    D''.specialDifferential N ℤ k n₀ n (B.specialMul N k h₀ w y) =
      B.specialMul N k h (D.specialDifferential N ℤ k i₀ i w) y := by
  rw [B.specialDifferential_specialMul' k h₀ hi rfl (show n₀ + 1 = n by omega), hy, map_zero,
    zsmul_zero, add_zero]

theorem Beside.specialDifferential_cycle_left {i i₀' i' n₀ n : ℤ} (h₀ : i + i₀' = n₀)
    (h : i + i' = n) (hi : i₀' + 1 = i') {x : D.SpecialChain N ℤ k i}
    (hx : D.specialDifferential N ℤ k i (i + 1) x = 0) (w : D'.SpecialChain N ℤ k i₀') :
    D''.specialDifferential N ℤ k n₀ n (B.specialMul N k h₀ x w) =
      (i.negOnePow : ℤ) • B.specialMul N k h x (D'.specialDifferential N ℤ k i₀' i' w) := by
  rw [B.specialDifferential_specialMul' k h₀ rfl hi (show n₀ + 1 = n by omega), hx, map_zero,
    LinearMap.zero_apply, zero_add]

theorem Beside.cycleMul_boundary_left {i i' j j' : ℤ} (x : cycles k D N i j)
    (y : cycles k D' N i' j')
    (hx : x.1 ∈ (D.specialPart N ℤ k (i - 1) j).map (D.specialDifferential N ℤ k (i - 1) i)) :
    B.specialMul N k (rfl : i + i' = i + i') x.1 y.1 ∈
      (D''.specialPart N ℤ k (i + i' - 1) (j + j')).map
        (D''.specialDifferential N ℤ k (i + i' - 1) (i + i')) := by
  obtain ⟨w, hw, e⟩ := hx
  refine ⟨B.specialMul N k (show i - 1 + i' = i + i' - 1 by omega) w y.1,
    B.specialMul_mem k _ hw y.2.1, ?_⟩
  rw [B.specialDifferential_cycle_right k _ rfl (sub_add_cancel i 1) w
    (LinearMap.mem_ker.1 y.2.2), e]

theorem Beside.cycleMul_boundary_right {i i' j j' : ℤ} (x : cycles k D N i j)
    (y : cycles k D' N i' j')
    (hy : y.1 ∈ (D'.specialPart N ℤ k (i' - 1) j').map
      (D'.specialDifferential N ℤ k (i' - 1) i')) :
    B.specialMul N k (rfl : i + i' = i + i') x.1 y.1 ∈
      (D''.specialPart N ℤ k (i + i' - 1) (j + j')).map
        (D''.specialDifferential N ℤ k (i + i' - 1) (i + i')) := by
  obtain ⟨w, hw, e⟩ := hy
  refine ⟨(i.negOnePow : ℤ) •
      B.specialMul N k (show i + (i' - 1) = i + i' - 1 by omega) x.1 w,
    zsmul_mem (B.specialMul_mem k _ x.2.1 hw) _, ?_⟩
  rw [map_zsmul, B.specialDifferential_cycle_left k _ rfl (sub_add_cancel i' 1)
    (LinearMap.mem_ker.1 x.2.2) w, e]
  exact negOnePow_zsmul_zsmul i _

/-- The product in one pair of bidegrees of homology. -/
noncomputable def Beside.bidegreeMul (N : ℕ) (k : Type) [CommRing k] (i j i' j' : ℤ) :
    (D.specialHomology N ℤ k i j : Type) →ₗ[k] (D'.specialHomology N ℤ k i' j' : Type) →ₗ[k]
      (D''.specialHomology N ℤ k (i + i') (j + j') : Type) :=
  LinearMap.liftQ₂ _ _ ((B.cycleMul N k i j i' j').compr₂ (Submodule.mkQ _))
    (fun x hx => LinearMap.mem_ker.2 (LinearMap.ext fun y =>
      (Submodule.Quotient.mk_eq_zero _).2 (B.cycleMul_boundary_left k x y hx)))
    (fun y hy => LinearMap.mem_ker.2 (LinearMap.ext fun x =>
      (Submodule.Quotient.mk_eq_zero _).2 (B.cycleMul_boundary_right k x y hy)))

/-- The product with the classes of one bidegree. -/
noncomputable def Beside.mulAt (N : ℕ) (k : Type) [CommRing k] (i j : ℤ) :
    (D.specialHomology N ℤ k i j : Type) →ₗ[k] KhR N k D' →ₗ[k] KhR N k D'' :=
  LinearMap.flip <| KhR.lift fun i' j' => LinearMap.flip <|
    (B.bidegreeMul N k i j i' j').compr₂ (KhR.of N k D'' (i + i') (j + j'))

theorem Beside.mulAt_of {i j i' j' : ℤ} (x : (D.specialHomology N ℤ k i j : Type))
    (y : (D'.specialHomology N ℤ k i' j' : Type)) :
    B.mulAt N k i j x (KhR.of N k D' i' j' y) =
      KhR.of N k D'' (i + i') (j + j') (B.bidegreeMul N k i j i' j' x y) := by
  rw [mulAt, LinearMap.flip_apply, KhR.lift_of]
  rfl

/-- **The product on homology.** -/
noncomputable def Beside.mul (N : ℕ) (k : Type) [CommRing k] :
    KhR N k D →ₗ[k] KhR N k D' →ₗ[k] KhR N k D'' :=
  KhR.lift (B.mulAt N k)

theorem Beside.mul_classOf {i j i' j' : ℤ} (cx : cycles k D N i j) (cy : cycles k D' N i' j') :
    B.mul N k (classOf k cx) (classOf k cy) = classOf k (B.cycleMul N k i j i' j' cx cy) :=
  (LinearMap.congr_fun (KhR.lift_of (B.mulAt N k) i j _) _).trans (B.mulAt_of k _ _)

theorem exists_classOf {p : ℤ × ℤ} {x : KhR N k D} (hx : x ∈ KhR.part N k D p) :
    ∃ c : cycles k D N p.1 p.2, classOf k c = x := by
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨c, rfl⟩

/-- Split products are values of the product. -/
theorem Beside.mul_eq {x : KhR N k D} {y : KhR N k D'} {z : KhR N k D''}
    (h : IsSplitProduct N k x y z) : B.mul N k x y = z := by
  obtain ⟨i, j, i', j', cx, cy, cz, m, n, a, b, r, r', t, F, G, W, hW, hx, hy, hz, rfl, rfl,
    rfl⟩ := h
  rw [B.mul_classOf k cx cy]
  refine congrArg (classOf k) (Subtype.ext ?_)
  show B.specialMul N k rfl cx.1 cy.1 = cz.1
  rw [hx, hy, hz, LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, LinearMap.map_smul₂, smul_smul, mul_comm (b v),
    B.specialMul_foamChain k rfl (r u) (r' v) (t u v) (hW u v).1 (hW u v).2]

/-- Values of the product are split products. -/
theorem Beside.isSplitProduct_mul {p q : ℤ × ℤ} {x : KhR N k D} (hx : x ∈ KhR.part N k D p)
    {y : KhR N k D'} (hy : y ∈ KhR.part N k D' q) : IsSplitProduct N k x y (B.mul N k x y) := by
  obtain ⟨cx, rfl⟩ := exists_classOf k hx
  obtain ⟨cy, rfl⟩ := exists_classOf k hy
  obtain ⟨m, a, r, F, hF, ex⟩ := exists_confined_sum (N := N) k (σ := -1) (by norm_num)
    (fun r e => by
      obtain ⟨r', -⟩ : ∃ r' : D'.State, True := ⟨fun _ => ⟨0, by simp⟩, trivial⟩
      exact (B.webUnion r r').neg_left e) cx.1
  obtain ⟨n, b, r', G, hG, ey⟩ := exists_confined_sum (N := N) k (σ := 1) (by norm_num)
    (fun r' e => by
      obtain ⟨r, -⟩ : ∃ r : D.State, True := ⟨fun _ => ⟨0, by simp⟩, trivial⟩
      exact (B.webUnion r r').pos_right e) cy.1
  refine ⟨p.1, p.2, q.1, q.2, cx, cy, B.cycleMul N k _ _ _ _ cx cy, m, n, a, b, r, r',
    fun u v => ⟨B.joint ((r u).1, (r' v).1), by rw [B.stateDegree_joint, (r u).2, (r' v).2]⟩,
    F, G, fun u v => intoUnion (B.webUnion _ _) (F u) (G v) (hF u).1 (hG v).1
      ⟨1 / 12, by norm_num, (hF u).2, (hG v).2⟩,
    fun u v => ⟨(B.isJointState_iff _ _ _).2 rfl,
      isFoamUnion_intoUnion (B.webUnion _ _) (hF u).1 (hG v).1 _⟩, ex, ey, ?_, rfl, rfl,
    B.mul_classOf k cx cy⟩
  show B.specialMul N k rfl cx.1 cy.1 = _
  rw [ex, ey, LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, LinearMap.map_smul₂, smul_smul, mul_comm (b v),
    B.specialMul_foamChain k rfl (r u) (r' v) ⟨B.joint ((r u).1, (r' v).1), _⟩
      ((B.isJointState_iff _ _ _).2 rfl) (isFoamUnion_intoUnion _ (hF u).1 (hG v).1 _)]

variable (N)

open Classical in
/-- The product of classes of diagrams side by side: the one that puts classes of foams side by
side, for uncoloured diagrams, and zero where there is none. -/
noncomputable def splitMul (_hs : IsSideBySide D D' D'') :
    KhR N k D →ₗ[k] KhR N k D' →ₗ[k] KhR N k D'' :=
  if h : Nonempty (Beside D D' D'') then h.some.mul N k else 0

variable (hs : IsSideBySide D D' D'') (hD : D.IsUncoloured) (hD' : D'.IsUncoloured)
  (hD'' : D''.IsUncoloured)

include hD hD' hD'' in
theorem exists_splitMul_eq : ∃ B : Beside D D' D'', splitMul N k hs = B.mul N k :=
  ⟨_, dif_pos (exists_beside hs hD hD' hD'')⟩

include hD hD' hD'' in
/-- **Split products are the values of `splitMul`.** -/
theorem splitMul_eq {x : KhR N k D} {y : KhR N k D'} {z : KhR N k D''}
    (h : IsSplitProduct N k x y z) : splitMul N k hs x y = z := by
  obtain ⟨B, e⟩ := exists_splitMul_eq N k hs hD hD' hD''
  rw [e]
  exact B.mul_eq k h

include hD hD' hD'' in
/-- **Values of `splitMul` on homogeneous classes are split products.** -/
theorem isSplitProduct_splitMul {p q : ℤ × ℤ} {x : KhR N k D} (hx : x ∈ KhR.part N k D p)
    {y : KhR N k D'} (hy : y ∈ KhR.part N k D' q) :
    IsSplitProduct N k x y (splitMul N k hs x y) := by
  obtain ⟨B, e⟩ := exists_splitMul_eq N k hs hD hD' hD''
  rw [e]
  exact B.isSplitProduct_mul k hx hy

include hD hD' hD'' in
/-- **`splitMul` adds bidegrees.** -/
theorem splitMul_mem_part {p q : ℤ × ℤ} {x : KhR N k D} (hx : x ∈ KhR.part N k D p)
    {y : KhR N k D'} (hy : y ∈ KhR.part N k D' q) :
    splitMul N k hs x y ∈ KhR.part N k D'' (p + q) := by
  obtain ⟨B, e⟩ := exists_splitMul_eq N k hs hD hD' hD''
  obtain ⟨cx, rfl⟩ := exists_classOf k hx
  obtain ⟨cy, rfl⟩ := exists_classOf k hy
  rw [e, B.mul_classOf k cx cy]
  exact ⟨_, rfl⟩

end FurtherProofs.SplitProduct
