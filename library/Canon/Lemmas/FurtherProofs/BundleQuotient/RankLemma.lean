import Canon.Lemmas.AffineGroup.Torsor.HomInjective
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Generation
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.MatrixAlgebra
import Canon.Lemmas.FurtherProofs.BundleQuotient.ColumnSpace
import Canon.Lemmas.FurtherProofs.BundleQuotient.Perfect
import Canon.Lemmas.FurtherProofs.BundleQuotient.Theta

/-!
# Gram matrices with an invertible determinant

A matrix of functions on two charts of a curve, twisted on the overlap, with small rank and with an
invertible determinant of values at the marked points is the Gram matrix of a frame: its columns
span a bundle of the expected rank, of which they are a basis of the sections.

## Main results

* `BundleQuotient.Setting.perfect_of_theta_ne_zero`: the bundle of the columns.
* `BundleQuotient.Setting.span_minors_eq_top`: the minors have no common zero.
* `BundleQuotient.Setting.isFrame_of_theta_ne_zero`: generating sections with an invertible
  determinant are a frame.
-/

open AlgebraicSet CurveField Module TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]

/-- The image of a module with generators over the functions on a chart. -/
theorem exists_eq_iff_forall_mem {t : K} (ht : Transcendental k t) {B M : Type*} [CommRing B]
    [AddCommGroup M] [Module B M] {ι : Type*} [Fintype ι] {s : ι → M}
    (hs : Submodule.span B (Set.range s) = ⊤) {φ : B → K}
    (hφ : ∀ z, z ∈ Set.range φ ↔ IsRegularAway k t z) {w : ι → V} {Ψ : M → V}
    (hΨ : ∀ b : ι → B, Ψ (∑ i, b i • s i) = ∑ i, φ (b i) • w i) {v : V} :
    (∃ p, Ψ p = v) ↔ ∀ x : Place k K, t ∈ x.ring → v ∈ generatedLattice w x := by
  constructor
  · rintro ⟨p, rfl⟩ x hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_range_iff_exists_fun B |>.1
      (hs ▸ Submodule.mem_top : p ∈ _)
    rw [hΨ]
    exact mem_generatedLattice_iff.2 ⟨_, fun i ↦ (hφ _).1 ⟨b i, rfl⟩ x hx, rfl⟩
  · intro h
    obtain ⟨f, hf, rfl⟩ := exists_sum_smul_eq ht h
    choose b hb using fun i ↦ (hφ _).2 (hf i)
    exact ⟨∑ i, b i • s i, by simp only [hΨ, hb]⟩

/-- A matrix of functions on a chart whose columns have a dual lattice there has minors without
common zero. -/
theorem span_det_eq_top {B : Type*} [CommRing B] {t : K} (ht : Transcendental k t) {ψ : B →+* K}
    (hψ : Function.Injective ψ) (hreg : ∀ z, z ∈ Set.range ψ ↔ IsRegularAway k t z) {a n : ℕ}
    {g : Matrix (Fin a) (Fin a) K} (hn : finrank K g.columnSpace = n) {c : K} (hc : c ≠ 0)
    {G : Matrix (Fin a) (Fin a) B} (hg : ∀ i j, g i j = c * ψ (G i j))
    (hx : ∀ x : Place k K, t ∈ x.ring → ∀ v, (∀ i, c⁻¹ * g.rowForm i v ∈ x.ring) →
      v ∈ generatedLattice g.column x) :
    Ideal.span (Set.range fun p : (Fin n → Fin a) × (Fin n → Fin a) ↦
      (G.submatrix p.1 p.2).det) = ⊤ := by
  subst hn
  by_contra hI
  obtain ⟨x, hxt, hxI⟩ := exists_place_of_ideal ht hψ hreg hI
  have hspan : Submodule.span K (Set.range fun i ↦ c⁻¹ • g.rowForm i) = ⊤ := by
    rw [← g.span_rowForm, ← Submodule.span_smul_eq_of_isUnit (Set.range g.rowForm) c⁻¹
      (inv_ne_zero hc).isUnit, ← Set.range_smul]
  obtain ⟨f, h, hfh⟩ := exists_det_inv_mem (β := LinearMap.id) LinearMap.IsPerfPair.id
    g.span_column hspan (hx x hxt)
  refine hfh ?_
  have h' := hxI _ (Ideal.subset_span ⟨(f, h), rfl⟩)
  rw [RingHom.map_det] at h'
  convert h' using 3
  ext i j
  simp [g.rowForm_column, hg, hc]

end CurveField

namespace BundleQuotient.Setting

variable {k H : Type u} [Field k] {C : TwoChartCurve k}
  [CommRing H] [HopfAlgebra k H] (D : Setting C H) {l : Fin (D.r * D.e) → Fin D.r → k}
  {G₀ : Matrix (Fin D.a) (Fin D.a) (k ⊗[k] C.A₀)}
  {G₁ : Matrix (Fin D.a) (Fin D.a) (k ⊗[k] C.A₁)}

/-- The twisted structure sheaf has no first cohomology. -/
theorem surjective_twistedDifference_self :
    Function.Surjective (C.twistedDifference D.m) := fun z ↦ by
  obtain ⟨⟨x, y⟩, rfl⟩ := D.surjective_twistedDifference z
  refine ⟨(x, C.s * y), ?_⟩
  have h : (↑(C.overlapUnit ^ D.m) : C.A) = ↑(C.overlapUnit ^ (D.m - 1)) * C.i₀ C.t := by
    rw [show C.i₀ C.t = ↑C.overlapUnit from rfl, ← Units.val_mul, ← zpow_add_one, sub_add_cancel]
  rw [TwoChartCurve.twistedDifference_apply, TwoChartCurve.twistedDifference_apply, map_mul, h,
    mul_assoc, ← mul_assoc (C.i₀ C.t), C.mul_eq_one, one_mul]

variable {K : Type u} [Field K] [Algebra k K] [Algebra C.A K] [IsScalarTower k C.A K]

/-- A function that vanishes at the place of a marked point has value zero there. -/
theorem eval_eq_zero {i : Fin (D.r * D.e)} {x : Place k K}
    (hx : ∀ b, D.eval i b = 0 → C.toField K (C.res₀ k b) ∈ x.ring.nonunits) {b : k ⊗[k] C.A₀}
    (hb : ∀ f ∈ ordGE x (-1), f * C.toField K (C.res₀ k b) ∈ x.ring) : D.eval i b = 0 := by
  by_contra h0
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  have h1 := hx (b - algebraMap k _ (D.eval i b)) (by rw [map_sub, AlgHom.commutes]; simp)
  have h2 := hb π⁻¹ (.inr (by rw [ord_inv, hπ]))
  have h3 : C.toField K (C.res₀ k (algebraMap k _ (D.eval i b))) = algebraMap k K (D.eval i b) := by
    rw [AlgHom.commutes, AlgHom.commutes]
  rw [map_sub, map_sub, h3] at h1
  have hc : algebraMap k K (D.eval i b) ≠ 0 := by simpa using h0
  have h4 : algebraMap k K (D.eval i b) ∈ ordGE x 1 := by
    rw [← sub_sub_cancel (C.toField K (C.res₀ k b)) (algebraMap k K (D.eval i b))]
    refine sub_mem ?_ ?_
    · rw [← mem_regular, ← ordGE_zero] at h2
      have h5 : π ∈ ordGE x 1 := .inr hπ.ge
      have h6 := mul_mem_ordGE h5 h2
      rwa [mul_inv_cancel_left₀ hπ0, add_zero] at h6
    · rcases x.ring.mem_nonunits_iff_or.1 h1 with h | h
      · rw [h]; exact zero_mem _
      · refine .inr ?_
        have := ord_neg_of_notMem x h
        rw [ord_inv] at this
        omega
  have h5 := (mem_ordGE.1 h4).resolve_left hc
  rw [ord_algebraMap] at h5
  omega

/-- The sum of the values of a family of sections at a marked point, from its image. -/
theorem sum_eval_eq_zero {i : Fin (D.r * D.e)} {x : Place k K}
    (hx : ∀ b, D.eval i b = 0 → C.toField K (C.res₀ k b) ∈ x.ring.nonunits)
    (hreg : ∀ b, C.toField K (C.res₀ k b) ∈ x.ring)
    {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
    {w : Fin D.a → V} {φ : V →ₗ[K] K} {b : Fin D.a → k ⊗[k] C.A₀}
    (hφ : ∀ j, φ (w j) = C.toField K (C.res₀ k (b j))) {P : Place k K →₀ ℤ} (hP : P x = -1)
    {u : Fin D.r → Fin D.a → k}
    (hu : ∑ p, l i p • ∑ j, u p j • w j ∈ twist (generatedLattice w) P x) :
    ∑ p, ∑ j, l i p * u p j * D.eval i (b j) = 0 := by
  have h : C.toField K (C.res₀ k (∑ p, ∑ j, (l i p * u p j) • b j)) =
      φ (∑ p, l i p • ∑ j, u p j • w j) := by
    simp only [map_sum, map_smul, LinearMap.map_smul_of_tower, Finset.smul_sum, smul_smul, hφ]
  have h' := D.eval_eq_zero hx (b := ∑ p, ∑ j, (l i p * u p j) • b j) fun f hf ↦ by
    obtain ⟨c, hc, hcv⟩ := mem_generatedLattice_iff.1 (hu f (hP ▸ hf))
    rw [h, ← smul_eq_mul, ← map_smul, ← hcv, map_sum]
    refine sum_mem fun j _ ↦ ?_
    rw [map_smul, hφ, smul_eq_mul]
    exact mul_mem (hc j) (hreg _)
  simpa only [map_sum, map_smul, smul_eq_mul] using h'

variable [IsAlgClosed k] [CharZero k] [IsFractionRing C.A K] [IsCurveField k K]

/-- **The two-chart form of `CurveField.perfect_of_injective`.** -/
theorem perfect_of_theta_ne_zero (hG : C.IsTwistedMatrix (2 * D.m) G₀ G₁)
    (hn : ∀ f g : Fin (D.n + 1) → Fin D.a, (G₀.submatrix f g).det = 0)
    (hθ : D.theta l l G₀ ≠ 0) {P : Place k K →₀ ℤ} (hP : ∀ x, 0 ≤ P x)
    (hP₀ : ∀ x, C.coordField K ∈ x.ring → P x = 0)
    (hP₁ : ∀ x, (C.coordField K)⁻¹ ∈ x.ring → P x = -ord x (C.coordField K))
    {g : Matrix (Fin D.a) (Fin D.a) K} (hg : g = G₀.map fun b ↦ C.toField K (C.res₀ k b)) :
    finrank K g.columnSpace = D.n ∧ LinearIndependent k g.column ∧
      H0 (generatedLattice g.column : Place k K → Submodule k g.columnSpace) =
        Submodule.span k (Set.range g.column) ∧
      Subsingleton (H1 (twist (generatedLattice g.column : Place k K → Submodule k g.columnSpace)
        (-P))) ∧
      ∀ x v, (∀ i, g.rowForm i v ∈ divisorLattice ((2 * D.m) • P) x) →
        v ∈ generatedLattice g.column x := by
  have h2 : (2 * D.m) • P = D.m • P + D.m • P := by rw [two_mul, add_smul]
  have hreg (b) {x : Place k K} (hx : C.coordField K ∈ x.ring) :
      C.toField K (C.res₀ k b) ∈ x.ring := (C.mem_range_toField_res₀ K _).1 ⟨b, rfl⟩ x hx
  have hD (x : Place k K) (i j) : g i j ∈ divisorLattice (D.m • P + D.m • P) x := by
    rw [← h2, hg, Matrix.map_apply]
    rcases x.ring.mem_or_inv_mem (C.coordField K) with hx | hx
    · exact (mem_divisorLattice_smul_iff₀ (hP₀ x hx) _ _).2 (hreg _ hx)
    · refine (mem_divisorLattice_smul_iff₁ (C.coordField_ne_zero K) (hP₁ x hx) _ _).2 ?_
      rw [hG i j, map_mul, C.toField_coord_zpow,
        inv_mul_cancel_left₀ (zpow_ne_zero _ (C.coordField_ne_zero K))]
      exact (C.mem_range_toField_res₁ K _).1 ⟨_, rfl⟩ x hx
  let ψ : k ⊗[k] C.A₀ →+* K := (C.toField K).toRingHom.comp (C.res₀ k).toRingHom
  have hnle : finrank K g.columnSpace ≤ D.n := Matrix.finrank_columnSpace_le fun f h ↦ by
    rw [hg, Matrix.submatrix_map]
    exact (RingHom.map_det ψ _).symm.trans (by rw [hn, map_zero])
  have hx (i) : ∃ x : Place k K, C.coordField K ∈ x.ring ∧
      ∀ b, D.eval i b = 0 → C.toField K (C.res₀ k b) ∈ x.ring.nonunits :=
    exists_place_of_ideal (C.transcendental_coordField K) (ψ := ψ) (C.injective_toField_res₀ K)
      (C.mem_range_toField_res₀ K)
      (RingHom.ker_ne_top (D.eval i).toRingHom)
  choose x hxt hx using hx
  rw [h2]
  refine perfect_of_injective hnle g.span_column g.span_rowForm (β := LinearMap.id)
    LinearMap.IsPerfPair.id hD (x := x) (l := l) hP D.r_pos D.a_eq_mul ?_ ?_ ?_ ?_ ?_
  · obtain ⟨e⟩ := C.nonempty_ker_equiv_H0 hP₀ hP₁ D.m
    rw [← e.finrank_eq, D.finrank_ker]
  · obtain ⟨e⟩ := C.nonempty_quotient_equiv_H1 hP₀ hP₁ D.m
    rw [← e.toEquiv.subsingleton_congr, Submodule.Quotient.subsingleton_iff,
      LinearMap.range_eq_top]
    exact D.surjective_twistedDifference_self
  · obtain ⟨e⟩ := C.nonempty_quotient_equiv_H1 hP₀ hP₁ (-1)
    rw [← neg_one_zsmul, ← e.finrank_eq]
    exact D.finrank_quotient_lt
  · intro u hu
    have h0 (i i') := D.sum_eval_eq_zero (hx i) (fun b ↦ hreg b (hxt i)) (φ := g.rowForm i')
      (b := G₀ i') (fun j ↦ by rw [g.rowForm_column, hg]; rfl) (by simp) (hu i)
    refine funext₂ fun p j ↦ congrFun (a := (p, j))
      (Matrix.eq_zero_of_mulVec_eq_zero hθ (v := fun p ↦ u p.1 p.2) (funext fun p ↦ ?_))
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Algebra.algebraMap_self,
      RingHom.id_apply, Finset.sum_mul, Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ Eq.trans ?_ (congrArg (l i p.1 * ·) (h0 i p.2)) |>.trans
      (mul_zero _)
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · intro u hu
    have h0 (i i') := D.sum_eval_eq_zero (hx i) (fun b ↦ hreg b (hxt i))
      (φ := Dual.eval K _ (g.column i'))
      (b := fun j ↦ G₀ j i') (fun j ↦ by rw [Dual.eval_apply, g.rowForm_column, hg]; rfl) (by simp)
      (hu i)
    refine funext₂ fun p j ↦ congrFun (a := (p, j))
      (Matrix.eq_zero_of_vecMul_eq_zero hθ (v := fun p ↦ u p.1 p.2) (funext fun p ↦ ?_))
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Algebra.algebraMap_self,
      RingHom.id_apply, Finset.mul_sum, Pi.zero_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ Eq.trans ?_ (congrArg (l i p.1 * ·) (h0 i p.2)) |>.trans
      (mul_zero _)
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **The minors of the expected size have no common zero.** -/
theorem span_minors_eq_top (hG : C.IsTwistedMatrix (2 * D.m) G₀ G₁)
    (hn : ∀ f g : Fin (D.n + 1) → Fin D.a, (G₀.submatrix f g).det = 0)
    (hθ : D.theta l l G₀ ≠ 0) :
    Ideal.span (Set.range fun p : (Fin D.n → Fin D.a) × (Fin D.n → Fin D.a) ↦
        (G₀.submatrix p.1 p.2).det) = ⊤ ∧
      Ideal.span (Set.range fun p : (Fin D.n → Fin D.a) × (Fin D.n → Fin D.a) ↦
        (G₁.submatrix p.1 p.2).det) = ⊤ := by
  let K := FractionRing C.A
  have : IsCurveField k K := C.isCurveField K
  obtain ⟨P, hP, hP₀, hP₁⟩ := exists_poles (k := k) (C.coordField K)
  obtain ⟨hr, -, -, -, hx⟩ := D.perfect_of_theta_ne_zero hG hn hθ hP hP₀ hP₁ rfl
  constructor
  · refine span_det_eq_top (C.transcendental_coordField K)
      (ψ := (C.toField K).toRingHom.comp (C.res₀ k).toRingHom) (C.injective_toField_res₀ K)
      (C.mem_range_toField_res₀ K) hr one_ne_zero (fun i j ↦ (one_mul _).symm)
      fun x hxt v hv ↦ hx x v fun i ↦ ?_
    rw [mem_divisorLattice_smul_iff₀ (hP₀ x hxt)]
    simpa using hv i
  · refine span_det_eq_top (t := (C.coordField K)⁻¹)
      (fun h ↦ C.transcendental_coordField K (inv_inv (C.coordField K) ▸ h.inv))
      (ψ := (C.toField K).toRingHom.comp (C.res₁ k).toRingHom) (C.injective_toField_res₁ K)
      (C.mem_range_toField_res₁ K) hr (zpow_ne_zero (2 * D.m) (C.coordField_ne_zero K))
      (fun i j ↦ ?_) fun x hxt v hv ↦ hx x v fun i ↦ ?_
    · rw [Matrix.map_apply, hG i j, map_mul, C.toField_coord_zpow]
      rfl
    · rw [mem_divisorLattice_smul_iff₁ (C.coordField_ne_zero K) (hP₁ x hxt)]
      exact hv i

/-- **Generating sections with an invertible determinant are a frame**, and there is no first
cohomology one twist below. -/
theorem isFrame_of_theta_ne_zero {T : TwoChartTorsor H C k}
    {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c} (hw : ∀ i, w i ∈ T.sections D.c D.m)
    (hgen : T.IsGenerating w) (hG : T.IsGram D.σ w G₀ G₁) (hθ : D.theta l l G₀ ≠ 0) :
    Function.Surjective (T.cech D.c (D.m - 1)) ∧ T.IsFrame D.c D.m w := by
  let K := FractionRing C.A
  have : IsCurveField k K := C.isCurveField K
  have ht := C.transcendental_coordField K
  have ht0 := C.coordField_ne_zero K
  obtain ⟨P, hP, hP₀, hP₁⟩ := exists_poles (k := k) (C.coordField K)
  let g : Matrix (Fin D.a) (Fin D.a) K := (G₀.map (C.res₀ k)).map (C.toField K)
  obtain ⟨-, hli, hH0, hH1, -⟩ := D.perfect_of_theta_ne_zero (hG.map_res hw)
    (fun f h ↦ HopfAlgebra.AffineTorsor.det_gram_submatrix_eq_zero hG.1 f h) hθ hP hP₀ hP₁
    (g := g) rfl
  have hc := D.isComatrix
  obtain ⟨Φ, hΦ, hΦs, hΦv⟩ := HopfAlgebra.AffineTorsor.exists_toColumnSpace
    (v := fun i ↦ T.ι₀.mapRows (w i).1) (G := G₀.map (C.res₀ k)) (σ := D.σ) hc
    (T.ι₀.span_mapRows_eq_top hc hgen.1) (fun i j ↦ by
      rw [Matrix.map_apply]
      refine (T.ι₀.map_algebraMap _).symm.trans ?_
      rw [hG.1, map_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ map_mul _ _ _) (C.toField K)
    (C.toField_injective K) (g := g) rfl
  have hsec (i) : T.ι₀.mapRows (w i).1 =
      (↑(C.coord k ^ D.m) : k ⊗[k] C.A) • T.ι₁.mapRows (w i).2 := sub_eq_zero.1 (hw i)
  have h₀ (v : g.columnSpace) : (∃ p, Φ (T.ι₀.mapRows p) = v) ↔
      ∀ x : Place k K, C.coordField K ∈ x.ring → v ∈ generatedLattice g.column x :=
    exists_eq_iff_forall_mem ht hgen.1 (C.mem_range_toField_res₀ K) fun b ↦ by
      rw [← hΦv fun i ↦ C.res₀ k (b i), map_sum]
      exact congrArg Φ (Finset.sum_congr rfl fun i _ ↦ T.ι₀.mapRows_smul _ _)
  have h₁ (v : g.columnSpace) :
      (∃ q, Φ ((↑(C.coord k ^ D.m) : k ⊗[k] C.A) • T.ι₁.mapRows q) = v) ↔
      ∀ x : Place k K, (C.coordField K)⁻¹ ∈ x.ring → v ∈ generatedLattice g.column x :=
    exists_eq_iff_forall_mem (fun h ↦ ht (inv_inv (C.coordField K) ▸ h.inv)) hgen.2
      (C.mem_range_toField_res₁ K) fun b ↦ by
      rw [← hΦv fun i ↦ C.res₁ k (b i), map_sum, Finset.smul_sum]
      refine congrArg Φ (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [hsec, smul_comm]
      exact congrArg _ (T.ι₁.mapRows_smul _ _)
  constructor
  · intro y
    obtain ⟨p, q, hp, hq, hpq⟩ := exists_sub_smul_eq
      (isLatticeFamily_generatedLattice g.span_column)
      (A₀ := {x | C.coordField K ∈ x.ring}) (A₁ := {x | (C.coordField K)⁻¹ ∈ x.ring}) (a := Φ y)
      (finite_setOf_notMem _) ht0 hP₀ hP₁ (m := -1) (by rwa [neg_one_zsmul]) fun x hx ↦ by
        obtain ⟨f, rfl⟩ := Submodule.mem_span_range_iff_exists_fun _ |>.1
          ((T.ι₀.span_mapRows_eq_top hc hgen.1).symm ▸ Submodule.mem_top : y ∈ _)
        rw [hΦv]
        exact mem_generatedLattice_iff.2
          ⟨_, fun i ↦ (C.mem_range_iff K _).1 ⟨_, rfl⟩ x hx.1 hx.2, rfl⟩
    obtain ⟨p, rfl⟩ := (h₀ p).2 hp
    obtain ⟨q, rfl⟩ := (h₁ q).2 hq
    refine ⟨(p, q), hΦ (Eq.trans ?_ hpq)⟩
    rw [← C.toField_coord_zpow, ← hΦs, ← map_sub, smul_smul, ← Units.val_mul, ← zpow_add,
      neg_add_eq_sub]
    rfl
  · have hinj {x y} (hx : x ∈ T.sections D.c D.m) (hy : y ∈ T.sections D.c D.m)
        (h : Φ (T.ι₀.mapRows x.1) = Φ (T.ι₀.mapRows y.1)) : x = y := by
      have h' := hΦ h
      refine Prod.ext (Subtype.ext (((T.ι₀.injective ?_).comp_left) (congrArg Subtype.val h')))
        (Subtype.ext (((T.ι₁.injective ?_).comp_left) (congrArg Subtype.val
          ((C.coord k ^ D.m).isUnit.smul_left_cancel.1
            ((sub_eq_zero.1 hx).symm.trans (h'.trans (sub_eq_zero.1 hy)))))))
      · exact (C.injective_toField_res₀ K).of_comp
      · exact (C.injective_toField_res₁ K).of_comp
    refine ⟨hw, fun x hx ↦ ?_⟩
    have hx0 : Φ (T.ι₀.mapRows x.1) ∈ H0 (generatedLattice g.column : Place k K → _) := by
      refine mem_H0.2 fun y ↦ ?_
      rcases y.ring.mem_or_inv_mem (C.coordField K) with hy | hy
      · exact (h₀ _).1 ⟨_, rfl⟩ y hy
      · exact (h₁ _).1 ⟨x.2, congrArg Φ (sub_eq_zero.1 hx).symm⟩ y hy
    rw [hH0, Submodule.mem_span_range_iff_exists_fun] at hx0
    obtain ⟨r, hr⟩ := hx0
    have hval (r : Fin D.a → k) : Φ (T.ι₀.mapRows (∑ i, T.baseSMul D.c (r i) (w i)).1) =
        ∑ i, r i • g.column i := by
      have h (i) : C.toField K (C.res₀ k (r i ⊗ₜ 1)) = algebraMap k K (r i) := by
        rw [← (C.toField K).commutes, ← (C.res₀ k).commutes]
        rfl
      refine Eq.trans ?_ ((hΦv fun i ↦ C.res₀ k (r i ⊗ₜ 1)).trans ?_)
      · rw [Prod.fst_sum, map_sum]
        exact congrArg Φ (Finset.sum_congr rfl fun i _ ↦ T.ι₀.mapRows_smul _ _)
      · simp only [h, algebraMap_smul]
    refine ⟨r, hinj (sum_mem fun i _ ↦ ?_) hx ((hval r).trans hr), fun r' hr' ↦ ?_⟩
    · rw [LinearMap.mem_ker, T.cech_baseSMul, LinearMap.mem_ker.1 (hw i), smul_zero]
    · refine funext (hli.eq_coords_of_eq ?_)
      rw [hr, ← hr', hval]

end BundleQuotient.Setting
