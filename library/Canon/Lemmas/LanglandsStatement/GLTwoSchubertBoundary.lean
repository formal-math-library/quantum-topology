import Canon.ClassicalLanglands.ClosedSubfunctor
import Canon.LanglandsStatement.Satake.SchubertVariety
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.Points
import Canon.Lemmas.ClassicalLanglands.GLTwoBorelTorus

/-!
# The boundary of the orbit of `(1, -1)` for `GL₂`

The loops `[[1, c t⁻¹], [0, 1]]` with `c ≠ 0` lie in the orbit of `diag(t, t⁻¹)` and tend to the
identity, whose class is not in the orbit. At level one their lattices form a line in the ambient
variety of the standard representation, so the point of the identity lies in the Schubert variety.
The loops `[[1, 0], [c t⁻¹, 1]]` with `c ≠ 0` do the same for the semi-infinite orbit of
`diag(t, t⁻¹)`.

## Main results

* `GLTwoSchubert.base_notMem_arcOrbit`, `GLTwoSchubert.base_mem_closure_arcOrbit`.
* `GLTwoSchubert.basePoint_mem_schubertVariety`.
* `GLTwoSchubert.base_notMem_semiInfiniteOrbit`, `GLTwoSchubert.base_mem_closure_semiInfiniteOrbit`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry HopfPoint HopfAlgebra WithConv Polynomial
open scoped TensorProduct

namespace LanglandsStatement.GLTwoSchubert

open GLTwoBorelTorus (G glTwo e)

variable (k : Type) [Field k]

/-- The standard representation of `GL₂` as a matrix realisation. -/
@[reducible]
def standard : MatrixRealisation k (G k) where
  count := 1
  size := fun _ => 2
  coeff := fun _ i j => (1 : k) ⊗ₜ[k] GLTwo.x i j
  isComatrix := fun _ => ⟨fun i j => GLTwo.comul_one_tmul_x i j, fun i j => by
    rw [TensorProduct.counit_tmul, GLTwo.counit_x]; split_ifs <;> simp⟩
  generates := by
    set S := Algebra.adjoin k (⋃ _ : Fin 1, ⋃ a : Fin 2, ⋃ b : Fin 2,
      ({(1 : k) ⊗ₜ[k] GLTwo.x a b,
        HopfAlgebra.antipode k ((1 : k) ⊗ₜ[k] (GLTwo.x a b : GLTwo k))} : Set (G k))) with hS
    let φ : GLTwo k →ₐ[k] G k := Algebra.TensorProduct.includeRight
    have hx : ∀ a b, GLTwo.x a b ∈ S.comap φ := fun a b =>
      Algebra.subset_adjoin (by
        simp only [Set.mem_iUnion]
        exact ⟨0, a, b, Or.inl rfl⟩)
    have hs : ∀ a b, HopfAlgebra.antipode k (GLTwo.x a b : GLTwo k) ∈ S.comap φ := fun a b =>
      Algebra.subset_adjoin (by
        simp only [Set.mem_iUnion]
        refine ⟨0, a, b, Or.inr ?_⟩
        show (1 : k) ⊗ₜ[k] _ = _
        rw [TensorProduct.antipode_def]
        simp)
    have hd : (GLTwo.dinv : GLTwo k) ∈ S.comap φ := by
      have h : (GLTwo.dinv : GLTwo k) =
          HopfAlgebra.antipode k (GLTwo.x 0 0 : GLTwo k) * HopfAlgebra.antipode k (GLTwo.x 1 1) -
            HopfAlgebra.antipode k (GLTwo.x 0 1) * HopfAlgebra.antipode k (GLTwo.x 1 0) := by
        simp only [GLTwo.antipode_x, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (-(GLTwo.dinv : GLTwo k)) * GLTwo.det_mul_dinv (k := k)
      rw [h]
      exact sub_mem (mul_mem (hs 0 0) (hs 1 1)) (mul_mem (hs 0 1) (hs 1 0))
    have htop : ∀ f, f ∈ S.comap φ := fun f => by
      obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers (GLTwo.det k)) f
      have hp : algebraMap (MvPolynomial (Fin 2 × Fin 2) k) (GLTwo k) p ∈ S.comap φ := by
        clear h
        induction p using MvPolynomial.induction_on with
        | C c => exact (S.comap φ).algebraMap_mem c
        | add p q hp hq => rw [map_add]; exact add_mem hp hq
        | mul_X p ij hp => rw [map_mul]; exact mul_mem hp (hx ij.1 ij.2)
      have h1 : algebraMap _ (GLTwo k) (GLTwo.det k ^ n) * GLTwo.dinv ^ n = 1 := by
        rw [map_pow, ← mul_pow, show algebraMap _ (GLTwo k) (GLTwo.det k) * GLTwo.dinv = 1 from
          IsLocalization.Away.mul_invSelf _, one_pow]
      have h2 : f = algebraMap (MvPolynomial (Fin 2 × Fin 2) k) (GLTwo k) p * GLTwo.dinv ^ n := by
        rw [← h, mul_assoc, h1, mul_one]
      rw [h2]
      exact mul_mem hp (pow_mem hd n)
    refine eq_top_iff.2 fun t _ => ?_
    induction t using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul a f =>
      have h : a ⊗ₜ[k] f = a • φ f := by
        simp [φ, TensorProduct.smul_tmul']
      rw [h]
      exact Subalgebra.smul_mem S (htop f) a
    | add a b ha hb => exact add_mem (ha trivial) (hb trivial)

/-- The matrix of a point with values in Laurent series. -/
abbrev loopMatrix (R : Type) [CommRing R] [Algebra k R] :
    LoopGroup k (G k) R ≃* (Matrix (Fin 2) (Fin 2) (LaurentSeries R))ˣ :=
  GLTwo.matrixEquiv (k := k) (K := k) (R := LaurentSeries R)

/-- The matrix `[[1, x], [0, 1]]`. -/
def unipotent {R : Type} [CommRing R] (x : R) : (Matrix (Fin 2) (Fin 2) R)ˣ :=
  ⟨!![1, x; 0, 1], !![1, -x; 0, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

/-- The loop `[[1, c t⁻¹], [0, 1]]`. -/
def line (R : Type) [CommRing R] [Algebra k R] (c : R) : LoopGroup k (G k) R :=
  (loopMatrix k R).symm (unipotent (HahnSeries.single (-1 : ℤ) c))

theorem line_apply (R : Type) [CommRing R] [Algebra k R] (c : R) (i j : Fin 2) :
    (line k R c).val.ofConv (1 ⊗ₜ GLTwo.x i j) =
      (!![1, HahnSeries.single (-1 : ℤ) c; 0, 1] : Matrix (Fin 2) (Fin 2) (LaurentSeries R)) i j :=
  congrArg (fun M : (Matrix (Fin 2) (Fin 2) (LaurentSeries R))ˣ => M.val i j)
    ((loopMatrix k R).apply_symm_apply (unipotent _))

theorem line_zero : line k k 0 = 1 := by
  refine (loopMatrix k k).injective (Units.ext ?_)
  rw [line, MulEquiv.apply_symm_apply, map_one, Units.val_one, Matrix.one_fin_two]
  simp [unipotent]

/-- The cocharacter `(1, -1)`. -/
def cochar : ℤ × ℤ →+ ℤ := AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ

variable [IsAlgClosed k]

theorem loopPoint_matrix (l : ℤ × ℤ →+ ℤ) (i j : Fin 2) :
    ((glTwo k).loopPoint l).val.ofConv (1 ⊗ₜ GLTwo.x i j) =
      if i = j then HahnSeries.single (l (e i)) 1 else 0 := by
  show LaurentPolynomial.toLaurentSeriesAlgHom k
    ((glTwo k).cocharacterHom l ((1 : k) ⊗ₜ[k] GLTwo.x i j)) = _
  rw [show (glTwo k).cocharacterHom l ((1 : k) ⊗ₜ[k] GLTwo.x i j) =
      AddMonoidAlgebra.mapDomainBialgHom k l (GLTwoBorelTorus.diagEntry k i j) from
    congrArg (AddMonoidAlgebra.mapDomainBialgHom k l) (GLTwoBorelTorus.diagAlgHom_x k i j),
    GLTwoBorelTorus.diagEntry]
  split_ifs
  · refine (congrArg _ (AddMonoidAlgebra.mapDomainBialgHom_single ..)).trans ?_
    simp [LaurentPolynomial.toLaurentSeriesAlgHom]
    refine (AddMonoidAlgebra.lift_single _ _ _).trans ?_
    rw [Algebra.smul_def, map_one, one_mul]
    rfl
  · simp

theorem loopPoint_cochar :
    (loopMatrix k k ((glTwo k).loopPoint cochar)).val =
      !![HahnSeries.single (1 : ℤ) 1, 0; 0, HahnSeries.single (-1 : ℤ) 1] := by
  ext i j : 2
  rw [GLTwo.matrixEquiv_apply, loopPoint_matrix]
  fin_cases i <;> fin_cases j <;> simp [cochar, e]

omit [IsAlgClosed k] in
theorem toLoopGroup_matrix (a : ArcGroup k (G k) k) (i j : Fin 2) :
    (loopMatrix k k (ArcGroup.toLoopGroup k (G k) k a)).val i j =
      HahnSeries.ofPowerSeries ℤ k (a.val.ofConv (1 ⊗ₜ GLTwo.x i j)) :=
  rfl

/-- The class of the identity is not in the orbit of `(1, -1)`. -/
theorem base_notMem_arcOrbit :
    loopQuotientPoint k (G k) (CommAlgCat.of k k) 1 ∉ (glTwo k).arcOrbit cochar := by
  rintro ⟨a, ha⟩
  obtain ⟨b, hb⟩ := loopQuotientPoint_ground_eq_iff.1 ha.symm
  rw [inv_one, one_mul] at hb
  have key : ∀ i, PowerSeries.constantCoeff (a.val.ofConv (1 ⊗ₜ GLTwo.x i 1)) = 0 := fun i => by
    have h := congrArg (fun g : LoopGroup k (G k) k => ((loopMatrix k k g).val i 1).coeff (-1)) hb
    simp only [map_mul, Units.val_mul, loopPoint_cochar, Matrix.mul_apply, Fin.sum_univ_two,
      toLoopGroup_matrix] at h
    rw [PowerSeries.coeff_coe, if_pos (by norm_num)] at h
    simp at h
    have h1 := HahnSeries.coeff_mul_single_add (r := (1 : k)) (a := (0 : ℤ)) (b := -1)
      (x := HahnSeries.ofPowerSeries ℤ k (a.val.ofConv (1 ⊗ₜ GLTwo.x i 1)))
    rw [show (0 : ℤ) + -1 = -1 by norm_num] at h1
    rw [h1, mul_one, show (0 : ℤ) = ((0 : ℕ) : ℤ) by norm_num,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff] at h
    exact h.symm
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1
    (GLTwo.matrixEquiv (k := k) (K := k) (R := PowerSeries k) a).isUnit
  rw [Matrix.det_fin_two] at hdet
  simp only [GLTwo.matrixEquiv_apply] at hdet
  have := hdet.map (PowerSeries.constantCoeff (R := k))
  simp [key 0, key 1] at this

/-- The loops of the line other than the identity lie in the orbit of `(1, -1)`. -/
theorem line_mem_arcOrbit {c : k} (hc : c ≠ 0) :
    loopQuotientPoint k (G k) (CommAlgCat.of k k) (line k k c) ∈ (glTwo k).arcOrbit cochar := by
  let A : (Matrix (Fin 2) (Fin 2) (PowerSeries k))ˣ :=
    ⟨!![0, PowerSeries.C c; -PowerSeries.C c⁻¹, PowerSeries.X],
      !![PowerSeries.X, -PowerSeries.C c; PowerSeries.C c⁻¹, 0],
      by simp [Matrix.one_fin_two, ← map_mul, hc]; ring,
      by simp [Matrix.one_fin_two, ← map_mul, hc]; ring⟩
  let B : (Matrix (Fin 2) (Fin 2) (PowerSeries k))ˣ :=
    ⟨!![1, 0; PowerSeries.C c⁻¹ * PowerSeries.X, 1],
      !![1, 0; -(PowerSeries.C c⁻¹ * PowerSeries.X), 1],
      by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  refine ⟨(GLTwo.matrixEquiv (k := k) (K := k) (R := PowerSeries k)).symm A, ?_⟩
  rw [loopQuotientPoint_ground_eq_iff]
  refine ⟨(GLTwo.matrixEquiv (k := k) (K := k) (R := PowerSeries k)).symm B, ?_⟩
  rw [eq_inv_mul_iff_mul_eq]
  refine (loopMatrix k k).injective (Units.ext ?_)
  have hA : ∀ (M : (Matrix (Fin 2) (Fin 2) (PowerSeries k))ˣ) (i j : Fin 2),
      (loopMatrix k k (ArcGroup.toLoopGroup k (G k) k
        ((GLTwo.matrixEquiv (k := k) (K := k) (R := PowerSeries k)).symm M))).val i j =
      HahnSeries.ofPowerSeries ℤ k (M.val i j) := fun M i j => by
    rw [toLoopGroup_matrix, ← GLTwo.matrixEquiv_apply, MulEquiv.apply_symm_apply]
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, loopPoint_cochar,
    line, MulEquiv.apply_symm_apply]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hA]
  fin_cases i <;> fin_cases j <;>
    simp [A, B, unipotent, HahnSeries.C_apply, HahnSeries.single_mul_single, hc, mul_comm]

omit [IsAlgClosed k] in
/-- The value at zero of a family over the affine line is in the closure of the other values. -/
theorem mem_closure_of_family [Infinite k] {F : CommAlgCat.{0} k ⥤ Type 1}
    (x : F.obj (CommAlgCat.of k k[X])) {s : Set (F.obj (CommAlgCat.of k k))}
    (h : ∀ c : k, c ≠ 0 → F.map (CommAlgCat.ofHom (Polynomial.aeval c)) x ∈ s) :
    F.map (CommAlgCat.ofHom (Polynomial.aeval (0 : k))) x ∈
      @closure _ (zariskiTopologyPoints F) s := by
  rw [← pointsClosure_obj_eq_closure, mem_pointsClosure]
  intro Z hZ hs
  obtain ⟨I, hI⟩ := hZ (CommAlgCat.of k k[X]) x
  refine (hI _ (CommAlgCat.ofHom (Polynomial.aeval (0 : k)))).2 fun a ha => ?_
  obtain rfl : a = 0 := Polynomial.eq_zero_of_infinite_isRoot a
    ((Set.finite_singleton (0 : k)).infinite_compl.mono fun c hc => by
      simpa [IsRoot.def] using
        (hI _ (CommAlgCat.ofHom (Polynomial.aeval c))).1 (hs (h c hc)) a ha)
  simp

/-- The class of the identity is in the closure of the orbit of `(1, -1)`. -/
theorem base_mem_closure_arcOrbit :
    loopQuotientPoint k (G k) (CommAlgCat.of k k) 1 ∈
      @closure _ (zariskiTopologyPoints (loopQuotient k (G k))) ((glTwo k).arcOrbit cochar) := by
  have hmap : ∀ c : k, (loopQuotient k (G k)).map
      (CommAlgCat.ofHom (Polynomial.aeval c) : CommAlgCat.of k k[X] ⟶ CommAlgCat.of k k)
      (loopQuotientPoint k (G k) (CommAlgCat.of k k[X]) (line k k[X] Polynomial.X)) =
      loopQuotientPoint k (G k) (CommAlgCat.of k k) (line k k c) := fun c => by
    rw [loopQuotientPoint_map]
    refine congrArg _ ((loopMatrix k k).injective (Units.ext (Matrix.ext fun i j => ?_)))
    change LaurentSeries.mapCoeffAlgHom (Polynomial.aeval c)
      ((line k k[X] Polynomial.X).val.ofConv (1 ⊗ₜ GLTwo.x i j)) =
        (line k k c).val.ofConv (1 ⊗ₜ GLTwo.x i j)
    rw [line_apply, line_apply]
    fin_cases i <;> fin_cases j <;> simp
    ext n
    by_cases hn : n = -1 <;> simp [hn, LaurentSeries.mapCoeffAlgHom, HahnSeries.map]
  rw [← line_zero k, ← hmap]
  exact mem_closure_of_family k _ fun c hc => hmap c ▸ line_mem_arcOrbit k hc

omit [IsAlgClosed k] in
/-- The loops of the line have level one. -/
theorem isBounded_line (c : k) : (standard k).IsBounded 1 (line k k c) := by
  let f := (line k k c).val.ofConv
  let ψ : GLTwo k →ₐ[k] LaurentSeries k := f.comp Algebra.TensorProduct.includeRight
  have hψ : ∀ a b, ψ (GLTwo.x a b) =
      (!![1, HahnSeries.single (-1 : ℤ) c; 0, 1] : Matrix (Fin 2) (Fin 2) (LaurentSeries k)) a b :=
    line_apply k k c
  have hd : ψ GLTwo.dinv = 1 := by
    have h := congrArg ψ (GLTwo.det_mul_dinv (k := k))
    simpa [hψ] using h
  suffices ∀ (a b : Fin 2) (n : ℤ), n < -1 → (f (1 ⊗ₜ GLTwo.x a b)).coeff n = 0 ∧
      (f (HopfAlgebra.antipode k ((1 : k) ⊗ₜ[k] (GLTwo.x a b : GLTwo k)))).coeff n = 0 from
    fun _ a b n hn => this a b n hn
  intro a b n hn
  have hS : f (HopfAlgebra.antipode k ((1 : k) ⊗ₜ[k] (GLTwo.x a b : GLTwo k))) =
      ψ (HopfAlgebra.antipode k (GLTwo.x a b : GLTwo k)) := by
    rw [TensorProduct.antipode_def]
    simp [ψ]
  have hsingle : ∀ d : k, (HahnSeries.single (-1 : ℤ) d).coeff n = 0 :=
    fun d => HahnSeries.coeff_single_of_ne (by omega)
  rw [hS, show f (1 ⊗ₜ GLTwo.x a b) = ψ (GLTwo.x a b) from rfl, GLTwo.antipode_x]
  fin_cases a <;> fin_cases b <;> simp [hψ, hd, hsingle, ne_of_lt (show n < 0 by omega)]

omit [IsAlgClosed k] in
theorem isBounded_one : (standard k).IsBounded 1 (1 : LoopGroup k (G k) k) :=
  line_zero k ▸ isBounded_line k 0

/-- The slots of level one of the standard representation. -/
abbrev Slot : Type := ULift.{0} (Fin 2 × Fin (2 * 1))

/-- The slot of level one of `t^(s - 1) e_a`. -/
def slot (a s : Fin 2) : Slot := ⟨(a, s)⟩

/-- A frame of the lattices of the line at level one: `e₀` and `c t⁻¹ e₀ + e₁`. -/
def frame {R : Type} [CommRing R] (c : R) : Matrix (Fin 2) Slot R :=
  Matrix.of ![fun p => if p = slot 0 1 then 1 else 0,
    fun p => if p = slot 0 0 then c else if p = slot 1 1 then 1 else 0]

/-- The columns of a unit minor of the frame. -/
def minor : Fin 2 → Slot := ![slot 0 1, slot 1 1]

theorem isUnit_minor {R : Type} [CommRing R] (c : R) :
    IsUnit ((frame c).submatrix id (minor)).det := by
  rw [Matrix.det_fin_two]
  simp [frame, minor, slot, ULift.ext_iff, Prod.ext_iff]

omit [IsAlgClosed k] in
theorem span_frame (c : k) :
    Submodule.span k (Set.range (frame c).row) =
      (standard k).window 1 (line k k c) (0 : Fin 1) := by
  have hv : ∀ (b : Fin 2) (i : ℕ), (fun p : Slot =>
      ((standard k).matrix (line k k c) (0 : Fin 1) p.down.1 b).coeff
        ((p.down.2.1 : ℤ) - ((1 : ℕ) : ℤ) - i)) =
      if i = 0 then frame c b else if i = 1 then (if b = 1 then c • frame c 0 else 0) else 0 := by
    intro b i
    funext p
    obtain ⟨(a : Fin 2), (s : Fin 2)⟩ := p
    refine (congrArg (fun x : LaurentSeries k => x.coeff ((s.1 : ℤ) - ((1 : ℕ) : ℤ) - i))
      (line_apply k k c a b)).trans ?_
    rcases i with _ | _ | i <;> fin_cases a <;> fin_cases b <;> fin_cases s <;>
      simp [frame, slot, HahnSeries.coeff_one, HahnSeries.coeff_single] <;>
      omega
  apply le_antisymm <;> refine Submodule.span_le.2 ?_
  · rintro _ ⟨b, rfl⟩
    refine Submodule.subset_span ⟨(b, 0), ?_⟩
    exact (hv b 0).trans (if_pos rfl)
  · rintro _ ⟨⟨b, i⟩, rfl⟩
    have h := hv b i
    dsimp only
    rw [h]
    have hf : ∀ b, frame c b ∈ Submodule.span k (Set.range (frame c).row) :=
      fun b => Submodule.subset_span ⟨b, rfl⟩
    split_ifs
    exacts [hf b, Submodule.smul_mem _ _ (hf 0), zero_mem _, zero_mem _]

theorem two_lt : 2 < Fintype.card Slot + 1 := by simp

/-- The line in the ambient variety of level one. -/
def lineMap : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k[X]))) ⟶
    (standard k).latticeAmbient 1 k :=
  Pi.lift fun j : Fin 1 => Over.homMk
    (Grassmannian.chartPoint (k := k) (frame (Polynomial.X : k[X])) (minor)
      (isUnit_minor _) ≫
      Sigma.ι (fun d : Fin (Fintype.card Slot + 1) =>
        (grassmannianScheme k Slot d).left) ⟨2, two_lt⟩)
    (by
      dsimp only [latticeFactor, grassmannianScheme, Over.mk_left, Over.mk_hom]
      erw [Category.assoc, Sigma.ι_desc]
      exact Grassmannian.point_toBase (k := k) (A := k[X]) _ _ _ _)

omit [IsAlgClosed k] in
/-- The point of a subspace is that of any of its frames. -/
theorem subspacePoint_left {ι : Type} [Fintype ι] (W : Submodule k (ι → k))
    (h : Module.finrank k W < Fintype.card ι + 1) {d : ℕ} (M : Matrix (Fin d) ι k) (J : Fin d → ι)
    (hJ : IsUnit (M.submatrix id J).det) (hM : Submodule.span k (Set.range M.row) = W)
    (hd : d < Fintype.card ι + 1) :
    (MatrixRealisation.subspacePoint (k := k) W h).left = Grassmannian.chartPoint (k := k) M J hJ ≫
      Sigma.ι (fun d : Fin (Fintype.card ι + 1) => (grassmannianScheme k ι d).left) ⟨d, hd⟩ := by
  obtain rfl : Module.finrank k W = d := by
    have hli : LinearIndependent k M.row := LinearIndependent.of_comp (LinearMap.funLeft k k J)
      (Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 hJ))
    rw [← hM, finrank_span_eq_card hli, Fintype.card_fin]
  refine congrArg (· ≫ _) (Grassmannian.chartPoint_eq_of_span_eq _ _ ?_)
  rw [(Grassmannian.exists_frame W).choose_spec.choose_spec.2, hM]

omit [IsAlgClosed k] in
/-- The line passes through the lattices of its loops. -/
theorem lineMap_eval (c : k) :
    Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) c).toRingHom) ≫ (lineMap k).left =
      ((standard k).loopPoint 1 (line k k c)).left := by
  let ψ : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k[X]))) :=
    Over.homMk (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) c).toRingHom)) (by
      dsimp only [Over.mk_hom]
      refine (Spec.map_comp _ _).symm.trans ?_
      congr 1
      ext a
      exact (Polynomial.aeval (R := k) c).commutes a)
  suffices ψ ≫ lineMap k = (standard k).loopPoint 1 (line k k c) from congrArg Over.Hom.left this
  refine Pi.hom_ext _ _ fun j => ?_
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rw [lineMap, MatrixRealisation.loopPoint]
  erw [Category.assoc, Pi.lift_π, Pi.lift_π]
  refine Over.OverMorphism.ext ?_
  refine Eq.trans ?_
    (subspacePoint_left k _ _ (frame c) minor (isUnit_minor c) (span_frame k c) two_lt).symm
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  change Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) c).toRingHom) ≫ _ = _
  rw [Grassmannian.chartPoint, Grassmannian.point_map]
  have hf : (frame (Polynomial.X : k[X])).map (Polynomial.aeval (R := k) c) = frame c := by
    ext b p
    fin_cases b <;> simp [frame, apply_ite (Polynomial.eval c)]
  simp only [Grassmannian.chartPoint, hf]

/-- The point of the identity lies in the Schubert variety of `(1, -1)` at level one. -/
theorem basePoint_mem_schubertVariety :
    (standard k).loopClosedPoint 1 1 ∈ (standard k).schubertVariety (glTwo k) 1 cochar := by
  let π : k → Spec (CommRingCat.of k[X]) := fun c =>
    (Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := k) c).toRingHom)).base
      (IsLocalRing.closedPoint k)
  have hπ : ∀ c, (lineMap k).left.base (π c) = (standard k).loopClosedPoint 1 (line k k c) :=
    fun c => congrArg (fun f : Spec (CommRingCat.of k) ⟶ _ =>
      f.base (IsLocalRing.closedPoint k)) (lineMap_eval k c)
  have hcl : π 0 ∈ closure (π '' {0}ᶜ) := by
    obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal
      (closure (π '' ({0}ᶜ : Set k)))).1 isClosed_closure
    refine hI ▸ ?_
    intro a ha
    have h0 : a = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot a
        ((Set.finite_singleton (0 : k)).infinite_compl.mono fun c hc => ?_)
      have : π c ∈ PrimeSpectrum.zeroLocus (I : Set k[X]) :=
        hI ▸ subset_closure (Set.mem_image_of_mem π hc)
      have h := this ha
      change Polynomial.aeval c a ∈ IsLocalRing.maximalIdeal k at h
      simpa [IsRoot.def] using h
    exact h0 ▸ zero_mem _
  have h1 : (standard k).loopClosedPoint 1 1 = (lineMap k).left.base (π 0) := by
    rw [hπ, line_zero]
  rw [h1]
  refine map_mem_closure (lineMap k).left.base.hom.continuous hcl ?_
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨line k k c, ⟨isBounded_line k c, line_mem_arcOrbit k hc⟩, (hπ c).symm⟩

/-- The loop `[[1, 0], [c t⁻¹, 1]]`. -/
def lowerLine (R : Type) [CommRing R] [Algebra k R] (c : R) : LoopGroup k (G k) R :=
  (loopMatrix k R).symm ⟨!![1, 0; HahnSeries.single (-1 : ℤ) c, 1],
    !![1, 0; -HahnSeries.single (-1 : ℤ) c, 1], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

omit [IsAlgClosed k] in
theorem lowerLine_apply (R : Type) [CommRing R] [Algebra k R] (c : R) (i j : Fin 2) :
    (lowerLine k R c).val.ofConv (1 ⊗ₜ GLTwo.x i j) =
      (!![1, 0; HahnSeries.single (-1 : ℤ) c, 1] : Matrix (Fin 2) (Fin 2) (LaurentSeries R)) i j :=
  congrArg (fun M : (Matrix (Fin 2) (Fin 2) (LaurentSeries R))ˣ => M.val i j)
    ((loopMatrix k R).apply_symm_apply _)

/-- The loops of the lower line other than the identity lie in `S_(1,-1)`. -/
theorem lowerLine_mem_semiInfiniteOrbit {c : k} (hc : c ≠ 0) :
    loopQuotientPoint k (G k) (CommAlgCat.of k k) (lowerLine k k c) ∈
      (glTwo k).semiInfiniteOrbit cochar := by
  let A : (Matrix (Fin 2) (Fin 2) (PowerSeries k))ˣ :=
    ⟨!![0, -PowerSeries.C c⁻¹; PowerSeries.C c, PowerSeries.X],
      !![PowerSeries.X, PowerSeries.C c⁻¹; -PowerSeries.C c, 0],
      by simp [Matrix.one_fin_two, ← map_mul, hc]; ring,
      by simp [Matrix.one_fin_two, ← map_mul, hc]; ring⟩
  refine ⟨(loopMatrix k k).symm (unipotent (HahnSeries.single (1 : ℤ) c⁻¹)),
    (GLTwo.forall_mem_map_span_unipotent_iff 1 0 _).2 ?_, ?_⟩
  · have h := (loopMatrix k k).apply_symm_apply (unipotent (HahnSeries.single (1 : ℤ) c⁻¹))
    have hu : ∀ i j, ((loopMatrix k k).symm
        (unipotent (HahnSeries.single (1 : ℤ) c⁻¹))).val.ofConv (1 ⊗ₜ GLTwo.x i j) =
          (unipotent (HahnSeries.single (1 : ℤ) c⁻¹)).val i j := fun i j => by
      rw [← GLTwo.matrixEquiv_apply, h]
    refine ⟨(hu 1 0).trans ?_, (hu 0 0).trans ?_, (hu 1 1).trans ?_⟩ <;> simp [unipotent]
  rw [loopQuotientPoint_ground_eq_iff]
  refine ⟨(GLTwo.matrixEquiv (k := k) (K := k) (R := PowerSeries k)).symm A, ?_⟩
  rw [eq_inv_mul_iff_mul_eq]
  refine (loopMatrix k k).injective (Units.ext ?_)
  have hA : ∀ i j, (loopMatrix k k (ArcGroup.toLoopGroup k (G k) k
      ((GLTwo.matrixEquiv (k := k) (K := k) (R := PowerSeries k)).symm A))).val i j =
      HahnSeries.ofPowerSeries ℤ k (A.val i j) := fun i j => by
    rw [toLoopGroup_matrix, ← GLTwo.matrixEquiv_apply, MulEquiv.apply_symm_apply]
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, loopPoint_cochar,
    lowerLine, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, Fin.sum_univ_two, hA]
  fin_cases i <;> fin_cases j <;>
    simp [A, unipotent, HahnSeries.C_apply, HahnSeries.single_mul_single, hc]

/-- The class of the identity is not in `S_(1,-1)`. -/
theorem base_notMem_semiInfiniteOrbit :
    loopQuotientPoint k (G k) (CommAlgCat.of k k) 1 ∉ (glTwo k).semiInfiniteOrbit cochar := by
  rintro ⟨n, hn, h⟩
  obtain ⟨b, hb⟩ := loopQuotientPoint_ground_eq_iff.1 h.symm
  rw [inv_one, one_mul] at hb
  obtain ⟨h10, -, h11⟩ := (GLTwo.forall_mem_map_span_unipotent_iff 1 0 n.val.ofConv).1 hn
  have h' := congrArg (fun g : LoopGroup k (G k) k => ((loopMatrix k k g).val 1 1).coeff (-1)) hb
  simp only [map_mul, Units.val_mul, loopPoint_cochar, Matrix.mul_apply, Fin.sum_univ_two,
    toLoopGroup_matrix] at h'
  rw [PowerSeries.coeff_coe, if_pos (by norm_num)] at h'
  simp [GLTwo.matrixEquiv_apply, h10, h11] at h'

/-- The class of the identity is in the closure of `S_(1,-1)`. -/
theorem base_mem_closure_semiInfiniteOrbit :
    loopQuotientPoint k (G k) (CommAlgCat.of k k) 1 ∈
      @closure _ (zariskiTopologyPoints (loopQuotient k (G k)))
        ((glTwo k).semiInfiniteOrbit cochar) := by
  have hmap : ∀ c : k, (loopQuotient k (G k)).map
      (CommAlgCat.ofHom (Polynomial.aeval c) : CommAlgCat.of k k[X] ⟶ CommAlgCat.of k k)
      (loopQuotientPoint k (G k) (CommAlgCat.of k k[X]) (lowerLine k k[X] Polynomial.X)) =
      loopQuotientPoint k (G k) (CommAlgCat.of k k) (lowerLine k k c) := fun c => by
    rw [loopQuotientPoint_map]
    refine congrArg _ ((loopMatrix k k).injective (Units.ext (Matrix.ext fun i j => ?_)))
    change LaurentSeries.mapCoeffAlgHom (Polynomial.aeval c)
      ((lowerLine k k[X] Polynomial.X).val.ofConv (1 ⊗ₜ GLTwo.x i j)) =
        (lowerLine k k c).val.ofConv (1 ⊗ₜ GLTwo.x i j)
    rw [lowerLine_apply, lowerLine_apply]
    fin_cases i <;> fin_cases j <;> simp
    ext n
    by_cases hn : n = -1 <;> simp [hn, LaurentSeries.mapCoeffAlgHom, HahnSeries.map]
  have h0 : lowerLine k k 0 = 1 := by
    refine (loopMatrix k k).injective (Units.ext ?_)
    rw [lowerLine, MulEquiv.apply_symm_apply, map_one, Units.val_one, Matrix.one_fin_two]
    simp
  rw [← h0, ← hmap]
  exact mem_closure_of_family k _ fun c hc => hmap c ▸ lowerLine_mem_semiInfiniteOrbit k hc

end LanglandsStatement.GLTwoSchubert

end
