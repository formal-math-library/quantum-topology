import Canon.Lemmas.GeometricCanonicalBasis.FlagChart
import Canon.Lemmas.GeometricCanonicalBasis.FlagSheaf
import Canon.Lemmas.GeometricCanonicalBasis.OpenChart

/-!
# The functor of representations with a stable flag is representable

Choose a bijection `σ i` from `Σ r, Fin (ν r i)` to `Fin (d i)` for every vertex `i`. The pairs of a
representation and a stable flag that lie in the charts of the `σ i` are represented by an affine
space: coordinates are the free entries of the block unipotent matrices of the flags, and the free
entries of the block triangular matrices of the arrows in the adapted bases. These affine spaces are
open charts that cover the functor, so it is represented by a scheme.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section Matrices

variable {J J' κ κ' R S : Type*} [Fintype J] [DecidableEq J] [Fintype J'] [CommRing R] [CommRing S]
  {ρ : J → ℕ} {ρ' : J' → ℕ} {u : Matrix J J R}

/-- The determinant of a block unipotent matrix is invertible. -/
theorem IsBlockUnipotent.isUnit_det (hu : IsBlockUnipotent ρ u) : IsUnit u.det := by
  have h : u.BlockTriangular ρ := fun i j hij => by
    rw [hu i j (not_lt.2 hij.le), Matrix.one_apply_ne (by rintro rfl; exact lt_irrefl _ hij)]
  rw [h.det]
  refine IsUnit.prod_iff.2 fun k _ => ?_
  rw [show u.toSquareBlock ρ k = 1 from ?_, Matrix.det_one]
  · exact isUnit_one
  · ext i j
    rw [Matrix.toSquareBlock_def, Matrix.of_apply, hu i j (by rw [i.2, j.2]; exact lt_irrefl _),
      Matrix.one_apply, Matrix.one_apply]
    simp only [Subtype.ext_iff]

/-- The matrix with the columns `chartVector σ u`. -/
def chartMatrix (σ : J ≃ κ) (u : Matrix J J R) : Matrix κ J R := u.submatrix σ.symm id

/-- The inverse of `chartMatrix σ u`. -/
noncomputable def chartMatrixInv (σ : J ≃ κ) (u : Matrix J J R) : Matrix J κ R :=
  u⁻¹.submatrix id σ.symm

/-- `chartMatrixInv σ u` is a right inverse of `chartMatrix σ u`. -/
theorem chartMatrix_mul_inv [DecidableEq κ] (σ : J ≃ κ) (hu : IsBlockUnipotent ρ u) :
    chartMatrix σ u * chartMatrixInv σ u = 1 := by
  rw [chartMatrix, chartMatrixInv, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.mul_nonsing_inv u hu.isUnit_det, Matrix.submatrix_one_equiv]

/-- `chartMatrixInv σ u` is a left inverse of `chartMatrix σ u`. -/
theorem inv_mul_chartMatrix [Fintype κ] (σ : J ≃ κ) (hu : IsBlockUnipotent ρ u) :
    chartMatrixInv σ u * chartMatrix σ u = 1 := by
  rw [chartMatrix, chartMatrixInv, Matrix.submatrix_mul_equiv,
    Matrix.nonsing_inv_mul u hu.isUnit_det, Matrix.submatrix_id_id]

/-- The columns of a block unipotent matrix form a basis. -/
theorem IsBlockUnipotent.exists_basis [Fintype κ] (hu : IsBlockUnipotent ρ u) (σ : J ≃ κ) :
    ∃ b : Module.Basis J R (κ → R), ⇑b = chartVector σ u := by
  classical
  refine ⟨.ofEquivFun (Matrix.toLin'OfInv (chartMatrix_mul_inv σ hu) (inv_mul_chartMatrix σ hu)),
    funext fun j => ?_⟩
  rw [Module.Basis.coe_ofEquivFun]
  ext a
  simp [chartVector, Matrix.toLin'OfInv, chartMatrix]

omit [Fintype J] [DecidableEq J] in
/-- A matrix that is block triangular in adapted bases maps the steps of one flag into those of the
other. -/
theorem mulVec_mem_flagStep [Fintype κ] {X : Matrix κ' κ R} {b : J → κ → R} {b' : J' → κ' → R}
    {Z : Matrix J' J R} (hX : ∀ q, X.mulVec (b q) = ∑ p, Z p q • b' p)
    (hZ : ∀ p q, ρ' p < ρ q → Z p q = 0) {r : ℕ} {v : κ → R} (hv : v ∈ flagStep ρ b r) :
    X.mulVec v ∈ flagStep ρ' b' r := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨q, hq, rfl⟩ := hv
    rw [hX]
    refine Submodule.sum_mem _ fun p _ => ?_
    by_cases h : ρ' p < ρ q
    · rw [hZ p q h, zero_smul]; exact zero_mem _
    · exact Submodule.smul_mem _ _ (mem_flagStep _ _ (le_trans hq (not_lt.1 h)))
  | zero => rw [Matrix.mulVec_zero]; exact zero_mem _
  | add v w _ _ hv hw => rw [Matrix.mulVec_add]; exact add_mem hv hw
  | smul c v _ hv => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ hv

/-- The coefficients of a member of a step vanish on the earlier blocks. -/
theorem eq_zero_of_mem_flagStep (b : Module.Basis J' R (κ' → R)) {w : κ' → R} {z : J' → R}
    (hw : w = ∑ p, z p • b p) {r : ℕ} (h : w ∈ flagStep ρ' b r) {p : J'} (hp : ρ' p < r) :
    z p = 0 := by
  by_contra hne
  refine absurd (b.mem_span_image.1 h (Finsupp.mem_support_iff.2 ?_)) (not_le.2 hp)
  rwa [hw, b.repr_sum_self]

omit [Fintype J] [DecidableEq J] in
/-- If `X` has the matrix `Z` in the bases of columns of two chart matrices, then `X` maps each
column of the first to the combination of the columns of the second with coefficients from `Z`, also
after a homomorphism of rings. -/
theorem mulVec_chartVector [Fintype κ] {σ : J ≃ κ} {σ' : J' ≃ κ'} {u' : Matrix J' J' R}
    {X : Matrix κ' κ R} {Z : Matrix J' J R}
    (h : X * chartMatrix σ u = chartMatrix σ' u' * Z) (φ : R →+* S) (q : J) :
    (X.map φ).mulVec (chartVector σ (u.map φ) q) =
      ∑ p, Z.map φ p q • chartVector σ' (u'.map φ) p := by
  have e := congrArg (fun M : Matrix _ _ R => M.map φ) h
  rw [Matrix.map_mul, Matrix.map_mul] at e
  ext b
  refine (congrFun (congrFun e b) q).trans ?_
  rw [Matrix.mul_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

end Matrices

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {m : ℕ} {d : I → ℕ}
  {ν : Fin m → I → ℕ} {T T' : Scheme.{u}}

variable (out inn ν) in
/-- The index set of the coordinates of a chart: pairs of basis vectors at one vertex, the first in
an earlier block, and pairs of basis vectors at the end and the start of an arrow, the first not in
an earlier block. -/
abbrev ChartIndex : Type u :=
  (Σ i : I, {p : (Σ r, Fin (ν r i)) × (Σ r, Fin (ν r i)) // level p.1 < level p.2}) ⊕
    Σ h : Ω, {p : (Σ r, Fin (ν r (inn h))) × (Σ r, Fin (ν r (out h))) // level p.2 ≤ level p.1}

section Coordinates

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : ChartIndex out inn ν → R)

/-- The block unipotent matrix of the flag at the vertex `i`. -/
def flagMatrix (i : I) : Matrix (Σ r, Fin (ν r i)) (Σ r, Fin (ν r i)) R :=
  .of fun p q => if h : level p < level q then c (.inl ⟨i, (p, q), h⟩) else (1 : Matrix _ _ R) p q

/-- The block triangular matrix of the arrow `h` in the adapted bases. -/
def arrowMatrix (h : Ω) : Matrix (Σ r, Fin (ν r (inn h))) (Σ r, Fin (ν r (out h))) R :=
  .of fun p q => if hpq : level q ≤ level p then c (.inr ⟨h, (p, q), hpq⟩) else 0

/-- The matrix of the flag at a vertex is block unipotent. -/
theorem isBlockUnipotent_flagMatrix (i : I) : IsBlockUnipotent level (flagMatrix c i) :=
  fun _ _ h => dif_neg h

/-- The matrix of the flag is compatible with homomorphisms of rings. -/
theorem flagMatrix_comp (i : I) : flagMatrix (φ ∘ c) i = (flagMatrix c i).map φ := by
  ext p q
  simp only [flagMatrix, Matrix.of_apply, Matrix.map_apply, Function.comp_apply]
  split_ifs
  · rfl
  · rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

/-- The matrix of an arrow in the adapted bases is compatible with homomorphisms of rings. -/
theorem arrowMatrix_comp (h : Ω) : arrowMatrix (φ ∘ c) h = (arrowMatrix c h).map φ := by
  ext p q
  simp only [arrowMatrix, Matrix.of_apply, Matrix.map_apply, Function.comp_apply]
  split_ifs <;> simp

end Coordinates

/-- The family of representations `x` and the flag `V` have the coordinates `c` in the chart of the
bijections `σ i`. -/
structure IsChartPoint (σ : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i))
    (c : ChartIndex out inn ν → Γ(T, ⊤)) (x : T ⟶ repSpace out inn k d)
    (V : ∀ i, BundleFlag (d i) (fun r => ν r i) T) : Prop where
  sub (i : I) (t : T) (r : Fin (m + 1)) : (V i).sub t r = flagStep level (chartVector (σ i)
    ((flagMatrix c i).map (T.presheaf.germ ⊤ t trivial))) r
  mul (h : Ω) : pointMatrix x h * chartMatrix (σ (out h)) (flagMatrix c (out h)) =
    chartMatrix (σ (inn h)) (flagMatrix c (inn h)) * arrowMatrix c h

namespace IsChartPoint

variable {σ : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i)} {c c' : ChartIndex out inn ν → Γ(T, ⊤)}
  {x x' : T ⟶ repSpace out inn k d} {V V' : ∀ i, BundleFlag (d i) (fun r => ν r i) T}

/-- The pull-back of a family and a flag has the pull-backs of the coordinates as coordinates. -/
theorem pullback (h : IsChartPoint σ c x V) (f : T' ⟶ T) :
    IsChartPoint σ (f.appTop ∘ c) (f ≫ x) (fun i => (V i).pullback f) where
  sub i t r := by
    change Submodule.span _ ((f.stalkMap t ∘ ·) '' ((V i).sub (f t) r : Set (Fin (d i) → _))) = _
    rw [h.sub]
    refine (flagStep_comp (f.stalkMap t).hom level _ r).trans ?_
    congr 1
    ext j a
    exact (Scheme.Hom.germ_stalkMap_apply f ⊤ t trivial _).trans
      (congrArg _ (congrFun (congrFun (flagMatrix_comp f.appTop.hom c i).symm _) _))
  mul a := by
    have e := congrArg (fun M : Matrix _ _ Γ(T, ⊤) => M.map f.appTop.hom) (h.mul a)
    rw [Matrix.map_mul, Matrix.map_mul] at e
    rw [pointMatrix_comp]
    refine Eq.trans ?_ (e.trans ?_)
    · exact congrArg (fun M => _ * chartMatrix _ M) (flagMatrix_comp f.appTop.hom c _)
    · exact (congrArg₂ (fun M N => chartMatrix _ M * N) (flagMatrix_comp f.appTop.hom c _)
        (arrowMatrix_comp f.appTop.hom c _)).symm

/-- A flag with coordinates in the chart of the `σ i` lies in this chart at every point. -/
theorem inChart (h : IsChartPoint σ c x V) (i : I) (t : T) : (V i).InChart (σ i) t :=
  ⟨_, (isBlockUnipotent_flagMatrix c i).map _, h.sub i t⟩

/-- The coordinates determine the family of representations and the flag. -/
theorem ext (h : IsChartPoint σ c x V) (h' : IsChartPoint σ c x' V')
    (hx : x ≫ (repSpace out inn k d ↘ Spec (.of k)) = x' ≫ (repSpace out inn k d ↘ Spec (.of k))) :
    x = x' ∧ V = V' := by
  refine ⟨AffineSpace.hom_ext hx ?_, ?_⟩
  · rintro ⟨a, p, q⟩
    have e := congrArg (· * chartMatrixInv (σ (out a)) (flagMatrix c (out a)))
      ((h.mul a).trans (h'.mul a).symm)
    simp only [Matrix.mul_assoc, chartMatrix_mul_inv _ (isBlockUnipotent_flagMatrix c _),
      Matrix.mul_one] at e
    exact congrFun (congrFun e p) q
  · ext i t r : 4
    rw [h.sub, h'.sub]

/-- The coordinates are determined by the family of representations and the flag. -/
theorem eq (h : IsChartPoint σ c x V) (h' : IsChartPoint σ c' x V) : c = c' := by
  have e (i : I) : flagMatrix c i = flagMatrix c' i := by
    ext p q
    refine section_ext fun t => ?_
    have := ((isBlockUnipotent_flagMatrix c i).map (T.presheaf.germ ⊤ t trivial).hom).eq
      ((isBlockUnipotent_flagMatrix c' i).map _) (σ := σ i)
      (flagStep_eq_of_fin fun r => (h.sub i t r).symm.trans (h'.sub i t r))
    exact congrFun (congrFun this p) q
  ext a
  obtain ⟨i, ⟨p, q⟩, hpq⟩ | ⟨a, ⟨p, q⟩, hpq⟩ := a
  · have := congrFun (congrFun (e i) p) q
    simp only [flagMatrix, Matrix.of_apply] at this
    rwa [dif_pos hpq, dif_pos hpq] at this
  · have e₁ := (h.mul a).symm.trans ((congrArg (fun M => _ * chartMatrix _ M) (e (out a))).trans
      (h'.mul a))
    rw [e (inn a)] at e₁
    have e₂ := congrArg (chartMatrixInv (σ (inn a)) (flagMatrix c' (inn a)) * ·) e₁
    simp only [← Matrix.mul_assoc, inv_mul_chartMatrix _ (isBlockUnipotent_flagMatrix c' _),
      Matrix.one_mul] at e₂
    have := congrFun (congrFun e₂ p) q
    simp only [arrowMatrix, Matrix.of_apply] at this
    rwa [dif_pos hpq, dif_pos hpq] at this

/-- A flag with coordinates is stable. -/
theorem isStableFlag (h : IsChartPoint σ c x V) : IsStableFlag x V := by
  intro t r a v hv
  rw [h.sub] at hv ⊢
  refine mulVec_mem_flagStep (mulVec_chartVector (h.mul a) (T.presheaf.germ ⊤ t trivial).hom)
    (fun p q hpq => ?_) hv
  rw [Matrix.map_apply, arrowMatrix, Matrix.of_apply, dif_neg (not_le.2 hpq)]
  exact map_zero _

variable (σ c) in
/-- All coordinates occur. -/
theorem exists_of_coord (s : T ⟶ Spec (.of k)) :
    ∃ (x : T ⟶ repSpace out inn k d) (V : ∀ i, BundleFlag (d i) (fun r => ν r i) T),
      IsChartPoint σ c x V ∧ x ≫ (repSpace out inn k d ↘ Spec (.of k)) = s := by
  let X (a : Ω) := chartMatrix (σ (inn a)) (flagMatrix c (inn a)) * arrowMatrix c a *
    chartMatrixInv (σ (out a)) (flagMatrix c (out a))
  have hX (a : Ω) : pointMatrix (AffineSpace.homOfVector s fun b : Σ h : Ω, _ => X b.1 b.2.1 b.2.2)
      a = X a := by
    ext p q
    exact AffineSpace.homOfVector_appTop_coord _ _ _
  refine ⟨AffineSpace.homOfVector s fun b => X b.1 b.2.1 b.2.2,
    fun i => ⟨fun t r => flagStep level (chartVector (σ i)
      ((flagMatrix c i).map (T.presheaf.germ ⊤ t trivial))) r, fun t => ?_⟩,
    ⟨fun i t r => rfl, fun a => ?_⟩, AffineSpace.homOfVector_over _ _⟩
  · obtain ⟨b, hb⟩ := (isBlockUnipotent_flagMatrix c i).exists_basis (σ i)
    refine ⟨⊤, trivial, b, fun s hs r => ?_⟩
    rw [hb]
    rfl
  · rw [hX, Matrix.mul_assoc, inv_mul_chartMatrix _ (isBlockUnipotent_flagMatrix c _),
      Matrix.mul_one]

end IsChartPoint

/-- A stable flag that lies in the chart everywhere has coordinates. -/
theorem IsStableFlag.exists_isChartPoint {σ : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i)}
    {x : T ⟶ repSpace out inn k d} {V : ∀ i, BundleFlag (d i) (fun r => ν r i) T}
    (h : IsStableFlag x V) (hV : ∀ i t, (V i).InChart (σ i) t) : ∃ c, IsChartPoint σ c x V := by
  choose u hu hVu using fun i => BundleFlag.exists_isBlockUnipotent (hV i)
  let Z (a : Ω) := chartMatrixInv (σ (inn a)) (u (inn a)) * pointMatrix x a *
    chartMatrix (σ (out a)) (u (out a))
  have hZ (a : Ω) : pointMatrix x a * chartMatrix (σ (out a)) (u (out a)) =
      chartMatrix (σ (inn a)) (u (inn a)) * Z a := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, chartMatrix_mul_inv _ (hu _), Matrix.one_mul]
  let c : ChartIndex out inn ν → Γ(T, ⊤) := Sum.elim (fun a => u a.1 a.2.1.1 a.2.1.2)
    (fun a => Z a.1 a.2.1.1 a.2.1.2)
  have hc (i : I) : flagMatrix c i = u i := by
    ext p q
    rw [flagMatrix, Matrix.of_apply]
    split_ifs with hpq
    · rfl
    · exact (hu i p q hpq).symm
  refine ⟨c, fun i t r => by rw [hc, hVu], fun a => ?_⟩
  rw [hc, hc, hZ]
  congr 1
  ext p q
  rw [arrowMatrix, Matrix.of_apply]
  split_ifs with hpq
  · rfl
  · refine section_ext fun t => Eq.trans ?_ (map_zero _).symm
    obtain ⟨b, hb⟩ := ((hu (inn a)).map (T.presheaf.germ ⊤ t trivial).hom).exists_basis (σ (inn a))
    have e := mulVec_chartVector (hZ a) (T.presheaf.germ ⊤ t trivial).hom q
    have hq := h t q.1.castSucc a _ (by rw [hVu]; exact mem_flagStep _ _ (le_refl (level q)))
    rw [hVu] at hq
    rw [← hb] at e
    refine eq_zero_of_mem_flagStep b e (r := level q) ?_ (not_le.1 hpq)
    rw [hb]
    exact hq

/-- The part of the base where a flag lies in a chart is open. -/
theorem isOpen_inChart [Finite I] (σ : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i))
    (V : ∀ i, BundleFlag (d i) (fun r => ν r i) T) : IsOpen {t | ∀ i, (V i).InChart (σ i) t} := by
  rw [Set.ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_iff_forall_mem_open.2 fun t ht => ?_
  obtain ⟨U, hU, u, hu, hVu⟩ := BundleFlag.InChart.exists_opens ht
  exact ⟨U, fun s hs => ⟨_, hu.map (T.presheaf.germ U s hs).hom, hVu s hs⟩, U.2, hU⟩

/-- The pairs of a representation and a stable flag that lie in a given chart are represented by an
affine space, with the coordinates of `IsChartPoint`. -/
theorem exists_chart (σ : ∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i)) :
    ∃ ξ : (flagFamilyFunctor out inn k d ν).obj (op 𝔸(ChartIndex out inn ν; Spec (.of k))),
      IsChartPoint σ (AffineSpace.coord _) ξ.1.1 ξ.1.2 ∧
      ξ.1.1 ≫ (repSpace out inn k d ↘ Spec (.of k)) =
        (𝔸(ChartIndex out inn ν; Spec (.of k)) ↘ Spec (.of k)) ∧
      (∀ (T : Scheme.{u}) (b b' : T ⟶ 𝔸(ChartIndex out inn ν; Spec (.of k))),
        (flagFamilyFunctor out inn k d ν).map b.op ξ =
          (flagFamilyFunctor out inn k d ν).map b'.op ξ → b = b') ∧
      ∀ (T : Scheme.{u}) (q : (flagFamilyFunctor out inn k d ν).obj (op T)),
        (∃ b : T ⟶ 𝔸(ChartIndex out inn ν; Spec (.of k)),
          (flagFamilyFunctor out inn k d ν).map b.op ξ = q) ↔
            ∀ i t, (q.1.2 i).InChart (σ i) t := by
  obtain ⟨x, V, h, hx⟩ := IsChartPoint.exists_of_coord σ
    (AffineSpace.coord (n := ChartIndex out inn ν) (Spec (.of k)))
    (𝔸(ChartIndex out inn ν; Spec (.of k)) ↘ Spec (.of k))
  refine ⟨⟨(x, V), h.isStableFlag⟩, h, hx, fun T b b' hb => ?_, fun T q => ⟨?_, fun hq => ?_⟩⟩
  · have e₁ : b ≫ x = b' ≫ x := congrArg (fun q => q.1.1) hb
    have e₂ : (fun i => (V i).pullback b) = fun i => (V i).pullback b' :=
      congrArg (fun q => q.1.2) hb
    have h₁ := h.pullback b
    rw [e₁, e₂] at h₁
    refine AffineSpace.hom_ext ?_ (congrFun (h₁.eq (h.pullback b')))
    rw [← hx, ← Category.assoc, e₁, Category.assoc]
  · rintro ⟨b, rfl⟩ i t
    exact (h.pullback b).inChart i t
  · obtain ⟨c, hc⟩ := q.2.exists_isChartPoint hq
    have h' := h.pullback
      (AffineSpace.homOfVector (q.1.1 ≫ (repSpace out inn k d ↘ Spec (.of k))) c)
    rw [show _ ∘ _ = c from funext (AffineSpace.homOfVector_appTop_coord _ _)] at h'
    have := h'.ext hc (by rw [Category.assoc, hx, AffineSpace.homOfVector_over])
    exact ⟨_, Subtype.ext (Prod.ext this.1 this.2)⟩

/-- Affine spaces that are open charts of the functor of representations with a stable flag and
cover it. -/
theorem exists_isOpenChart [Finite I] :
    ∃ ξ : (∀ i, (Σ r, Fin (ν r i)) ≃ Fin (d i)) →
        (flagFamilyFunctor out inn k d ν).obj (op 𝔸(ChartIndex out inn ν; Spec (.of k))),
      (∀ σ, IsOpenChart (ξ σ) ∧ IsChartPoint σ (AffineSpace.coord _) (ξ σ).1.1 (ξ σ).1.2 ∧
        (ξ σ).1.1 ≫ (repSpace out inn k d ↘ Spec (.of k)) =
          (𝔸(ChartIndex out inn ν; Spec (.of k)) ↘ Spec (.of k))) ∧
      ∀ (T : Scheme.{u}) (q : (flagFamilyFunctor out inn k d ν).obj (op T)) (t : T),
        ∃ σ, ∃ (U : T.Opens) (_ : t ∈ U) (b : U.toScheme ⟶ 𝔸(ChartIndex out inn ν; Spec (.of k))),
          (flagFamilyFunctor out inn k d ν).map b.op (ξ σ) =
            (flagFamilyFunctor out inn k d ν).map U.ι.op q := by
  choose ξ hc hk inj surj using fun σ => exists_chart (out := out) (inn := inn) (k := k) (ν := ν) σ
  have hξ (σ) : IsOpenChart (ξ σ) := by
    refine ⟨inj σ, fun T q => ⟨⟨_, isOpen_inChart σ q.1.2⟩, fun T' g => (surj σ T' _).trans ?_⟩⟩
    exact ⟨fun h t i => ((q.1.2 i).inChart_pullback_iff g).1 (h i t),
      fun h i t => ((q.1.2 i).inChart_pullback_iff g).2 (h t i)⟩
  refine ⟨ξ, fun σ => ⟨hξ σ, hc σ, hk σ⟩, fun T q t => ?_⟩
  choose σ hσ using fun i => (q.1.2 i).exists_inChart t
  exact ⟨σ, ⟨_, isOpen_inChart σ q.1.2⟩, hσ, (surj σ _ _).2 fun i t' =>
    ((q.1.2 i).inChart_pullback_iff _).2 (t'.2 i)⟩

instance [Finite I] : (flagFamilyFunctor out inn k d ν).IsRepresentable := by
  obtain ⟨ξ, hξ, cover⟩ := exists_isOpenChart (out := out) (inn := inn) (k := k) (d := d) (ν := ν)
  exact isRepresentable_of_isOpenChart (isSheaf_flagFamilyFunctor d ν) (fun σ => (hξ σ).1) cover

instance [Finite I] : (stableFlagFunctor out inn k d ν).IsRepresentable :=
  isRepresentable_of_natIso _ (stableFlagFunctorIso out inn k d ν).symm

end ComparisonTheorems.GeometricCanonicalBasis
