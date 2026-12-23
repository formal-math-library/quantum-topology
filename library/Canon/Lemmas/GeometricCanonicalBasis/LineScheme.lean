import Canon.Lemmas.GeometricCanonicalBasis.ClosedCondition
import Canon.Lemmas.GeometricCanonicalBasis.SmoothChart
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# The scheme of lines

We consider the scheme of the lines in a free module of finite rank, together with a complement. It
is covered by affine spaces: the lines on which the coordinate with number `m` does not vanish.

## Main definitions

* `IsUniversalLine`: the universal line.
* `rowOpens`: the lines on which one of several coordinates does not vanish.

## Main results

* `exists_isUniversalLine`: the scheme of lines.
* `IsUniversalLine.exists_chart`: the charts.
-/

universe u

open CategoryTheory AlgebraicGeometry Matrix

namespace ComparisonTheorems.GeometricCanonicalBasis

section Algebra

variable {R S : Type*} [CommRing R] [CommRing S] {ι : Type*} [Fintype ι] {f : Matrix ι ι R} {m : ι}
  {r r' : ι → R}

/-- A vector and a linear form with value `1` on it give a line. -/
theorem isLine_vecMulVec {v w : ι → R} (h : v ⬝ᵥ w = 1) : IsLine (vecMulVec v w) where
  hasRankLEOne a a' b b' := by
    simp only [vecMulVec_apply]
    ring
  trace_eq := by rw [trace_vecMulVec, h]

/-- If all rows of a line are multiples of one row, then this row generates the unit ideal. -/
theorem IsLine.sum_mul_eq_one (hf : IsLine f) (h : ∀ a b, f a b = r a * f m b) :
    ∑ a, r a * f m a = 1 :=
  (Finset.sum_congr rfl fun a _ => (h a a).symm).trans hf.trace_eq

/-- The factors are determined by the line. -/
theorem IsLine.eq_of_forall_eq_mul (hf : IsLine f) (h : ∀ a b, f a b = r a * f m b)
    (h' : ∀ a b, f a b = r' a * f m b) : r = r' := by
  have (s : ι → R) (hs : ∀ a b, f a b = s a * f m b) (a : ι) : s a = ∑ b, r b * f a b := by
    rw [← mul_one (s a), ← hf.sum_mul_eq_one h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [hs a b]; ring
  exact funext fun a => (this r h a).trans (this r' h' a).symm

omit [Fintype ι] in
/-- If an entry of the row `m` is invertible, then all rows are multiples of this row. -/
theorem HasRankLEOne.exists_eq_mul (hf : HasRankLEOne f) {c : ι} (h : IsUnit (f m c)) :
    ∃ r : ι → R, ∀ a b, f a b = r a * f m b := by
  obtain ⟨u, hu⟩ := h.exists_right_inv
  exact ⟨fun a => f a c * u, fun a b => by linear_combination u * hf a m b c - f a b * hu⟩

variable [DecidableEq ι]

/-- The line that is spanned by a vector with coordinate `1` at `m`. The other coordinates of this
vector and of the linear form that vanishes on the complement are given. -/
def chartLine (m : ι) (x : {a // a ≠ m} ⊕ {a // a ≠ m} → R) : Matrix ι ι R :=
  vecMulVec (fun a => if h : a = m then 1 else x (.inl ⟨a, h⟩)) fun a =>
    if h : a = m then 1 - ∑ b, x (.inl b) * x (.inr b) else x (.inr ⟨a, h⟩)

/-- The matrix of the chart is the matrix of a line. -/
theorem isLine_chartLine (x : {a // a ≠ m} ⊕ {a // a ≠ m} → R) : IsLine (chartLine m x) :=
  isLine_vecMulVec <| by
    rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ m, dif_pos rfl, dif_pos rfl, one_mul,
      sub_add_eq_add_sub, add_sub_assoc, add_eq_left, sub_eq_zero]
    exact Finset.sum_congr rfl fun a _ => by rw [dif_neg a.2, dif_neg a.2]

/-- The rows of the matrix of the chart are multiples of the row with number `m`. -/
theorem chartLine_eq_mul (x : {a // a ≠ m} ⊕ {a // a ≠ m} → R) (a b : ι) :
    chartLine m x a b = (if h : a = m then 1 else x (.inl ⟨a, h⟩)) * chartLine m x m b := by
  rw [chartLine, vecMulVec_apply, vecMulVec_apply, dif_pos (rfl : m = m), one_mul]

/-- The charts are compatible with ring homomorphisms. -/
theorem map_chartLine (φ : R →+* S) (x : {a // a ≠ m} ⊕ {a // a ≠ m} → R) :
    (chartLine m x).map φ = chartLine m (φ ∘ x) := by
  ext a b
  simp only [chartLine, map_apply, vecMulVec_apply, map_mul]
  congr 1 <;> split_ifs <;> simp

/-- Different coordinates give different lines. -/
theorem chartLine_injective : Function.Injective (chartLine (R := R) m) := by
  intro x y h
  have h' := (isLine_chartLine x).eq_of_forall_eq_mul (chartLine_eq_mul x)
    (r' := fun a => if h : a = m then 1 else y (.inl ⟨a, h⟩)) fun a b => by
      rw [h]
      exact chartLine_eq_mul y a b
  ext (a | a)
  · simpa [a.2] using congrFun h' a
  · simpa [a.2, chartLine, vecMulVec_apply] using congrFun (congrFun h m) a

/-- The lines in the chart are those of which all rows are multiples of the row `m`. -/
theorem IsLine.eq_chartLine (hf : IsLine f) (h : ∀ a b, f a b = r a * f m b) :
    f = chartLine m (Sum.elim (fun a => r a) fun a => f m a) := by
  have h₁ : r m = 1 := by
    rw [← mul_one (r m), ← hf.sum_mul_eq_one h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by
      conv_rhs => rw [h m b]
      ring
  have h₂ := hf.sum_mul_eq_one h
  rw [Fintype.sum_eq_add_sum_subtype_ne _ m, h₁, one_mul] at h₂
  ext a b
  rw [h, chartLine, vecMulVec_apply]
  congr 1
  · split_ifs with ha
    · rw [ha, h₁]
    · rfl
  · split_ifs with hb
    · rw [hb, ← h₂]
      simp
    · rfl

end Algebra

variable {S Z T : Scheme.{u}} {ι : Type} [Fintype ι]

/-- The line `F` on `Z` is universal among the lines on schemes over `S`. -/
structure IsUniversalLine (z : Z ⟶ S) (F : Matrix ι ι Γ(Z, ⊤)) : Prop where
  isLine : IsLine F
  existsUnique ⦃T : Scheme.{u}⦄ (t : T ⟶ S) {f : Matrix ι ι Γ(T, ⊤)} :
    IsLine f → ∃! g : T ⟶ Z, g ≫ z = t ∧ F.map g.appTop.hom = f

variable (ι) in
/-- The scheme of lines. -/
theorem exists_isUniversalLine (S : Scheme.{u}) [IsAffine S] :
    ∃ (Z : Scheme.{u}) (z : Z ⟶ S) (F : Matrix ι ι Γ(Z, ⊤)), IsAffineHom z ∧
      LocallyOfFiniteType z ∧ IsUniversalLine z F := by
  obtain ⟨Z, i, v, hi, hv, hZ⟩ := exists_universal_solution (X := S) (σ := ι × ι)
    (P := fun _ _ _ v => IsLine (.of fun a b => v (a, b)))
    (isClosedCondition_isLine (R := Γ(𝔸(ULift.{u} (ι × ι); S), ⊤))
      (.of fun a b => AffineSpace.coord S ⟨a, b⟩))
  refine ⟨Z, i ≫ 𝔸(ULift.{u} (ι × ι); S) ↘ S, .of fun a b => v (a, b), inferInstance,
    inferInstance, hv, fun T t f hf => ?_⟩
  obtain ⟨y, hy, hy'⟩ := hZ t (fun p => f p.1 p.2) hf
  exact ⟨y, ⟨hy.1, Matrix.ext fun a b => hy.2 (a, b)⟩,
    fun y' h => hy' y' ⟨h.1, fun p => congrFun (congrFun h.2 p.1) p.2⟩⟩

/-- If the functions `y a` generate the unit ideal, they have no common zero. -/
theorem exists_mem_basicOpen_of_sum_mul_eq_one {x y : ι → Γ(T, ⊤)} (h : ∑ a, x a * y a = 1)
    (t : T) : ∃ a, t ∈ T.basicOpen (y a) := by
  by_contra! h'
  have h₁ := congrArg (T.presheaf.germ ⊤ t trivial).hom h
  rw [map_sum, map_one] at h₁
  refine (IsLocalRing.maximalIdeal.isMaximal (T.presheaf.stalk t)).ne_top
    ((Ideal.eq_top_iff_one _).2 (h₁ ▸ sum_mem fun a _ => ?_))
  rw [map_mul]
  exact Ideal.mul_mem_left _ _ fun hu => h' a ((Scheme.mem_basicOpen_top ..).2 hu)

variable {z : Z ⟶ S} {F : Matrix ι ι Γ(Z, ⊤)}

/-- The open subscheme where one of the rows of `F` with numbers in `t` does not vanish. -/
def rowOpens (F : Matrix ι ι Γ(Z, ⊤)) (t : Finset ι) : Z.Opens :=
  ⨆ a ∈ t, ⨆ b, Z.basicOpen (F a b)

omit [Fintype ι] in
/-- The points where one of the rows does not vanish. -/
theorem mem_rowOpens {t : Finset ι} {x : Z} :
    x ∈ rowOpens F t ↔ ∃ a ∈ t, ∃ b, x ∈ Z.basicOpen (F a b) := by
  simp only [rowOpens, TopologicalSpace.Opens.mem_iSup, exists_prop]

/-- The part of the scheme of lines where the row `m` does not vanish is an affine space. The first
half of the coordinates are the quotients of the rows by the row `m`. -/
theorem IsUniversalLine.exists_chart (hF : IsUniversalLine z F) (m : ι) :
    ∃ (φ : 𝔸(ULift.{u} ({a // a ≠ m} ⊕ {a // a ≠ m}); S) ⟶ Z) (r : ι → Γ(𝔸(_; S), ⊤)),
      IsOpenImmersion φ ∧ φ ≫ z = 𝔸(_; S) ↘ S ∧
      (∀ x, x ∈ Set.range φ ↔ ∃ b, x ∈ Z.basicOpen (F m b)) ∧
      (∀ a (ha : a ≠ m), r a = AffineSpace.coord S ⟨.inl ⟨a, ha⟩⟩) ∧
      ∀ a b, F.map φ.appTop.hom a b = r a * F.map φ.appTop.hom m b := by
  classical
  let J := ULift.{u} ({a // a ≠ m} ⊕ {a // a ≠ m})
  let x (j : {a // a ≠ m} ⊕ {a // a ≠ m}) : Γ(𝔸(J; S), ⊤) := AffineSpace.coord S ⟨j⟩
  obtain ⟨φ, ⟨hφ, hφ'⟩, -⟩ := hF.existsUnique (𝔸(J; S) ↘ S) (isLine_chartLine x)
  have hl {T : Scheme.{u}} (l : T ⟶ 𝔸(J; S)) :
      F.map (l ≫ φ).appTop.hom = chartLine m (l.appTop.hom ∘ x) := by
    rw [← map_chartLine, ← hφ']
    rfl
  have hmono : Mono φ := ⟨fun l l' h => by
    have := congrFun (chartLine_injective ((hl l).symm.trans ((congrArg (fun t => F.map
      (Scheme.Hom.appTop t).hom) h).trans (hl l'))))
    refine AffineSpace.hom_ext ?_ fun j => this j.down
    rw [← hφ, reassoc_of% h]⟩
  have hlift {T : Scheme.{u}} (t : T ⟶ Z) {b : ι} (h : ∀ s, t s ∈ Z.basicOpen (F m b)) :
      ∃ l, l ≫ φ = t := by
    have ht := hF.isLine.map t.appTop.hom
    obtain ⟨r, hr⟩ := ht.hasRankLEOne.exists_eq_mul (m := m)
      (isUnit_appTop_of_forall_mem_basicOpen t h)
    let v (j : J) : Γ(T, ⊤) := Sum.elim (fun a : {a // a ≠ m} => r a)
      (fun a : {a // a ≠ m} => F.map t.appTop.hom m a) j.down
    let l := AffineSpace.homOfVector (t ≫ z) v
    refine ⟨l, (hF.existsUnique (t ≫ z) ht).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩⟩
    · rw [Category.assoc, hφ, AffineSpace.homOfVector_over]
    · refine (hl l).trans ((congrArg _ (funext fun j => ?_)).trans (ht.eq_chartLine hr).symm)
      exact AffineSpace.homOfVector_appTop_coord (t ≫ z) v ⟨j⟩
  have hr (a b : ι) := (congrFun (congrFun hφ' a) b).trans ((chartLine_eq_mul x a b).trans
    (congrArg _ (congrFun (congrFun hφ' m) b).symm))
  have hcover (p : 𝔸(J; S)) : ∃ b, φ p ∈ Z.basicOpen (F m b) := by
    obtain ⟨b, hb⟩ := exists_mem_basicOpen_of_sum_mul_eq_one
      ((hF.isLine.map φ.appTop.hom).sum_mul_eq_one hr) p
    refine ⟨b, ?_⟩
    rwa [map_apply, ← Scheme.preimage_basicOpen_top] at hb
  have hopen (b : ι) := isOpenImmersion_preimage_ι_comp φ (Z.basicOpen (F m b)) fun T t ht =>
    let ⟨l, hl⟩ := hlift t ht
    ⟨l, hl, fun l' h => (cancel_mono φ).1 (h.trans hl.symm)⟩
  have : IsZariskiLocalAtSource @Etale.{u} := HasRingHomProperty.instIsZariskiLocalAtSource
  have : Etale φ := (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Etale)
    (fun b => φ ⁻¹ᵁ Z.basicOpen (F m b)) (top_unique fun p _ =>
      TopologicalSpace.Opens.mem_iSup.2 (hcover p))).2 fun b => inferInstance
  refine ⟨φ, _, .of_flat_of_mono φ, hφ, fun p => ⟨?_, ?_⟩, fun a ha => dif_neg ha, hr⟩
  · rintro ⟨p, rfl⟩
    exact hcover p
  · rintro ⟨b, hb⟩
    obtain ⟨l, hl⟩ := hlift (Z.basicOpen (F m b)).ι fun s => s.2
    exact ⟨l ⟨p, hb⟩, congr($hl ⟨p, hb⟩)⟩

end ComparisonTheorems.GeometricCanonicalBasis
