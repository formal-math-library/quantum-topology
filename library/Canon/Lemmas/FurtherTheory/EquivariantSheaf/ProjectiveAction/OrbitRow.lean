/-
The homogeneous coordinates of the orbits of the points of a chart.
-/
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.ProjectiveAction.LaurentRows
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.ProjectiveAction.Weights
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.StableCover.Diagram

/-!
# The homogeneous coordinates of the orbits of the points of a chart

Let the multiplicative group act on a projective scheme with charts whose functions are integrally
closed domains.  The orbits of the points of a chart have homogeneous coordinates that are Laurent
polynomials over the functions on the chart.  Normalised ones are unique, and their coefficients are
semi-invariant.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.IsOrbitRow`: the normalised coordinates.
* `FurtherTheory.EquivariantSheaf.exists_isOrbitRow`: their existence.
* `FurtherTheory.EquivariantSheaf.IsOrbitRow.coeff_smul`: their coefficients are semi-invariant.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  LaurentCoaction SmoothLifting

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {Y : Over (Spec (.of ℂ))} {D : ProjectiveChartData Y.hom} {j l : D.index}

/-- Two charts meet in an affine open. -/
theorem isAffineOpen_chart_inf (D : ProjectiveChartData Y.hom) (j l : D.index) :
    IsAffineOpen (D.chart j ⊓ D.chart l) :=
  D.basicOpen_ratio j l ▸ (D.isAffineOpen_chart j).basicOpen _

/-- Functions on an integral chart are determined by their values where it meets another chart. -/
theorem injective_res_of_le [IsDomain Γ(Y.left, D.chart j)] {V : Y.left.Opens} (hV : V ≤ D.chart j)
    (h : V = D.chart j ⊓ D.chart l) (hne : V ≠ ⊥) :
    IsDomain Γ(Y.left, V) ∧ Function.Injective (res Y.hom hV) := by
  let := (Y.left.presheaf.map (homOfLE hV).op).hom.toAlgebra
  have h1 := (D.isAffineOpen_chart j).isLocalization_of_eq_basicOpen (D.ratio j l) (homOfLE hV)
    (h.trans (D.basicOpen_ratio j l).symm)
  have h2 : D.ratio j l ≠ 0 := fun h0 => hne (by
    rw [h, ← D.basicOpen_ratio, h0, Scheme.basicOpen_zero])
  have h3 := powers_le_nonZeroDivisors_of_noZeroDivisors h2
  exact ⟨IsLocalization.isDomain_of_le_nonZeroDivisors _ h3,
    show Function.Injective (algebraMap Γ(Y.left, D.chart j) Γ(Y.left, V)) from
      IsLocalization.injective _ h3⟩

variable (j l) in
/-- The ratio of the coordinates of two charts is invertible where they meet. -/
theorem isUnit_res_ratio : IsUnit (res Y.hom (inf_le_left : D.chart j ⊓ D.chart l ≤ _)
    (D.ratio j l)) := by
  let := (Y.left.presheaf.map (homOfLE (inf_le_left : D.chart j ⊓ D.chart l ≤ _)).op).hom.toAlgebra
  have := (D.isAffineOpen_chart j).isLocalization_of_eq_basicOpen (D.ratio j l)
    (homOfLE (inf_le_left : D.chart j ⊓ D.chart l ≤ _)) (D.basicOpen_ratio j l).symm
  exact IsLocalization.Away.algebraMap_isUnit (S := Γ(Y.left, D.chart j ⊓ D.chart l)) (D.ratio j l)

/-- A point in an affine open is given by its functions. -/
theorem exists_specOver_comp {R : Type} [CommRing R] [Algebra ℂ R] {U : Y.left.Opens}
    (hU : IsAffineOpen U) (x : (Spec (.of R)).asOver (Spec (.of ℂ)) ⟶ Y) (h : ⊤ ≤ x.left ⁻¹ᵁ U) :
    ∃ f : Functions Y.hom U →ₐ[ℂ] R, specOver f ≫ affineOver hU = x := by
  have h1 : Set.range x.left ⊆ Set.range (affineOver hU).left := by
    rintro _ ⟨y, rfl⟩
    exact hU.range_fromSpec.ge (h trivial)
  exact ⟨algebraHom (openLift (affineOver hU) x h1), by rw [specOver_algebraHom, openLift_comp]⟩

/-- The value at one followed by a map. -/
theorem laurentValue_one {A R : Type} [CommRing A] [Algebra ℂ A] [CommRing R] [Algebra ℂ R]
    (f : A →ₐ[ℂ] R) (q : A[T;T⁻¹]) : laurentValue f 1 q = f (valueOne A q) := by
  induction q using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | C_mul_T n a =>
    refine (eval₂_C_mul_T _ _ a n).trans (Eq.trans ?_ (congrArg f (eval₂_C_mul_T _ _ a n)).symm)
    rw [one_zpow, one_zpow, Units.val_one, Units.val_one, mul_one, mul_one]
    rfl

variable [ModObj multiplicativeGroup Y]

/-- The functions on a chart. -/
abbrev ChartRing (D : ProjectiveChartData Y.hom) (j : D.index) : Type :=
  Functions Y.hom (D.chart j)

/-- The homogeneous coordinates of the orbits of the points of a chart, normalised and equal to the
ratios of the chart at one. -/
structure IsOrbitRow (D : ProjectiveChartData Y.hom) (j : D.index)
    (p : D.index → (ChartRing D j)[T;T⁻¹]) : Prop where
  /-- They are coordinates of the orbit of the tautological point of the chart. -/
  hasCoordinates : D.HasCoordinates (R := (ChartRing D j)[T;T⁻¹])
    (orbitPoint (affineOver (D.isAffineOpen_chart j))).left p
  /-- The values at one are the ratios. -/
  valueOne (k : D.index) : valueOne (ChartRing D j) (p k) = D.ratio j k
  /-- The least weight is zero. -/
  isNormalised : IsNormalised p

/-- A chart with an integrally closed domain of functions has such coordinates. -/
theorem exists_isOrbitRow (j : D.index) [IsDomain Γ(Y.left, D.chart j)]
    [IsIntegrallyClosed Γ(Y.left, D.chart j)] : ∃ p, IsOrbitRow D j p := by
  have h0 : IsDomain (ChartRing D j) := inferInstanceAs (IsDomain Γ(Y.left, D.chart j))
  have : IsIntegrallyClosed (ChartRing D j) :=
    inferInstanceAs (IsIntegrallyClosed Γ(Y.left, D.chart j))
  let U := D.isAffineOpen_chart j
  have h : ⊤ ≤ U.fromSpec ⁻¹ᵁ D.chart j := U.fromSpec_preimage_self.ge
  obtain ⟨p, hp, hp1⟩ := exists_hasCoordinates_orbitPoint D (affineOver U) h
  have h1 (k : D.index) : valueOne (ChartRing D j) (p k) = D.ratio j k :=
    (hp1 k).trans (valueAt_fromSpec U h _)
  obtain ⟨m, hm⟩ := exists_isNormalised (p := p) fun h2 => by
    have h3 := h1 j
    rw [h2, D.ratio_self] at h3
    exact (zero_ne_one (α := ChartRing D j)) ((map_zero _).symm.trans h3)
  refine ⟨fun k => T m * p k, hp.mul_left (isUnit_T m), fun k => ?_, hm⟩
  have h4 : valueOne (ChartRing D j) (T m) = 1 := (eval₂_T _ _ m).trans (by
    rw [one_zpow, Units.val_one])
  rw [map_mul, h1, h4]
  exact one_mul _

/-- The weights on two charts agree. -/
theorem IsOrbitRow.shift_eq_zero [IsDomain Γ(Y.left, D.chart j)] [IsDomain Γ(Y.left, D.chart l)]
    {p : D.index → (ChartRing D j)[T;T⁻¹]} {q : D.index → (ChartRing D l)[T;T⁻¹]}
    (hp : IsOrbitRow D j p) (hq : IsOrbitRow D l q) (hne : D.chart j ⊓ D.chart l ≠ ⊥)
    {e : Functions Y.hom (D.chart j ⊓ D.chart l)} (he : IsUnit e) {m : ℤ}
    (h : ∀ k d, res Y.hom inf_le_right ((q k).coeff (d + m)) =
      e * res Y.hom inf_le_left ((p k).coeff d)) : m = 0 := by
  obtain ⟨h0, h1⟩ := injective_res_of_le (inf_le_left : D.chart j ⊓ D.chart l ≤ _) rfl hne
  obtain ⟨-, h2⟩ := injective_res_of_le (inf_le_right : D.chart j ⊓ D.chart l ≤ _)
    (inf_comm _ _) hne
  have : IsDomain (Functions Y.hom (D.chart j ⊓ D.chart l)) := h0
  refine (hp.isNormalised.map (f := (res Y.hom inf_le_left).toRingHom) h1).eq_zero_of_coeff_add
    (hq.isNormalised.map (f := (res Y.hom inf_le_right).toRingHom) h2) he.ne_zero fun k d => ?_
  rw [coeff_eval₂_C_comp, coeff_eval₂_C_comp]
  exact h k d

/-- **The coefficients of the coordinates of the orbits are semi-invariant.** -/
theorem IsOrbitRow.coeff_smul [IsDomain Γ(Y.left, D.chart j)] [IsDomain Γ(Y.left, D.chart l)]
    {p : D.index → (ChartRing D j)[T;T⁻¹]} {q : D.index → (ChartRing D l)[T;T⁻¹]}
    (hp : IsOrbitRow D j p) (hq : IsOrbitRow D l q) {K : Type} [Field K] [Algebra ℂ K]
    {f : ChartRing D j →ₐ[ℂ] K} {g : ChartRing D l →ₐ[ℂ] K} {t : Kˣ}
    (h : specOver (unitPoint t) • (specOver f ≫ affineOver (D.isAffineOpen_chart j)) =
      specOver g ≫ affineOver (D.isAffineOpen_chart l)) :
    ∃ e : Kˣ, ∀ k d, g ((q k).coeff d) = e * ((t ^ d : Kˣ) * f ((p k).coeff d)) := by
  have : IsDomain (ChartRing D j) := inferInstanceAs (IsDomain Γ(Y.left, D.chart j))
  let F : (ChartRing D j)[T;T⁻¹] →ₐ[ℂ] K := laurentValue f t
  have hF : specOver F ≫ orbitPoint (affineOver (D.isAffineOpen_chart j)) =
      specOver g ≫ affineOver (D.isAffineOpen_chart l) :=
    (specOver_laurentValue_comp_orbitPoint f t _).trans h
  have h1 : F (p l) ≠ 0 := by
    refine (hp.hasCoordinates.comp F.toRingHom).ne_zero ?_
    have h2 : Spec.map (CommRingCat.ofHom F.toRingHom) ≫
        (orbitPoint (affineOver (D.isAffineOpen_chart j))).left =
          (specOver g ≫ affineOver (D.isAffineOpen_chart l)).left := congrArg (fun x => x.left) hF
    rw [h2]
    exact fun y _ => (D.isAffineOpen_chart l).range_fromSpec.le ⟨_, rfl⟩
  have h2 : p l ≠ 0 := fun h0 => h1 (by rw [h0, map_zero])
  -- the universal point of the orbits that lies in the second chart
  let B := Localization.Away (p l)
  have hB : IsDomain B := IsLocalization.isDomain_of_le_nonZeroDivisors _
    (powers_le_nonZeroDivisors_of_noZeroDivisors h2)
  let φ : (ChartRing D j)[T;T⁻¹] →ₐ[ℂ] B := IsScalarTower.toAlgHom ℂ _ B
  obtain ⟨g', hg'⟩ := exists_specOver_comp (D.isAffineOpen_chart l)
    (specOver φ ≫ orbitPoint (affineOver (D.isAffineOpen_chart j)))
    ((hp.hasCoordinates.comp φ.toRingHom).top_le_preimage
      (IsLocalization.Away.algebraMap_isUnit (p l)))
  obtain ⟨e, m, he⟩ := exists_coeff_eq hp.hasCoordinates hq.hasCoordinates
    ((specOver_comp_orbitPoint φ _).symm.trans hg'.symm)
  have key (S : Type) [CommRing S] [Algebra ℂ S] (f₀ : ChartRing D j →ₐ[ℂ] S)
      (g₀ : ChartRing D l →ₐ[ℂ] S) (t₀ : Sˣ) (hu : IsUnit (laurentValue f₀ t₀ (p l)))
      (h₀ : specOver (unitPoint t₀) • (specOver f₀ ≫ affineOver (D.isAffineOpen_chart j)) =
        specOver g₀ ≫ affineOver (D.isAffineOpen_chart l)) : ∃ e₀ : Sˣ, ∀ k d,
      g₀ ((q k).coeff (d + m)) = e₀ * ((t₀ ^ d : Sˣ) * f₀ ((p k).coeff d)) := by
    let H : B →ₐ[ℂ] S := IsLocalization.liftAlgHom (M := Submonoid.powers (p l))
      (f := laurentValue f₀ t₀) (by
        rintro ⟨_, n, rfl⟩
        exact (map_pow (laurentValue f₀ t₀) (p l) n).symm ▸ hu.pow n)
    have hH (a) : H (φ a) = laurentValue f₀ t₀ a := IsLocalization.lift_eq _ a
    have h3 : H.comp g' = g₀ := by
      refine specOver_injective ((cancel_mono (affineOver (D.isAffineOpen_chart l))).1 ?_)
      have h4 : H.comp φ = laurentValue f₀ t₀ := AlgHom.ext hH
      rw [specOver_comp, Category.assoc, hg', ← Category.assoc, ← specOver_comp, h4,
        specOver_laurentValue_comp_orbitPoint, h₀]
    have h4 : Units.map (H : B →* S) (Units.map (φ : _ →* B) (unitT (ChartRing D j))) = t₀ :=
      (Units.ext (hH _)).trans (map_laurentValue_unitT f₀ t₀)
    refine ⟨Units.map (H : B →* S) e, fun k d => ?_⟩
    rw [← h3, ← h4, ← map_zpow]
    refine (congrArg H (he k d)).trans ((map_mul H _ _).trans (congrArg (H e * ·)
      ((map_mul H _ _).trans (congrArg (_ * ·) ?_))))
    exact (hH _).trans (eval₂_C _ _ _)
  -- the two charts meet
  have hne : D.chart j ⊓ D.chart l ≠ ⊥ := fun h0 => by
    let E := FractionRing (ChartRing D j)[T;T⁻¹]
    let ψ := algebraMap (ChartRing D j)[T;T⁻¹] E
    have hψ (a) (ha : a ≠ 0) : ψ a ≠ 0 := fun h3 =>
      ha (IsFractionRing.injective _ E (h3.trans (map_zero ψ).symm))
    have h3 : p j ≠ 0 := fun h4 => by
      have h5 := hp.valueOne j
      rw [h4, D.ratio_self] at h5
      exact (zero_ne_one (α := ChartRing D j)) ((map_zero _).symm.trans h5)
    obtain ⟨h4, -⟩ := hp.hasCoordinates.2 E ψ j (hψ _ h3)
    obtain ⟨h5, -⟩ := hp.hasCoordinates.2 E ψ l (hψ _ h2)
    have h6 := h0.le ⟨h4 (x := IsLocalRing.closedPoint E) trivial, h5 trivial⟩
    exact h6
  have hV := isAffineOpen_chart_inf D j l
  have hm : m = 0 := by
    obtain ⟨e₀, he₀⟩ := key _ (res Y.hom (inf_le_left : D.chart j ⊓ D.chart l ≤ _))
      (res Y.hom inf_le_right) 1 (by
        rw [laurentValue_one, hp.valueOne]
        exact isUnit_res_ratio j l) (by
        rw [specOver_unitPoint_one, one_smul, specOver_res_affineOver _ hV,
          specOver_res_affineOver _ hV])
    refine hp.shift_eq_zero hq hne e₀.isUnit fun k d => (he₀ k d).trans ?_
    rw [one_zpow, Units.val_one, one_mul]
  obtain ⟨e₀, he₀⟩ := key K f g t (IsUnit.mk0 _ h1) h
  exact ⟨e₀, fun k d => by rw [← he₀, hm, add_zero]⟩

end FurtherTheory.EquivariantSheaf
