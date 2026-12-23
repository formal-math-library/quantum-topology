/-
Sections of torsors on smooth affine curves near the zeros of a function.
-/
import Canon.Lemmas.FurtherProofs.LoopAtlas.SectionOfAway

/-!
# Sections near the zeros of a function

A torsor under a split reductive group on a smooth affine curve `Spec A` with a section where
`b ≠ 0` has sections over the formal discs at the zeros of `b`.  The loops between them are products
of root elements times torus loops.  A product of root elements over `A[1/b]` approximates the first
factor, and functions with a simple zero at one of the discs give a torus point with the zeros and
poles of the second.

## Main results

* `exists_isCoprime_dvd_mul`: functions with a simple zero at one of the discs.
* `HopfAlgebra.CellDatum.exists_mul_tor`: a loop is a product of root elements times a torus loop.
* `HopfAlgebra.CellDatum.exists_section_near`: **a section where `b ≠ 0` gives one near the zeros of
  `b`.**
-/

open AlgebraicGeometry (LoopGroup ArcGroup)
open LaurentSeries
open scoped PowerSeries

universe u

namespace LaurentSeries

variable {k : Type*} [Field k]

/-- Invertible power series have order zero. -/
theorem order_ofPowerSeriesAlgHom_of_isUnit {p : k⟦X⟧} (hp : IsUnit p) :
    (ofPowerSeriesAlgHom k k p).order = 0 := by
  obtain ⟨u, rfl⟩ := hp
  have h (u : k⟦X⟧ˣ) : ofPowerSeriesAlgHom k k u ≠ 0 := (u.isUnit.map _).ne_zero
  have h' (u : k⟦X⟧ˣ) : 0 ≤ (ofPowerSeriesAlgHom k k u).order :=
    (HahnSeries.le_order_iff_forall (h u)).2 (mem_degreeGE_zero_iff.2 ⟨u, rfl⟩)
  have h₁ := HahnSeries.order_mul (h u) (h u⁻¹)
  rw [← map_mul, Units.mul_inv, map_one, HahnSeries.order_one] at h₁
  have := h' u
  have := h' u⁻¹
  omega

/-- A uniformiser has order one. -/
theorem order_ofPowerSeriesAlgHom_of_associated {p : k⟦X⟧} (hp : Associated p PowerSeries.X) :
    (ofPowerSeriesAlgHom k k p).order = 1 := by
  obtain ⟨u, rfl⟩ := hp.symm
  have hX : ofPowerSeriesAlgHom k k PowerSeries.X = HahnSeries.single 1 1 :=
    HahnSeries.ofPowerSeries_X
  rw [map_mul, hX, HahnSeries.order_mul (by simp) (u.isUnit.map _).ne_zero,
    order_ofPowerSeriesAlgHom_of_isUnit u.isUnit, HahnSeries.order_single one_ne_zero, add_zero]

end LaurentSeries

/-- Functions with a simple zero at one of finitely many discs and no zeros at the others, which
divide `b` up to a function coprime to `b`. -/
theorem exists_isCoprime_dvd_mul {k A S : Type*} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Finite S] {b : A} {φ : S → (A →ₐ[k] k⟦X⟧)} (hb : ∀ v, φ v b ≠ 0)
    (hX : ∀ v, PowerSeries.X ∣ φ v b)
    (hφ : ∀ (f : S → k⟦X⟧) (n : ℕ), ∃ a, ∀ v, PowerSeries.X ^ n ∣ φ v a - f v)
    (hdvd : ∀ (a : A) (n : ℕ), (∀ v, φ v b ^ n ∣ φ v a) → b ^ n ∣ a) :
    ∃ (h : A) (a : S → A), h ≠ 0 ∧ IsCoprime b h ∧ ∀ v, a v ∣ b * h ∧
      Associated (φ v (a v)) PowerSeries.X ∧ ∀ w ≠ v, IsUnit (φ w (a v)) := by
  classical
  have := Fintype.ofFinite S
  choose n hn using fun v ↦ IsDiscreteValuationRing.associated_pow_irreducible
    (pow_ne_zero 2 (hb v)) PowerSeries.X_irreducible
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  have key (v : S) : ∃ a d : A, a ∣ b * (1 + b * d) ∧ ∀ w,
      Associated (φ w a) (if w = v then PowerSeries.X else 1) := by
    obtain ⟨a, ha⟩ := hφ (fun w ↦ if w = v then PowerSeries.X else 1) 2
    have ha' (w : S) : Associated (φ w a) (if w = v then PowerSeries.X else 1) := by
      obtain ⟨r, hr⟩ := ha w
      have hu (r : k⟦X⟧) : IsUnit (1 + PowerSeries.X * r) := by
        simp [PowerSeries.isUnit_iff_constantCoeff]
      rw [sub_eq_iff_eq_add'] at hr
      split_ifs at hr ⊢ with hw
      · rw [hr, pow_two, mul_assoc, ← mul_one_add]
        exact (associated_mul_unit_left _ _ (hu r))
      · rw [hr, pow_two, mul_assoc]
        exact associated_one_iff_isUnit.2 (hu _)
    have hab (w : S) : φ w a ∣ φ w b := (ha' w).dvd.trans (by
      split_ifs
      exacts [hX w, one_dvd _])
    choose q hq using hab
    obtain ⟨c, hc⟩ := hφ q N
    obtain ⟨d, hd⟩ := hdvd (a * c - b) 2 fun w ↦ by
      rw [map_sub, map_mul, hq w, ← mul_sub, ← hq w]
      exact ((hn w).dvd.trans (pow_dvd_pow _ (hN ⟨w, rfl⟩))).trans ((hc w).mul_left _)
    exact ⟨a, d, ⟨c, by linear_combination -hd⟩, ha'⟩
  choose a d hd ha using key
  refine ⟨∏ v, (1 + b * d v), a, ?_, IsCoprime.prod_right fun v _ ↦
    isCoprime_one_right.add_mul_left_right _, fun v ↦ ⟨(hd v).trans (mul_dvd_mul_left _
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ v))), by simpa using ha v v, fun w hw ↦ ?_⟩⟩
  · exact Finset.prod_ne_zero_iff.2 fun v _ h ↦ PowerSeries.X_prime.not_isUnit
      (isUnit_of_dvd_unit (hX v) ((IsUnit.of_mul_eq_one (-d v) (by linear_combination -h)).map _))
  · simpa [hw] using ha v w

/-- A function without poles at the zeros of `b` is defined there: the expansions at these points
see divisibility by powers of `b`. -/
theorem exists_away_eq {k A S : Type*} [Field k] [CommRing A] [Algebra k A] {b h : A}
    {φ : S → (A →ₐ[k] k⟦X⟧)} (hdvd : ∀ (a : A) (n : ℕ), (∀ v, φ v b ^ n ∣ φ v a) → b ^ n ∣ a)
    {ψ : S → (Localization.Away (b * h) →ₐ[k] LaurentSeries k)}
    (hψ : ∀ v a, ψ v (algebraMap A _ a) = ofPowerSeriesAlgHom k k (φ v a))
    (i : Localization.Away h →ₐ[A] Localization.Away (b * h)) {z : Localization.Away (b * h)}
    (hz : ∀ v, ∃ p, ψ v z = ofPowerSeriesAlgHom k k p) : ∃ c, i c = z := by
  let B := Localization.Away (b * h)
  have hj : Function.Injective (ofPowerSeriesAlgHom k k) := HahnSeries.ofPowerSeries_injective
  choose p hp using hz
  obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj (b * h) z
  obtain ⟨d, rfl⟩ := hdvd c n fun v ↦ ⟨p v * φ v h ^ n, hj <| by
    rw [← hψ, ← hc, map_mul, map_pow, hψ, hp]
    simp only [map_mul, map_pow, mul_pow]
    ring⟩
  have hb : IsUnit (algebraMap A B b ^ n) :=
    (IsLocalization.Away.isUnit_of_dvd (b * h) (dvd_mul_right _ _)).pow n
  have hd : z * algebraMap A B h ^ n = algebraMap A B d := hb.mul_left_cancel (by
    rw [← map_pow, ← map_mul, ← hc, map_mul, mul_pow, map_pow]
    ring)
  refine ⟨algebraMap A _ d * IsLocalization.Away.invSelf h ^ n, ?_⟩
  rw [map_mul, i.commutes, ← hd, map_pow, mul_assoc, ← mul_pow, ← i.commutes, ← map_mul,
    IsLocalization.Away.mul_invSelf, map_one, one_pow, mul_one]

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- The torus normalises the group that the root elements generate. -/
theorem torusLoops_le_normalizer : D.torusLoops ≤
    Subgroup.normalizer (D.elementary (LaurentSeries k) : Set (LoopGroup k H k)) := by
  have h {t g : LoopGroup k H k} (ht : t ∈ D.torusLoops)
      (hg : g ∈ D.elementary (LaurentSeries k)) : t * g * t⁻¹ ∈ D.elementary (LaurentSeries k) := by
    obtain ⟨t, rfl⟩ := ht
    refine (Subgroup.closure_le ((D.elementary (LaurentSeries k)).comap
      (MulAut.conj (D.tor t)).toMonoidHom)).2 ?_ hg
    rintro _ ⟨i, r, rfl⟩
    change D.tor t * D.x i r * (D.tor t)⁻¹ ∈ D.elementary (LaurentSeries k)
    rw [D.tor_x]
    exact D.x_mem_elementary i _
  refine fun t ht g ↦ ⟨h ht, fun hg ↦ ?_⟩
  simpa [mul_assoc] using h (inv_mem ht) hg

/-- Every loop is a product of root elements times a loop in the torus. -/
theorem exists_mul_tor [Infinite k] (g : LoopGroup k H k) :
    ∃ e ∈ D.elementary (LaurentSeries k), ∃ t, e * D.tor t = g := by
  have hx (i : ι) (r) : D.x i r ∈ D.elementary (LaurentSeries k) ⊔ D.torusLoops :=
    Subgroup.mem_sup_left (D.x_mem_elementary i r)
  have ht (t) : D.tor t ∈ D.elementary (LaurentSeries k) ⊔ D.torusLoops :=
    Subgroup.mem_sup_right ⟨t, rfl⟩
  have hg : g ∈ D.elementary (LaurentSeries k) ⊔ D.torusLoops := by
    obtain ⟨t, a, t', a', h⟩ := D.exists_mul_constant_eq_cellPt g
    rw [← mul_inv_eq_iff_eq_mul.2 h.symm, map_cellPt]
    exact mul_mem (D.cellPt_mem _ (ht t') fun i ↦ hx i _)
      (inv_mem (D.cellPt_mem _ (ht _) fun i ↦ hx i _))
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left _ _
    D.torusLoops_le_normalizer] at hg
  obtain ⟨e, he, _, ⟨t, rfl⟩, h⟩ := hg
  exact ⟨e, he, t, h⟩

/-- Up to arcs, torus loops at finitely many discs come from a torus point over a ring that has for
each disc a unit with a simple zero there and no zeros or poles at the others. -/
theorem exists_inv_tor_mul_mem_range {B S : Type*} [CommRing B] [Algebra k B] [Finite S]
    (ψ : S → (B →ₐ[k] LaurentSeries k)) {α : S → Bˣ} (hα : ∀ v, (ψ v (α v)).order = 1)
    (hα' : ∀ v, ∀ w ≠ v, (ψ w (α v)).order = 0) (τ : S → (Multiplicative X →* LaurentSeries k)) :
    ∃ t, ∀ v, (D.tor (τ v))⁻¹ * pointsMap k H (ψ v) (D.tor t) ∈
      (ArcGroup.toLoopGroup k H k).range := by
  classical
  have := Fintype.ofFinite S
  let o : (LaurentSeries k)ˣ →* Multiplicative ℤ := .mk' (fun u ↦ .ofAdd u.val.order) fun u v ↦
    congrArg Multiplicative.ofAdd (HahnSeries.order_mul u.ne_zero v.ne_zero)
  let t : Multiplicative X →* Bˣ := ∏ v, (zpowersHom _ (α v)).comp (o.comp (τ v).toHomUnits)
  refine ⟨(Units.coeHom B).comp t, fun v ↦ D.torusArcs_le_range ⟨(Units.coeHom _).comp
    ((τ v).toHomUnits⁻¹ * (Units.map (ψ v : B →* _)).comp t), fun x ↦ ?_, ?_⟩⟩
  · have h (w : S) : o (Units.map (ψ v : B →* _) (α w)) = if v = w then .ofAdd 1 else 1 := by
      split_ifs with hw
      · exact congrArg Multiplicative.ofAdd (hw ▸ hα v)
      · exact congrArg Multiplicative.ofAdd (hα' w v hw)
    have h' : o ((τ v).toHomUnits⁻¹ x * Units.map (ψ v : B →* _) (t x)) = 1 := by
      simp [t, map_prod, h, ite_pow, ← ofAdd_zsmul]
    exact fun n hn ↦ HahnSeries.coeff_eq_zero_of_lt_order (hn.trans_eq h'.symm)
  · rw [map_tor, eq_inv_mul_iff_mul_eq, tor, tor, tor, ← torusPoint_mul]
    exact congrArg _ (MonoidHom.ext fun x ↦ Units.mul_inv_cancel_left ((τ v).toHomUnits x) _)


variable [IsAlgClosed k] [Algebra.Smooth k H] [Algebra.FiniteType k H] {A : Type u} [CommRing A]
  [Algebra k A] [IsDedekindDomain A] [Algebra.FiniteType k A]

/-- **A torsor of a split reductive group on a smooth affine curve with a section where `b ≠ 0` has
one near the zeros of `b`, too**, and they differ by root elements and a torus point. -/
theorem exists_section_near (T : AffineTorsor k H A) {b : A} (hb : b ≠ 0)
    (s : T.A →ₐ[A] Localization.Away b) :
    ∃ (h : A) (s' : T.A →ₐ[A] Localization.Away h), IsCoprime b h ∧
      ∀ {L : Type u} [CommRing L] [Algebra A L] [Algebra k L] [IsScalarTower k A L]
        (f : Localization.Away b →ₐ[A] L) (f' : Localization.Away h →ₐ[A] L),
        ∃ γ ∈ D.elementary L, ∃ t : Multiplicative X →* L,
          (f'.comp s').restrictScalars k = T.isAlgebraCoaction.act ((f.comp s).restrictScalars k)
            ((γ * D.tor t : Points k H L) : WithConv (H →ₐ[k] L)) := by
  obtain ⟨S, _, φ, hφb, hφX, hφ, hdvd⟩ := exists_discs (k := k) b hb
  obtain ⟨h, a, h0, hbh, ha⟩ := exists_isCoprime_dvd_mul hφb hφX hφ hdvd
  let hP := T.isAlgebraCoaction
  let j : k⟦X⟧ →ₐ[k] LaurentSeries k := ofPowerSeriesAlgHom k k
  have hj : Function.Injective j := HahnSeries.ofPowerSeries_injective
  let B := Localization.Away (b * h)
  -- The expansions of the functions with poles where `b` or `h` vanishes.
  have hB (v : S) : ∃ ψ : B →ₐ[k] LaurentSeries k, ∀ a, ψ (algebraMap A B a) = j (φ v a) := by
    have hv : j (φ v (b * h)) ≠ 0 := by
      rw [map_ne_zero_iff j hj, map_mul]
      exact mul_ne_zero (hφb v) fun hv ↦ PowerSeries.X_prime.not_isUnit (isUnit_of_dvd_unit (hφX v)
        (isCoprime_zero_right.1 (hv ▸ hbh.map (φ v).toRingHom)))
    exact ⟨IsLocalization.Away.liftAlgHom (b * h) (f := j.comp (φ v)) hv.isUnit,
      IsLocalization.Away.lift_eq (g := (j.comp (φ v)).toRingHom) (b * h) hv.isUnit⟩
  choose ψ hψ using hB
  let i : Localization.Away b →ₐ[A] B := IsLocalization.Away.liftAlgHom b (f := Algebra.ofId A B)
    (IsLocalization.Away.isUnit_of_dvd (b * h) (dvd_mul_right _ _))
  let i' : Localization.Away h →ₐ[A] B := IsLocalization.Away.liftAlgHom h (f := Algebra.ofId A B)
    (IsLocalization.Away.isUnit_of_dvd (b * h) (dvd_mul_left _ _))
  -- The loops from the given section to those over the discs, and a point that approximates them.
  choose g hg using fun v ↦ T.exists_loop (φ := φ v)
    (x := (ψ v).comp ((i.comp s).restrictScalars k))
    fun a ↦ (congrArg (ψ v) ((i.comp s).commutes a)).trans (hψ v a)
  choose e he τ hτ using fun v ↦ D.exists_mul_tor (g v)
  obtain ⟨γ, hγ, hγ'⟩ := D.exists_conj_approximation (fun v ↦ (ψ v).comp (i.restrictScalars k))
    (exists_away_sub_mem_degreeGE hφb hφX hφ fun v a ↦
      (congrArg (ψ v) (i.commutes a)).trans (hψ v a)) he fun v ↦ D.tor (τ v)
  choose α hα using fun v ↦ IsLocalization.Away.isUnit_of_dvd (S := B) (b * h) (ha v).1
  obtain ⟨t, ht⟩ := D.exists_inv_tor_mul_mem_range ψ (α := α)
    (fun v ↦ by
      rw [hα, hψ]
      exact order_ofPowerSeriesAlgHom_of_associated (ha v).2.1)
    (fun v w hw ↦ by
      rw [hα, hψ]
      exact order_ofPowerSeriesAlgHom_of_isUnit ((ha v).2.2 w hw)) τ
  let δ : Points k H B := pointsMap k H (i.restrictScalars k) γ * D.tor t
  -- The section moved by this point has no poles where `b` vanishes.
  let s₁ : T.A →ₐ[k] B := hP.act ((i.comp s).restrictScalars k) (δ : WithConv (H →ₐ[k] B))
  have hs₁ (v : S) : ∃ y, (ψ v).comp s₁ = j.comp y := by
    obtain ⟨κ, hκ⟩ := mul_mem (hγ' v) (ht v)
    obtain ⟨y, hy⟩ := hg v κ
    rw [show g v * ArcGroup.toLoopGroup k H k κ = pointsMap k H (ψ v) δ by
      rw [hκ, ← hτ]
      simp [δ, mul_assoc, pointsMap_pointsMap]] at hy
    exact ⟨y, (hP.comp_act (ψ v) _ _).trans hy⟩
  choose y hy using hs₁
  have hrange (z : T.A) : ∃ c, i' c = s₁ z :=
    exists_away_eq hdvd hψ i' fun v ↦ ⟨y v z, DFunLike.congr_fun (hy v) z⟩
  have hi' : Function.Injective i' := (IsLocalization.lift_injective_iff _).2 fun x y ↦ by
    rw [(IsLocalization.injective (Localization.Away h)
      (powers_le_nonZeroDivisors_of_noZeroDivisors h0)).eq_iff]
    exact (IsLocalization.injective B
      (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero hb h0))).eq_iff.symm
  let s₂ : T.A →ₐ[A] B := { s₁ with
    commutes' := fun a ↦ (hP.act_algebraMap T.isTorsor.isInvariantOver _ _ a).trans
      ((i.comp s).commutes a) }
  let s' : T.A →ₐ[A] Localization.Away h :=
    (AlgEquiv.ofInjective i' hi').symm.toAlgHom.comp (s₂.codRestrict i'.range hrange)
  have hs' : i'.comp s' = s₂ := AlgHom.ext fun z ↦ congrArg Subtype.val
    ((AlgEquiv.ofInjective i' hi').apply_symm_apply ⟨s₂ z, hrange z⟩)
  refine ⟨h, s', hbh, fun {L} _ _ _ _ f f' ↦ ?_⟩
  let F : B →ₐ[A] L := IsLocalization.Away.liftAlgHom (b * h) (f := Algebra.ofId A L) (by
    have h₁ := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away b) b).map f
    have h₂ := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away h) h).map f'
    rw [AlgHom.commutes] at h₁ h₂
    exact (map_mul (algebraMap A L) b h).symm ▸ h₁.mul h₂)
  have hf : f = F.comp i := (IsLocalization.algHom_subsingleton (.powers b)).elim _ _
  have hf' : f' = F.comp i' := (IsLocalization.algHom_subsingleton (.powers h)).elim _ _
  refine ⟨pointsMap k H (f.restrictScalars k) γ, D.pointsMap_mem_elementary _ hγ,
    (F.restrictScalars k : B →* L).comp t, ?_⟩
  rw [hf', AlgHom.comp_assoc, hs', hf, show pointsMap k H ((F.comp i).restrictScalars k) γ *
    D.tor ((F.restrictScalars k : B →* L).comp t) = pointsMap k H (F.restrictScalars k) δ by
      rw [map_mul, pointsMap_pointsMap, map_tor]; rfl]
  exact hP.comp_act (F.restrictScalars k) _ _

end HopfAlgebra.CellDatum
