/-
The dimension of the fibres of the Grothendieck–Springer map.
-/
import Canon.Lemmas.RingTheory.RegularLocal.DimensionFormula
import Canon.Lemmas.StatementNotions.GenusOne.ChartResidue
import Canon.Lemmas.StatementNotions.GenusOne.FlaggedClosure
import Canon.Lemmas.StatementNotions.GenusOne.LinearForms
import Canon.Lemmas.StatementNotions.GenusOne.TwoFlagsPoints
import Canon.Lemmas.StatementNotions.GenusOne.TwoPoints
import Canon.Lemmas.StatementNotions.SurfaceRelations.Dimension

/-!
# The fibres of the Grothendieck–Springer map

The points of a reductive group with a Borel subgroup that contains them form a scheme over the
group.  It is small: a fibre of dimension `e > 0` lies over a point of codimension at least
`2 e + 1`.  So `e + 1` linear forms in the homogeneous coordinates of the flags have no common zero
on the fibre.

## Main results

* `FurtherNotions.TorusCentre.ringKrullDim_quotient_le`: the dimension of the fibres.
* `FurtherNotions.TorusCentre.exists_linear_forms_of_borel`: linear forms without a common zero.
-/

noncomputable section

open HopfAlgebra Module StatementNotions.GenusOne StatementNotions.SurfaceRelations
open Multiplicative (ofAdd)

universe u

namespace FurtherNotions.TorusCentre

/-- A point of a torus with independent coordinates separates the characters. -/
theorem ne_of_range_torusDerivative_eq_top {k X E : Type*} [Field k] [AddCommGroup X]
    [Module.Free ℤ X] [Field E] [CharZero E] [Algebra k E] {t : Multiplicative X →* E}
    (h : LinearMap.range (torusDerivative (AddMonoidAlgebra.lift k E X t)) = ⊤) {γ δ : X}
    (hγ : γ ≠ δ) : t (ofAdd γ) ≠ t (ofAdd δ) := fun ht => by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : X →ₗ[ℤ] ℤ, ψ (γ - δ) ≠ 0 := by
    by_contra! H
    exact hγ (sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℤ _).1 H))
  obtain ⟨d, hd⟩ := LinearMap.range_eq_top.1 h ((Algebra.linearMap ℤ E).comp ψ)
  have h1 : t (ofAdd (γ - δ)) = 1 := by
    have h2 : t (ofAdd (γ - δ)) * t (ofAdd δ) = t (ofAdd δ) := by
      rw [← map_mul, ← ofAdd_add, sub_add_cancel, ht]
    exact (mul_eq_right₀ (IsUnit.map t (Group.isUnit _)).ne_zero).1 h2
  have h2 : torusDerivative (AddMonoidAlgebra.lift k E X t) d (γ - δ) = 0 := by
    refine mul_eq_zero_of_right _ ((congrArg d ?_).trans d.map_one_eq_zero)
    rw [AddMonoidAlgebra.lift_single, one_smul, h1]
  rw [hd] at h2
  exact hψ (Int.cast_eq_zero.1 h2)

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Finite ι] {D : CellDatum k H ι X Y}
  [D.P.IsReduced] {n : ℕ} (V : WeightRep D.torus n)
  (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤) (b : D.P.Base)
  {r : Y} (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r) {i₀ : Fin n} {J : Set (Fin n)}
  (hJ : ∀ i ∉ J, ∀ j ∈ J, V.c i j = 0) (h₀ : i₀ ∈ J)
  (hi₀ : ∀ i ∈ J, i ≠ i₀ → V.exps r i < V.exps r i₀)

include hJ h₀ hi₀ in
omit [Finite ι] [D.P.IsReduced] in
/-- A derivation that kills a point with independent eigenvalues keeps its highest line. -/
theorem eq_mul_of_torusDerivative_surjective {E : Type u} [Field E] [Algebra k E]
    [Module.Free ℤ X] {x g : Points k H E} {t : Multiplicative X →* E}
    (h : V.IsFlagged r (g⁻¹ * x * g) t)
    (ht : LinearMap.range (torusDerivative (AddMonoidAlgebra.lift k E X t)) = ⊤)
    {d : Derivation k E E} (hd : ∀ f, d (x.toAlgHom f) = 0) :
    ∃ a, ∀ i, d (V.mat g i i₀) = V.mat g i i₀ * a := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let L := V.mat g⁻¹ * (V.mat g).map d
  obtain ⟨Z, hZ, hZ1, hZt⟩ : ∃ Z : Matrix (Fin n) (Fin n) E, Z = V.mat (g⁻¹ * x * g) ∧
      (∀ i j, i ≠ j → V.exps r i ≤ V.exps r j → Z i j = 0) ∧ ∀ i, Z i i = t (ofAdd (V.χ i)) :=
    ⟨_, rfl, h.1, h.2⟩
  have hL : (V.mat g).map d = V.mat g * L := by
    rw [← mul_assoc, V.mat_mul_inv, one_mul]
  -- the derivative of `Z`
  have hdZ : Z * L = L * Z + Z.map d := by
    have h1 : V.mat x * V.mat g = V.mat g * Z := by
      rw [hZ, ← V.mat_mul, ← V.mat_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    have h2 := congrArg (fun M : Matrix (Fin n) (Fin n) E => M.map d) h1
    have hx : (V.mat x).map d = 0 := Matrix.ext fun i j => hd _
    simp only [map_mul_derivation, hx, zero_mul, zero_add, hL] at h2
    rw [← mul_assoc, h1, mul_assoc, mul_assoc, ← mul_add] at h2
    have h3 := congrArg (V.mat g⁻¹ * ·) h2
    simpa only [← mul_assoc, V.mat_inv_mul, one_mul] using h3
  have hJL (l : Fin n) (hl : l ∉ J) : L l i₀ = 0 := by
    refine (Matrix.mul_apply ..).trans (Finset.sum_eq_zero fun q _ => ?_)
    by_cases hq : q ∈ J
    · exact mul_eq_zero_of_left ((congrArg _ (hJ l hl q hq)).trans (map_zero (g⁻¹).toAlgHom)) _
    · exact mul_eq_zero_of_right _ ((congrArg d ((congrArg _ (hJ q hq i₀ h₀)).trans
        (map_zero g.toAlgHom))).trans (map_zero d))
  have h1 (l : Fin n) (hl : l ≠ i₀) : L l i₀ = 0 := by
    by_contra hl0
    obtain ⟨l, ⟨hl, hl0⟩, hmin⟩ := Set.exists_min_image {l | l ≠ i₀ ∧ L l i₀ ≠ 0} (V.exps r)
      (Set.toFinite _) ⟨l, hl, hl0⟩
    have hlJ : l ∈ J := by
      by_contra h
      exact hl0 (hJL l h)
    have hZ0 (m : Fin n) (hm : m ≠ i₀) : Z m i₀ = 0 := by
      by_cases h : m ∈ J
      · exact hZ1 m i₀ hm (hi₀ m h hm).le
      · exact (congrFun (congrFun hZ m) i₀).trans
          ((congrArg _ (hJ m h i₀ h₀)).trans (map_zero (g⁻¹ * x * g).toAlgHom))
    have h2 : (Z * L) l i₀ = Z l l * L l i₀ := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_single l (fun m _ hm => ?_) (by simp)
      by_cases h2 : V.exps r l ≤ V.exps r m
      · rw [hZ1 l m hm.symm h2, zero_mul]
      · by_cases h3 : m = i₀
        · exact absurd (h3 ▸ (hi₀ l hlJ hl).le) h2
        · have h4 : L m i₀ = 0 := by
            by_contra h4
            exact h2 (hmin m ⟨h3, h4⟩)
          rw [h4, mul_zero]
    have h3 : (L * Z) l i₀ = L l i₀ * Z i₀ i₀ := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_single i₀ (fun m _ hm => by rw [hZ0 m hm, mul_zero]) (by simp)
    have h4 := congrFun (congrFun hdZ l) i₀
    rw [Matrix.add_apply, h2, h3, Matrix.map_apply, hZ0 l hl, map_zero, add_zero, hZt, hZt,
      mul_comm] at h4
    refine ne_of_range_torusDerivative_eq_top ht (fun h5 => (hi₀ l hlJ hl).ne ?_)
      (mul_left_cancel₀ hl0 h4)
    exact congrArg (D.P.toLinearMap · r) h5
  refine ⟨L i₀ i₀, fun i => (congrFun (congrFun hL i) i₀).trans ?_⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single i₀ (fun l _ hl => by rw [h1 l hl, mul_zero]) (by simp)]

include hV hr hJ h₀ hi₀ in
/-- The dimension of a fibre, for the functions on a chart as an algebra over the field. -/
theorem ringKrullDim_quotient_le_of_adjoin [IsDomain H] [Module.Free ℤ X] [Module.Finite ℤ X]
    (hD : Function.Surjective D.torus) {K : Type u} [Field K] [Algebra k K] {g y : Points k H K}
    (hy : y ∈ D.borel b K) {i : Fin n} (hi : V.mat g i i₀ ≠ 0) {A : Subalgebra k K}
    [Algebra.FiniteType k A] (hA : ∀ f, (g * y * g⁻¹).toAlgHom f ∈ A)
    (hv : ∀ j, V.mat g j i₀ / V.mat g i i₀ ∈ A)
    (hgen : Algebra.adjoin k ((Set.range fun f => (⟨_, hA f⟩ : A)) ∪
      Set.range fun j => (⟨_, hv j⟩ : A)) = ⊤)
    {p : Ideal H} [p.IsPrime] (q : Ideal A) [q.IsPrime] (hq : ∀ f, ⟨_, hA f⟩ ∈ q ↔ f ∈ p) :
    ringKrullDim (A ⧸ q) ≤ ringKrullDim (H ⧸ p) + ((p.height.toNat - 1) / 2 : ℕ) := by
  have : Algebra.FiniteType k H :=
    ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, hV⟩⟩
  let w : H →ₐ[k] A := (g * y * g⁻¹).toAlgHom.codRestrict A hA
  have hwq : q.comap w = p := Ideal.ext hq
  let j : H ⧸ p →ₐ[k] A ⧸ q := Ideal.quotientMapₐ q w hwq.ge
  have hj : Function.Injective j := Ideal.quotientMap_injective' (H := hwq.ge) hwq.le
  obtain ⟨E, _, _, _, φ, φ', hφ, hdim, hE, hE'⟩ := exists_two_points j hj
  obtain ⟨s, -, hs⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := H ⧸ p)
  obtain ⟨m, -, hm⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := A ⧸ q)
  let u : A →ₐ[k] A ⧸ q := Ideal.Quotient.mkₐ k q
  have hflag (χ : A ⧸ q →ₐ[k] E) := exists_isFlagged_of_algHom hD V hV b hr hJ h₀ hi₀ hy hA hi hv
    (χ.comp u)
  obtain ⟨x₁, g₁, t₁, hx₁, ht₁, hg₁, hv₁, -⟩ := hflag φ
  obtain ⟨x₂, g₂, t₂, hx₂, ht₂, hg₂, hv₂, -⟩ := hflag φ'
  obtain rfl : x₂ = x₁ := Points.toAlgHom_injective (AlgHom.ext fun f => by
    rw [hx₁, hx₂]
    exact (hφ (Ideal.Quotient.mk p f)).symm)
  -- derivations that keep the line of the flag
  have hkill {χ : A ⧸ q →ₐ[k] E} {g' : Points k H E} {d : Derivation k E E}
      (hxd : ∀ f, d (χ (j f)) = 0) (hg' : V.mat g' i i₀ ≠ 0)
      (hv' : ∀ l, V.mat g' l i₀ = χ (u ⟨_, hv l⟩) * V.mat g' i i₀)
      (hd : ∀ l m, V.mat g' l i₀ * d (V.mat g' m i₀) = V.mat g' m i₀ * d (V.mat g' l i₀))
      (a : A ⧸ q) : d (χ a) = 0 := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine derivation_apply_eq_zero (χ.comp u) d hgen ?_ a
    rintro _ (⟨f, rfl⟩ | ⟨l, rfl⟩)
    · exact hxd (Ideal.Quotient.mk p f)
    · have h1 := hd i l
      rw [hv' l, d.leibniz, smul_eq_mul, smul_eq_mul] at h1
      have h2 : V.mat g' i i₀ * V.mat g' i i₀ * d (χ (u ⟨_, hv l⟩)) = 0 := by
        linear_combination h1
      exact (mul_eq_zero.1 h2).resolve_left (mul_self_ne_zero.2 hg')
  have hcount := finrank_derivation_add_finrank_le V hV hr hJ h₀ hi₀ ht₁ ht₂ fun d hd hd₁ hd₂ => by
    have hd' (f : H ⧸ p) : d (φ (j f)) = 0 := by
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
      rw [← hd f, hx₁]
      rfl
    exact hE d (hkill hd' hg₁ hv₁ hd₁) (hkill (fun f => hφ f ▸ hd' f) hg₂ hv₂ hd₂)
  -- the number of parameters of the torus
  have hX := ((Module.finBasis ℤ X).constr E (M' := E)).finrank_eq
  rw [finrank_fintype_fun_eq_card, Fintype.card_fin] at hX
  have : FiniteDimensional E (X →ₗ[ℤ] E) := ((Module.finBasis ℤ X).constr E).finiteDimensional
  have hrk := (LinearMap.range (torusDerivative (AddMonoidAlgebra.lift k E X t₁))).finrank_le
  rw [← hX] at hrk
  have hht := Algebra.FiniteType.height_add_ringKrullDim_quotient k p
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.1 (p.height_ne_top (Ideal.IsPrime.ne_top ‹_›))
  rw [hs, hm] at hdim
  rw [hs, ringKrullDim_eq_finrank_lieAlgebra k H, ← hh] at hht
  rw [hs, hm, ← hh, ENat.toNat_natCast]
  norm_cast at hdim hht ⊢
  obtain hrk | hrk := hrk.lt_or_eq
  · omega
  · have hms := hE' fun d hd a => by
      obtain ⟨c, hc⟩ := eq_mul_of_torusDerivative_surjective V hJ h₀ hi₀ ht₁
        (Submodule.eq_top_of_finrank_eq (hrk.trans hX)) (d := d) fun f => by
          rw [hx₁]
          exact hd (Ideal.Quotient.mk p f)
      exact hkill hd hg₁ hv₁ (fun l m => by rw [hc, hc, mul_left_comm]) a
    rw [hs, hm] at hms
    norm_cast at hms
    omega

include hV hr hJ h₀ hi₀ in
/-- **The fibres of the Grothendieck–Springer map** over a prime of height `h` have at most the
dimension `(h - 1) / 2`. -/
theorem ringKrullDim_quotient_le [IsDomain H] [Module.Free ℤ X] [Module.Finite ℤ X]
    (hD : Function.Surjective D.torus) {K : Type u} [Field K] [Algebra k K] {g y : Points k H K}
    (hy : y ∈ D.borel b K) [Algebra H K] [IsScalarTower k H K]
    (hx : ∀ f, algebraMap H K f = (g * y * g⁻¹).toAlgHom f) {i : Fin n} (hi : V.mat g i i₀ ≠ 0)
    {A : Subalgebra H K} (hA : A = Algebra.adjoin H (Set.range fun j => V.mat g j i₀ / V.mat g i i₀))
    {p : Ideal H} [p.IsPrime] (q : Ideal A) [q.IsPrime] (hq : q.comap (algebraMap H A) = p) :
    ringKrullDim (A ⧸ q) ≤ ringKrullDim (H ⧸ p) + ((p.height.toNat - 1) / 2 : ℕ) := by
  have hv (j : Fin n) : V.mat g j i₀ / V.mat g i i₀ ∈ A := hA ▸ Algebra.subset_adjoin ⟨j, rfl⟩
  have : Algebra.FiniteType k H :=
    ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, hV⟩⟩
  have : Algebra.FiniteType H A :=
    (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, hA.symm⟩)
  have : Algebra.FiniteType k A := .trans ‹_› ‹_›
  let B := A.restrictScalars k
  have hB (f : H) : (g * y * g⁻¹).toAlgHom f ∈ B := by
    rw [← hx]
    exact A.algebraMap_mem f
  have hgen : Algebra.adjoin k ((Set.range fun f => (⟨_, hB f⟩ : B)) ∪
      Set.range fun j => (⟨_, hv j⟩ : B)) = ⊤ := by
    let S := Algebra.adjoin k ((Set.range fun f => (⟨_, hB f⟩ : B)) ∪
      Set.range fun j => (⟨_, hv j⟩ : B))
    have hS (a : K) (ha : a ∈ Algebra.adjoin H (Set.range fun j => V.mat g j i₀ / V.mat g i i₀)) :
        ∃ h : a ∈ B, ⟨a, h⟩ ∈ S := by
      induction ha using Algebra.adjoin_induction with
      | mem a ha =>
        obtain ⟨j, rfl⟩ := ha
        exact ⟨hv j, Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)⟩
      | algebraMap f => exact hx f ▸ ⟨hB f, Algebra.subset_adjoin (Or.inl ⟨f, rfl⟩)⟩
      | add a c _ _ ha hc => exact ⟨add_mem ha.1 hc.1, add_mem ha.2 hc.2⟩
      | mul a c _ _ ha hc => exact ⟨mul_mem ha.1 hc.1, mul_mem ha.2 hc.2⟩
    exact top_unique fun a _ => (hS a (hA ▸ a.2)).2
  have : Algebra.FiniteType k B := ‹Algebra.FiniteType k A›
  let e : B ≃+* A :=
    { toFun := fun a => ⟨a.1, a.2⟩
      invFun := fun a => ⟨a.1, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have h := ringKrullDim_quotient_le_of_adjoin V hV b hr hJ h₀ hi₀ hD hy hi hB hv hgen (p := p)
    (q.comap e) fun f => by
      rw [← hq, Ideal.mem_comap, Ideal.mem_comap]
      exact iff_of_eq (congrArg (· ∈ q) (Subtype.ext (hx f).symm))
  refine (ringKrullDim_eq_of_ringEquiv (Ideal.quotientEquiv (q.comap e) q e ?_)).ge.trans h
  exact (Ideal.map_comap_of_surjective e e.surjective q).symm

include hV hr hJ h₀ hi₀ in
/-- **Few linear forms without a common zero**: the fibre of the Grothendieck–Springer map over each
prime has `e + 1` linear forms without a common zero, where `e = 0` or the height of the prime is at
least `2 e + 1`. -/
theorem exists_linear_forms_of_borel [IsDomain H] [Module.Free ℤ X] [Module.Finite ℤ X]
    (hD : Function.Surjective D.torus) {K : Type u} [Field K] [Algebra k K] {g y : Points k H K}
    (hy : y ∈ D.borel b K) [Algebra H K] [IsScalarTower k H K]
    (hx : ∀ f, algebraMap H K f = (g * y * g⁻¹).toAlgHom f) (p : Ideal H) [p.IsPrime] :
    ∃ e : ℕ, (e = 0 ∨ (2 * e + 1 : ℕ) ≤ p.height) ∧ ∃ z : Fin (e + 1) → K,
      (∀ j, z j ∈ Submodule.span k (Set.range fun j => V.mat g j i₀)) ∧ ∃ a ∉ p, ∃ m : ℕ,
        ∀ w ∈ Submodule.span H (Set.range fun j => V.mat g j i₀) ^ (m + 1),
          a • w ∈ Submodule.span H (Set.range z) *
            Submodule.span H (Set.range fun j => V.mat g j i₀) ^ m := by
  have : Algebra.FiniteType k H :=
    ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, hV⟩⟩
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.1 (p.height_ne_top (Ideal.IsPrime.ne_top ‹_›))
  refine ⟨(p.height.toNat - 1) / 2, ?_, exists_linear_forms (k := k) p _ fun i hi q hq hqp =>
    ringKrullDim_quotient_le V hV b hr hJ h₀ hi₀ hD hy hx hi rfl q hqp⟩
  rw [← hh, ENat.toNat_natCast, Nat.cast_le]
  omega

include hV hr hJ h₀ hi₀ in
/-- **Heights on the charts of the Grothendieck–Springer scheme**, over a flat regular algebra `R`
of the functions on the group: for each prime of `R` there is a number `e`, with `e = 0` or `2 e + 1`
at most the height, such that the height drops by at most `e` on the charts. -/
theorem exists_forall_height_le [IsDomain H] [Module.Free ℤ X] [Module.Finite ℤ X]
    (hD : Function.Surjective D.torus) {R K : Type u} [CommRing R] [IsRegularRing R] [Algebra H R]
    [Module.Flat H R] [Field K] [Algebra k K] {g y : Points k H K} (hy : y ∈ D.borel b K)
    [Algebra H K] [IsScalarTower k H K] (hx : ∀ f, algebraMap H K f = (g * y * g⁻¹).toAlgHom f)
    [Algebra R K] [FaithfulSMul R K] [IsScalarTower H R K] (ξ : Ideal R) [ξ.IsPrime] :
    ∃ e : ℕ, (e = 0 ∨ (2 * e + 1 : ℕ) ≤ ξ.height) ∧ ∀ i, V.mat g i i₀ ≠ 0 →
      ∀ P : Ideal (chartRing R (fun j => V.mat g j i₀) i), P.IsPrime → P.LiesOver ξ →
        ξ.height ≤ P.height + e := by
  have : Algebra.FiniteType k H :=
    ⟨Subalgebra.fg_def.2 ⟨_, Set.finite_range _, hV⟩⟩
  have : IsNoetherianRing H := Algebra.FiniteType.isNoetherianRing k H
  obtain ⟨e, he, z, hz, a, ha, m, hm⟩ := exists_linear_forms_of_borel V hV b hr hJ h₀ hi₀ hD hy hx
    (ξ.under H)
  have hξ : (ξ.under H).height ≤ ξ.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (ξ.under H) ξ]
    exact le_self_add
  refine ⟨e, he.imp_right fun h => h.trans hξ, fun i hi P _ _ => ?_⟩
  let x (j : Fin n) : K := V.mat g j i₀
  have hle {s : Set K} {w : K} (hw : w ∈ Submodule.span H s) : w ∈ Submodule.span R s :=
    Submodule.span_le_restrictScalars H R s hw
  have hfin : Algebra.FiniteType R (chartRing R x i) :=
    (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)
  have hz' (j) : z j ∈ Submodule.span R (Set.range x) :=
    hle (Submodule.span_le_restrictScalars k H _ (hz j))
  have hm' : ∀ w ∈ Submodule.span R (Set.range x) ^ (m + 1), algebraMap H R a • w ∈
      Submodule.span R (Set.range z) * Submodule.span R (Set.range x) ^ m := fun w hw => by
    rw [Submodule.span_pow] at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      have h1 := hm w (by rw [Submodule.span_pow]; exact Submodule.subset_span hw)
      rw [Submodule.span_pow, Submodule.span_mul_span] at h1 ⊢
      rw [algebraMap_smul]
      exact hle h1
    | zero => rw [smul_zero]; exact zero_mem _
    | add v w _ _ hv hw => rw [smul_add]; exact add_mem hv hw
    | smul c w _ hw => rw [smul_comm]; exact Submodule.smul_mem _ c hw
  have : FaithfulSMul R (chartRing R x i) := (faithfulSMul_iff_algebraMap_injective _ _).2
    (.of_comp (f := (chartRing R x i).val) (FaithfulSMul.algebraMap_injective R K))
  exact Ideal.height_le_height_add_of_trdeg_le P
    (trdeg_le_of_linear_forms (x := x) hi hz' (a := algebraMap H R a) ha hm' P)

end FurtherNotions.TorusCentre

end
