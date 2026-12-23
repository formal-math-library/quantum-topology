/-
The values of the invariants `J^E` at `q = t = s⁻²`, `u = v²` and the trefoils.
-/
import Canon.FieldTheory.RationalFunctionValue
import Canon.Lemmas.FurtherTheory.EllipticHall.CableValue
import Canon.Lemmas.Homfly.FramedSkein.UnknotEvaluation
import Canon.Lemmas.FurtherTheorems.MortonSamuelson.IteratedCable
import Canon.Lemmas.FurtherTheorems.MortonSamuelson.MacdonaldCable
import Canon.FurtherTheorems.MortonSamuelson.HallCable

/-!
# The values of `J^E` and the invariants `J^H` of iterated cables

For every sequence of coprime pairs the value of `J^E` at `q = t = s⁻²`, `u = v²` is `J^H` up to a
monomial in `v` and `s`.  The sign of the meridian matters: the value for the pair `(2, 3)` is not
a monomial times the invariant of the other trefoil.

## Main results

* `FurtherTheorems.MortonSamuelson.exists_monomial_mul_value`: the comparison.
* `FurtherTheorems.MortonSamuelson.exists_value_trefoil`: the value for the pair `(2, 3)`.
-/

noncomputable section

namespace FurtherTheorems.MortonSamuelson

open EllipticHall EllipticHall.HallAlgebra Homfly Homfly.FramedAnnulus MvPolynomial SkeinStructure
  SkeinStructure.Deformation

variable {K : Type} [Field K] [CharZero K] [Algebra (MvPolynomial (Fin 2) ℚ) K]
  [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] (s v : Kˣ)
  (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 0))
  (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1))
  (q t u : FractionRing (MvPolynomial (Fin 3) ℚ))
  (hq : q = algebraMap (MvPolynomial (Fin 3) ℚ) _ (X 0))
  (ht : t = algebraMap (MvPolynomial (Fin 3) ℚ) _ (X 1))
  (hu : u = algebraMap (MvPolynomial (Fin 3) ℚ) _ (X 2))

include hs hv hq ht hu

/-- There is exactly one `J^E` and exactly one `J^H`, and the second is the value of the first at
`q = t = s⁻²`, `u = v²` up to a monomial that depends on the pairs and the number of cells alone. -/
theorem exists_monomial_mul_value (xs : List (ℤ × ℤ)) (hxs : ∀ x ∈ xs, 0 < x.1 ∧ IsCoprime x.1 x.2)
    (d : ℕ) : ∃ a b : ℤ, ∀ μ : YoungDiagram, μ.cells.card = d →
      (∃! J, IsHallInvariant q t u xs μ J) ∧ (∃! J, IsHomflyptInvariant v s xs μ J) ∧
      ∀ J J', IsHallInvariant q t u xs μ J → IsHomflyptInvariant v s xs μ J' →
        ∃ z : K, IsRationalValue ![(s : K)⁻¹ ^ 2, (s : K)⁻¹ ^ 2, (v : K) ^ 2] J z ∧
          (v : K) ^ a * (s : K) ^ b * z = J' := by
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  have hs2 : (s : K) ^ 2 ≠ 1 := fun h => zpow_parameter_ne_one hs (n := 2) two_ne_zero
    (Units.ext (by rw [zpow_ofNat, Units.val_pow_eq_pow_val, h, Units.val_one]))
  have hs1 : (s : K) - ↑s⁻¹ ≠ 0 := fun h => hs2 (by
    rw [pow_two]
    nth_rw 2 [sub_eq_zero.1 h]
    exact s.mul_inv)
  -- the generic parameters and their values
  have hqt : AlgebraicIndependent ℚ ![q, t] := by
    have h := (algebraicIndependent_X (Fin 3) ℚ).map' (f := IsScalarTower.toAlgHom ℚ
      (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ)))
      (IsFractionRing.injective _ _)
    convert h.comp ![0, 1] (by decide) using 1
    funext i
    fin_cases i <;> simp [hq, ht]
  have hqt' : AlgebraicIndependent ℚ ![q⁻¹, t⁻¹] :=
    FurtherTheory.algebraicIndependent_inv_left (FurtherTheory.algebraicIndependent_inv_right hqt)
  let g : MvPolynomial (Fin 3) ℚ →+* K :=
    (aeval ![(s : K)⁻¹ ^ 2, (s : K)⁻¹ ^ 2, (v : K) ^ 2]).toRingHom
  have hg : ∀ i, SpecializesTo g (algebraMap _ (FractionRing (MvPolynomial (Fin 3) ℚ)) (X i))
      (![(s : K)⁻¹ ^ 2, (s : K)⁻¹ ^ 2, (v : K) ^ 2] i) := fun i => by
    simpa [g] using specializesTo_algebraMap (g := g) (X i)
  have hqg : SpecializesTo g q ((s : K)⁻¹ ^ 2) := hq ▸ hg 0
  have htg : SpecializesTo g t ((s : K)⁻¹ ^ 2) := ht ▸ hg 1
  have hc : ∀ k : ℕ, 0 < k → SpecializesTo g (q⁻¹⁻¹ ^ k - 1)
      (((s ^ (-1 : ℤ) : Kˣ) : K) ^ k * qDiff s (-(k : ℤ))) := fun k _ => by
    rw [inv_inv]
    have e : ((s ^ (-1 : ℤ) : Kˣ) : K) ^ k * qDiff s (-(k : ℤ)) = ((s : K)⁻¹ ^ 2) ^ k - 1 := by
      simp only [qDiff, neg_neg, zpow_neg, zpow_natCast, zpow_one, Units.val_inv_eq_inv_val,
        Units.val_pow_eq_pow_val, inv_pow, pow_right_comm _ 2 k]
      field_simp
    exact e ▸ (hqg.pow k).sub .one
  obtain ⟨ρ, hρ, -⟩ := FurtherTheory.existsUnique_isMacdonaldRepresentation hqt'
  obtain ⟨φ, hφ⟩ := FurtherTheory.exists_isRayMap hρ fun k => q⁻¹⁻¹ ^ k - 1
  obtain ⟨ev, hev, -⟩ := existsUnique_isUnknotEvaluation (v := v) hs2
  obtain ⟨ι, -, -, hschur⟩ := exists_schurEmbedding_parameters s v hs hv
  -- the comparison
  lift xs to List Index using fun x hx h0 => (hxs x hx).1.ne' (by rw [h0]; rfl) with ys
  have hys : ∀ y ∈ ys, 0 < (y : ℤ × ℤ).1 ∧ deg (y : ℤ × ℤ) = 1 := fun y hy =>
    (hxs y (List.mem_map_of_mem hy)).imp_right Int.isCoprime_iff_gcd_eq_one.1
  obtain ⟨a, b, hab⟩ := exists_monomial_eval_macdonald s v hs hv
    (by simpa using hqg.inv (by simp)) (by simpa using htg.inv (by simp)) (hu ▸ hg 2)
    (FurtherTheory.alpha_ne_zero hqt') hρ hc hev ys hys d
  refine ⟨b, a, fun μ hμ => ?_⟩
  obtain ⟨P, hP, hPu⟩ := SymmetricFunction.existsUnique_isMacdonaldFunction hqt μ
  have hiff : ∀ {f G}, IsCableValue q⁻¹ t⁻¹ ys f G ↔ G = ys.foldr (fun x G => ρ (φ x G) 1) f :=
    FurtherTheory.isCableValue_iff hρ hys fun x hx => hφ x (hys x hx).1.le
  obtain ⟨r, hr, hval⟩ := hab φ (fun x hx => hφ x (hys x hx).1.le) μ hμ P
    (Macdonald.isMacdonaldFunction_inv (hqt.ne_zero 0) (hqt.ne_zero 1) hP)
  rw [inv_inv] at hr
  -- `first`, here and below: `IsHallInvariant` with or without a representation of its own
  have hE : ∀ J, IsHallInvariant q t u (ys.map Subtype.val) μ J →
      J = SymmetricFunction.principalSpecialization t u
        (ys.foldr (fun x G => ρ (φ x G) 1) P) := by
    first
      | rintro J ⟨-, ys', P', h', hys', hP', hh', rfl⟩
      | rintro J ⟨-, _, ys', P', h', -, hys', hP', hh', rfl⟩
    rw [List.map_injective_iff.2 Subtype.val_injective hys', hPu P' hP'] at hh'
    rw [hiff.1 hh']
  have hH : ∀ J, IsHomflyptInvariant v s (ys.map Subtype.val) μ J →
      J = ((s ^ a * v ^ b : Kˣ) : K) * r := fun J hJ => by
    obtain ⟨γs, Q, hγs, hQ, rfl⟩ := hJ.exists_eq hev
    exact (hval Q hQ γs hγs).symm
  obtain ⟨J, hJ⟩ := exists_isHomflyptInvariant hs1 (fun x hx => (hxs x hx).2) (hschur μ)
  have hJE : IsHallInvariant q t u (ys.map Subtype.val) μ
      (SymmetricFunction.principalSpecialization t u
        (ys.foldr (fun x G => ρ (φ x G) 1) P)) := by
    first
      | exact ⟨hxs, ys, P, _, rfl, hP, hiff.2 rfl, rfl⟩
      | exact ⟨hxs, ρ, ys, P, _, hρ, rfl, hP, hiff.2 rfl, rfl⟩
  refine ⟨⟨_, hJE, hE⟩,
    ⟨J, hJ, fun J' hJ' => (hH J' hJ').trans (hH J hJ).symm⟩, fun J J' hJ hJ' => ?_⟩
  obtain ⟨A, B, hB, hx, rfl⟩ := specializesTo_iff.1 hr
  refine ⟨g A / g B, ⟨A, B, hB, hE J hJ ▸ hx, div_mul_cancel₀ _ hB⟩, ?_⟩
  rw [hH J' hJ', Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
    mul_comm ((v : K) ^ b)]

omit [CharZero K] hq ht hu in
/-- The invariants of the two trefoils, the `(2, 3)` and the `(2, -3)` cable of the unknot, do not
differ by a monomial: at `s = 1`, `v = 2` one is positive and the other negative, after division by
the value of the unknot. -/
theorem monomial_mul_trefoil_ne (a b : ℤ) :
    (v : K) ^ a * (s : K) ^ b * (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹) *
        ((v : K) ^ 4 * ((s : K) ^ 2 + (↑s⁻¹ : K) ^ 2) - (v : K) ^ 2)) ≠
      ((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹) *
        ((↑v⁻¹ : K) ^ 4 * ((s : K) ^ 2 + (↑s⁻¹ : K) ^ 2) - (↑v⁻¹ : K) ^ 2) := by
  intro h
  have hne : ∀ x : Kˣ, (∀ n : ℤ, n ≠ 0 → x ^ n ≠ 1) → (x : K) - ↑x⁻¹ ≠ 0 := fun x hx e =>
    hx 2 two_ne_zero (Units.ext (by
      rw [zpow_ofNat, Units.val_pow_eq_pow_val, pow_two, Units.val_one]
      nth_rw 2 [sub_eq_zero.1 e]
      exact x.mul_inv))
  have hs1 := hne s fun n hn => zpow_parameter_ne_one hs hn
  have hv1 := hne v fun n hn e => hn ((zpow_mul_zpow_eq_one_iff hs hv (a := 0) (b := n)).1
    (by rw [zpow_zero, one_mul, e])).2
  rw [mul_left_comm] at h
  have h' := mul_left_cancel₀ (div_ne_zero (by rwa [← neg_sub, neg_ne_zero]) hs1) h
  -- the values at `s = 1`, `v = 2`
  let g : MvPolynomial (Fin 2) ℚ →+* ℚ := (aeval ![1, 2]).toRingHom
  have hgs : SpecializesTo g (s : K) 1 := by
    simpa [g, hs] using specializesTo_algebraMap (L := K) (g := g) (X 0)
  have hgv : SpecializesTo g (v : K) 2 := by
    simpa [g, hv] using specializesTo_algebraMap (L := K) (g := g) (X 1)
  have hz : ∀ {x : K} {c : ℚ}, SpecializesTo g x c → c ≠ 0 → ∀ n : ℤ,
      SpecializesTo g (x ^ n) (c ^ n) := fun {x c} hx hc n => by
    rcases n with n | n
    · simpa using hx.pow n
    · simpa [zpow_negSucc] using (hx.pow (n + 1)).inv (pow_ne_zero _ hc)
  have hsi := hgs.inv one_ne_zero
  have hvi := hgv.inv two_ne_zero
  rw [← Units.val_inv_eq_inv_val] at hsi hvi
  have e := ((((hz hgv two_ne_zero a).mul (hz hgs one_ne_zero b)).mul
    (((hgv.pow 4).mul ((hgs.pow 2).add (hsi.pow 2))).sub (hgv.pow 2)))).unique
      (h' ▸ ((hvi.pow 4).mul ((hgs.pow 2).add (hsi.pow 2))).sub (hvi.pow 2))
  have hpos : (0 : ℚ) < 2 ^ a := zpow_pos two_pos a
  norm_num at e
  linarith

/-- **The sign of the meridian.**  With one cell as colour the value of `J^E` for the pair `(2, 3)`
at `q = t = s⁻²`, `u = v²` is the invariant of the trefoil of negative crossings up to a monomial,
and it is not that of the other trefoil up to a monomial. -/
theorem exists_value_trefoil {μ : YoungDiagram} (hμ : μ.cells.card = 1)
    {J : FractionRing (MvPolynomial (Fin 3) ℚ)} (hJ : IsHallInvariant q t u [(2, 3)] μ J)
    (hJ' : IsHomflyptInvariant v s [(2, 3)] μ (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹) *
      ((v : K) ^ 4 * ((s : K) ^ 2 + (↑s⁻¹ : K) ^ 2) - (v : K) ^ 2))) :
    ∃ z : K, IsRationalValue ![(s : K)⁻¹ ^ 2, (s : K)⁻¹ ^ 2, (v : K) ^ 2] J z ∧
      (∃ a b : ℤ, (v : K) ^ a * (s : K) ^ b * z = ((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹) *
        ((v : K) ^ 4 * ((s : K) ^ 2 + (↑s⁻¹ : K) ^ 2) - (v : K) ^ 2)) ∧
      ∀ a b : ℤ, (v : K) ^ a * (s : K) ^ b * z ≠ ((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹) *
        ((↑v⁻¹ : K) ^ 4 * ((s : K) ^ 2 + (↑s⁻¹ : K) ^ 2) - (↑v⁻¹ : K) ^ 2) := by
  obtain ⟨a, b, hab⟩ := exists_monomial_mul_value s v hs hv q t u hq ht hu [(2, 3)]
    (fun x hx => by rw [List.mem_singleton.1 hx]; exact ⟨two_pos, -1, 1, by norm_num⟩) 1
  obtain ⟨z, hz, e⟩ := (hab μ hμ).2.2 J _ hJ hJ'
  refine ⟨z, hz, ⟨a, b, e⟩, fun a' b' e' => monomial_mul_trefoil_ne s v hs hv (a' - a) (b' - b) ?_⟩
  rw [← e, ← e', zpow_sub₀ v.ne_zero, zpow_sub₀ s.ne_zero]
  have := zpow_ne_zero a v.ne_zero
  have := zpow_ne_zero b s.ne_zero
  field_simp

end FurtherTheorems.MortonSamuelson

end
