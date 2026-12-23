/-
The state sum on the shadow of a fundamental shadow link is a rational function.
-/
import Canon.Lemmas.FurtherTheory.RationalExpr
import Canon.Topology.Knot.FundamentalShadowLink.Basic

/-!
# The state sum of a fundamental shadow link as a rational function

A stable state is fixed by the colours of the link, as each region of the shadow adjoins a component.
So the state sum has one term or none, and the term is a product of powers of quantum integers.  The
coloured Jones invariant is the normal form of the state sum, and so a rational function.

## Main results

* `FurtherTheory.exists_shadowStateSum_eq`: the state sum at `u` is rational in `u ^ 4`.
* `FurtherTheory.isRationalExpr_coloredJones`: the state sum is rational in `t = q^{1/2}`.
* `FurtherTheory.existsUnique_ratFunc_coloredJonesInvariant`: the coloured Jones invariant is one
  element of `ℚ(t)`.
-/

noncomputable section

open Filter Finset FundamentalShadowLink QuantumGroup

namespace FurtherTheory

/-- A balanced quantum integer is rational in its variable. -/
theorem exists_balancedInt_eq (i : ℤ) :
    ∃ b : ℂ → ℂ, IsRationalExpr b ∧ ∀ t : ℂˣ, balancedInt t i = b t :=
  ⟨fun t => (i.sign : ℂ) * ∑ k ∈ range i.natAbs, t ^ ((i.natAbs : ℤ) - 1 - 2 * k),
    (by simpa using IsRationalExpr.const i.sign : IsRationalExpr fun _ => (i.sign : ℂ)).mul
      (.sum _ fun _ _ => IsRationalExpr.id.zpow _),
    fun t => by simp [balancedInt, Units.val_zpow_eq_zpow_val]⟩

/-- A quantum factorial is rational in its variable. -/
theorem exists_balancedFactorial_eq (n : ℕ) :
    ∃ B : ℂ → ℂ, IsRationalExpr B ∧ ∀ t : ℂˣ, balancedFactorial t n = B t := by
  choose b hb hbs using exists_balancedInt_eq
  exact ⟨fun t => ∏ k ∈ range n, b (k + 1) t, .prod _ fun _ _ => hb _, fun t => by
    simp only [balancedFactorial, hbs]⟩

variable {g : ℕ} (D : FundamentalShadowLink g) (c : ConnectedComponents D.link → ℕ)

/-- The colours of the link fix a stable state. -/
theorem subsingleton_isStableState :
    {s | ShadowSum.IsStableState D.Adjoins D.edgeRegions c s}.Subsingleton := by
  have h : ∀ s, ShadowSum.IsStableState D.Adjoins D.edgeRegions c s →
      ∀ v j, s (D.regionAt v j) = c (D.strand v j) := fun s hs v j => by
    obtain ⟨r, -, hr, -⟩ := hs.exists
    exact hr _ _ ⟨v, j, rfl, rfl⟩
  exact fun s hs s' hs' => funext fun Y => Quot.inductionOn Y fun x =>
    (h s hs x.1 x.2).trans (h s' hs' x.1 x.2).symm

/-- The state sum at `u` is a rational function of `u ^ 4`. -/
theorem exists_shadowStateSum_eq : ∃ W : ℂ → ℂ, IsRationalExpr W ∧
    ∀ u : ℂˣ, D.shadowStateSum u c = W ((u : ℂ) ^ 4) := by
  rcases (subsingleton_isStableState D c).eq_empty_or_singleton with h | ⟨s, h⟩
  · exact ⟨fun _ => 0, by simpa using IsRationalExpr.const 0, fun u => by
      simp [shadowStateSum, ShadowSum.stableStateSum, h]⟩
  choose b hb hbs using exists_balancedInt_eq
  choose B hB hBs using exists_balancedFactorial_eq
  have : Finite D.Region := Quot.finite _
  have := Fintype.ofFinite D.Region
  have hfac : ∀ u : ℂˣ, balancedFactorial (u ^ 4) = fun k => B k ((u : ℂ) ^ 4) := fun u =>
    funext fun k => by rw [hBs, Units.val_pow_eq_pow_val]
  have hsign : ∀ n : ℕ, IsRationalExpr fun _ => (-1 : ℂ) ^ n := fun n => by
    simpa using (IsRationalExpr.const (-1)).pow n
  refine ⟨fun t => (∏ Y, ((-1) ^ s Y * b ((s Y : ℤ) + 1) t) ^ D.regionEulerChar Y) *
    (∏ v, (∏ x, ∏ y, B (racahQuadSum (s (D.regionAt v 0)) (s (D.regionAt v 1)) (s (D.regionAt v 2))
        (s (D.regionAt v 3)) (s (D.regionAt v 4)) (s (D.regionAt v 5)) y -
        racahFaceSum (s (D.regionAt v 0)) (s (D.regionAt v 1)) (s (D.regionAt v 2))
        (s (D.regionAt v 3)) (s (D.regionAt v 4)) (s (D.regionAt v 5)) x) t) /
      (B (s (D.regionAt v 0)) t * B (s (D.regionAt v 1)) t * B (s (D.regionAt v 2)) t *
        B (s (D.regionAt v 3)) t * B (s (D.regionAt v 4)) t * B (s (D.regionAt v 5)) t) *
      racahSum (fun k => B k t) (s (D.regionAt v 0)) (s (D.regionAt v 1)) (s (D.regionAt v 2))
        (s (D.regionAt v 3)) (s (D.regionAt v 4)) (s (D.regionAt v 5))) *
    ∏ e : D.ShadowEdge,
      (let i := s (D.edgeRegions e 0)
       let j := s (D.edgeRegions e 1)
       let k := s (D.edgeRegions e 2)
       (-1) ^ ((i + j + k) / 2) * (B ((i + j + k) / 2 + 1) t * B ((i + j - k) / 2) t *
        B ((j + k - i) / 2) t * B ((k + i - j) / 2) t) / (B i t * B j t * B k t)) ^ (-1 : ℤ),
    ?_, fun u => ?_⟩
  · refine ((IsRationalExpr.prod _ fun Y _ => ((hsign _).mul (hb _)).zpow _).mul
      (IsRationalExpr.prod _ fun v _ => .mul ((IsRationalExpr.prod _ fun x _ =>
        IsRationalExpr.prod _ fun y _ => hB _).div
          ((((((hB _).mul (hB _)).mul (hB _)).mul (hB _)).mul (hB _)).mul (hB _))) ?_)).mul
            (IsRationalExpr.prod _ fun e _ => .zpow (((hsign _).mul
              ((((hB _).mul (hB _)).mul (hB _)).mul (hB _))).div
                (((hB _).mul (hB _)).mul (hB _))) _)
    exact IsRationalExpr.sum _ fun z _ => ((hsign z).mul (hB _)).div
      ((IsRationalExpr.prod _ fun x _ => hB _).mul (IsRationalExpr.prod _ fun y _ => hB _))
  · rw [shadowStateSum, ShadowSum.stableStateSum, h, finsum_mem_singleton, ShadowSum.stateWeight]
    simp only [LinkShadow.regionTwist, zpow_zero, mul_one, tet_sq, theta_sq, colorWeight,
      tetrahedralCoefficient, trihedralCoefficient, sixJSymbol, hfac, hbs,
      finprod_eq_prod_of_fintype, Units.val_pow_eq_pow_val]

/-- The state sum at `u` is its value at `t = u ^ 4`, whatever fourth root of `t` is taken. -/
theorem shadowStateSum_eq_coloredJones (u : ℂˣ) :
    D.shadowStateSum u c = D.coloredJones c ((u : ℂ) ^ 4) := by
  obtain ⟨W, -, hW⟩ := exists_shadowStateSum_eq D c
  rw [coloredJones, dif_neg (pow_ne_zero _ u.ne_zero), hW, hW, Units.val_mk0, one_div]
  exact congrArg W (Complex.cpow_nat_inv_pow _ (by norm_num)).symm

/-- The state sum of a fundamental shadow link is rational in `t = q^{1/2}`, over `ℚ`. -/
theorem isRationalExpr_coloredJones : IsRationalExpr (D.coloredJones c) := by
  obtain ⟨W, hr, hW⟩ := exists_shadowStateSum_eq D c
  refine IsRationalExpr.congr ?_ hr
  filter_upwards [(Set.finite_singleton (0 : ℂ)).compl_mem_cofinite] with t (ht : t ≠ 0)
  rw [coloredJones, dif_neg ht, hW, Units.val_mk0, one_div]
  exact congrArg W (Complex.cpow_nat_inv_pow _ (by norm_num))

/-- **The coloured Jones invariant is one rational function of `t = q^{1/2}` over `ℚ`**: an element
of `ℚ(t)` has its values at all points, and at all but finitely many `u` its value at `t = u ^ 4` is
the state sum on the shadow. -/
theorem existsUnique_ratFunc_coloredJonesInvariant : ∃! J : RatFunc ℚ,
    (∀ t : ℂ, coloredJonesInvariant D c t = J.eval (algebraMap ℚ ℂ) t) ∧
      ∀ᶠ u : ℂˣ in cofinite, D.shadowStateSum u c = J.eval (algebraMap ℚ ℂ) ((u : ℂ) ^ 4) := by
  obtain ⟨J, hJ⟩ := isRationalExpr_coloredJones D c
  have hJ' : coloredJonesInvariant D c = fun t => J.eval (algebraMap ℚ ℂ) t :=
    toMeromorphicNFOn_eq_eval hJ
  refine ⟨J, ⟨fun t => congrFun hJ' t, ?_⟩, fun K hK =>
    ratFunc_eq_of_eval_eq fun t => (hK.1 t).symm.trans (congrFun hJ' t)⟩
  have ht : Tendsto (fun u : ℂˣ => (u : ℂ) ^ 4) cofinite cofinite := by
    refine Tendsto.cofinite_of_finite_preimage_singleton fun t => ?_
    refine Set.Finite.of_finite_image (f := ((↑) : ℂˣ → ℂ)) ?_ Units.val_injective.injOn
    refine ((Polynomial.X ^ 4 - Polynomial.C t : Polynomial ℂ).rootSet_finite ℂ).subset ?_
    rintro _ ⟨u, hu, rfl⟩
    rw [Polynomial.mem_rootSet]
    exact ⟨Polynomial.X_pow_sub_C_ne_zero (by norm_num) t, by simp [sub_eq_zero.2 hu]⟩
  filter_upwards [ht.eventually hJ] with u hu
  rw [shadowStateSum_eq_coloredJones, hu]

end FurtherTheory
