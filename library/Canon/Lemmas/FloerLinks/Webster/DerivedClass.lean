import Canon.Lemmas.FloerLinks.Webster.ClassEuler
import Canon.Lemmas.FloerLinks.Webster.DerivedExists
import Canon.Lemmas.GradedModule.LinearMaps

/-!
# Euler characteristics of derived functors

The Euler characteristic of the value of a left derived functor is computed on a resolution by
projective modules. So a linear relation between the graded dimensions of the values of the
functor on projective modules and those of the modules themselves passes to all objects.

## Main definitions

* `FloerLinks.Webster.pieceSeries`: the graded dimension of `e(s) M`.

## Main results

* `FloerLinks.Webster.mul_eulerSeries_obj_eq`
-/

universe u v

open CategoryTheory

namespace FloerLinks.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}

/-- The graded dimensions of a finite-dimensional module vanish in low degrees. -/
theorem exists_finrank_piece_eq_zero (s : StendhalTriple ls ν) (M : Mod C Q D ls ν) :
    ∃ B : ℤ, ∀ j < B, Module.finrank k ((piece C Q D ls s j).obj M) = 0 := by
  obtain ⟨S, hS⟩ := @GradedModuleCatB.exists_degree_bound k _ _ _ _ _ _ M.obj M.property
  obtain ⟨B, hB⟩ : ∃ B : ℤ, ∀ n ∈ S, B ≤ n := S.bddBelow
  refine ⟨B, fun j hj => ?_⟩
  have := subsingleton_piece_of_deg s j M ((AddSubgroup.eq_bot_iff_forall _).2 fun x hx => by
    rw [← hS x]
    exact Finset.sum_eq_zero fun n hn =>
      GradedModule.component_of_mem_ne _ hx (by have := hB n hn; omega))
  exact Module.finrank_zero_of_subsingleton

open scoped Classical in
/-- The graded dimension of `e(s) M`. -/
noncomputable def pieceSeries (s : StendhalTriple ls ν) (M : Mod C Q D ls ν) : QSeries :=
  (⟨fun j => (Module.finrank k ((piece C Q D ls s j).obj M) : ℤ), by
    obtain ⟨B, hB⟩ := exists_finrank_piece_eq_zero s M
    exact (BddBelow.isWF ⟨B, fun j hj => le_of_not_gt fun hlt =>
      Function.mem_support.1 hj (Nat.cast_eq_zero.2 (hB j hlt))⟩).isPWO⟩ : LaurentSeries ℤ)

/-- The coefficients of the graded dimension. -/
theorem coeff_pieceSeries (s : StendhalTriple ls ν) (M : Mod C Q D ls ν) (j : ℤ) :
    QSeries.coeff (pieceSeries s M) j =
      (Module.finrank k ((piece C Q D ls s j).obj M) : ℤ) :=
  rfl

/-- Series with the same coefficients are equal. -/
theorem qSeries_ext {f g : QSeries} (h : ∀ j, QSeries.coeff f j = QSeries.coeff g j) : f = g :=
  HahnSeries.ext (funext h)

/-- Taking a coefficient is additive. -/
noncomputable def coeffHom (j : ℤ) : QSeries →+ ℤ :=
  AddMonoidHom.mk' (fun f => QSeries.coeff f j) fun _ _ => HahnSeries.coeff_add

/-- Coefficients of finite sums of series. -/
theorem coeff_finsetSum {ι : Type*} (S : Finset ι) (f : ι → QSeries) (j : ℤ) :
    QSeries.coeff (∑ i ∈ S, f i) j = ∑ i ∈ S, QSeries.coeff (f i) j :=
  map_sum (coeffHom j) f S

/-- Coefficients of integral multiples of series. -/
theorem coeff_zsmul (n : ℤ) (f : QSeries) (j : ℤ) :
    QSeries.coeff (n • f) j = n * QSeries.coeff f j :=
  (map_zsmul (coeffHom j) n f).trans (smul_eq_mul _ _)

/-- Finitely many series have a common bound below which their coefficients vanish. -/
theorem exists_forall_coeff_eq_zero {ι : Type*} [Finite ι] (f : ι → QSeries) :
    ∃ B : ℤ, ∀ i, ∀ j < B, QSeries.coeff (f i) j = 0 := by
  have := Fintype.ofFinite ι
  obtain ⟨B, hB⟩ := Finset.bddBelow (Finset.univ.image fun i => (f i : LaurentSeries ℤ).order)
  exact ⟨B, fun i j hj => HahnSeries.coeff_eq_zero_of_lt_order
    (hj.trans_le (hB (Finset.mem_image_of_mem _ (Finset.mem_univ i))))⟩

/-- For the coefficient `J` of a product with a series that starts at `B` only the coefficients
up to `J - B` of the other factor matter. -/
theorem coeff_mul_congr {f g g' : QSeries} {B J : ℤ} (hf : ∀ j < B, QSeries.coeff f j = 0)
    (h : ∀ j ≤ J - B, QSeries.coeff g j = QSeries.coeff g' j) :
    QSeries.coeff (f * g) J = QSeries.coeff (f * g') J := by
  have key : ∀ (a b b' : LaurentSeries ℤ), (∀ j < B, a.coeff j = 0) →
      (∀ j ≤ J - B, b.coeff j = b'.coeff j) → (a * b).coeff J = (a * b').coeff J := by
    intro a b b' ha hb
    rw [← sub_eq_zero, ← HahnSeries.coeff_sub, ← mul_sub, HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hp
    have h1 : B ≤ p.1 := le_of_not_gt fun hlt => hp.1 (ha _ hlt)
    rw [HahnSeries.coeff_sub, hb _ (by omega), sub_self, mul_zero]
  exact key f g g' hf h

variable [NeZero D]

/-- The Euler characteristic of a complex of `C↑` agrees, up to a given degree, with the
alternating sum of the graded dimensions of finitely many terms. -/
theorem exists_coeff_eulerSeries_eq_sum (s : StendhalTriple ls ν) (K : Cplx C Q D ls ν) (J : ℤ) :
    ∃ S₀ : Finset ℤ, ∀ S, S₀ ⊆ S → ∀ j ≤ J,
      eulerCoeff C Q D ls s ((scaledQuasiIso C Q D ls ν).Q.obj K) j =
        QSeries.coeff (∑ i ∈ S, (i.negOnePow : ℤ) • pieceSeries s (K.obj.X i)) j := by
  obtain ⟨M, N, h⟩ := K.property
  refine ⟨Finset.Icc (-|M - J|) N, fun S hS j hj => ?_⟩
  rw [coeff_finsetSum, eulerCoeff_Q_obj]
  refine (finsum_eq_sum_of_support_subset _ fun i hi => hS (Finset.mem_Icc.2 ?_)).trans
    (Finset.sum_congr rfl fun i _ => (coeff_zsmul _ (pieceSeries s (K.obj.X i)) j).symm)
  by_contra hlt
  refine Function.mem_support.1 hi ?_
  have hb : (K.obj.X i).obj.deg j = ⊥ := h i j <| by
    rcases le_or_gt N i with hi | hi
    · exact Or.inl hi
    · refine Or.inr ?_
      have hlt' : i < -|M - J| := lt_of_not_ge fun h' => hlt ⟨h', hi.le⟩
      have hD : (1 : ℤ) ≤ D := by exact_mod_cast NeZero.one_le
      nlinarith [le_abs_self (M - J), neg_abs_le (M - J), abs_nonneg (M - J)]
  have := subsingleton_piece_of_deg s j _ hb
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

variable {l' : ℕ} {ls' : Fin l' → I → ℕ} {ν' : Multiset I}
  {F : Mod C Q D ls ν ⥤ Mod C Q D ls' ν'} [F.Additive] {hF : IsDegreeBounded C Q D F}
  {Φ : ScaledDerivedCategory C Q D ls ν ⥤ ScaledDerivedCategory C Q D ls' ν'}

/-- If on projective modules the graded dimension of the value of a functor is a combination of
graded dimensions of the module, then the Euler characteristics of the left derived functor are
the same combination of those of the object. -/
theorem mul_eulerSeries_obj_eq (h : HasUpperResolutions C Q D ls ν)
    (hΦ : IsLeftDerived F hF Φ) (s : StendhalTriple ls' ν') (d : QSeries)
    (c : StendhalTriple ls ν → QSeries)
    (hc : ∀ P : Mod C Q D ls ν, Projective P →
      d * pieceSeries s (F.obj P) = ∑ u, c u * pieceSeries u P)
    (X : ScaledDerivedCategory C Q D ls ν) :
    d * eulerSeries s (Φ.obj X) = ∑ u, c u * eulerSeries u X := by
  obtain ⟨α, hα⟩ := hΦ
  obtain ⟨K, rfl⟩ := (Localization.Construction.objEquiv (scaledQuasiIso C Q D ls ν)).surjective X
  obtain ⟨R, ε, hR, hε⟩ := exists_resolution_cplx C Q D ls ν h K
  have := Localization.inverts (scaledQuasiIso C Q D ls ν).Q (scaledQuasiIso C Q D ls ν) ε
    ((scaledQuasiIso_iff C Q D ls ν ε).2 hε)
  let eX := asIso ((scaledQuasiIso C Q D ls ν).Q.map ε)
  have := isIso_counit_app h α R hR
  let eY := (Φ.mapIso eX).symm ≪≫ asIso (α.app R)
  obtain ⟨B, hB⟩ := exists_forall_coeff_eq_zero fun o : Option (StendhalTriple ls ν) => o.elim d c
  refine qSeries_ext fun J => ?_
  obtain ⟨S₁, hS₁⟩ := exists_coeff_eulerSeries_eq_sum s ((termwise F hF).obj R) (J - B)
  choose S₂ hS₂ using fun u => exists_coeff_eulerSeries_eq_sum u R (J - B)
  let S := S₁ ∪ Finset.univ.biUnion S₂
  refine ((coeff_mul_congr (hB none) fun j hj =>
    ((coeff_eulerSeries s _ j).trans (eulerCoeff_congr s eY j)).trans
      (hS₁ S Finset.subset_union_left j hj)).trans ?_)
  have hR' : ∀ u, QSeries.coeff (c u * eulerSeries u ((scaledQuasiIso C Q D ls ν).Q.obj K)) J =
      QSeries.coeff (c u * ∑ i ∈ S, (i.negOnePow : ℤ) • pieceSeries u (R.obj.X i)) J := fun u =>
    coeff_mul_congr (hB (some u)) fun j hj =>
      ((coeff_eulerSeries u _ j).trans (eulerCoeff_congr u eX.symm j)).trans
        (hS₂ u S ((Finset.subset_biUnion_of_mem S₂ (Finset.mem_univ u)).trans
          Finset.subset_union_right) j hj)
  rw [coeff_finsetSum Finset.univ]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun u _ => (hR' u).symm)
  rw [← coeff_finsetSum]
  refine congrArg (fun f => QSeries.coeff f J) ?_
  simp only [Finset.mul_sum, mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.smul_sum, ← hc _ (hR i)]
  rfl

end FloerLinks.Webster
