/-
Automorphisms of a bundle over the dual numbers.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Deformation.FirstOrder
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.HomMaps
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Generation
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointRows

/-!
# Automorphisms over the dual numbers

An automorphism over the dual numbers of the constant deformation of a torsor over a curve that is
the identity over the closed point is a section `σ` of the adjoint bundle: it takes a section `w` of
an associated bundle to `w + ε σ w`.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.SplitLift.mapPair_autSections`: the action of the
  automorphism of a section.
* `ClassicalLanglands.BunG.TwoChartTorsor.SplitLift.exists_adjointAction_eq`: every automorphism
  acts in this way.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.exists_isOver`: maps to a deformation with the same
  reduction differ by such an automorphism.
-/

noncomputable section

open HopfAlgebra RightComodule TensorProduct
open ClassicalLanglands.BunG.TwoChartTorsor (chartInr map_fst_chartInr)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace HopfAlgebra.AffineTorsor

section Rows

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B'] {n : ℕ} {c : Fin n → Fin n → H}

/-- The twist of a map by an adjoint form on rows. -/
theorem Hom.twist_apply_row {ψ : B →ₐ[k] B'} {T : AffineTorsor k H B} {T' : AffineTorsor k H B'}
    (f : Hom ψ T T') (hc : FDComod.IsComatrix (k := k) c) {I : Ideal T'.A} (hI : I ^ 2 = ⊥)
    (δ : adjointForms T'.coaction I) (w : T.rows c) (j : Fin n) :
    (f.twist hI δ).toAlgHom ((w : Fin n → T) j) =
      f.toAlgHom ((w : Fin n → T) j) + ∑ i, f.toAlgHom ((w : Fin n → T) i) * δ.1 (c i j) := by
  have hw := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 w.2 j
  change T.isAlgebraCoaction.act f.toAlgHom (formPoint hI δ) ((w : Fin n → T) j) = _
  rw [IsAlgebraCoaction.act_apply, hw, map_sum]
  simp only [Algebra.TensorProduct.lift_tmul, formPoint_apply, mul_add, Finset.sum_add_distrib,
    hc.2]
  congr 1
  rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp)]
  simp

end Rows

variable {k H A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]
  {n : ℕ} {c : Fin n → Fin n → H} {T : AffineTorsor k H (k ⊗[k] A)}

/-- The automorphism of a section of the adjoint bundle, on one chart. -/
theorem mapRows_twist_splitForms [Algebra.FiniteType k H] {d : ℕ}
    (e : Module.Basis (Fin d) k (adjointComodule k H)) (hc : FDComod.IsComatrix (k := k) c)
    {E : AffineTorsor k H (TrivSqZeroExt k k ⊗[k] A)}
    (i : AffineTorsor.Hom
      (Algebra.TensorProduct.map (Algebra.ofId k (TrivSqZeroExt k k)) (AlgHom.id k A)) T E)
    (q : AffineTorsor.Hom
      (Algebra.TensorProduct.map (TrivSqZeroExt.fstHom k k k) (AlgHom.id k A)) E T)
    (hI : q.ker ^ 2 = ⊥) (σ : T.rows (adjointCoeff e)) (w : T.rows c) :
    ((AffineTorsor.Hom.id E).twist hI (i.splitForms q (chartInr k A) (map_fst_chartInr k A)
      (1 ⊗ₜ T.adjointRowsEquiv e (FDComod.coact_basis (adjointComodule k H) e) σ))).mapRows
        (i.mapRows w) = i.mapRows w + ((TrivSqZeroExt.inr 1 : TrivSqZeroExt k k) ⊗ₜ[k] (1 : A)) •
          i.mapRows (T.adjointAction e hc σ w) := by
  refine Subtype.ext (funext fun j ↦ ?_)
  refine ((AffineTorsor.Hom.id E).twist_apply_row hc hI _ (i.mapRows w) j).trans ?_
  refine congrArg (i.toAlgHom ((w : Fin n → T) j) + ·) ?_
  refine Eq.trans ?_ (Algebra.smul_def _ _).symm
  refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans ((Finset.mul_sum Finset.univ _ _).symm.trans
    (congrArg (algebraMap _ E.A (chartInr (k := k) k A 1) * ·) (map_sum i.toAlgHom _ _).symm))
  have h : ∑ m, PointDerivation.toForm k H (e m) (c l j) •
      ((σ : Fin d → T) m * (w : Fin n → T) l) =
        formOfRow e (σ : Fin d → T) (c l j) * (w : Fin n → T) l := by
    refine Eq.trans ?_ (congrArg (· * (w : Fin n → T) l) (formOfRow_apply e _ _).symm)
    simp only [Finset.sum_mul, smul_mul_assoc]
    rfl
  rw [h, map_mul]
  exact (mul_left_comm _ _ _).trans
    (congrArg (algebraMap _ E.A (chartInr (k := k) k A 1) * ·) (mul_comm _ _))

variable {R : Type u} [CommRing R] [Algebra k R] {E : AffineTorsor k H (R ⊗[k] A)}
  (i : AffineTorsor.Hom (Algebra.TensorProduct.map (Algebra.ofId k R) (AlgHom.id k A)) T E)

/-- Sections are determined by their multiples by a parameter that is not zero. -/
theorem eq_of_tmul_smul_mapRows {ε : R} {q : R →ₗ[k] k} (hq : q ε = 1) {w w' : T.rows c}
    (h : (ε ⊗ₜ[k] (1 : A)) • i.mapRows w = (ε ⊗ₜ[k] (1 : A)) • i.mapRows w') : w = w' := by
  obtain ⟨π, hπ, -⟩ := i.exists_component (q.rTensor A) fun y x ↦ by
    induction x with
    | zero => simp
    | add x x' hx hx' => simp only [mul_add, map_add, hx, hx']
    | tmul r a =>
      induction y with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, add_mul, hy, hy']
      | tmul s a' => simp [Algebra.ofId_apply, ← Algebra.smul_def]
  refine Subtype.ext (funext fun j ↦ ?_)
  have h1 (w : T.rows c) : π (((ε ⊗ₜ[k] (1 : A)) • i.mapRows w : E.rows c).1 j) =
      (w : Fin n → T) j := by
    refine (congrArg π (Algebra.smul_def _ _)).trans ((hπ _ _).trans ?_)
    rw [LinearMap.rTensor_tmul, hq, ← Algebra.TensorProduct.one_def, map_one, one_mul]
  rw [← h1 w, h, h1]

/-- Combinations of sections with coefficients in the constants and the multiples of a parameter. -/
theorem sum_tmul_smul_mapRows {a : ℕ} (ε : R) (r : Fin a → k) (w : Fin a → T.rows c) (j : Fin a) :
    ∑ m, (((if m = j then 1 else 0) + r m • ε) ⊗ₜ[k] (1 : A)) • i.mapRows (w m) =
      i.mapRows (w j) + (ε ⊗ₜ[k] (1 : A)) • i.mapRows (∑ m, r m • w m) := by
  have h (m : Fin a) : (((if m = j then 1 else 0) + r m • ε) ⊗ₜ[k] (1 : A)) • i.mapRows (w m) =
      (if m = j then i.mapRows (w m) else 0) +
        r m • (ε ⊗ₜ[k] (1 : A)) • i.mapRows (w m) := by
    rw [add_tmul, add_smul, ← smul_tmul', smul_assoc]
    split_ifs
    · rw [← Algebra.TensorProduct.one_def, one_smul]
    · rw [zero_tmul, zero_smul]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, map_sum,
    map_smul, Finset.smul_sum]
  exact congrArg (i.mapRows (w j) + ·) (Finset.sum_congr rfl fun m _ ↦ smul_comm _ _ _)

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

section Lift

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n a : ℕ}
  {c : Fin n → Fin n → H} {B R R₀ : Type u} [CommRing B] [Algebra k B] [CommRing R] [Algebra k R]
  [CommRing R₀] [Algebra k R₀] {V : TwoChartTorsor H C B} {E : TwoChartTorsor H C R}
  {D : TwoChartTorsor H C R₀} {ψ ψ' : B →ₐ[k] R} {π : R →ₐ[k] R₀}

/-- Two maps to a lift whose reductions agree on generating sections differ by an automorphism over
the reduction. -/
theorem Hom.exists_isOver (hc : FDComod.IsComatrix (k := k) c)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)
    {v : Fin a → V.P₀.rows c × V.P₁.rows c} (hv : V.IsGenerating v) (q : Hom π E D)
    (f : Hom ψ V E) (f' : Hom ψ' V E) (hψ : ψ' = ψ)
    (h : ∀ i, q.mapPair (f'.mapPair (v i)) = q.mapPair (f.mapPair (v i))) :
    ∃ d : Hom (AlgHom.id k R) E E, q.IsOver d ∧
      ∀ i, d.mapPair (f.mapPair (v i)) = f'.mapPair (v i) := by
  subst hψ
  obtain ⟨d, hd⟩ := f.exists_factor (χ := AlgHom.id k R) rfl f'
  have h1 : q.comp f' = q.comp f := Hom.eq_of_mapPair_eq hc htop hv _ _ fun i ↦ by
    rw [mapPair_comp, mapPair_comp, h]
  have h2 : (q.comp d).maps = q.maps := f.maps_eq_of_comp rfl
    ((maps_comp_congr (h₁ := d.comp f) hd rfl).trans (congrArg maps h1))
  refine ⟨d, ⟨fun b ↦ DFunLike.congr_fun (congrArg Prod.fst h2) b,
    fun b ↦ DFunLike.congr_fun (congrArg (fun m ↦ m.2.1) h2) b⟩, fun i ↦ ?_⟩
  exact (mapPair_comp f d (v i)).symm.trans (mapPair_congr hd _)

end Lift

namespace SplitLift

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {T : TwoChartTorsor H C k} {n : ℕ} {c : Fin n → Fin n → H} (S : SplitLift k T)

/-- Pairs of sections are determined by their multiples by `ε` over the dual numbers. -/
theorem eq_of_baseSMul_inr {x : S.obj.P₀.rows c × S.obj.P₁.rows c}
    {w w' : T.P₀.rows c × T.P₁.rows c}
    (h : x + S.obj.baseSMul c (TrivSqZeroExt.inr 1) (S.incl.mapPair w) =
      x + S.obj.baseSMul c (TrivSqZeroExt.inr 1) (S.incl.mapPair w')) : w = w' := by
  have hq : TrivSqZeroExt.sndHom k k (TrivSqZeroExt.inr 1) = 1 := TrivSqZeroExt.snd_inr k 1
  exact Prod.ext (AffineTorsor.eq_of_tmul_smul_mapRows S.incl.hom₀ hq
      (add_left_cancel (congrArg Prod.fst h)))
    (AffineTorsor.eq_of_tmul_smul_mapRows S.incl.hom₁ hq (add_left_cancel (congrArg Prod.snd h)))

/-- Multiples of `ε` reduce to zero. -/
theorem mapPair_add_baseSMul_inr (x y : S.obj.P₀.rows c × S.obj.P₁.rows c) :
    S.proj.mapPair (x + S.obj.baseSMul c (TrivSqZeroExt.inr 1) y) = S.proj.mapPair x := by
  have h : T.baseSMul c (0 : k) (S.proj.mapPair y) = 0 := by
    refine Prod.ext ?_ ?_ <;> simp [baseSMul]
  rw [map_add, Hom.mapPair_baseSMul]
  exact (congrArg (_ + ·) h).trans (add_zero _)

variable [Algebra.FiniteType k H] {d : ℕ} (e : Module.Basis (Fin d) k (adjointComodule k H))
  (hc : FDComod.IsComatrix (k := k) c)

/-- **The automorphism of a section of the adjoint bundle** over the dual numbers. -/
theorem mapPair_autSections (σ : T.sections (adjointCoeff e) 0) (w : T.P₀.rows c × T.P₁.rows c) :
    (S.autSections e (FDComod.coact_basis (adjointComodule k H) e) (1 ⊗ₜ σ)).1.mapPair
      (S.incl.mapPair w) = S.incl.mapPair w + S.obj.baseSMul c (TrivSqZeroExt.inr 1)
        (S.incl.mapPair (T.P₀.adjointAction e hc σ.1.1 w.1,
          T.P₁.adjointAction e hc σ.1.2 w.2)) := by
  have hq := S.proj.isSquareZero TrivSqZeroExt.fst_surjective (ker_fstHom_sq k)
  exact Prod.ext (AffineTorsor.mapRows_twist_splitForms e hc S.incl.hom₀ S.proj.hom₀ hq.sq₀ _ _)
    (AffineTorsor.mapRows_twist_splitForms e hc S.incl.hom₁ S.proj.hom₁ hq.sq₁ _ _)

/-- Every automorphism over the dual numbers is that of a section of the adjoint bundle. -/
theorem exists_autSections_eq (f : {f : Hom (AlgHom.id k _) S.obj S.obj // S.proj.IsOver f}) :
    ∃ σ : T.sections (adjointCoeff e) 0,
      S.autSections e (FDComod.coact_basis (adjointComodule k H) e) (1 ⊗ₜ σ) = f := by
  obtain ⟨u, rfl⟩ := (S.autSections e (FDComod.coact_basis (adjointComodule k H) e)).surjective f
  obtain ⟨σ, rfl⟩ := (TensorProduct.lid k (T.sections (adjointCoeff e) 0)).symm.surjective u
  exact ⟨σ, rfl⟩

/-- An automorphism over the dual numbers acts on sections by a section of the adjoint bundle. -/
theorem exists_adjointAction_eq {f : Hom (AlgHom.id k (TrivSqZeroExt k k)) S.obj S.obj}
    (hf : S.proj.IsOver f) : ∃ σ : T.sections (adjointCoeff e) 0, ∀ w u,
      f.mapPair (S.incl.mapPair w) = S.incl.mapPair w +
        S.obj.baseSMul c (TrivSqZeroExt.inr 1) (S.incl.mapPair u) →
      (T.P₀.adjointAction e hc σ.1.1 w.1, T.P₁.adjointAction e hc σ.1.2 w.2) = u := by
  obtain ⟨σ, hσ⟩ := S.exists_autSections_eq e ⟨f, hf⟩
  refine ⟨σ, fun w u h ↦ S.eq_of_baseSMul_inr (x := S.incl.mapPair w) ?_⟩
  rw [← S.mapPair_autSections e hc σ w, hσ, h]

end SplitLift

end ClassicalLanglands.BunG.TwoChartTorsor
