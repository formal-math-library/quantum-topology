/-
The induction product on `⨁_ν K₀(R(ν))` rescaled by a bilinear form of the degrees.
-/
import Canon.KLR.GrothendieckRing
import Canon.KLR.Duality

/-!
# A rescaled induction product on the Grothendieck groups of the algebras `R(ν)`

For `x` in degree `ν` and `y` in degree `ν'` the rescaled product is `q^{-ν·ν'} [Ind](x ⊗ y)`,
where `ν · ν'` is the bilinear form given by `c`. It is again a graded ring over `ℤ[q, q⁻¹]`;
it differs from the induction product by the factor that twists the product of the tensor square.
-/

universe u v

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- The pairing `ν · ν'` of two degrees. -/
def degreeForm : Multiset I →+ Multiset I →+ ℤ :=
  AddMonoidHom.mk'
    (fun ν => AddMonoidHom.mk' (fun ν' => (ν.map fun a => (ν'.map (c a)).sum).sum)
      fun x y => by simp only [Multiset.map_add, Multiset.sum_add, Multiset.sum_map_add])
    fun x y => by ext z; simp [Multiset.map_add, Multiset.sum_add]

/-- Classes that agree keep agreeing after a shift. -/
theorem mk_T_smul {a b : Multiset I} {x : K₀ c Q a} {y : K₀ c Q b} (m n : ℤ) (hmn : m = n)
    (h : GradedMonoid.mk a x = GradedMonoid.mk b y) :
    GradedMonoid.mk a ((LaurentPolynomial.T m : LaurentPolynomial ℤ) • x) =
      GradedMonoid.mk b ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • y) := by
  subst hmn
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  rw [eq_of_heq h]

/-- The product `[Ind]` shifted by `-(ν · ν')`, the twist of the product of the tensor square. -/
noncomputable def shiftedInd (ν ν' : Multiset I) :
    K₀ c Q ν →ₗ[LaurentPolynomial ℤ] K₀ c Q ν' →ₗ[LaurentPolynomial ℤ] K₀ c Q (ν + ν') :=
  (LaurentPolynomial.T (-degreeForm c ν ν') : LaurentPolynomial ℤ) • K0.indₗ c Q ν ν'

/-- The graded ring with the shifted product. -/
@[instance_reducible]
noncomputable def shiftedRing : (g : DirectSum.GRing (K₀ c Q)) ×'
    (letI := g; DirectSum.GAlgebra (LaurentPolynomial ℤ) (K₀ c Q)) :=
  letI : GradedMonoid.GMul (K₀ c Q) := ⟨fun x y => shiftedInd c Q _ _ x y⟩
  letI : GradedMonoid.GOne (K₀ c Q) := ⟨K0.one c Q⟩
  letI g : DirectSum.GRing (K₀ c Q) :=
    { mul := fun x y => shiftedInd c Q _ _ x y
      one := K0.one c Q
      mul_zero := fun x => map_zero (shiftedInd c Q _ _ x)
      zero_mul := fun {ν ν'} y => DFunLike.congr_fun (map_zero (shiftedInd c Q ν ν')) y
      mul_add := fun x y z => map_add (shiftedInd c Q _ _ x) y z
      add_mul := fun {ν ν'} x y z => DFunLike.congr_fun (map_add (shiftedInd c Q ν ν') x y) z
      one_mul := fun a => by
        refine (mk_T_smul c Q _ 0 ?_ (K0.mk_one_ind c Q a.snd)).trans ?_
        · exact neg_eq_zero.2 (DFunLike.congr_fun (map_zero (degreeForm c)) _)
        · rw [LaurentPolynomial.T_zero, one_smul]; rfl
      mul_one := fun a => by
        refine (mk_T_smul c Q _ 0 ?_ (K0.mk_ind_one c Q a.snd)).trans ?_
        · exact neg_eq_zero.2 (map_zero _)
        · rw [LaurentPolynomial.T_zero, one_smul]; rfl
      mul_assoc := fun a b d => by
        obtain ⟨α, x⟩ := a
        obtain ⟨β, y⟩ := b
        obtain ⟨δ, z⟩ := d
        show GradedMonoid.mk _ (shiftedInd c Q _ _ (shiftedInd c Q _ _ x y) z) =
          GradedMonoid.mk _ (shiftedInd c Q _ _ x (shiftedInd c Q _ _ y z))
        simp only [shiftedInd, LinearMap.smul_apply, map_smul, smul_smul,
          ← LaurentPolynomial.T_add]
        refine mk_T_smul c Q _ _ ?_ (K0.mk_ind_assoc c Q x y z)
        simp only [map_add, AddMonoidHom.add_apply]
        ring
      natCast := fun n => n • K0.one c Q
      natCast_zero := zero_smul _ _
      natCast_succ := fun n => succ_nsmul _ _
      intCast := fun n => n • K0.one c Q
      intCast_ofNat := fun n => natCast_zsmul _ _
      intCast_negSucc_ofNat := fun n => negSucc_zsmul _ _ }
  have hl : ∀ {ν : Multiset I} (r : K₀ c Q 0) (x : K₀ c Q ν),
      shiftedInd c Q 0 ν r x = K0.ind c Q 0 ν r x := fun {ν} r x => by
    show (LaurentPolynomial.T _ : LaurentPolynomial ℤ) • K0.indₗ c Q 0 ν r x = _
    rw [show degreeForm c 0 ν = 0 from DFunLike.congr_fun (map_zero (degreeForm c)) ν, neg_zero,
      LaurentPolynomial.T_zero, one_smul]
    rfl
  have hr : ∀ {ν : Multiset I} (x : K₀ c Q ν) (r : K₀ c Q 0),
      shiftedInd c Q ν 0 x r = K0.ind c Q ν 0 x r := fun {ν} x r => by
    show (LaurentPolynomial.T _ : LaurentPolynomial ℤ) • K0.indₗ c Q ν 0 x r = _
    rw [map_zero, neg_zero, LaurentPolynomial.T_zero, one_smul]
    rfl
  ⟨g,
    { toFun :=
        { toFun := fun r => r • K0.one c Q
          map_zero' := zero_smul _ _
          map_add' := fun r s => add_smul r s _ }
      map_one := one_smul (LaurentPolynomial ℤ) _
      map_mul := fun r s => by
        refine (((congrArg (GradedMonoid.mk _) (hl _ _)).trans
          (K0.mk_smul_one_ind c Q r (s • K0.one c Q))).trans
          (congrArg (GradedMonoid.mk 0) (mul_smul r s _).symm)).symm
      commutes := fun r x =>
        ((congrArg (GradedMonoid.mk _) (hl _ _)).trans (K0.mk_smul_one_ind c Q r x.snd)).trans
          ((congrArg (GradedMonoid.mk _) (hr _ _)).trans (K0.mk_ind_smul_one c Q r x.snd)).symm
      smul_def := fun r x =>
        ((congrArg (GradedMonoid.mk _) (hl _ _)).trans (K0.mk_smul_one_ind c Q r x.snd)).symm }⟩

end KLRAlgebra
