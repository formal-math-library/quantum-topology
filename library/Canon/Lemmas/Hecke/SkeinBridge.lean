import Canon.RepresentationTheory.Hecke.TypeA
import Canon.Lemmas.Braid.CoxeterBraidGroup
import Canon.Lemmas.Homfly.SkeinAlgebra

/-!
# The two quotients of the group algebra of a braid group by a skein relation

The library presents the Hecke algebra of braids twice: `HeckeAlgebra K x z n` is the group
algebra of the braid group of the Coxeter matrix of type `A` modulo `x⁻¹ σ_i - x σ_i⁻¹ = z`,
and `Homfly.SkeinAlgebra K t z n` is the group algebra of the braid group of Artin's presentation
modulo `t σ_i - t⁻¹ σ_i⁻¹ = z`.  For `t = x⁻¹` the two are isomorphic, by the isomorphism that
matches the classes of the generators (`HeckeAlgebra.skeinEquiv`).
-/

namespace HeckeAlgebra

variable {K : Type*} [Field K] (x : Kˣ) (z : K) (n : ℕ)

/-- The class of a braid of Artin's presentation in the algebra `HeckeAlgebra K x z n`. -/
noncomputable def ofArtin : Braid.BraidGroup n →* HeckeAlgebra K x z n :=
  (ofBraid : BraidGroup n →* HeckeAlgebra K x z n).comp (BraidGroup.artinEquiv n).symm.toMonoidHom

/-- The class of the Artin generator `σ i` is the generator `T i`. -/
theorem ofArtin_σ (i : Fin (n - 1)) : ofArtin x z n (Braid.BraidGroup.σ i) = T i := by
  show ofBraid ((BraidGroup.artinEquiv n).symm (Braid.BraidGroup.σ i)) = T i
  rw [BraidGroup.artinEquiv_symm_σ]
  rfl

/-- The relation of `HeckeAlgebra K x z n` for the classes of the Artin generators. -/
theorem ofBraid_sigma_skein (i : Fin (n - 1)) :
    (x : K)⁻¹ • (ofBraid (BraidGroup.sigma i) : HeckeAlgebra K x z n) -
        (x : K) • ofBraid (BraidGroup.sigma i)⁻¹ = z • (1 : HeckeAlgebra K x z n) := by
  have h := RingQuot.mkAlgHom_rel K (Rel.quadratic (Λ := K) (x := x) (z := z) (n := n) i)
  simp only [map_sub, map_smul, Units.val_inv_eq_inv_val] at h
  have h2 : (z • 1 : HeckeAlgebra K x z n) = algebraMap K _ z := by
    rw [Algebra.smul_def, mul_one]
  rw [h2]
  exact h.trans (AlgHom.commutes _ z)

/-- The algebra map from the skein algebra of braids with `t = x⁻¹` to `HeckeAlgebra K x z n`
that sends the class of a braid to its class. -/
noncomputable def ofSkeinAlgebra :
    Homfly.SkeinAlgebra K (x : K)⁻¹ z n →ₐ[K] HeckeAlgebra K x z n :=
  Homfly.SkeinAlgebra.lift (x : K)⁻¹ z (ofArtin x z n) fun i => by
    have h := ofBraid_sigma_skein x z n i
    have e1 : ofArtin x z n (Braid.BraidGroup.σ i) = ofBraid (BraidGroup.sigma i) := by
      show ofBraid ((BraidGroup.artinEquiv n).symm (Braid.BraidGroup.σ i)) = _
      rw [BraidGroup.artinEquiv_symm_σ]
    have e2 : ofArtin x z n (Braid.BraidGroup.σ i)⁻¹ = ofBraid (BraidGroup.sigma i)⁻¹ := by
      show ofBraid ((BraidGroup.artinEquiv n).symm (Braid.BraidGroup.σ i)⁻¹) = _
      rw [map_inv, BraidGroup.artinEquiv_symm_σ]
    rw [e1, e2, inv_inv]
    exact h

/-- The map from the skein algebra sends the class of `σ i` to the generator `T i`. -/
theorem ofSkeinAlgebra_ofBraid_σ (i : Fin (n - 1)) :
    ofSkeinAlgebra x z n
        (Homfly.SkeinAlgebra.ofBraid (x : K)⁻¹ z (Braid.BraidGroup.σ i)) = T i := by
  rw [ofSkeinAlgebra, Homfly.SkeinAlgebra.lift_ofBraid, ofArtin_σ]

/-- The algebra map from `HeckeAlgebra K x z n` to the skein algebra of braids with `t = x⁻¹`
that sends the class of a braid to its class. -/
noncomputable def toSkeinAlgebra :
    HeckeAlgebra K x z n →ₐ[K] Homfly.SkeinAlgebra K (x : K)⁻¹ z n :=
  RingQuot.liftAlgHom K
    ⟨MonoidAlgebra.lift K (Homfly.SkeinAlgebra K (x : K)⁻¹ z n) (BraidGroup n)
      ((Homfly.SkeinAlgebra.ofBraid (x : K)⁻¹ z).comp
        (BraidGroup.artinEquiv n).toMonoidHom), by
      rintro a b ⟨i⟩
      have h := Homfly.SkeinAlgebra.ofBraid_skein (x : K)⁻¹ z (k := n) i
      rw [inv_inv] at h
      simp only [map_sub, map_smul, MonoidAlgebra.lift_of, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, map_inv, BraidGroup.artinEquiv_sigma, AlgHom.commutes,
        Units.val_inv_eq_inv_val]
      rw [h, Algebra.smul_def, mul_one]⟩

/-- The map to the skein algebra sends the generator `T i` to the class of `σ i`. -/
theorem toSkeinAlgebra_T (i : Fin (n - 1)) :
    toSkeinAlgebra x z n (T i) =
      Homfly.SkeinAlgebra.ofBraid (x : K)⁻¹ z (Braid.BraidGroup.σ i) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (by
    simp only [MonoidAlgebra.lift_of, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      BraidGroup.artinEquiv_sigma])

/-- Two algebra maps out of `HeckeAlgebra K x z n` that agree on the generators are equal. -/
theorem algHom_ext_T {A : Type*} [Semiring A] [Algebra K A]
    {f g : HeckeAlgebra K x z n →ₐ[K] A} (h : ∀ i : Fin (n - 1), f (T i) = g (T i)) : f = g := by
  have key' : ((f : HeckeAlgebra K x z n →* A).comp (ofArtin x z n)) =
      (g : HeckeAlgebra K x z n →* A).comp (ofArtin x z n) :=
    Braid.BraidGroup.monoidHom_ext fun i => by
      simpa [ofArtin_σ] using h i
  have key : ∀ β : BraidGroup n, f (ofBraid β) = g (ofBraid β) := fun β => by
    have h1 := congrArg (fun φ : Braid.BraidGroup n →* A => φ (BraidGroup.artinEquiv n β)) key'
    simpa [ofArtin] using h1
  refine RingQuot.ringQuot_ext' K f g ?_
  refine (MonoidAlgebra.lift K A (BraidGroup n)).symm.injective ?_
  exact MonoidHom.ext fun β => key β

/-- The isomorphism between the two quotients of the group algebra of the braid group: the
algebra `HeckeAlgebra K x z n`, with relation `x⁻¹ σ_i - x σ_i⁻¹ = z`, and the skein algebra of
braids `Homfly.SkeinAlgebra K x⁻¹ z n`, with relation `t σ_i - t⁻¹ σ_i⁻¹ = z` for `t = x⁻¹`. -/
noncomputable def skeinEquiv :
    HeckeAlgebra K x z n ≃ₐ[K] Homfly.SkeinAlgebra K (x : K)⁻¹ z n :=
  AlgEquiv.ofAlgHom (toSkeinAlgebra x z n) (ofSkeinAlgebra x z n)
    (Homfly.SkeinAlgebra.algHom_ext _ z fun i => by
      rw [AlgHom.comp_apply, ofSkeinAlgebra_ofBraid_σ, toSkeinAlgebra_T, AlgHom.id_apply])
    (algHom_ext_T x z n fun i => by
      rw [AlgHom.comp_apply, toSkeinAlgebra_T, ofSkeinAlgebra_ofBraid_σ, AlgHom.id_apply])

/-- The isomorphism of the two quotients sends the generator `T i` to the class of the Artin
generator `σ i`. -/
theorem skeinEquiv_T (i : Fin (n - 1)) :
    skeinEquiv x z n (T i) =
      Homfly.SkeinAlgebra.ofBraid (x : K)⁻¹ z (Braid.BraidGroup.σ i) :=
  toSkeinAlgebra_T x z n i

/-- The isomorphism of the two quotients for any scalar `t` inverse to `x`, matching the
generator `T i` with the class of the Artin generator `σ i`. -/
theorem exists_algEquiv_skeinAlgebra (t : K) (ht : t * x = 1) :
    ∃ e : HeckeAlgebra K x z n ≃ₐ[K] Homfly.SkeinAlgebra K t z n,
      ∀ i : Fin (n - 1), e (T i) = Homfly.SkeinAlgebra.ofBraid t z (Braid.BraidGroup.σ i) := by
  obtain rfl : t = (x : K)⁻¹ := eq_inv_of_mul_eq_one_left ht
  exact ⟨skeinEquiv x z n, skeinEquiv_T x z n⟩

end HeckeAlgebra
