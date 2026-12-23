import Canon.Lemmas.GeometricCanonicalBasis.Comparison.AdicUnits
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Roots
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# The tower of root covers of the punctured line

Let `k` be an algebraically closed field and `ℓ` a prime that is invertible in `k`. The punctured
line `Spec k[T;T⁻¹]` has the cover `Spec k[ℤ[1/ℓ]]`, over which the coordinate `T` has compatible
`ℓ ^ n`-th roots for all `n`. We show that this is a torsor under the group `ℤ_ℓ` of `ℓ`-adic
integers that is trivial over all affine schemes on which étale covers split.

Homomorphisms on the group algebra of `ℤ[1/ℓ]` are homomorphisms from `ℤ[1/ℓ]` to the group of
units, that is, sequences of units in which every member is the `ℓ`-th power of the next one. Two of
them that agree on `T` differ by an element of the Tate module of the units.

## Main definitions

* `rootCover`: the cover of the punctured line by the spectrum of `k[ℤ[1/ℓ]]`.
* `rootTwist`: the endomorphisms of `k[ℤ[1/ℓ]]` that give the action of `ℤ_ℓ` on the cover.

## Main results

* `exists_comp_rootMap_eq`: the cover has a section over a ring on which étale covers split.
* `exists_homeomorph_rootCover`: over such a ring the cover is the product with `ℤ_ℓ`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry LaurentPolynomial AddCommGroup TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

section Hom

variable {ℓ : ℕ} {N : Type*} [AddCommGroup N]

/-- The families in which every member is `ℓ` times the next one. -/
def rootSequences (ℓ : ℕ) (N : Type*) [AddCommGroup N] : Submodule ℤ (ℕ → N) where
  carrier := {b | ∀ n, (ℓ : ℤ) • b (n + 1) = b n}
  add_mem' h h' n := by rw [Pi.add_apply, smul_add, h, h', Pi.add_apply]
  zero_mem' n := smul_zero _
  smul_mem' c b h n := by rw [Pi.smul_apply, smul_comm, h, Pi.smul_apply]

/-- A family in which every member is `ℓ` times the next one extends to `ℤ[1/ℓ]`. -/
theorem exists_invSelf_pow_eq (b : rootSequences ℓ N) :
    ∃ f : Localization.Away (ℓ : ℤ) →+ N,
      ∀ n, f (IsLocalization.Away.invSelf (ℓ : ℤ) ^ n) = b.1 n := by
  have h : IsUnit (algebraMap ℤ (Module.End ℤ (rootSequences ℓ N)) ℓ) := by
    refine (Module.End.isUnit_iff _).2 ⟨(injective_iff_map_eq_zero _).2 fun c hc ↦ ?_, fun c ↦ ?_⟩
    · refine Subtype.ext (funext fun n ↦ ?_)
      rw [← c.2]
      exact congrFun (congrArg Subtype.val hc) (n + 1)
    · exact ⟨⟨fun n ↦ c.1 (n + 1), fun n ↦ c.2 (n + 1)⟩, Subtype.ext (funext c.2)⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : Localization.Away (ℓ : ℤ) →+ rootSequences ℓ N, φ 1 = b := by
    let _ : Module ℤ (Localization.Away (ℓ : ℤ)) := Algebra.toModule
    have h' (x : Submonoid.powers (ℓ : ℤ)) :
        IsUnit (algebraMap ℤ (Module.End ℤ (rootSequences ℓ N)) x) := by
      obtain ⟨n, hn⟩ := x.2
      rw [← hn, map_pow]
      exact h.pow n
    refine ⟨(IsLocalizedModule.lift _ (Algebra.linearMap ℤ (Localization.Away (ℓ : ℤ)))
      (LinearMap.toSpanSingleton ℤ _ b) h').toAddMonoidHom, ?_⟩
    refine (congrArg _ (map_one (algebraMap ℤ _)).symm).trans ?_
    exact (IsLocalizedModule.lift_apply _ _ _ h' 1).trans (one_smul ℤ b)
  have hb (c : rootSequences ℓ N) (n : ℕ) : (ℓ : ℤ) ^ n • c.1 n = c.1 0 := by
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ, mul_smul, c.2, ih]
  refine ⟨(LinearMap.proj 0 ∘ₗ (rootSequences ℓ N).subtype).toAddMonoidHom.comp φ, fun n ↦ ?_⟩
  have h₁ : (ℓ : ℤ) ^ n • φ (IsLocalization.Away.invSelf (ℓ : ℤ) ^ n) = b := by
    rw [← map_zsmul, zsmul_eq_mul, ← eq_intCast (algebraMap ℤ (Localization.Away (ℓ : ℤ))),
      map_pow, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, hφ]
  conv_rhs => rw [← h₁]
  exact (hb _ n).symm

/-- Elements of `ℤ[1/ℓ]` are multiples of powers of `1/ℓ`. -/
theorem exists_zsmul_invSelf_pow (m : Localization.Away (ℓ : ℤ)) :
    ∃ (n : ℕ) (a : ℤ), m = a • IsLocalization.Away.invSelf (ℓ : ℤ) ^ n := by
  obtain ⟨a, ⟨_, n, rfl⟩, h⟩ := IsLocalization.exists_mk'_eq (.powers (ℓ : ℤ)) m
  refine ⟨n, a, h.symm.trans (IsLocalization.mk'_eq_iff_eq_mul.2 ?_)⟩
  rw [zsmul_eq_mul, mul_assoc, map_pow, ← mul_pow, mul_comm (IsLocalization.Away.invSelf _),
    IsLocalization.Away.mul_invSelf, one_pow, mul_one, eq_intCast]

/-- Homomorphisms on `ℤ[1/ℓ]` that agree on the powers of `1/ℓ` are equal. -/
theorem hom_ext_invSelf_pow {f f' : Localization.Away (ℓ : ℤ) →+ N}
    (h : ∀ n, f (IsLocalization.Away.invSelf (ℓ : ℤ) ^ n) =
      f' (IsLocalization.Away.invSelf (ℓ : ℤ) ^ n)) : f = f' := by
  refine AddMonoidHom.ext fun m ↦ ?_
  obtain ⟨n, a, rfl⟩ := exists_zsmul_invSelf_pow m
  rw [map_zsmul, map_zsmul, h]

/-- Homomorphisms on `ℤ[1/ℓ]` that are zero on the integers give elements of the Tate module. -/
theorem exists_tateModule_eq {f : Localization.Away (ℓ : ℤ) →+ N} (h : f 1 = 0) :
    ∃ u : tateModule N (ℓ : ℤ), ∀ n, u.1 n = f (IsLocalization.Away.invSelf (ℓ : ℤ) ^ n) := by
  have h' : (ℓ : Localization.Away (ℓ : ℤ)) * IsLocalization.Away.invSelf (ℓ : ℤ) = 1 := by
    rw [← IsLocalization.Away.mul_invSelf (S := Localization.Away (ℓ : ℤ)) (ℓ : ℤ), eq_intCast,
      Int.cast_natCast]
  refine ⟨⟨fun n ↦ f (IsLocalization.Away.invSelf (ℓ : ℤ) ^ n), fun n ↦ ?_, fun n ↦ ?_⟩,
    fun _ ↦ rfl⟩
  · rw [← map_zsmul, zsmul_eq_mul, Int.cast_pow, Int.cast_natCast, ← mul_pow, h', one_pow, h]
  · rw [← map_zsmul, zsmul_eq_mul, Int.cast_natCast, pow_succ', ← mul_assoc, h', one_mul]

end Hom

section Character

variable {k : Type u} [Field k] {ℓ : ℕ}

/-- The character of `ℤ[1/ℓ]` that belongs to an element of the Tate module. -/
noncomputable def rootCharacter (w : tateModule (Additive kˣ) (ℓ : ℤ)) :
    Localization.Away (ℓ : ℤ) →+ Additive kˣ :=
  (exists_invSelf_pow_eq (ℓ := ℓ) ⟨w.1, w.2.2⟩).choose

/-- The character of an element of the Tate module takes its `n`-th member at the `n`-th power of
`1/ℓ`. -/
theorem rootCharacter_invSelf_pow (w : tateModule (Additive kˣ) (ℓ : ℤ)) (n : ℕ) :
    rootCharacter w (IsLocalization.Away.invSelf (ℓ : ℤ) ^ n) = w.1 n :=
  (exists_invSelf_pow_eq (ℓ := ℓ) ⟨w.1, w.2.2⟩).choose_spec n

/-- The character of a sum is the sum of the characters. -/
theorem rootCharacter_add (w w' : tateModule (Additive kˣ) (ℓ : ℤ)) :
    rootCharacter (w + w') = rootCharacter w + rootCharacter w' := by
  refine hom_ext_invSelf_pow fun n ↦ ?_
  rw [AddMonoidHom.add_apply, rootCharacter_invSelf_pow, rootCharacter_invSelf_pow,
    rootCharacter_invSelf_pow]
  rfl

/-- The characters of the elements of the Tate module are zero on the integers. -/
theorem rootCharacter_algebraMap (w : tateModule (Additive kˣ) (ℓ : ℤ)) (a : ℤ) :
    rootCharacter w (algebraMap ℤ _ a) = 0 := by
  have h := rootCharacter_invSelf_pow w 0
  have h' := w.2.1 0
  rw [pow_zero, one_smul] at h'
  rw [eq_intCast, ← zsmul_one, map_zsmul, ← pow_zero (IsLocalization.Away.invSelf (ℓ : ℤ)), h, h',
    smul_zero]

end Character

section Units

variable {k G : Type*} [CommRing k] [AddCommGroup G] {B C : Type*} [CommRing B] [Algebra k B]
  [CommRing C] [Algebra k C]

/-- The units that are the images of the elements of the group under a homomorphism on a group
algebra. -/
noncomputable def groupUnits (j : AddMonoidAlgebra k G →ₐ[k] B) : G →+ Additive Bˣ :=
  (((AddMonoidAlgebra.lift k B G).symm j).toHomUnits).toAdditiveRight

/-- The unit of an element of the group is the image of its basis vector. -/
theorem coe_groupUnits (j : AddMonoidAlgebra k G →ₐ[k] B) (m : G) :
    ((groupUnits j m).toMul : B) = j (.single m 1) := rfl

/-- The units of a composite are the images of the units. -/
theorem groupUnits_comp (f : B →ₐ[k] C) (j : AddMonoidAlgebra k G →ₐ[k] B) (m : G) :
    groupUnits (f.comp j) m = unitsMap f.toRingHom (groupUnits j m) :=
  Additive.toMul.injective (Units.ext rfl)

/-- Homomorphisms on a group algebra are equal when they have the same units. -/
theorem groupUnits_ext {j j' : AddMonoidAlgebra k G →ₐ[k] B}
    (h : ∀ m, groupUnits j m = groupUnits j' m) : j = j' :=
  (AddMonoidAlgebra.lift k B G).symm.injective <| MonoidHom.ext fun m ↦
    congrArg (fun u : Additive Bˣ ↦ (u.toMul : B)) (h m.toAdd)

/-- Homomorphisms to the group of units give homomorphisms on the group algebra. -/
theorem exists_groupUnits_eq (f : G →+ Additive Bˣ) :
    ∃ j : AddMonoidAlgebra k G →ₐ[k] B, ∀ m, groupUnits j m = f m :=
  ⟨AddMonoidAlgebra.lift k B G ((Units.coeHom B).comp f.toMultiplicativeLeft),
    fun m ↦ Additive.toMul.injective (Units.ext <| by
      rw [coe_groupUnits, AddMonoidAlgebra.lift_single, one_smul]; rfl)⟩

/-- The values of a homomorphism on the elements of the group can be multiplied by the values of a
character. -/
theorem exists_groupUnits_eq_add (j : AddMonoidAlgebra k G →ₐ[k] B) (f : G →+ Additive kˣ) :
    ∃ t : AddMonoidAlgebra k G →ₐ[k] B, ∀ m, groupUnits t m =
      groupUnits j m + unitsMap (algebraMap k B) (f m) :=
  exists_groupUnits_eq (groupUnits j + (unitsMap (algebraMap k B)).comp f)

end Units

section Ring

variable (k : Type u) [Field k] (ℓ : ℕ)

/-- The map of group algebras `k[ℤ] → k[ℤ[1/ℓ]]`. -/
noncomputable def rootMap : k[T;T⁻¹] →ₐ[k] AddMonoidAlgebra k (Localization.Away (ℓ : ℤ)) :=
  AddMonoidAlgebra.mapDomainAlgHom k k (algebraMap ℤ (Localization.Away (ℓ : ℤ))).toAddMonoidHom

variable {k ℓ} {B C : Type*} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

/-- Restricted to `k[ℤ]`, a homomorphism has the units that belong to the integers. -/
theorem groupUnits_comp_rootMap (j : AddMonoidAlgebra k (Localization.Away (ℓ : ℤ)) →ₐ[k] B)
    (a : ℤ) : groupUnits (j.comp (rootMap k ℓ)) a = groupUnits j (algebraMap ℤ _ a) :=
  Additive.toMul.injective <| Units.ext <| congrArg j AddMonoidAlgebra.mapDomain_single

/-- The endomorphism of `k[ℤ[1/ℓ]]` that multiplies the elements of the group by the values of the
character of an element of the Tate module. -/
noncomputable def rootTwist (w : tateModule (Additive kˣ) (ℓ : ℤ)) :
    AddMonoidAlgebra k (Localization.Away (ℓ : ℤ)) →ₐ[k]
      AddMonoidAlgebra k (Localization.Away (ℓ : ℤ)) :=
  (exists_groupUnits_eq_add (AlgHom.id k (AddMonoidAlgebra k (Localization.Away (ℓ : ℤ))))
    (rootCharacter w)).choose

/-- The units of the twist are the elements of the group times the values of the character. -/
theorem groupUnits_rootTwist (w : tateModule (Additive kˣ) (ℓ : ℤ))
    (m : Localization.Away (ℓ : ℤ)) : groupUnits (rootTwist w) m =
      groupUnits (AlgHom.id k (AddMonoidAlgebra k (Localization.Away (ℓ : ℤ)))) m +
        unitsMap (algebraMap k _) (rootCharacter w m) :=
  (exists_groupUnits_eq_add (AlgHom.id k (AddMonoidAlgebra k (Localization.Away (ℓ : ℤ))))
    (rootCharacter w)).choose_spec m

/-- Composition with a twist multiplies the units by the values of the character. -/
theorem groupUnits_comp_rootTwist (j : AddMonoidAlgebra k (Localization.Away (ℓ : ℤ)) →ₐ[k] B)
    (w : tateModule (Additive kˣ) (ℓ : ℤ)) (m : Localization.Away (ℓ : ℤ)) :
    groupUnits (j.comp (rootTwist w)) m =
      groupUnits j m + unitsMap (algebraMap k B) (rootCharacter w m) := by
  rw [groupUnits_comp, groupUnits_rootTwist]
  exact Additive.toMul.injective <| Units.ext <| (map_mul j _ _).trans (congrArg _ (j.commutes _))

/-- The twists fix `k[ℤ]`. -/
theorem rootTwist_comp_rootMap (w : tateModule (Additive kˣ) (ℓ : ℤ)) :
    (rootTwist w).comp (rootMap k ℓ) = rootMap k ℓ := by
  refine groupUnits_ext fun a ↦ ?_
  rw [groupUnits_comp_rootMap, groupUnits_rootTwist, rootCharacter_algebraMap, map_zero, add_zero,
    ← groupUnits_comp_rootMap, AlgHom.id_comp]

/-- The twist of a sum is the composite of the twists. -/
theorem rootTwist_comp_rootTwist (w w' : tateModule (Additive kˣ) (ℓ : ℤ)) :
    (rootTwist w).comp (rootTwist w') = rootTwist (w + w') := by
  refine groupUnits_ext fun m ↦ ?_
  rw [groupUnits_comp_rootTwist, groupUnits_rootTwist, groupUnits_rootTwist, rootCharacter_add,
    add_assoc, ← map_add]
  rfl

end Ring

section Sections

variable {k : Type u} [Field k] {ℓ : ℕ} [Fact ℓ.Prime] {x : tateModule (Additive kˣ) (ℓ : ℤ)}
  {C D : Type*} [CommRing C] [Algebra k C] [CommRing D] [Algebra k D] {i : C →ₐ[k] D}
  {j : AddMonoidAlgebra k (Localization.Away (ℓ : ℤ)) →ₐ[k] D}
  {s : AddMonoidAlgebra k (Localization.Away (ℓ : ℤ)) →ₐ[k] C} {σ : ℤ_[ℓ] → D →ₐ[k] C}

/-- The characters depend locally constantly on the `ℓ`-adic integer. -/
theorem isLocallyConstant_rootCharacter (m : Localization.Away (ℓ : ℤ)) :
    IsLocallyConstant fun z : ℤ_[ℓ] ↦ rootCharacter (z • x) m := by
  obtain ⟨n, a, rfl⟩ := exists_zsmul_invSelf_pow m
  simp_rw [map_zsmul, rootCharacter_invSelf_pow, smul_tateModule_apply]
  exact (continuous_iff_isLocallyConstant.1 continuous_id n).comp fun b ↦ a • b.val • x.1 n

/-- The sections depend locally constantly on the `ℓ`-adic integer. -/
theorem isLocallyConstant_section (hij : i.range ⊔ j.range = ⊤)
    (hi : ∀ z, (σ z).comp i = .id k C) (hj : ∀ z, (σ z).comp j = s.comp (rootTwist (z • x)))
    (d : D) : IsLocallyConstant fun z ↦ σ z d := by
  let S : Subalgebra k D :=
    { carrier := {d | IsLocallyConstant fun z ↦ σ z d}
      mul_mem' {a b} h h' := by
        have := IsLocallyConstant.mul h h'
        simpa only [Set.mem_ofPred_eq, map_mul]
      add_mem' {a b} h h' := by
        have := IsLocallyConstant.add h h'
        simpa only [Set.mem_ofPred_eq, map_add]
      algebraMap_mem' r := .of_constant _ fun z z' ↦ ((σ z).commutes r).trans
        ((σ z').commutes r).symm }
  suffices h : S = ⊤ from (h ▸ Algebra.mem_top : d ∈ S)
  refine top_le_iff.1 (hij ▸ sup_le ?_ ?_)
  · rintro _ ⟨c, rfl⟩
    exact .of_constant _ fun z z' ↦ (DFunLike.congr_fun (hi z) c).trans
      (DFunLike.congr_fun (hi z') c).symm
  · rintro _ ⟨a, rfl⟩
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => exact (map_zero j).symm ▸ S.zero_mem
    | add f g h h' => exact (map_add j f g).symm ▸ S.add_mem h h'
    | single m r =>
      have h : j (.single m 1) ∈ S := by
        have h' := (isLocallyConstant_rootCharacter (x := x) m).comp
          fun u ↦ ((groupUnits s m + unitsMap (algebraMap k C) u).toMul : C)
        have e : (fun z ↦ σ z (j (.single m 1))) = _ := funext fun z ↦ congrArg
          (fun u : Additive Cˣ ↦ (u.toMul : C)) ((congrArg (groupUnits · m) (hj z)).trans
            (groupUnits_comp_rootTwist s (z • x) m))
        exact (congrArg IsLocallyConstant e).mpr h'
      have := S.smul_mem h r
      rwa [← map_smul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one] at this

/-- The sections identify the spectrum of `D` with the product of the spectrum of `C` and the
`ℓ`-adic integers. -/
theorem exists_homeomorph_section (hx : ∀ n, addOrderOf (x.1 n) = ℓ ^ n)
    (hs : (i.comp s).comp (rootMap k ℓ) = j.comp (rootMap k ℓ)) (hij : i.range ⊔ j.range = ⊤)
    (hi : ∀ z, (σ z).comp i = .id k C) (hj : ∀ z, (σ z).comp j = s.comp (rootTwist (z • x))) :
    ∃ e : PrimeSpectrum C × ℤ_[ℓ] ≃ₜ PrimeSpectrum D,
      ∀ p z, e (p, z) = PrimeSpectrum.comap (σ z).toRingHom p := by
  obtain ⟨u, hu⟩ := exists_tateModule_eq (f := groupUnits j - groupUnits (i.comp s)) (by
    have h := congrArg (groupUnits · 1) hs
    simp only [groupUnits_comp_rootMap, map_one] at h
    exact sub_eq_zero.2 h.symm)
  have h₁ (p : PrimeSpectrum C) (z : ℤ_[ℓ]) :
      tateValues hx u (PrimeSpectrum.comap (σ z).toRingHom p) = z := by
    have h : HasValues x (tateMap ℓ (unitsMap (σ z).toRingHom) u) fun _ ↦ z := by
      refine hasValues_iff.2 fun n P ↦ ?_
      have : unitsMap (σ z).toRingHom (u.1 n) = unitsMap (algebraMap k C) ((z • x).1 n) := by
        rw [hu, AddMonoidHom.sub_apply, map_sub, ← groupUnits_comp, ← groupUnits_comp,
          ← AlgHom.comp_assoc, hi, hj, AlgHom.id_comp, groupUnits_comp_rootTwist,
          add_sub_cancel_left, rootCharacter_invSelf_pow]
      have := sub_eq_zero.2 (congrArg (fun v : Additive Cˣ ↦ (v.toMul : C)) this)
      exact (congrArg (· ∈ P.asIdeal) this).mpr (zero_mem _)
    exact congrFun (((hasValues_tateValues hx u).map (σ z)).eq hx h) p
  have h₂ (p : PrimeSpectrum D) : PrimeSpectrum.comap (σ (tateValues hx u p)).toRingHom
      (PrimeSpectrum.comap i.toRingHom p) = p := by
    let z := tateValues hx u p
    let f := Ideal.Quotient.mkₐ k p.asIdeal
    have hj' : (f.comp (i.comp (σ z))).comp j = f.comp j := by
      refine groupUnits_ext <| DFunLike.congr_fun <| hom_ext_invSelf_pow fun n ↦ ?_
      have h := congrFun (congrArg Subtype.val ((hasValues_tateValues hx u p).trans
        (map_smul (tateMap ℓ (unitsMap (algebraMap k (D ⧸ p.asIdeal)))) z x).symm)) n
      replace h : unitsMap f.toRingHom (u.1 n) = unitsMap (algebraMap k _) ((z • x).1 n) := h
      rw [hu, AddMonoidHom.sub_apply, map_sub, ← groupUnits_comp, ← groupUnits_comp] at h
      rw [AlgHom.comp_assoc, AlgHom.comp_assoc, hj, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc,
        groupUnits_comp_rootTwist, rootCharacter_invSelf_pow, AlgHom.comp_assoc]
      exact (eq_add_of_sub_eq' h).symm
    have h : i.range ⊔ j.range ≤ AlgHom.equalizer (f.comp (i.comp (σ z))) f := by
      refine sup_le ?_ ?_
      · rintro _ ⟨c, rfl⟩
        exact congrArg (fun c ↦ f (i c)) (DFunLike.congr_fun (hi z) c)
      · rintro _ ⟨a, rfl⟩
        exact DFunLike.congr_fun hj' a
    refine PrimeSpectrum.ext (Ideal.ext fun d ↦ ?_)
    have hd : f (i (σ z d)) = f d := h (hij ▸ Algebra.mem_top)
    change i (σ z d) ∈ p.asIdeal ↔ _
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
    exact (congrArg (· = 0) hd).to_iff
  refine ⟨⟨⟨fun p ↦ PrimeSpectrum.comap (σ p.2).toRingHom p.1,
    fun p ↦ (PrimeSpectrum.comap i.toRingHom p, tateValues hx u p), fun p ↦ ?_, h₂⟩, ?_, ?_⟩,
    fun _ _ ↦ rfl⟩
  · refine Prod.ext (PrimeSpectrum.ext (Ideal.ext fun c ↦ ?_)) (h₁ _ _)
    exact (congrArg (· ∈ p.1.asIdeal) (DFunLike.congr_fun (hi p.2) c)).to_iff
  · refine PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.2 ?_
    rintro _ ⟨d, rfl⟩
    refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
    filter_upwards [prod_mem_nhds ((PrimeSpectrum.basicOpen (σ p.2 d)).2.mem_nhds hp)
      ((isLocallyConstant_section hij hi hj d).eventually_eq p.2)] with q hq
    exact fun h ↦ hq.1 ((congrArg (· ∈ q.1.asIdeal) hq.2).mp h)
  · exact (PrimeSpectrum.continuous_comap _).prodMk (tateValues hx u).continuous

/-- Over a ring with étale sections the unit `T` has compatible `ℓ ^ n`-th roots. -/
theorem exists_comp_rootMap_eq {k : Type*} [Field k] {ℓ : ℕ} (hℓ : (ℓ : k) ≠ 0) {C : Type u}
    [CommRing C] [Algebra k C] [StatementNotions.HasEtaleSections C] (φ : k[T;T⁻¹] →ₐ[k] C) :
    ∃ s : AddMonoidAlgebra k (Localization.Away (ℓ : ℤ)) →ₐ[k] C, s.comp (rootMap k ℓ) = φ := by
  have hC : IsUnit (ℓ : C) := by
    simpa using (isUnit_iff_ne_zero.2 hℓ).map (algebraMap k C)
  have h (u : Additive Cˣ) : ∃ v, (ℓ : ℤ) • v = u := by
    obtain ⟨v, hv⟩ := StatementNotions.HasEtaleSections.exists_pow_eq C (N := ℓ)
      (fun h ↦ hℓ (by rw [h, Nat.cast_zero])) hC u.toMul
    exact ⟨.ofMul v, (natCast_zsmul _ _).trans (congrArg Additive.ofMul hv)⟩
  choose r hr using h
  let b (n : ℕ) : Additive Cˣ := n.rec (groupUnits φ 1) fun _ ↦ r
  obtain ⟨f, hf⟩ := exists_invSelf_pow_eq (ℓ := ℓ) ⟨b, fun _ ↦ hr _⟩
  obtain ⟨s, hs⟩ := exists_groupUnits_eq (k := k) f
  refine ⟨s, groupUnits_ext fun a ↦ ?_⟩
  have h : f 1 = groupUnits φ 1 := (congrArg f (pow_zero _)).symm.trans (hf 0)
  rw [groupUnits_comp_rootMap, hs, eq_intCast, ← zsmul_one, map_zsmul, h, ← map_zsmul, zsmul_one,
    Int.cast_id]

/-- The algebra of all `ℓ ^ n`-th roots of a unit, and its homomorphisms to a ring that has such
roots. -/
theorem exists_isPushout_rootMap {k : Type u} [Field k] {ℓ : ℕ} {C : Type u} [CommRing C]
    [Algebra k C] (s : AddMonoidAlgebra k (Localization.Away (ℓ : ℤ)) →ₐ[k] C) :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra k D) (i : C →ₐ[k] D)
      (j : AddMonoidAlgebra k (Localization.Away (ℓ : ℤ)) →ₐ[k] D)
      (σ : tateModule (Additive kˣ) (ℓ : ℤ) → D →ₐ[k] C),
      IsPushout (CommRingCat.ofHom (s.comp (rootMap k ℓ)).toRingHom)
        (CommRingCat.ofHom (rootMap k ℓ).toRingHom)
        (CommRingCat.ofHom i.toRingHom) (CommRingCat.ofHom j.toRingHom) ∧
      i.range ⊔ j.range = ⊤ ∧ (∀ w, (σ w).comp i = .id k C) ∧
      ∀ w, (σ w).comp j = s.comp (rootTwist w) := by
  let _ := (s.comp (rootMap k ℓ)).toRingHom.toAlgebra
  let _ := (rootMap k ℓ).toRingHom.toAlgebra
  have : IsScalarTower k k[T;T⁻¹] C :=
    .of_algebraMap_eq fun r ↦ ((s.comp (rootMap k ℓ)).commutes r).symm
  have : IsScalarTower k k[T;T⁻¹] (AddMonoidAlgebra k (Localization.Away (ℓ : ℤ))) :=
    .of_algebraMap_eq fun r ↦ ((rootMap k ℓ).commutes r).symm
  let t (w : tateModule (Additive kˣ) (ℓ : ℤ)) :
      AddMonoidAlgebra k (Localization.Away (ℓ : ℤ)) →ₐ[k[T;T⁻¹]] C :=
    { s.comp (rootTwist w) with
      commutes' r := DFunLike.congr_fun (congrArg s.comp (rootTwist_comp_rootMap w)) r }
  refine ⟨C ⊗[k[T;T⁻¹]] AddMonoidAlgebra k (Localization.Away (ℓ : ℤ)), inferInstance,
    inferInstance, Algebra.TensorProduct.includeLeft,
    Algebra.TensorProduct.includeRight.restrictScalars k, fun w ↦
    (Algebra.TensorProduct.lift (AlgHom.id C C) (t w) fun _ _ ↦ .all _ _).restrictScalars k,
    CommRingCat.isPushout_tensorProduct _ _ _, ?_, fun w ↦ ?_, fun w ↦ ?_⟩
  · refine top_le_iff.1 fun d _ ↦ ?_
    induction d using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add d d' h h' => exact add_mem (h trivial) (h' trivial)
    | tmul c a =>
      rw [← mul_one c, ← one_mul a, ← Algebra.TensorProduct.tmul_mul_tmul]
      exact mul_mem (Algebra.mem_sup_left ⟨c, rfl⟩) (Algebra.mem_sup_right ⟨a, rfl⟩)
  · exact AlgHom.ext fun c ↦ (congrArg (c * ·) (map_one (t w))).trans (mul_one c)
  · exact AlgHom.ext fun a ↦ one_mul _

end Sections

section Cover

variable (k : Type u) [Field k] (ℓ : ℕ)

/-- The cover of the punctured line that has all `ℓ ^ n`-th roots of the coordinate. -/
noncomputable def rootCover : Spec (.of (AddMonoidAlgebra k (Localization.Away (ℓ : ℤ)))) ⟶
    Spec (.of k[T;T⁻¹]) :=
  Spec.map (CommRingCat.ofHom (rootMap k ℓ).toRingHom)

/-- The cover `rootCover` has an endomorphism `g` such that the following holds. Over an affine
scheme `U` on which étale covers split, the cover is the product of `U` and the space of `ℓ`-adic
integers, and `g` becomes the addition of one. -/
theorem exists_homeomorph_rootCover [IsAlgClosed k] [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    ∃ (g : Spec (.of (AddMonoidAlgebra k (Localization.Away (ℓ : ℤ)))) ⟶ Spec (.of _))
      (hg : g ≫ rootCover k ℓ = rootCover k ℓ),
      ∀ {U : Scheme.{u}} [IsAffine U] [StatementNotions.HasEtaleSections Γ(U, ⊤)]
        (y : U ⟶ Spec (.of k[T;T⁻¹])),
        ∃ e : U × ℤ_[ℓ] ≃ₜ ↥(pullback y (rootCover k ℓ)),
          (∀ x z, pullback.fst y (rootCover k ℓ) (e (x, z)) = x) ∧
          ∀ x z, pullback.lift (pullback.fst y (rootCover k ℓ)) (pullback.snd _ _ ≫ g)
            (by rw [Category.assoc, hg, pullback.condition]) (e (x, z)) = e (x, z + 1) := by
  have : NeZero (ℓ : k) := ⟨hℓ⟩
  obtain ⟨x, hx⟩ := exists_tateModule_addOrderOf (ℓ := ℓ) k
  refine ⟨Spec.map (CommRingCat.ofHom (rootTwist x).toRingHom), ?_, fun {U} _ _ y ↦ ?_⟩
  · rw [rootCover, ← Spec.map_comp]
    exact congrArg (fun f : _ →ₐ[k] _ ↦ Spec.map (CommRingCat.ofHom f.toRingHom))
      (rootTwist_comp_rootMap x)
  let φ : .of k[T;T⁻¹] ⟶ Γ(U, ⊤) := Spec.preimage (U.isoSpec.inv ≫ y)
  let _ : Algebra k Γ(U, ⊤) := (φ.hom.comp (algebraMap k k[T;T⁻¹])).toAlgebra
  obtain ⟨s, hs⟩ := exists_comp_rootMap_eq (ℓ := ℓ) hℓ
    ({ φ.hom with commutes' r := rfl } : k[T;T⁻¹] →ₐ[k] Γ(U, ⊤))
  obtain ⟨D, _, _, i, j, σ, h, hij, hi, hj⟩ := exists_isPushout_rootMap s
  obtain ⟨e, he⟩ := exists_homeomorph_section (σ := fun z ↦ σ (z • x)) hx
    (AlgHom.ext fun r ↦ ConcreteCategory.congr_hom h.w r) hij (fun z ↦ hi _) (fun z ↦ hj _)
  have hy : Spec.map (CommRingCat.ofHom (s.comp (rootMap k ℓ)).toRingHom) = U.isoSpec.inv ≫ y := by
    rw [hs]
    exact Spec.map_preimage _
  have hp : IsPullback (Spec.map (CommRingCat.ofHom i.toRingHom) ≫ U.isoSpec.inv)
      (Spec.map (CommRingCat.ofHom j.toRingHom)) y (rootCover k ℓ) :=
    (isPullback_SpecMap_of_isPushout _ _ _ _ h).of_iso (.refl _) U.isoSpec.symm (.refl _) (.refl _)
      (by simp) (by simp) ((Category.comp_id _).trans hy) (by simp [rootCover])
  let m (z : ℤ_[ℓ]) : U ⟶ pullback y (rootCover k ℓ) :=
    U.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (σ (z • x)).toRingHom) ≫ hp.isoPullback.hom
  have hm (z : ℤ_[ℓ]) : m z ≫ pullback.fst _ _ = 𝟙 U := by
    have h' : CommRingCat.ofHom i.toRingHom ≫ CommRingCat.ofHom (σ (z • x)).toRingHom = 𝟙 _ :=
      congrArg (fun f : _ →ₐ[k] _ ↦ CommRingCat.ofHom f.toRingHom) (hi (z • x))
    rw [Category.assoc, Category.assoc, hp.isoPullback_hom_fst, ← Spec.map_comp_assoc, h',
      Spec.map_id]
    exact (congrArg (U.isoSpec.hom ≫ ·) (Category.id_comp _)).trans U.isoSpec.hom_inv_id
  have hm' (z : ℤ_[ℓ]) : m z ≫ pullback.snd _ _ = U.isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom (s.comp (rootTwist (z • x))).toRingHom) := by
    rw [Category.assoc, Category.assoc, hp.isoPullback_hom_snd, ← Spec.map_comp, ← hj]
    rfl
  let e' : U × ℤ_[ℓ] ≃ₜ ↥(pullback y (rootCover k ℓ)) :=
    ((Scheme.homeoOfIso U.isoSpec).prodCongr (.refl _)).trans
      (e.trans (Scheme.homeoOfIso hp.isoPullback))
  have he' (p : U) (z : ℤ_[ℓ]) : e' (p, z) = m z p := congrArg hp.isoPullback.hom (he _ z)
  refine ⟨e', fun p z ↦ ?_, fun p z ↦ ?_⟩
  · rw [he']
    exact congrArg (fun f : U ⟶ U ↦ f p) (hm z)
  · rw [he', he']
    refine (Scheme.Hom.comp_apply _ _ _).symm.trans
      (congrArg (fun f : U ⟶ pullback y (rootCover k ℓ) ↦ f p) ?_)
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hm, hm]
    · have h' : CommRingCat.ofHom (rootTwist x).toRingHom ≫
          CommRingCat.ofHom (s.comp (rootTwist (z • x))).toRingHom =
          CommRingCat.ofHom (s.comp (rootTwist ((z + 1) • x))).toRingHom := by
        rw [add_smul, one_smul, ← rootTwist_comp_rootTwist, ← CommRingCat.ofHom_comp]
        exact congrArg CommRingCat.ofHom (RingHom.ext fun _ ↦ rfl)
      rw [Category.assoc, pullback.lift_snd, reassoc_of% hm', hm', ← Spec.map_comp, h']

end Cover

end ComparisonTheorems.GeometricCanonicalBasis
