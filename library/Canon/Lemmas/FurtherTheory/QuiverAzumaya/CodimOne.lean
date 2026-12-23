/-
Large representations in codimension one are large everywhere.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Azumaya
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Commuting
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.CornerPoint
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.FamilyHom
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Fibre
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.FrobeniusInjective

/-!
# Large representations in codimension one

Suppose that the representations of `D_q(Mat(Q, d))°` over the big cell are large where one of two
coprime functions does not vanish.  Then they are large over the whole big cell.
-/

noncomputable section

universe u v

namespace FurtherTheory.QuiverAzumaya

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver ShortProofs.QuiverFinite

section Simple

variable {K Z A W : Type*} [Field K] [IsAlgClosed K] [CommRing Z] [Algebra K Z] [Ring A]
  [Algebra K A] [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Nontrivial W]

/-- A finite-dimensional representation contains one on which a central subring acts by a point. -/
theorem exists_matrix_over_point (F : Z →ₐ[K] A) (hF : ∀ z a, F z * a = a * F z)
    (π : A →ₐ[K] Module.End K W) :
    ∃ (r : ℕ) (ρ : A →ₐ[K] Matrix (Fin r) (Fin r) K) (x : Z →ₐ[K] K), r ≠ 0 ∧
      r ≤ Module.finrank K W ∧ (∀ z, ρ (F z) = Matrix.scalar (Fin r) (x z)) ∧
        ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) A), HasCorners (M.map π) → HasCorners (M.map ρ) := by
  let := Module.compHom W π.toRingHom
  have : IsScalarTower K A W := ⟨fun c a w => by
    change π (c • a) w = c • π a w
    rw [map_smul, LinearMap.smul_apply]⟩
  have : IsArtinian A W := isArtinian_of_tower K inferInstance
  obtain ⟨S, hS, -⟩ := (eq_bot_or_exists_atom_le (⊤ : Submodule A W)).resolve_left top_ne_bot
  have := isSimpleModule_iff_isAtom.2 hS
  have : FiniteDimensional K S := .of_injective (S.subtype.restrictScalars K) S.subtype_injective
  have : Nontrivial S := IsSimpleModule.nontrivial A S
  -- the central subring acts by scalars
  let φ : Z →ₐ[K] Module.End A S :=
    { toFun z :=
        { toFun s := F z • s
          map_add' := smul_add _
          map_smul' a s := by rw [RingHom.id_apply, smul_smul, smul_smul, hF] }
      map_one' := LinearMap.ext fun s => by simp
      map_mul' y z := LinearMap.ext fun s =>
        (congrArg (· • s) (map_mul F y z)).trans (mul_smul _ _ _)
      map_zero' := LinearMap.ext fun s => by simp
      map_add' y z := LinearMap.ext fun s => by simp [add_smul]
      commutes' c := LinearMap.ext fun s => by simp }
  let e := AlgEquiv.ofBijective (Algebra.ofId K (Module.End A S))
    (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed K)
  let x : Z →ₐ[K] K := e.symm.toAlgHom.comp φ
  have hx : ∀ z (s : S), F z • s = x z • s := fun z s =>
    (LinearMap.congr_fun (e.apply_symm_apply (φ z)) s).symm
  let b := Module.finBasis K S
  let ρ : A →ₐ[K] Module.End K S := Algebra.lsmul K K S
  refine ⟨_, (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp ρ, x, Module.finrank_pos.ne',
    LinearMap.finrank_le_finrank_of_injective (f := S.subtype.restrictScalars K)
      S.subtype_injective, fun z => ?_, fun M hM => ?_⟩
  · have e' : ρ (F z) = algebraMap K _ (x z) := LinearMap.ext fun s => hx z s
    exact (congrArg (LinearMap.toMatrixAlgEquiv b) e').trans
      ((LinearMap.toMatrixAlgEquiv b).commutes _)
  · have hsurj := π.rangeRestrict_surjective
    have hker : RingHom.ker π.rangeRestrict.toRingHom ≤ RingHom.ker ρ.toRingHom := fun a ha => by
      refine LinearMap.ext fun s => Subtype.ext ?_
      exact LinearMap.congr_fun (congrArg Subtype.val ha) (s : W)
    let res := π.rangeRestrict.toRingHom.liftOfSurjective hsurj ⟨ρ.toRingHom, hker⟩
    have h₁ : HasCorners (M.map π.rangeRestrict) :=
      hasCorners_of_map (f := π.range.val) Subtype.val_injective hM
    have h₂ := (h₁.map res).map (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toRingHom
    refine (congrArg HasCorners (Matrix.ext fun i j => ?_)).mp h₂
    exact congrArg (LinearMap.toMatrixAlgEquiv b)
      (π.rangeRestrict.toRingHom.liftOfSurjective_comp_apply hsurj ⟨ρ.toRingHom, hker⟩ (M i j))

end Simple

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)

/-- **Large representations in codimension one are large everywhere.** -/
theorem hasLargeModules_of_coprime [Fintype Q.I₀] {f g : FramedCoordinateRing ℂ Q d} (hf : f ≠ 0)
    (hfg : ∀ c, f ∣ g * c → f ∣ c)
    (H : ∀ (r : ℕ) (ρ : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)
      (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ), r ≠ 0 →
      (∀ z, ρ (frobeniusEmbedding Q d hℓ hℓ1 hq z) = Matrix.scalar (Fin r) (x z)) →
      (∀ v, HasCorners ((DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v).map ρ)) →
      x f ≠ 0 ∨ x g ≠ 0 → ℓ ^ (∑ e, d (Q.s e) * d (Q.t e)) ≤ r) : HasLargeModules ℓ q Q d := by
  intro W _ _ _ _ G Gs Gt hG hcorn
  obtain ⟨π, -, hπ⟩ := exists_algHom_of_isLocalizedFamily hG
  have hc : ∀ (z : FramedCoordinateRing ℂ Q d) (a : DetLocalizedQuantumQuiverAlgebra q Q d),
      frobeniusEmbedding Q d hℓ hℓ1 hq z * a = a * frobeniusEmbedding Q d hℓ hℓ1 hq z :=
    fun z a => (Subalgebra.mem_center_iff.1
      (frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq z) a).symm
  obtain ⟨r, ρ, x, hr, hle, hρ, hM⟩ :=
    exists_matrix_over_point (frobeniusEmbedding Q d hℓ hℓ1 hq) hc π
  let := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
  have : IsScalarTower ℂ (FramedCoordinateRing ℂ Q d) (DetLocalizedQuantumQuiverAlgebra q Q d) :=
    .of_algebraMap_eq fun c => ((frobeniusEmbedding Q d hℓ hℓ1 hq).commutes c).symm
  have : FaithfulSMul (FramedCoordinateRing ℂ Q d) (DetLocalizedQuantumQuiverAlgebra q Q d) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (frobeniusEmbedding_injective hℓ hℓ1 hq)
  have corner : ∀ (r : ℕ)
      (ρ : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[ℂ] Matrix (Fin r) (Fin r) ℂ)
      (x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ), r ≠ 0 →
      (∀ z, ρ (frobeniusEmbedding Q d hℓ hℓ1 hq z) = Matrix.scalar (Fin r) (x z)) →
      ∀ v, HasCorners ((FramedCoordinateRing.momentMap ℂ Q d v).map x) ↔
        HasCorners ((DetLocalizedQuantumQuiverAlgebra.momentMap q Q d v).map ρ) := by
    intro r ρ x hr hx v
    have : NeZero r := ⟨hr⟩
    exact (hasCorners_momentMap_iff hℓ hℓ1 hq hx v).symm
  have : Nonempty (Fin (ℓ ^ ∑ e, d (Q.s e) * d (Q.t e))) := ⟨⟨0, pow_pos (by omega) _⟩⟩
  obtain ⟨a, ha⟩ := exists_span_frobeniusEmbedding hℓ hℓ1 hq hc
  have hx : x (momentMinors Q d) ≠ 0 := by
    refine ((isUnit_map_momentMinors (x : FramedCoordinateRing ℂ Q d →+* ℂ)).2 fun v =>
      (corner r ρ x hr hρ v).2 (hM _ ?_)).ne_zero
    exact (congrArg HasCorners (hπ v)).mpr (hcorn v)
  have key := hasMatrixPoint_of_coprime (K := ℂ) ha (card_exponents ℓ) hf hfg (fun y hy hy' =>
    (hasMatrixPoint_iff_forall_le ha (card_exponents ℓ) y).2 fun r ρ hr hρ => by
      rw [Fintype.card_fin]
      exact H r ρ y hr hρ (fun v => (corner r ρ y hr hρ v).1
        ((isUnit_map_momentMinors (y : FramedCoordinateRing ℂ Q d →+* ℂ)).1 (.mk0 _ hy) v)) hy')
    x hx
  have hr' := (hasMatrixPoint_iff_forall_le ha (card_exponents ℓ) x).1 key r ρ hr hρ
  rw [Fintype.card_fin] at hr'
  exact hr'.trans hle

end FurtherTheory.QuiverAzumaya

end
