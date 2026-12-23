import Canon.Lemmas.GeometricCanonicalBasis.BundleFlag
import Canon.Lemmas.GeometricCanonicalBasis.BlockUnipotent

/-!
# First properties of partial flags of subbundles

The steps of a partial flag decrease from the whole bundle to zero, their quotients are free of the
ranks `μ r`, and these ranks add up to the rank of the bundle.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {m n : ℕ} {μ : Fin m → ℕ}

/-- The image of a basis under a homomorphism of rings is a basis. -/
private theorem exists_basis_map_ringHom {R S J κ : Type*} [CommRing R] [CommRing S]
    [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ] (φ : R →+* S)
    (b : Module.Basis J R (κ → R)) :
    ∃ b' : Module.Basis J S (κ → S), ∀ j i, b' j i = φ (b j i) := by
  have h₁ : ((Pi.basisFun R κ).toMatrix b).map φ * (b.toMatrix (Pi.basisFun R κ)).map φ = 1 := by
    rw [← Matrix.map_mul, Module.Basis.toMatrix_mul_toMatrix_flip,
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  have h₂ : (b.toMatrix (Pi.basisFun R κ)).map φ * ((Pi.basisFun R κ).toMatrix b).map φ = 1 := by
    rw [← Matrix.map_mul, Module.Basis.toMatrix_mul_toMatrix_flip,
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  have e₁ : (Matrix.toLin' (((Pi.basisFun R κ).toMatrix b).map φ)).comp
      (Matrix.toLin' ((b.toMatrix (Pi.basisFun R κ)).map φ)) = LinearMap.id := by
    rw [← Matrix.toLin'_mul, h₁, Matrix.toLin'_one]
  have e₂ : (Matrix.toLin' ((b.toMatrix (Pi.basisFun R κ)).map φ)).comp
      (Matrix.toLin' (((Pi.basisFun R κ).toMatrix b).map φ)) = LinearMap.id := by
    rw [← Matrix.toLin'_mul, h₂, Matrix.toLin'_one]
  refine ⟨(Pi.basisFun S J).map (LinearEquiv.ofLinear _ _ e₁ e₂), fun j i => ?_⟩
  simp [Module.Basis.toMatrix_apply]

namespace BundleFlag

variable {T : Scheme.{u}} (V : BundleFlag n μ T) (t : T)

/-- The stalk of a flag has a basis whose blocks span the steps. -/
private theorem exists_basis_span :
    ∃ b : Module.Basis (Σ r : Fin m, Fin (μ r)) (T.presheaf.stalk t) (Fin n → T.presheaf.stalk t),
      ∀ r : Fin (m + 1),
        V.sub t r = Submodule.span (T.presheaf.stalk t) (b '' {j | r.1 ≤ j.1.1}) := by
  obtain ⟨U, hU, b, hb⟩ := V.2 t
  obtain ⟨b', hb'⟩ := exists_basis_map_ringHom (T.presheaf.germ U t hU).hom b
  have h : (fun j i => (T.presheaf.germ U t hU).hom (b j i)) = ⇑b' :=
    funext fun j => funext fun i => (hb' j i).symm
  refine ⟨b', fun r => ?_⟩
  rw [← h]
  exact hb t hU r

/-- The first step of a partial flag is the whole bundle. -/
theorem sub_zero : V.sub t 0 = ⊤ := by
  obtain ⟨b, hb⟩ := V.exists_basis_span t
  rw [hb, Fin.val_zero]
  simp [b.span_eq]

/-- The last step of a partial flag is zero. -/
theorem sub_last : V.sub t (Fin.last m) = ⊥ := by
  obtain ⟨b, hb⟩ := V.exists_basis_span t
  rw [hb, Submodule.span_eq_bot]
  rintro _ ⟨j, hj, rfl⟩
  exact absurd j.1.2 (not_lt.2 hj)

/-- The steps of a partial flag decrease. -/
theorem sub_antitone : Antitone (V.sub t) := by
  obtain ⟨b, hb⟩ := V.exists_basis_span t
  intro r s h
  rw [hb, hb]
  exact Submodule.span_mono (Set.image_mono fun j hj =>
    show r.1 ≤ j.1.1 from le_trans (Fin.le_def.1 h) hj)

/-- The quotient with number `r` of a partial flag is locally free of rank `μ r`. -/
theorem nonempty_quotient (r : Fin m) :
    Nonempty ((V.sub t r.castSucc ⧸ (V.sub t r.succ).submoduleOf (V.sub t r.castSucc))
      ≃ₗ[T.presheaf.stalk t] (Fin (μ r) → T.presheaf.stalk t)) := by
  obtain ⟨b, hb⟩ := V.exists_basis_span t
  rw [hb, hb]
  exact nonempty_quotient_span_blocks b r

include V in
/-- The ranks of the quotients of a flag add up to the rank of the bundle. -/
theorem sum_eq [Nonempty T] : ∑ r, μ r = n := by
  obtain ⟨t⟩ := ‹Nonempty T›
  obtain ⟨b, -⟩ := V.exists_basis_span t
  simpa using (Module.finrank_eq_card_basis b).symm

end BundleFlag

/-- The trivial bundle has exactly one partial flag with a single quotient. -/
instance {n : ℕ} {μ : Fin 1 → ℕ} {T : Scheme.{u}} : Subsingleton (BundleFlag n μ T) where
  allEq V W := by
    ext t r : 3
    obtain rfl | rfl : r = 0 ∨ r = Fin.last 1 :=
      (by decide : ∀ r : Fin (1 + 1), r = 0 ∨ r = Fin.last 1) r
    · rw [V.sub_zero, W.sub_zero]
    · rw [V.sub_last, W.sub_last]

/-- If the `μ r` add up to `n`, the trivial bundle of rank `n` has a partial flag of type `μ`. -/
theorem nonempty_bundleFlag {m n : ℕ} {μ : Fin m → ℕ} (h : ∑ r, μ r = n) (T : Scheme.{u}) :
    Nonempty (BundleFlag n μ T) := by
  let e : (Σ r : Fin m, Fin (μ r)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr h)
  refine ⟨⟨fun t r => Submodule.span _ ((fun j => Pi.single (e j) 1) '' {j | r.1 ≤ j.1.1}),
    fun t => ⟨⊤, trivial, (Pi.basisFun _ _).reindex e.symm, fun s hs r => ?_⟩⟩⟩
  congr 2
  ext j a
  simp [Pi.single_apply, apply_ite]

end ComparisonTheorems.GeometricCanonicalBasis
