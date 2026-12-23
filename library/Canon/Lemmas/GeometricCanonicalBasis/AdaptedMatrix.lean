import Canon.Lemmas.GeometricCanonicalBasis.FlagRepresentable

/-!
# Adapted bases of flags of subbundles as matrices

Near every point a partial flag in a trivial vector bundle has an adapted basis, given by an
invertible matrix of functions. A matrix of functions maps one flag into another one if and only if
it is block triangular in the adapted bases.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- If `M G = H Z`, then `M` maps the columns of `G` to the linear combinations of the columns of
`H` with coefficients in `Z`, after every ring homomorphism. -/
theorem mulVec_map_of_mul_eq {R S κ κ' J J' : Type*} [CommRing R] [CommRing S] [Fintype κ]
    [Fintype J'] {M : Matrix κ' κ R} {G : Matrix κ J R} {H : Matrix κ' J' R} {Z : Matrix J' J R}
    (h : M * G = H * Z) (φ : R →+* S) (q : J) :
    (M.map φ).mulVec (fun a => φ (G a q)) = ∑ p, φ (Z p q) • fun a => φ (H a p) := by
  have e := congrArg (fun M : Matrix _ _ R => M.map φ) h
  rw [Matrix.map_mul, Matrix.map_mul] at e
  ext b
  refine (congrFun (congrFun e b) q).trans ?_
  rw [Matrix.mul_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

variable {m n n' : ℕ} {μ μ' : Fin m → ℕ} {T T' : Scheme.{u}}

/-- The columns of the matrix `G`, with inverse `G'`, form a basis that is adapted to the flag
`V`. -/
structure BundleFlag.IsAdapted (V : BundleFlag n μ T)
    (G : Matrix (Fin n) (Σ r, Fin (μ r)) Γ(T, ⊤)) (G' : Matrix (Σ r, Fin (μ r)) (Fin n) Γ(T, ⊤)) :
    Prop where
  mul_inv : G * G' = 1
  inv_mul : G' * G = 1
  sub (t : T) (r : Fin (m + 1)) :
    V.sub t r = flagStep level (fun j a => T.presheaf.germ ⊤ t trivial (G a j)) r

/-- The matrix `M` maps every step of the flag `V` into the same step of the flag `V'`. -/
def BundleFlag.MapsTo (V : BundleFlag n μ T) (V' : BundleFlag n' μ' T)
    (M : Matrix (Fin n') (Fin n) Γ(T, ⊤)) : Prop :=
  ∀ (t : T) (r : Fin (m + 1)), ∀ v ∈ V.sub t r,
    (M.map (T.presheaf.germ ⊤ t trivial)).mulVec v ∈ V'.sub t r

namespace BundleFlag.IsAdapted

variable {V : BundleFlag n μ T} {V' : BundleFlag n' μ' T}
  {G : Matrix (Fin n) (Σ r, Fin (μ r)) Γ(T, ⊤)} {G' : Matrix (Σ r, Fin (μ r)) (Fin n) Γ(T, ⊤)}
  {H : Matrix (Fin n') (Σ r, Fin (μ' r)) Γ(T, ⊤)} {H' : Matrix (Σ r, Fin (μ' r)) (Fin n') Γ(T, ⊤)}

/-- The inverse image of an adapted basis is adapted to the inverse image of the flag. -/
theorem pullback (h : V.IsAdapted G G') (f : T' ⟶ T) :
    (V.pullback f).IsAdapted (G.map f.appTop) (G'.map f.appTop) where
  mul_inv := by
    rw [← Matrix.map_one f.appTop.hom (map_zero _) (map_one _), ← h.mul_inv]
    exact (Matrix.map_mul (f := f.appTop.hom)).symm
  inv_mul := by
    rw [← Matrix.map_one f.appTop.hom (map_zero _) (map_one _), ← h.inv_mul]
    exact (Matrix.map_mul (f := f.appTop.hom)).symm
  sub t r := by
    change Submodule.span _ ((f.stalkMap t ∘ ·) '' (V.sub (f t) r : Set (Fin n → _))) = _
    rw [h.sub]
    refine (flagStep_comp (f.stalkMap t).hom level _ r).trans ?_
    congr 1
    ext j a
    exact Scheme.Hom.germ_stalkMap_apply f ⊤ t trivial _

/-- The columns of an adapted matrix form a basis of the stalk. -/
theorem exists_basis (h : V.IsAdapted G G') (t : T) :
    ∃ b : Module.Basis (Σ r, Fin (μ r)) (T.presheaf.stalk t) (Fin n → T.presheaf.stalk t),
      ⇑b = fun j a => T.presheaf.germ ⊤ t trivial (G a j) := by
  let φ := (T.presheaf.germ ⊤ t trivial).hom
  have h₁ : G.map φ * G'.map φ = 1 := by
    rw [← Matrix.map_mul, h.mul_inv, Matrix.map_one φ (map_zero _) (map_one _)]
  have h₂ : G'.map φ * G.map φ = 1 := by
    rw [← Matrix.map_mul, h.inv_mul, Matrix.map_one φ (map_zero _) (map_one _)]
  refine ⟨.ofEquivFun (Matrix.toLin'OfInv h₁ h₂), funext fun j => ?_⟩
  rw [Module.Basis.coe_ofEquivFun]
  ext a
  simp [Matrix.toLin'OfInv, φ]

/-- A matrix maps one flag into another one if and only if it is block triangular in adapted
bases. -/
theorem mapsTo_iff (h : V.IsAdapted G G') (h' : V'.IsAdapted H H')
    {M : Matrix (Fin n') (Fin n) Γ(T, ⊤)} :
    V.MapsTo V' M ↔ ∀ p q, level p < level q → (H' * M * G) p q = 0 := by
  have e : M * G = H * (H' * M * G) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h'.mul_inv, Matrix.one_mul]
  have key (t : T) := mulVec_map_of_mul_eq e (T.presheaf.germ ⊤ t trivial).hom
  constructor
  · intro hM p q hpq
    refine section_ext fun t => Eq.trans ?_ (map_zero _).symm
    obtain ⟨b, hb⟩ := h'.exists_basis t
    have hq := hM t q.1.castSucc _ (by rw [h.sub]; exact mem_flagStep _ _ (le_refl (level q)))
    rw [h'.sub, ← hb] at hq
    exact eq_zero_of_mem_flagStep b ((key t q).trans (by rw [hb])) hq hpq
  · intro hM t r v hv
    rw [h.sub] at hv
    rw [h'.sub]
    exact mulVec_mem_flagStep (key t) (fun p q hpq => by rw [hM p q hpq, map_zero]) hv

end BundleFlag.IsAdapted

/-- Near every point a finite family of flags has adapted bases. -/
theorem exists_isAdapted {I : Type u} [Finite I] {d : I → ℕ} {ν : Fin m → I → ℕ}
    (V : ∀ i, BundleFlag (d i) (fun r => ν r i) T) (t : T) :
    ∃ (U : T.Opens) (_ : t ∈ U) (G : ∀ i, Matrix (Fin (d i)) (Σ r, Fin (ν r i)) Γ(U, ⊤))
      (G' : ∀ i, Matrix (Σ r, Fin (ν r i)) (Fin (d i)) Γ(U, ⊤)),
      ∀ i, ((V i).pullback U.ι).IsAdapted (G i) (G' i) := by
  choose σ hσ using fun i => (V i).exists_inChart t
  let U : T.Opens := ⟨_, isOpen_inChart σ V⟩
  choose u hu hVu using fun i => BundleFlag.exists_isBlockUnipotent (V := (V i).pullback U.ι)
    (σ := σ i) fun s => (BundleFlag.inChart_pullback_iff _ _).2 (s.2 i)
  exact ⟨U, hσ, fun i => chartMatrix (σ i) (u i), fun i => chartMatrixInv (σ i) (u i), fun i =>
    ⟨chartMatrix_mul_inv _ (hu i), inv_mul_chartMatrix _ (hu i), hVu i⟩⟩

end ComparisonTheorems.GeometricCanonicalBasis
