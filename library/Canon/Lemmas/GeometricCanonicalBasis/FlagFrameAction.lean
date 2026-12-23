import Canon.Lemmas.GeometricCanonicalBasis.FlagRepresentable
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Changes of frames for representations with a stable flag

A family of invertible matrices of functions on `T`, one for each vertex, acts on the families of
representations over `T` and on the flags that they stabilise.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry Matrix

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {m n : ℕ} {μ : Fin m → ℕ} {T T' : Scheme.{u}}

/-- The linear map of a matrix of functions on the stalk at `t`. -/
noncomputable def stalkLin {n' : ℕ} (g : Matrix (Fin n') (Fin n) Γ(T, ⊤)) (t : T) :
    (Fin n → T.presheaf.stalk t) →ₗ[T.presheaf.stalk t] (Fin n' → T.presheaf.stalk t) :=
  (g.map (T.presheaf.germ ⊤ t trivial)).mulVecLin

/-- On stalks, a product of matrices acts as the composite of the two maps. -/
theorem stalkLin_mul {n' n'' : ℕ} (g : Matrix (Fin n') (Fin n) Γ(T, ⊤))
    (h : Matrix (Fin n) (Fin n'') Γ(T, ⊤)) (t : T) :
    stalkLin (g * h) t = stalkLin g t ∘ₗ stalkLin h t := by
  rw [stalkLin, Matrix.map_mul, Matrix.mulVecLin_mul]
  rfl

/-- On stalks, the unit matrix acts as the identity. -/
theorem stalkLin_one (t : T) : stalkLin (1 : Matrix (Fin n) (Fin n) Γ(T, ⊤)) t = LinearMap.id := by
  rw [stalkLin, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mulVecLin_one]

/-- The flag that consists of the images of the steps of a flag under an invertible matrix. -/
noncomputable def BundleFlag.act (g : GL (Fin n) Γ(T, ⊤)) (V : BundleFlag n μ T) :
    BundleFlag n μ T where
  sub t r := (V.sub t r).map (stalkLin g.1 t)
  exists_basis t := by
    obtain ⟨U, hU, b, hb⟩ := V.exists_basis t
    let φ : Γ(T, ⊤) →+* Γ(T, U) := (T.presheaf.map (homOfLE le_top).op).hom
    refine ⟨U, hU, b.map (Matrix.toLin'OfInv (M := g⁻¹.1.map φ) (M' := g.1.map φ) ?_ ?_),
      fun s hs r => ?_⟩
    · rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [hb s hs, Submodule.map_span, Set.image_image]
      congr 2
      ext j a
      have hφ : (g.1.map φ).map (T.presheaf.germ U s hs) =
          g.1.map (T.presheaf.germ ⊤ s trivial) := by
        ext p q
        exact TopCat.Presheaf.germ_res_apply T.presheaf (homOfLE le_top) s hs (g.1 p q)
      rw [stalkLin, ← hφ]
      exact (RingHom.map_mulVec (T.presheaf.germ U s hs).hom (g.1.map φ) (b j) a).symm

/-- The action of invertible matrices on flags commutes with pullback. -/
theorem BundleFlag.act_pullback (g : GL (Fin n) Γ(T, ⊤)) (V : BundleFlag n μ T) (f : T' ⟶ T) :
    (V.act g).pullback f = (V.pullback f).act (GeneralLinearGroup.map f.appTop.hom g) := by
  ext t r : 3
  change Submodule.span _
      ((f.stalkMap t ∘ ·) '' ((V.sub (f t) r).map (stalkLin g.1 (f t)) : Set _)) =
    (Submodule.span _ ((f.stalkMap t ∘ ·) '' (V.sub (f t) r : Set _))).map
      (stalkLin (GeneralLinearGroup.map f.appTop.hom g).1 t)
  have hg : (g.1.map (T.presheaf.germ ⊤ (f t) trivial)).map (f.stalkMap t) =
      (GeneralLinearGroup.map f.appTop.hom g).1.map (T'.presheaf.germ ⊤ t trivial) := by
    ext p q
    exact Scheme.Hom.germ_stalkMap_apply f ⊤ t trivial _
  rw [Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  congr 2
  ext v a
  rw [stalkLin, stalkLin, ← hg]
  exact RingHom.map_mulVec (f.stalkMap t).hom _ v a

/-- A product of invertible matrices acts on flags by one factor after the other. -/
theorem BundleFlag.act_mul (g h : GL (Fin n) Γ(T, ⊤)) (V : BundleFlag n μ T) :
    V.act (g * h) = (V.act h).act g := by
  ext t r : 3
  exact (congrArg (fun f => (V.sub t r).map f) (stalkLin_mul g.1 h.1 t)).trans
    (Submodule.map_comp _ _ _)

/-- The unit matrix fixes every flag. -/
@[simp] theorem BundleFlag.act_one (V : BundleFlag n μ T) : V.act 1 = V := by
  ext t r : 3
  exact (congrArg (fun f => (V.sub t r).map f) (stalkLin_one t)).trans (Submodule.map_id _)

section Representation

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {d : I → ℕ} {ν : Fin m → I → ℕ}

/-- The family of representations `x` in new frames. -/
noncomputable def repAct (g : ∀ i, GL (Fin (d i)) Γ(T, ⊤)) (x : T ⟶ repSpace out inn k d) :
    T ⟶ repSpace out inn k d :=
  AffineSpace.homOfVector (x ≫ (repSpace out inn k d ↘ Spec (.of k))) fun a =>
    ((g (inn a.1)).1 * pointMatrix x a.1 * (g (out a.1))⁻¹.1) a.2.1 a.2.2

/-- The matrices of a family of representations in new frames. -/
theorem pointMatrix_repAct (g : ∀ i, GL (Fin (d i)) Γ(T, ⊤)) (x : T ⟶ repSpace out inn k d)
    (a : Ω) : pointMatrix (repAct g x) a = (g (inn a)).1 * pointMatrix x a * (g (out a))⁻¹.1 := by
  ext p q
  exact AffineSpace.homOfVector_appTop_coord _ _ _

/-- A change of frames keeps the structure morphism to the base field. -/
theorem repAct_over (g : ∀ i, GL (Fin (d i)) Γ(T, ⊤)) (x : T ⟶ repSpace out inn k d) :
    repAct g x ≫ (repSpace out inn k d ↘ Spec (.of k)) =
      x ≫ (repSpace out inn k d ↘ Spec (.of k)) :=
  AffineSpace.homOfVector_over _ _

/-- A change of frames commutes with base change. -/
theorem comp_repAct (f : T' ⟶ T) (g : ∀ i, GL (Fin (d i)) Γ(T, ⊤))
    (x : T ⟶ repSpace out inn k d) :
    f ≫ repAct g x = repAct (fun i => GeneralLinearGroup.map f.appTop.hom (g i)) (f ≫ x) := by
  refine AffineSpace.hom_ext ?_ fun ⟨a, p, q⟩ => ?_
  · rw [Category.assoc, repAct_over, repAct_over, Category.assoc]
  · refine congrFun (congrFun
      (?_ : pointMatrix (f ≫ repAct g x) a = pointMatrix (repAct _ _) a) p) q
    rw [pointMatrix_comp, pointMatrix_repAct, pointMatrix_repAct, pointMatrix_comp, ← map_inv]
    exact (Matrix.map_mul (f := f.appTop.hom)).trans
      (congrArg (· * _) (Matrix.map_mul (f := f.appTop.hom)))

/-- A product of frame changes acts on representations by one factor after the other. -/
theorem repAct_mul (g h : ∀ i, GL (Fin (d i)) Γ(T, ⊤)) (x : T ⟶ repSpace out inn k d) :
    repAct (g * h) x = repAct g (repAct h x) := by
  refine AffineSpace.hom_ext ?_ fun ⟨a, p, q⟩ => ?_
  · rw [repAct_over, repAct_over, repAct_over]
  · refine congrFun (congrFun (?_ : pointMatrix (repAct (g * h) x) a = pointMatrix _ a) p) q
    rw [pointMatrix_repAct, pointMatrix_repAct, pointMatrix_repAct]
    simp [Matrix.mul_assoc]

/-- The trivial change of frames fixes every family of representations. -/
@[simp] theorem repAct_one (x : T ⟶ repSpace out inn k d) : repAct 1 x = x := by
  refine AffineSpace.hom_ext (repAct_over _ _) fun ⟨a, p, q⟩ => ?_
  refine congrFun (congrFun (?_ : pointMatrix (repAct 1 x) a = pointMatrix _ a) p) q
  rw [pointMatrix_repAct]
  simp

/-- A stable flag stays stable when the representation and the flag are written in new frames. -/
theorem IsStableFlag.act {x : T ⟶ repSpace out inn k d}
    {V : ∀ i, BundleFlag (d i) (fun r => ν r i) T} (h : IsStableFlag x V)
    (g : ∀ i, GL (Fin (d i)) Γ(T, ⊤)) : IsStableFlag (repAct g x) fun i => (V i).act (g i) := by
  rintro t r a _ ⟨v, hv, rfl⟩
  refine ⟨_, h t r a v hv, ?_⟩
  change (stalkLin (g (inn a)).1 t ∘ₗ stalkLin (pointMatrix x a) t) v =
    (stalkLin (pointMatrix (repAct g x) a) t ∘ₗ stalkLin (g (out a)).1 t) v
  rw [← stalkLin_mul, ← stalkLin_mul, pointMatrix_repAct, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]

end Representation

end ComparisonTheorems.GeometricCanonicalBasis
