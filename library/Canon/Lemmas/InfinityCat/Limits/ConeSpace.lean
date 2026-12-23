import Canon.AlgebraicTopology.Quasicategory.ConeOpDuality
import Canon.Lemmas.InfinityCat.Limits.FibreLimits
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.SSet.CoconeSpaceAltSlice

/-!
# Limit cones are the cones final over their diagrams

A map to the simplicial set of cones over a diagram `p : K ⟶ X` is a map `(K ⊗ Z) ⊗ Δ[1] ⟶ X`
from the family of apexes to `p`.  So in a quasicategory a cone is a limit cone, terminal among
the cones, exactly when every boundary of cones that ends in it has a filler.

## Main definitions and results

* `InfinityCat.coneSpaceCylinder`: the cones of a map to the cone space.
* `InfinityCat.coneCylinder`: the cylinder of a single cone.
* `InfinityCat.isLimitCone_iff_isFinalCone`: the two notions of limit agree.
-/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial SSet Opposite

namespace InfinityCat

variable {K X Z : SSet.{u}} {p : K ⟶ X}

/-- The condition for a pair `(curry (curry H), a)` to define a map `Z ⟶ coneSpace p`. -/
theorem coneSpace_condition_iff (p : K ⟶ X) (H : (Δ[1] : SSet.{u}) ⊗ (K ⊗ Z) ⟶ X) (a : Z ⟶ X) :
    curry (curry H) ≫ lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)) =
        a ≫ lift (curry (snd K X ≫ X.toEHomStdSimplexZero))
          (const (diagramVertex (p ≫ X.toEHomStdSimplexZero))) ↔
      ((const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z) ≫ H =
          snd Δ[0] (K ⊗ Z) ≫ snd K Z ≫ a) ∧
        ((const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z) ≫ H =
          snd Δ[0] (K ⊗ Z) ≫ fst K Z ≫ p) := by
  have e1 : (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)) :
      Z ⟶ (ihom K).obj (sHom Δ[0] X)) = curry (curry (snd Δ[0] (K ⊗ Z) ≫ fst K Z ≫ p)) := by
    rw [const_diagramVertex, comp_toEHomStdSimplexZero]
    erw [← curry_natural_left]
    rw [whiskerLeft_snd_assoc]
    rfl
  have e0 : a ≫ curry (snd K X ≫ X.toEHomStdSimplexZero) =
      curry (curry (snd Δ[0] (K ⊗ Z) ≫ snd K Z ≫ a)) := by
    rw [← curry_natural_left, whiskerLeft_snd_assoc, comp_toEHomStdSimplexZero]
    erw [← curry_natural_left]
    rw [whiskerLeft_snd_assoc]
    rfl
  constructor
  · intro h
    have h0 := congrArg (· ≫ fst _ _) h
    have h1 := congrArg (· ≫ snd _ _) h
    simp only [Category.assoc, lift_fst, lift_snd, comp_const] at h0 h1
    rw [curry_curry_comp_evVertex, e0] at h0
    rw [curry_curry_comp_evVertex, e1] at h1
    exact ⟨curry_injective (curry_injective h0), curry_injective (curry_injective h1)⟩
  · rintro ⟨h0, h1⟩
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst]
      rw [curry_curry_comp_evVertex, e0, h0]
    · simp only [Category.assoc, lift_snd, comp_const]
      rw [curry_curry_comp_evVertex, e1, h1]

/-- The cones of a map to the cone space: over the end `0` the apexes, over the end `1` the
diagram. -/
noncomputable def coneSpaceCylinder (f : Z ⟶ coneSpace p) : (K ⊗ Z) ⊗ Δ[1] ⟶ X :=
  lift (snd (K ⊗ Z) Δ[1]) (fst (K ⊗ Z) Δ[1]) ≫ uncurry (uncurry (f ≫ pullback.fst _ _))

/-- The two ends of the map of a map to the cone space. -/
theorem uncurry_uncurry_coneSpace_ends (f : Z ⟶ coneSpace p) :
    ((const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z) ≫
        uncurry (uncurry (f ≫ pullback.fst _ _)) =
          snd Δ[0] (K ⊗ Z) ≫ snd K Z ≫ f ≫ pullback.snd _ _) ∧
      ((const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z) ≫
        uncurry (uncurry (f ≫ pullback.fst _ _)) = snd Δ[0] (K ⊗ Z) ≫ fst K Z ≫ p) := by
  refine (coneSpace_condition_iff p _ (f ≫ pullback.snd _ _)).1 ?_
  rw [curry_uncurry, curry_uncurry]
  exact (Category.assoc _ _ _).trans
    ((f ≫= pullback.condition).trans (Category.assoc _ _ _).symm)

/-- The cones of a map to the cone space start at the apexes. -/
theorem ι₀_coneSpaceCylinder (f : Z ⟶ coneSpace p) :
    ι₀ ≫ coneSpaceCylinder f = snd K Z ≫ f ≫ pullback.snd _ _ := by
  have e : (ι₀ : K ⊗ Z ⟶ (K ⊗ Z) ⊗ Δ[1]) ≫ lift (snd (K ⊗ Z) Δ[1]) (fst (K ⊗ Z) Δ[1]) =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z) := by
    ext n x <;> rfl
  rw [coneSpaceCylinder, ← Category.assoc, e, Category.assoc,
    (uncurry_uncurry_coneSpace_ends f).1, lift_snd_assoc, Category.id_comp]

/-- The cones of a map to the cone space end at the diagram. -/
theorem ι₁_coneSpaceCylinder (f : Z ⟶ coneSpace p) :
    ι₁ ≫ coneSpaceCylinder f = fst K Z ≫ p := by
  have e : (ι₁ : K ⊗ Z ⟶ (K ⊗ Z) ⊗ Δ[1]) ≫ lift (snd (K ⊗ Z) Δ[1]) (fst (K ⊗ Z) Δ[1]) =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z) := by
    ext n x <;> rfl
  rw [coneSpaceCylinder, ← Category.assoc, e, Category.assoc,
    (uncurry_uncurry_coneSpace_ends f).2, lift_snd_assoc, Category.id_comp]

/-- The cones of a restricted family. -/
theorem coneSpaceCylinder_comp {Z' : SSet.{u}} (j : Z' ⟶ Z) (f : Z ⟶ coneSpace p) :
    coneSpaceCylinder (j ≫ f) = ((K ◁ j) ▷ Δ[1]) ≫ coneSpaceCylinder f := by
  have e : lift (snd (K ⊗ Z') Δ[1]) (fst (K ⊗ Z') Δ[1]) ≫ Δ[1] ◁ (K ◁ j) =
      ((K ◁ j) ▷ Δ[1]) ≫ lift (snd (K ⊗ Z) Δ[1]) (fst (K ⊗ Z) Δ[1]) := by
    ext n x <;> rfl
  have e' : uncurry (uncurry ((j ≫ f) ≫ pullback.fst _ _)) =
      Δ[1] ◁ (K ◁ j) ≫ uncurry (uncurry (f ≫ pullback.fst _ _)) :=
    (congrArg (fun t => uncurry (uncurry t)) (Category.assoc j f _)).trans
      ((congrArg uncurry (uncurry_natural_left _ _)).trans (uncurry_natural_left _ _))
  exact (congrArg (lift (snd (K ⊗ Z') Δ[1]) (fst (K ⊗ Z') Δ[1]) ≫ ·) e').trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _)))

/-- A map to the cone space is determined by its cones and its apexes. -/
theorem coneSpace_hom_ext {f f' : Z ⟶ coneSpace p}
    (hc : coneSpaceCylinder f = coneSpaceCylinder f')
    (ha : f ≫ pullback.snd _ _ = f' ≫ pullback.snd _ _) : f = f' :=
  pullback.hom_ext (uncurry_injective (uncurry_injective (eq_of_lift_snd_fst_comp_eq hc))) ha

/-- Every family of cones over `p` comes from a map to the cone space. -/
theorem exists_coneSpaceCylinder_eq (G : (K ⊗ Z) ⊗ Δ[1] ⟶ X) (v : Z ⟶ X)
    (h₀ : ι₀ ≫ G = snd K Z ≫ v) (h₁ : ι₁ ≫ G = fst K Z ≫ p) :
    ∃ f : Z ⟶ coneSpace p, coneSpaceCylinder f = G ∧ f ≫ pullback.snd _ _ = v := by
  have c := (coneSpace_condition_iff p (lift (snd Δ[1] (K ⊗ Z)) (fst Δ[1] (K ⊗ Z)) ≫ G) v).2
    ⟨by
      rw [← Category.assoc, whiskerRight_const_comp_lift_snd_fst, Category.assoc]
      exact congrArg (snd Δ[0] (K ⊗ Z) ≫ ·) h₀,
    by
      rw [← Category.assoc, whiskerRight_const_comp_lift_snd_fst, Category.assoc]
      exact congrArg (snd Δ[0] (K ⊗ Z) ≫ ·) h₁⟩
  refine ⟨pullback.lift _ v c, ?_, pullback.lift_snd _ _ _⟩
  have e : uncurry (uncurry (pullback.lift _ v c ≫ pullback.fst _ _)) =
      lift (snd Δ[1] (K ⊗ Z)) (fst Δ[1] (K ⊗ Z)) ≫ G :=
    (congrArg (fun t => uncurry (uncurry t)) (pullback.lift_fst _ _ _)).trans
      ((congrArg uncurry (uncurry_curry _)).trans (uncurry_curry _))
  exact (congrArg (lift (snd (K ⊗ Z) Δ[1]) (fst (K ⊗ Z) Δ[1]) ≫ ·) e).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ G) (lift_snd_fst_comp_lift_snd_fst_eq_id _ _)).trans (Category.id_comp G)))

/-- The cylinder of a cone: from the apex to the diagram. -/
noncomputable def coneCylinder (c : (coneSpace p) _⦋0⦌) : K ⊗ Δ[1] ⟶ X :=
  lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1] ≫
    coneSpaceCylinder (SSet.yonedaEquiv.symm c)

/-- The cylinder of a cone starts at its apex. -/
theorem ι₀_coneCylinder (c : (coneSpace p) _⦋0⦌) :
    ι₀ ≫ coneCylinder c = const (coneApex c) := by
  rw [coneCylinder, ι₀_comp_assoc, ι₀_coneSpaceCylinder, lift_snd_assoc, const_comp]
  refine congrArg const (congrArg ((pullback.snd _ _ : coneSpace p ⟶ X).app (op ⦋0⦌)) ?_)
  exact (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ coneSpace p =>
      φ.app _ (stdSimplex.obj₀Equiv.symm 0))
    (SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
      (SSet.yonedaEquiv_const c).symm))).trans (InitialVertex.const_app_zero c _)

/-- The cylinder of a cone ends at the diagram. -/
theorem ι₁_coneCylinder (c : (coneSpace p) _⦋0⦌) : ι₁ ≫ coneCylinder c = p := by
  rw [coneCylinder, ι₁_comp_assoc, ι₁_coneSpaceCylinder, lift_fst_assoc, Category.id_comp]

/-- The cylinder of the cone of a vertex of a family. -/
theorem coneCylinder_app (f : Z ⟶ coneSpace p) (z : Z _⦋0⦌) :
    coneCylinder (f.app _ z) = lift (𝟙 K) (const z) ▷ Δ[1] ≫ coneSpaceCylinder f := by
  have e : SSet.yonedaEquiv.symm (f.app _ z) = (const z : (Δ[0] : SSet.{u}) ⟶ Z) ≫ f :=
    SSet.yonedaEquiv.injective (by
      rw [Equiv.apply_symm_apply, const_comp, SSet.yonedaEquiv_const])
  rw [coneCylinder, e, coneSpaceCylinder_comp, ← comp_whiskerRight_assoc, lift_whiskerLeft,
    const_comp]
  congr 2
  exact congrArg (fun w => lift (𝟙 K) (const w)) (InitialVertex.const_app_zero z _)

/-- Every cone over `p` with a constant apex is the cylinder of a vertex of the cone space. -/
theorem exists_coneCylinder_eq (h : K ⊗ Δ[1] ⟶ X) (x : X _⦋0⦌) (h₀ : ι₀ ≫ h = const x)
    (h₁ : ι₁ ≫ h = p) :
    ∃ c : (coneSpace p) _⦋0⦌, coneCylinder c = h ∧ coneApex c = x := by
  obtain ⟨f, hf, hv⟩ := exists_coneSpaceCylinder_eq (p := p) ((fst K Δ[0] ▷ Δ[1]) ≫ h)
    (const x) (by rw [ι₀_comp_assoc, h₀]; rfl) (by rw [ι₁_comp_assoc, h₁])
  refine ⟨SSet.yonedaEquiv f, ?_, ?_⟩
  · rw [coneCylinder, Equiv.symm_apply_apply, hf, ← comp_whiskerRight_assoc, lift_fst,
      id_whiskerRight, Category.id_comp]
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv hv).trans (SSet.yonedaEquiv_const x))

/-- A cone is strongly final among the cones exactly when it is final over its diagram. -/
theorem isStronglyFinal_iff_isFinalCone (c : (coneSpace p) _⦋0⦌) :
    IsStronglyFinal c ↔ IsFinalCone (coneCylinder c) (coneApex c) := by
  constructor
  · intro h n G e h₀ h₁ hG he
    rw [ι₁_coneCylinder] at h₁
    obtain ⟨f, hf, hfv⟩ := exists_coneSpaceCylinder_eq (p := p) G e h₀ h₁
    have hfc : f.app _ (boundaryVertex n (Fin.last (n + 1))) = c := by
      refine SSet.yonedaEquiv.symm.injective (coneSpace_hom_ext ?_ ?_)
      · have hcyl : ∀ w : (coneSpace p) _⦋0⦌, coneSpaceCylinder (SSet.yonedaEquiv.symm w) =
            fst K Δ[0] ▷ Δ[1] ≫ coneCylinder w := fun w => by
          rw [coneCylinder, ← comp_whiskerRight_assoc]
          have : fst K (Δ[0] : SSet.{u}) ≫ lift (𝟙 K) (const (stdSimplex.obj₀Equiv.symm 0)) =
              𝟙 _ := CartesianMonoidalCategory.hom_ext _ _ (by simp)
            (stdSimplex.isTerminalObj₀.hom_ext _ _)
          rw [this, id_whiskerRight, Category.id_comp]
        rw [hcyl, hcyl, coneCylinder_app, hf, hG]
      · refine SSet.yonedaEquiv.injective ?_
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply]
        exact (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ X =>
          φ.app _ (boundaryVertex n (Fin.last (n + 1)))) hfv).trans he
    obtain ⟨τ, hτ⟩ := h n f hfc
    refine ⟨coneSpaceCylinder τ, τ ≫ pullback.snd _ _, ?_, ?_, ι₀_coneSpaceCylinder τ, ?_⟩
    · rw [← coneSpaceCylinder_comp, hτ, hf]
    · rw [← Category.assoc, hτ, hfv]
    · rw [ι₁_coneSpaceCylinder, ι₁_coneCylinder]
  · intro h n σ hσ
    obtain ⟨F, w, hF, hw, hF₀, hF₁⟩ := h n (coneSpaceCylinder σ) (σ ≫ pullback.snd _ _)
      (ι₀_coneSpaceCylinder σ) (by rw [ι₁_coneSpaceCylinder, ι₁_coneCylinder])
      (by rw [← coneCylinder_app, hσ]) (congrArg ((pullback.snd _ _ : coneSpace p ⟶ X).app _) hσ)
    rw [ι₁_coneCylinder] at hF₁
    obtain ⟨τ, hτ, hτw⟩ := exists_coneSpaceCylinder_eq F w hF₀ hF₁
    refine ⟨τ, coneSpace_hom_ext ?_ ?_⟩
    · rw [coneSpaceCylinder_comp, hτ, hF]
    · rw [Category.assoc, hτw, hw]

/-- The cones over a diagram in a quasicategory form a quasicategory. -/
theorem quasicategory_coneSpace [Quasicategory X] (p : K ⟶ X) : Quasicategory (coneSpace p) := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have := altSlice.quasicategory (opFunctor.map p)
  have : Quasicategory (coconeSpace (opFunctor.map p)) :=
    quasicategory_of_iso (asIso (coconeSpaceToAltSlice (opFunctor.map p))).symm
  have : Quasicategory (coneSpace p).op := quasicategory_of_iso (coneOpIso K p).symm
  have : Quasicategory (coneSpace p).op.op := SSet.JoyalHorn.quasicategory_op
  exact @quasicategory_of_iso _ _ (opFunctorCompOpFunctorIso.app (coneSpace p)) this

/-- **In a quasicategory a cone is a limit cone exactly when it is final over its diagram.** -/
theorem isLimitCone_iff_isFinalCone [Quasicategory X] (c : (coneSpace p) _⦋0⦌) :
    IsLimitCone c ↔ IsFinalCone (coneCylinder c) (coneApex c) := by
  have := quasicategory_coneSpace p
  rw [← isStronglyFinal_iff_isFinalCone, isStronglyFinal_iff_isHomTerminal]
  rfl

end InfinityCat
