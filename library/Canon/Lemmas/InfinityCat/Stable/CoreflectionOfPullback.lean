import Canon.Lemmas.InfinityCat.Stable.ArrowFillersLift
import Canon.Lemmas.InfinityCat.Stable.RelativeArrows

/-!
# Coreflections from pullback squares

Let `h` be a final cone with apex `w ∈ P` over a cospan `x ⟶ x'' ⟵ z` of a quasicategory with
`z` final, and suppose that spheres of arrows from the members of `P` to `x''` fill.  Then the
leg `w ⟶ x` is strongly final among the arrows from `P` to `x`: mapping spaces out of members of
`P` carry the square to a fibre sequence with contractible base (compare Lurie, *Higher algebra*,
§1.2.1, the truncation functors of a t-structure).

## Main definitions and results

* `InfinityCat.coreflectionArrow`: the leg, as an arrow from `P` to `x`.
* `InfinityCat.isStronglyFinal_coreflectionArrow`: it is a coreflection.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C B : SSet.{u}}

/-- An arm given on a simplicial subset, with a leg to the source of its edge given on the whole,
extends. -/
theorem exists_arm_of_leg [Quasicategory C] (e : Δ[1] ⟶ C) (V : B.Subcomplex) (g : B ⟶ C)
    (R : B ⊗ Δ[1] ⟶ C) (R₀ : ι₀ ≫ R = g)
    (R₁ : ι₁ ≫ R = SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)))
    (GS : ((V : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (hG₀ : ι₀ ▷ Δ[1] ≫ GS = fst _ _ ≫ V.ι ≫ g)
    (hG₁ : ι₁ ▷ Δ[1] ≫ GS = snd _ _ ≫ e) (hGR : ι₀ ≫ GS = V.ι ▷ Δ[1] ≫ R) :
    ∃ W : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, ι₀ ▷ Δ[1] ≫ W = fst _ _ ≫ g ∧
      ι₁ ▷ Δ[1] ≫ W = snd _ _ ≫ e ∧ ι₀ ≫ W = R ∧ (V.ι ▷ Δ[1]) ▷ Δ[1] ≫ W = GS := by
  obtain ⟨W, hWV, hW₀, hW₁, hWR⟩ := exists_square_zero V GS (fst _ _ ≫ g) (snd _ _ ≫ e) R
    (by rw [hG₀, whiskerRight_fst_assoc]) (by rw [hG₁, whiskerRight_snd_assoc]) hGR
    (by rw [R₀, ι₀_fst_assoc]) (by rw [R₁, ι₀_snd_assoc, const_comp])
    fun n b _ => ⟨_, homotopyTrace_fst _ _⟩
  exact ⟨W, hW₀, hW₁, hWR, hWV⟩

/-- An arm moves along a homotopy of its legs to the target of its edge. -/
theorem exists_arm_move [Quasicategory C] (V : B.Subcomplex) (W : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ C)
    (K : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ C) (hKW : ι₀ ≫ K = ι₁ ≫ W)
    (hK : ∀ i : Fin 2, lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ▷ Δ[1] ≫ K =
      fst _ _ ≫ lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ ι₁ ≫ W)
    (hKV : (V.ι ▷ Δ[1]) ▷ Δ[1] ≫ K = fst _ _ ≫ (V.ι ▷ Δ[1]) ≫ ι₁ ≫ W) :
    ∃ W' : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ C, ι₁ ≫ W' = ι₁ ≫ K ∧
      ((sideAndEnds V).ι ▷ Δ[1]) ≫ W' = (sideAndEnds V).ι ▷ Δ[1] ≫ W := by
  obtain ⟨Q, hQA, -, hQ₁, -⟩ := exists_square_zero (sideAndEnds V)
    (fst _ _ ≫ ((sideAndEnds V).ι ▷ Δ[1]) ≫ W) (fst _ _ ≫ ι₀ ≫ W) K W
    (by rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, ι₀_comp_assoc])
    (sideAndEnds_cylinder_ext
      (by
        rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, ι₁_comp_assoc, ← Category.assoc
          (toSide V), toSide_ι, ← comp_whiskerRight_assoc, toSide_ι, hKV])
      (by
        rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, ι₁_comp_assoc, ← Category.assoc
          (toEnd V 0), toEnd_zero_ι, ← comp_whiskerRight_assoc, toEnd_zero_ι]
        exact (hK 0).symm)
      (by
        rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, ι₁_comp_assoc, ← Category.assoc
          (toEnd V 1), toEnd_one_ι, ← comp_whiskerRight_assoc, toEnd_one_ι]
        exact (hK 1).symm))
    (by rw [ι₀_fst_assoc]) (by rw [ι₀_fst_assoc]) hKW.symm
    fun n b _ => ⟨_, homotopyTrace_fst _ _⟩
  exact ⟨ι₁ ≫ Q, by rw [← ι₁_comp_assoc, hQ₁], by rw [← ι₁_comp_assoc, hQA, ι₁_fst_assoc]⟩

variable {P : Set (C _⦋0⦌)} {h : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ C} {w : C _⦋0⦌}

/-- The leg of a cone at the first arm. -/
noncomputable abbrev firstLeg (h : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ C) : Δ[1] ⟶ C :=
  lift (SSet.const (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) ≫ h

/-- The square of an arm of a cone on a cospan. -/
noncomputable abbrev armSquare (h : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (k : Δ[1] ⟶ (Λ[2, 2] : SSet.{u})) : Δ[1] ⊗ Δ[1] ⟶ C :=
  lift (snd _ _ ≫ k) (fst _ _) ≫ h

/-- The leg at the first arm starts at the apex. -/
theorem ι₀_snd_firstLeg (h₀ : ι₀ ≫ h = SSet.const w) :
    ι₀ ≫ snd B Δ[1] ≫ firstLeg h = SSet.const w := by
  ext d b
  exact congrArg (fun φ : (Λ[2, 2] : SSet.{u}) ⟶ C => φ.app d
    ((SSet.const (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0)) :
      (Δ[1] : SSet.{u}) ⟶ _).app d (endSimplex d 0))) h₀

/-- The leg at the first arm ends at the start of the arm. -/
theorem ι₁_snd_firstLeg : ι₁ ≫ snd B Δ[1] ≫ firstLeg h =
    SSet.const ((cospanFirst h).app _ (stdSimplex.obj₀Equiv.symm 0)) := by
  ext d b
  exact NatTrans.naturality_apply (ι₁ ≫ h) (SimplexCategory.const d.unop ⦋0⦌ 0).op
    (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0))

/-- The leg at the first arm, as an arrow from `P`. -/
noncomputable def coreflectionArrow (h₀ : ι₀ ≫ h = SSet.const w) (hw : w ∈ P) :
    (overObjects (fullSubcomplex C P).ι
      ((cospanFirst h).app _ (stdSimplex.obj₀Equiv.symm 0))) _⦋0⦌ :=
  SSet.yonedaEquiv (overObjects.mk
    (SSet.const (⟨w, (vertex_mem_fullSubcomplex_iff _).2 hw⟩ :
      (fullSubcomplex C P : SSet.{u}) _⦋0⦌))
    (snd _ _ ≫ firstLeg h)
    (by
      rw [ι₀_snd_firstLeg h₀]
      refine Eq.trans ?_ (const_comp _ _).symm
      rfl)
    ι₁_snd_firstLeg)

/-- A boundary that sends the last vertex to the leg is constant there. -/
theorem eq_of_last_coreflectionArrow {h₀ : ι₀ ≫ h = SSet.const w} {hw : w ∈ P} {n : ℕ}
    {σ : (∂Δ[n + 1] : SSet.{u}) ⟶ overObjects (fullSubcomplex C P).ι
      ((cospanFirst h).app _ (stdSimplex.obj₀Equiv.symm 0))}
    (hσ : σ.app _ (boundaryVertex n (Fin.last (n + 1))) = coreflectionArrow h₀ hw)
    {V : (∂Δ[n + 1] : SSet.{u}).Subcomplex}
    (hV : V ≤ (stdSimplex.face {Fin.last (n + 1)}).preimage (∂Δ[n + 1] : Subcomplex.{u} _).ι) :
    V.ι ▷ Δ[1] ≫ overObjects.homotopy σ = snd _ _ ≫ firstLeg h := by
  let pm : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n (Fin.last (n + 1))
  have hpm : SSet.yonedaEquiv.symm pm ≫ σ = SSet.yonedaEquiv.symm (coreflectionArrow h₀ hw) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hσ
  have h' : SSet.yonedaEquiv.symm pm ▷ Δ[1] ≫ overObjects.homotopy σ = snd _ _ ≫ firstLeg h := by
    rw [← overObjects.homotopy_comp, hpm, coreflectionArrow, Equiv.symm_apply_apply,
      overObjects.homotopy_mk]
  have hι : V.ι = stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm pm := by
    rw [SSet.yonedaEquiv_symm_zero, comp_const]
    refine SSet.hom_ext fun ⟨⟨q⟩⟩ => ConcreteCategory.hom_ext _ _ fun a => ?_
    exact boundary_eq_const a.1 fun l =>
      Finset.mem_singleton.1 ((stdSimplex.mem_face_iff _ _).1 (hV _ a.2) l)
  rw [hι, comp_whiskerRight_assoc, h', whiskerRight_snd_assoc]

/-- The two arms and the apexes of a family glue to a family of cones. -/
theorem exists_cospanFamily {Y : SSet.{u}} (h : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ C) (g : Y ⟶ C)
    (W₁ W₂ : (Y ⊗ Δ[1]) ⊗ Δ[1] ⟶ C)
    (h₁ : ι₀ ▷ Δ[1] ≫ W₁ = fst _ _ ≫ g) (h₁' : ι₁ ▷ Δ[1] ≫ W₁ = snd _ _ ≫ cospanFirst h)
    (h₂ : ι₀ ▷ Δ[1] ≫ W₂ = fst _ _ ≫ g) (h₂' : ι₁ ▷ Δ[1] ≫ W₂ = snd _ _ ≫ cospanSecond h)
    (h₁₂ : ι₁ ≫ W₁ = ι₁ ≫ W₂) :
    ∃ G : ((Λ[2, 2] : SSet.{u}) ⊗ Y) ⊗ Δ[1] ⟶ C, ι₀ ≫ G = snd _ _ ≫ g ∧
      ι₁ ≫ G = fst _ _ ≫ ι₁ ≫ h ∧ (horn₂₂.ι₀₂ ▷ Y) ▷ Δ[1] ≫ G = armToCone W₁ ∧
        (horn₂₂.ι₁₂ ▷ Y) ▷ Δ[1] ≫ G = armToCone W₂ := by
  let sq₁ := horn₂₂.isPushout.{u}.map (tensorRight Y)
  let sq := sq₁.map (tensorRight (Δ[1] : SSet.{u}))
  obtain ⟨G, hG₁, hG₂⟩ : ∃ G : ((Λ[2, 2] : SSet.{u}) ⊗ Y) ⊗ Δ[1] ⟶ C,
      (horn₂₂.ι₀₂ ▷ Y) ▷ Δ[1] ≫ G = armToCone W₁ ∧
        (horn₂₂.ι₁₂ ▷ Y) ▷ Δ[1] ≫ G = armToCone W₂ := by
    refine ⟨sq.desc (armToCone W₁) (armToCone W₂) ?_, sq.inl_desc _ _ _, sq.inr_desc _ _ _⟩
    ext d ⟨⟨p, x⟩, t⟩
    have hp : (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app d p =
        endSimplex d 1 := stdSimplex.ext _ _ fun _ =>
      congrArg (0 : Fin 2).succAbove (Subsingleton.elim (α := Fin 1) _ 0)
    refine (congrArg (fun q => W₁.app d ((x, t), q)) hp).trans (Eq.trans ?_
      (congrArg (fun q => W₂.app d ((x, t), q)) hp).symm)
    exact congrArg (fun φ : Y ⊗ Δ[1] ⟶ C => φ.app d (x, t)) h₁₂
  refine ⟨G, sq₁.hom_ext ?_ ?_, sq₁.hom_ext ?_ ?_, hG₁, hG₂⟩
  · change (horn₂₂.ι₀₂ ▷ Y) ≫ ι₀ ≫ G = (horn₂₂.ι₀₂ ▷ Y) ≫ snd _ _ ≫ g
    rw [← ι₀_comp_assoc, hG₁]
    ext d ⟨l, x⟩
    exact congrArg (fun φ : Y ⊗ Δ[1] ⟶ C => φ.app d (x, l)) h₁
  · change (horn₂₂.ι₁₂ ▷ Y) ≫ ι₀ ≫ G = (horn₂₂.ι₁₂ ▷ Y) ≫ snd _ _ ≫ g
    rw [← ι₀_comp_assoc, hG₂]
    ext d ⟨l, x⟩
    exact congrArg (fun φ : Y ⊗ Δ[1] ⟶ C => φ.app d (x, l)) h₂
  · change (horn₂₂.ι₀₂ ▷ Y) ≫ ι₁ ≫ G = (horn₂₂.ι₀₂ ▷ Y) ≫ fst _ _ ≫ ι₁ ≫ h
    rw [← ι₁_comp_assoc, hG₁, whiskerRight_fst_assoc]
    ext d ⟨l, x⟩
    exact congrArg (fun φ : Y ⊗ Δ[1] ⟶ C => φ.app d (x, l)) h₁'
  · change (horn₂₂.ι₁₂ ▷ Y) ≫ ι₁ ≫ G = (horn₂₂.ι₁₂ ▷ Y) ≫ fst _ _ ≫ ι₁ ≫ h
    rw [← ι₁_comp_assoc, hG₂, whiskerRight_fst_assoc]
    ext d ⟨l, x⟩
    exact congrArg (fun φ : Y ⊗ Δ[1] ⟶ C => φ.app d (x, l)) h₂'

/-- The family of legs at the first arm. -/
theorem exists_arms_of_boundary [Quasicategory C] (h₀ : ι₀ ≫ h = SSet.const w)
    (hz : IsStronglyFinal ((cospanSecond h).app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hfill : ∀ v ∈ P, ∀ n,
      ArrowsFill v ((cospanFirst h).app _ (stdSimplex.obj₀Equiv.symm 1)) n)
    (V : B.Subcomplex) (g : B ⟶ (fullSubcomplex C P : SSet.{u})) (R : B ⊗ Δ[1] ⟶ C)
    (R₀ : ι₀ ≫ R = g ≫ (fullSubcomplex C P).ι)
    (R₁ : ι₁ ≫ R = SSet.const ((cospanFirst h).app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hRV : V.ι ▷ Δ[1] ≫ R = snd _ _ ≫ firstLeg h) :
    ∃ W₁ W₂ : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ C,
      (ι₀ ▷ Δ[1] ≫ W₁ = fst _ _ ≫ g ≫ (fullSubcomplex C P).ι ∧
        ι₁ ▷ Δ[1] ≫ W₁ = snd _ _ ≫ cospanFirst h ∧ ι₀ ≫ W₁ = R) ∧
      (ι₀ ▷ Δ[1] ≫ W₂ = fst _ _ ≫ g ≫ (fullSubcomplex C P).ι ∧
        ι₁ ▷ Δ[1] ≫ W₂ = snd _ _ ≫ cospanSecond h) ∧
      ι₁ ≫ W₁ = ι₁ ≫ W₂ ∧
      (V.ι ▷ Δ[1]) ▷ Δ[1] ≫ W₁ =
        lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ armSquare h horn₂₂.ι₀₂ ∧
      (V.ι ▷ Δ[1]) ▷ Δ[1] ≫ W₂ =
        lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ armSquare h horn₂₂.ι₁₂ := by
  let g' := g ≫ (fullSubcomplex C P).ι
  have hVg : V.ι ≫ g' = SSet.const w := by
    change V.ι ≫ g ≫ (fullSubcomplex C P).ι = _
    rw [← R₀, ← ι₀_comp_assoc, hRV, ι₀_snd_firstLeg h₀]
  let GS (k : Δ[1] ⟶ (Λ[2, 2] : SSet.{u})) : ((V : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
    lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ armSquare h k
  have hGS₀ : ∀ k, ι₀ ▷ Δ[1] ≫ GS k = fst _ _ ≫ V.ι ≫ g' := fun k => by
    rw [hVg, comp_const]
    ext d ⟨b, l⟩
    exact congrArg (fun φ : (Λ[2, 2] : SSet.{u}) ⟶ C => φ.app d (k.app d l)) h₀
  have hGS₁ : ∀ k, ι₁ ▷ Δ[1] ≫ GS k = snd _ _ ≫ k ≫ ι₁ ≫ h := fun _ => rfl
  have hGSL : ∀ k : Δ[1] ⟶ (Λ[2, 2] : SSet.{u}), ι₀ ≫ GS k = snd (V : SSet.{u}) Δ[1] ≫
      lift (SSet.const (k.app _ (stdSimplex.obj₀Equiv.symm 0))) (𝟙 Δ[1]) ≫ h := fun k => by
    ext d ⟨b, t⟩
    refine congrArg (fun z => h.app d (z, t)) (Eq.trans ?_ (NatTrans.naturality_apply k
      (SimplexCategory.const d.unop ⦋0⦌ 0).op _))
    exact congrArg (k.app d) (stdSimplex.ext _ _ fun _ => rfl)
  obtain ⟨W₁, hW₁₀, hW₁₁, hW₁R, hW₁V⟩ := exists_arm_of_leg (cospanFirst h) V g' R R₀ R₁
    (GS horn₂₂.ι₀₂) (hGS₀ _) (hGS₁ _) ((hGSL _).trans hRV.symm)
  -- the leg to the final corner
  obtain ⟨Rz, Rz₀, Rz₁, hRz⟩ := hz.exists_extension_ends (S := V) (ι₀ ≫ GS horn₂₂.ι₁₂) g'
    (SSet.const ((cospanSecond h).app _ (stdSimplex.obj₀Equiv.symm 0)))
    (by rw [← ι₀_comp_assoc, hGS₀, ι₀_fst_assoc])
    (by rw [← ι₀_comp_assoc, hGS₁, ι₀_snd_assoc, const_comp, comp_const])
    fun n b _ => SSet.const_app_vertex _ _
  obtain ⟨W₂, hW₂₀, hW₂₁, -, hW₂V⟩ := exists_arm_of_leg (cospanSecond h) V g' Rz Rz₀ Rz₁
    (GS horn₂₂.ι₁₂) (hGS₀ _) (hGS₁ _) hRz.symm
  -- the two legs to the common target are homotopic
  let y := (cospanFirst h).app _ (stdSimplex.obj₀Equiv.symm 1)
  have hy₁ : ι₁ ≫ ι₁ ≫ W₁ = SSet.const y := by
    rw [← ι₁_comp_assoc, hW₁₁, ι₁_snd_assoc, const_comp]
  have hy₂ : ι₁ ≫ ι₁ ≫ W₂ = SSet.const y := by
    rw [← ι₁_comp_assoc, hW₂₁, ι₁_snd_assoc, const_comp, cospanSecond_app_one]
  have hg₁ : ι₀ ≫ ι₁ ≫ W₁ = g' := by rw [← ι₁_comp_assoc, hW₁₀, ι₁_fst_assoc]
  have hg₂ : ι₀ ≫ ι₁ ≫ W₂ = g' := by rw [← ι₁_comp_assoc, hW₂₀, ι₁_fst_assoc]
  have hV₁₂ : V.ι ▷ Δ[1] ≫ ι₁ ≫ W₂ = V.ι ▷ Δ[1] ≫ ι₁ ≫ W₁ := by
    rw [← ι₁_comp_assoc, ← ι₁_comp_assoc, hW₁V, hW₂V]
    ext d ⟨b, t⟩
    refine congrArg (fun z => h.app d (z, t)) ?_
    have hp : (SSet.stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]).app d
        ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : (V : SSet.{u}) ⟶ Δ[0]).app d b) =
          endSimplex d 1 := stdSimplex.ext _ _ fun _ =>
      congrArg (0 : Fin 2).succAbove (Subsingleton.elim (α := Fin 1) _ 0)
    exact (congrArg (horn₂₂.ι₁₂.app d) hp).symm.trans
      ((congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ _ => φ.app d _) horn₂₂.isPushout.w).symm.trans
        (congrArg (horn₂₂.ι₀₂.app d) hp))
  obtain ⟨Gu, hGuV, hGu₀, hGu₁⟩ := exists_sideAndEnds_cylinder
    ((fst (V : SSet.{u}) Δ[1] ▷ Δ[1]) ≫ (V.ι ▷ Δ[1]) ≫ ι₁ ≫ W₂) (ι₁ ≫ W₂) (ι₁ ≫ W₁)
    (by rw [← comp_whiskerRight_assoc, ι₀_fst, id_whiskerRight, Category.id_comp])
    (by rw [← comp_whiskerRight_assoc, ι₁_fst, id_whiskerRight, Category.id_comp, hV₁₂])
  obtain ⟨Ku, Ku₀, Ku₁, hKu⟩ := exists_arrows_extension hfill (sideAndEnds V) (fst B Δ[1] ≫ g)
    Gu
    (sideAndEnds_hom_ext
      (by
        rw [← ι₀_comp_assoc, hGuV, ι₀_comp_assoc, ι₀_comp_assoc, hg₂, ← Category.assoc (toSide V),
          toSide_ι, Category.assoc, whiskerRight_fst_assoc])
      (by
        rw [← ι₀_comp_assoc, hGu₀, hg₂, ← Category.assoc (toEnd V 0), toEnd_zero_ι,
          Category.assoc, ι₀_fst_assoc])
      (by
        rw [← ι₀_comp_assoc, hGu₁, hg₁, ← Category.assoc (toEnd V 1), toEnd_one_ι,
          Category.assoc, ι₁_fst_assoc]))
    (sideAndEnds_hom_ext
      (by rw [← ι₁_comp_assoc, hGuV, ι₁_comp_assoc, ι₁_comp_assoc, hy₂, comp_const, comp_const,
          comp_const])
      (by rw [← ι₁_comp_assoc, hGu₀, hy₂, comp_const])
      (by rw [← ι₁_comp_assoc, hGu₁, hy₁, comp_const]))
  let rot : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ (B ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  have hKe : ∀ (d : SimplexCategoryᵒᵖ) (q : (sideAndEnds V : SSet.{u}).obj d) t,
      Ku.app d (q.1, t) = Gu.app d (q, t) := fun d q t =>
    congrArg (fun φ => φ.app d (q, t)) hKu
  obtain ⟨W₂', hW₂'K, hW₂'A⟩ := exists_arm_move V W₂ (rot ≫ Ku)
    (by
      ext d ⟨b, t⟩
      refine (hKe d ((toEnd V 0).app d b) t).trans ?_
      exact congrArg (fun φ : B ⊗ Δ[1] ⟶ C => φ.app d (b, t)) hGu₀)
    (fun i => by
      obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
      · ext d ⟨b, s⟩
        refine (congrArg (fun φ => φ.app d (b, s)) Ku₀).trans ?_
        exact (congrArg (fun φ : B ⟶ C => φ.app d b) hg₂).symm
      · ext d ⟨b, s⟩
        refine (congrArg (fun φ => φ.app d (b, s)) Ku₁).trans ?_
        exact (congrArg (fun φ : B ⟶ C => φ.app d b) hy₂).symm)
    (by
      ext d ⟨⟨b, t⟩, s⟩
      refine (hKe d ((toSide V).app d (b, s)) t).trans ?_
      exact congrArg (fun φ => φ.app d ((b, s), t)) hGuV)
  have hA := fun (j : B ⟶ (sideAndEnds V : SSet.{u})) => congrArg (j ▷ Δ[1] ≫ ·) hW₂'A
  refine ⟨W₁, W₂', ⟨hW₁₀, hW₁₁, hW₁R⟩, ⟨?_, ?_⟩, ?_, hW₁V, ?_⟩
  · have := hA (toEnd V 0)
    simp only [← comp_whiskerRight_assoc, toEnd_zero_ι] at this
    exact this.trans hW₂₀
  · have := hA (toEnd V 1)
    simp only [← comp_whiskerRight_assoc, toEnd_one_ι] at this
    exact this.trans hW₂₁
  · rw [hW₂'K]
    ext d ⟨b, t⟩
    refine Eq.trans ?_ (hKe d ((toEnd V 1).app d b) t).symm
    exact (congrArg (fun φ : B ⊗ Δ[1] ⟶ C => φ.app d (b, t)) hGu₁).symm
  · have := congrArg (toSide V ▷ Δ[1] ≫ ·) hW₂'A
    simp only [← comp_whiskerRight_assoc, toSide_ι] at this
    exact this.trans hW₂V

/-- **The leg of a final cone into `x` is a coreflection** when its apex lies in `P` and spheres
of arrows from `P` to the common target of the cospan fill. -/
theorem isStronglyFinal_coreflectionArrow [Quasicategory C] (h₀ : ι₀ ≫ h = SSet.const w)
    (hw : w ∈ P) (hh : IsFinalCone h w)
    (hz : IsStronglyFinal ((cospanSecond h).app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hfill : ∀ v ∈ P, ∀ n,
      ArrowsFill v ((cospanFirst h).app _ (stdSimplex.obj₀Equiv.symm 1)) n) :
    IsStronglyFinal (coreflectionArrow h₀ hw) := by
  intro n σ hσ
  let pm : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n (Fin.last (n + 1))
  let V : (∂Δ[n + 1] : SSet.{u}).Subcomplex :=
    (stdSimplex.face {Fin.last (n + 1)}).preimage (∂Δ[n + 1] : Subcomplex.{u} _).ι
  let g := σ ≫ overObjects.base _ _
  let g' := g ≫ (fullSubcomplex C P).ι
  obtain ⟨W₁, W₂, ⟨hW₁₀, hW₁₁, hW₁R⟩, ⟨hW₂₀, hW₂₁⟩, h₁₂, hW₁V, hW₂V⟩ :=
    exists_arms_of_boundary h₀ hz hfill V g (overObjects.homotopy σ) (overObjects.ι₀_homotopy σ)
      (overObjects.ι₁_homotopy σ) (eq_of_last_coreflectionArrow hσ le_rfl)
  obtain ⟨G, G₀, G₁, hG₁, hG₂⟩ := exists_cospanFamily h g' W₁ W₂ hW₁₀ hW₁₁ hW₂₀ hW₂₁ h₁₂
  have hmem : pm ∈ V.obj _ :=
    (stdSimplex.mem_face_iff _ _).2 fun _ => Finset.mem_singleton.2 rfl
  let jV : (Δ[1] : SSet.{u}) ⟶ (V : SSet.{u}) := SSet.const ⟨pm, hmem⟩
  have hlast : lift (𝟙 _) (SSet.const pm) ▷ Δ[1] ≫ G = h := by
    refine (horn₂₂.isPushout.{u}.map (tensorRight (Δ[1] : SSet.{u}))).hom_ext ?_ ?_
    · ext d ⟨l, t⟩
      exact (congrArg (fun φ : (Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] ⟶ C => φ.app d
        ((l, (jV.app d l).1), t)) hG₁).trans
          (congrArg (fun φ => φ.app d ((jV.app d l, t), l)) hW₁V)
    · ext d ⟨l, t⟩
      exact (congrArg (fun φ : (Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] ⟶ C => φ.app d
        ((l, (jV.app d l).1), t)) hG₂).trans
          (congrArg (fun φ => φ.app d ((jV.app d l, t), l)) hW₂V)
  obtain ⟨F, v, hF, hv, F₀, F₁⟩ := hh n G g' G₀ G₁ hlast (by
    have h := congrArg (fun φ : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ C =>
      (ι₀ ≫ φ).app _ (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0))) hlast
    rw [ι₀_comp_assoc, G₀, h₀, lift_snd_assoc, const_comp] at h
    exact (SSet.const_app_vertex _ _).symm.trans (h.trans (SSet.const_app_vertex _ _)))
  let L₀ : (Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    lift (lift (SSet.const (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0))) (fst _ _))
      (snd _ _) ≫ F
  have hL₀ : ι₀ ≫ L₀ = v := by
    ext d b
    exact congrArg (fun φ : (Λ[2, 2] : SSet.{u}) ⊗ Δ[n + 1] ⟶ C => φ.app d
      ((SSet.const (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0)) :
        (Δ[n + 1] : SSet.{u}) ⟶ _).app d b, b)) F₀
  have hL₁ : ι₁ ≫ L₀ = SSet.const ((cospanFirst h).app _ (stdSimplex.obj₀Equiv.symm 0)) := by
    ext d b
    refine (congrArg (fun φ : (Λ[2, 2] : SSet.{u}) ⊗ Δ[n + 1] ⟶ C => φ.app d
      ((SSet.const (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0)) :
        (Δ[n + 1] : SSet.{u}) ⟶ _).app d b, b)) F₁).trans ?_
    exact NatTrans.naturality_apply (ι₁ ≫ h) (SimplexCategory.const d.unop ⦋0⦌ 0).op
      (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0))
  have hvmem : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌, v.app _ b ∈ P := fun b => by
    have hb : b ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌) := by simp [boundary_obj_eq_univ]
    exact (congrArg (· ∈ P) (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ C =>
      φ.app (op ⦋0⦌) ⟨b, hb⟩) hv)).mpr
        ((vertex_mem_fullSubcomplex_iff _).1 (g.app _ ⟨b, hb⟩).2)
  refine ⟨overObjects.mk (Subcomplex.lift v (range_le_fullSubcomplex _ hvmem)) L₀
    (by rw [hL₀, Subcomplex.lift_ι]) hL₁, overObjects.hom_ext ?_ ?_⟩
  · rw [Category.assoc, overObjects.mk_base, ← cancel_mono (fullSubcomplex C P).ι,
      Category.assoc, Subcomplex.lift_ι, hv]
  · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, ← hW₁R]
    ext d ⟨b, t⟩
    refine (congrArg (fun φ : ((Λ[2, 2] : SSet.{u}) ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] ⟶ C =>
      φ.app d (((SSet.const (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0)) :
        (∂Δ[n + 1] : SSet.{u}) ⟶ _).app d b, b), t)) hF).trans ?_
    let l₀ : (Δ[1] : SSet.{u}).obj d := (Δ[1] : SSet.{u}).map
      (SimplexCategory.const d.unop ⦋0⦌ 0).op (stdSimplex.obj₀Equiv.symm 0)
    have hc : (SSet.const (horn₂₂.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 0)) :
        (∂Δ[n + 1] : SSet.{u}) ⟶ _).app d b = horn₂₂.ι₀₂.app d l₀ :=
      congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ _ => φ.app d b)
        (const_comp (stdSimplex.obj₀Equiv.symm 0) horn₂₂.ι₀₂).symm
    rw [hc]
    refine (congrArg (fun φ : (Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u})) ⊗ Δ[1] ⟶ C => φ.app d
      ((l₀, b), t)) hG₁).trans ?_
    exact congrArg (fun z => W₁.app d ((b, t), z)) (stdSimplex.ext _ _ fun _ => rfl)

end InfinityCat
