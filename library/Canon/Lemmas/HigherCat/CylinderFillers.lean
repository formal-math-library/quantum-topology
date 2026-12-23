/-
Fillers of cylinders in Kan complexes and their uniqueness.
-/
import Canon.Lemmas.HigherCat.OpenBox

/-!
# Fillers of cylinders

In a Kan complex a map on a subobject of a cylinder, together with one end, extends to the
cylinder, and two extensions have homotopic other ends, by a homotopy constant on the subobject.

## Main results

* `HigherCat.exists_cylinder_of_mono`: **fillers.**
* `HigherCat.exists_homotopy_of_cylinders`: **their free ends are homotopic relative to the
  subobject.**
* `HigherCat.exists_filler_of_subcomplex`, `exists_based_filler`: fillers over a space with a base
  subcomplex, or a base point.
* `HigherCat.exists_homotopy_rel_square`: two fillers over a square are homotopic relative to
  its boundary.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace HigherCat

variable {A K Z : SSet.{u}} [SSet.KanComplex Z]

/-- **A map on a subobject of a cylinder and one end extends.** -/
theorem exists_cylinder_of_mono (j : A ⟶ K) [Mono j] (top : A ⊗ Δ[1] ⟶ Z) (i : Fin 2) (l : K ⟶ Z)
    (he : j ≫ l = lift (𝟙 A) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ top) :
    ∃ G : K ⊗ Δ[1] ⟶ Z, j ▷ Δ[1] ≫ G = top ∧
      lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ G = l := by
  have : Fibration (Limits.terminal.from Z) :=
    (isFibrant_iff Z).1 inferInstance
  obtain ⟨G, -, hG, hG'⟩ := exists_lift_cylinder_of_mono j
    (p := Limits.terminal.from Z) (Limits.terminal.from _) top i l
    (Limits.terminalIsTerminal.hom_ext _ _) (Limits.terminalIsTerminal.hom_ext _ _) he
  exact ⟨G, hG, hG'⟩

/-- **Two extensions have homotopic free ends**, by a homotopy constant on the subobject. -/
theorem exists_homotopy_of_cylinders (j : A ⟶ K) [Mono j] (G G' : K ⊗ Δ[1] ⟶ Z)
    (hA : j ▷ Δ[1] ≫ G = j ▷ Δ[1] ≫ G') (h₁ : SSet.ι₁ ≫ G = SSet.ι₁ ≫ G') :
    ∃ H : K ⊗ Δ[1] ⟶ Z, SSet.ι₀ ≫ H = SSet.ι₀ ≫ G ∧ SSet.ι₁ ≫ H = SSet.ι₀ ≫ G' ∧
      j ▷ Δ[1] ≫ H = fst _ _ ≫ j ≫ SSet.ι₀ ≫ G := by
  let p := (MonoidalClosed.pre j).app Z
  have : Fibration p := inferInstance
  let ι := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
  let v : Fin 2 → ((Δ[1] : SSet.{u}) ⟶ Δ[1]) := fun i =>
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)
  have hp : ∀ L : K ⊗ Δ[1] ⟶ Z, curry L ≫ p = curry (j ▷ Δ[1] ≫ L) := fun L =>
    curry_pre_app _ _
  let B : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom A).obj Z := snd _ _ ≫ curry G ≫ p
  have htop : boundaryOneTensorDesc (curry G) (curry G') ≫ p = ι ▷ Δ[1] ≫ B := by
    have hdesc : boundaryOneTensorDesc (curry G) (curry G') ≫ p =
        boundaryOneTensorDesc (curry G ≫ p) (curry G' ≫ p) := by
      ext n s
      exact apply_ite (p.app n) _ _ _
    refine hdesc.trans (Eq.trans ?_ (boundary_ι_whiskerRight_comp B).symm)
    refine congrArg₂ boundaryOneTensorDesc ?_ ?_
    · simp [B, pathSpace.incl]
    · rw [hp G', ← hA, ← hp]
      simp [B, pathSpace.incl]
  have he : ι ≫ v 1 ≫ curry G = lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫
      boundaryOneTensorDesc (curry G) (curry G') := by
    have hd : lift (𝟙 (∂Δ[1] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫
          boundaryOneTensorDesc (curry G) (curry G') =
        lift (𝟙 (∂Δ[1] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫
          boundaryOneTensorDesc (v 1 ≫ curry G) (v 1 ≫ curry G') := by
      ext n s
      rfl
    have h₁' : v 1 ≫ curry G' = v 1 ≫ curry G := by
      rw [← curry_natural_left, ← curry_natural_left]
      refine congrArg curry ?_
      have e : K ◁ v 1 = fst K Δ[1] ≫ SSet.ι₁ := by ext n t <;> rfl
      rw [e, Category.assoc, Category.assoc, h₁]
    rw [hd, h₁']
    have hi : ι ≫ v 1 ≫ curry G = lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫
        ι ▷ Δ[1] ≫ fst _ _ ≫ v 1 ≫ curry G := by simp
    rw [hi, boundary_ι_whiskerRight_comp]
    refine congrArg (_ ≫ ·) (congrArg₂ boundaryOneTensorDesc ?_ ?_) <;>
    · rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ curry G) ?_
      simp [v, pathSpace.incl, SSet.comp_const]
  have hl : (v 1 ≫ curry G) ≫ p =
      lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ B := by
    simp [B, v]
  obtain ⟨L, hL, hLj, -⟩ := exists_lift_cylinder_of_mono ι B _ 1 (v 1 ≫ curry G) htop hl he
  have hside := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq hLj
  let M : (Δ[1] : SSet.{u}) ⟶ (ihom K).obj Z := lift (𝟙 _) (v 0) ≫ L
  have hend : ∀ (i : Fin 2) (G'' : K ⊗ Δ[1] ⟶ Z), pathSpace.incl Δ[1] i ≫ L = curry G'' →
      lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ uncurry M =
        SSet.ι₀ ≫ G'' := fun i G'' h => by
    have e : K ◁ v i ≫ uncurry M = K ◁ v 0 ≫ G'' := by
      rw [← uncurry_natural_left, ← uncurry_curry G'', ← uncurry_natural_left, ← h]
      refine congrArg uncurry ?_
      simp only [M, ← Category.assoc]
      refine congrArg (· ≫ L) ?_
      simp [v, pathSpace.incl, SSet.comp_const]
    have e' : ∀ k, lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm k)) =
        lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm k)) ≫ K ◁ v k := fun k => by
      simp [v, SSet.comp_const]
    have e'' : lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ K ◁ v 0 =
        (SSet.ι₀ : K ⟶ K ⊗ Δ[1]) := by
      ext : 1 <;> simp [v, SSet.comp_const]
    rw [e' i, Category.assoc, e, ← Category.assoc, e'']
  refine ⟨uncurry M, hend 0 G hside.1, hend 1 G' hside.2, ?_⟩
  refine curry_injective ?_
  rw [← hp, curry_uncurry, Category.assoc, hL]
  have e : A ◁ v 0 = fst A Δ[1] ≫ SSet.ι₀ := by ext n t <;> rfl
  have e' : j ≫ SSet.ι₀ = (SSet.ι₀ : A ⟶ A ⊗ Δ[1]) ≫ j ▷ Δ[1] := (SSet.ι₀_comp j).symm
  rw [reassoc_of% e', ← Category.assoc (fst A Δ[1]), ← e, curry_natural_left, ← hp]
  simp [B]

/-- **Fillers over a subcomplex**: a homotopy of maps to the end of a constant path, still on a
subcomplex, bounds a family of paths whose members on the subcomplex and at the end are one given
loop. -/
theorem exists_filler_of_subcomplex {W : SSet.{u}} (B : W ⊗ Δ[1] ⟶ Z) (T : W.Subcomplex)
    (c : Z _⦋0⦌) (h : Δ[1] ⟶ Z) (h₀ : SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ h =
      (SSet.const c : Δ[0] ⟶ Z))
    (h₁ : SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ h = (SSet.const c : Δ[0] ⟶ Z))
    (hB : SSet.ι₁ ≫ B = SSet.const c) (hT : T.ι ▷ (Δ[1] : SSet.{u}) ≫ B = SSet.const c) :
    ∃ G : (Δ[1] ⊗ W) ⊗ Δ[1] ⟶ Z, pathSpace.incl W 0 ▷ Δ[1] ≫ G = B ∧
      pathSpace.incl W 1 ▷ Δ[1] ≫ G = SSet.const c ∧
      ((Δ[1] : SSet.{u}) ◁ T.ι) ▷ Δ[1] ≫ G = fst _ _ ≫ fst _ _ ≫ h ∧
      SSet.ι₁ ≫ G = fst _ _ ≫ h := by
  let S := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have po := (SSet.Subcomplex.unionProd.isPushout S T).map (tensorRight (Δ[1] : SSet.{u}))
  have hh : ∀ {X : SSet.{u}} (v : Fin 2),
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) : X ⟶ Δ[1]) ≫ h = SSet.const c := by
    intro X v
    have e : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) : X ⟶ Δ[1]) =
        SSet.stdSimplex.isTerminalObj₀.from X ≫ SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) :=
      (SSet.comp_const _ _).symm
    rw [e, Category.assoc]
    fin_cases v
    · exact (congrArg (_ ≫ ·) h₀).trans (SSet.comp_const _ _)
    · exact (congrArg (_ ≫ ·) h₁).trans (SSet.comp_const _ _)
  obtain ⟨top, htop, htop'⟩ : ∃ top : (S.unionProd T : SSet) ⊗ Δ[1] ⟶ Z,
      SSet.Subcomplex.unionProd.ι₁ S T ▷ Δ[1] ≫ top = fst _ _ ≫ fst _ _ ≫ h ∧
        SSet.Subcomplex.unionProd.ι₂ S T ▷ Δ[1] ≫ top =
          (α_ _ _ _).hom ≫ boundaryOneTensorDesc B (SSet.const c) := by
    refine ⟨po.desc (fst _ _ ≫ fst _ _ ≫ h)
      ((α_ _ _ _).hom ≫ boundaryOneTensorDesc B (SSet.const c)) ?_,
      po.inl_desc _ _ _, po.inr_desc _ _ _⟩
    have hl : ∀ f : (Δ[1] : SSet.{u}) ⊗ (T : SSet) ⊗ Δ[1] ⟶ Z,
        (α_ _ _ _).hom ≫ S.ι ▷ ((T : SSet) ⊗ Δ[1]) ≫ f =
          (α_ _ _ _).hom ≫ boundaryOneTensorDesc (pathSpace.incl _ 0 ≫ f)
            (pathSpace.incl _ 1 ≫ f) := fun f => by
      rw [boundary_ι_whiskerRight_comp]
    change (S.ι ▷ (T : SSet)) ▷ Δ[1] ≫ fst _ _ ≫ fst _ _ ≫ h =
      ((S : SSet) ◁ T.ι) ▷ Δ[1] ≫ (α_ _ _ _).hom ≫ boundaryOneTensorDesc B (SSet.const c)
    rw [associator_naturality_middle_assoc, whiskerLeft_boundaryOneTensorDesc, hT, SSet.comp_const]
    refine Eq.trans (?_ : _ = (α_ _ _ _).hom ≫ S.ι ▷ ((T : SSet) ⊗ Δ[1]) ≫ fst _ _ ≫ h)
      ((hl _).trans ?_)
    · simp
    · refine congrArg (_ ≫ ·) (congrArg₂ boundaryOneTensorDesc ?_ ?_) <;>
      · rw [pathSpace.incl, lift_fst_assoc]
        exact hh _
  have he : (S.unionProd T).ι ≫ fst _ _ ≫ h =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ top := by
    refine (SSet.Subcomplex.unionProd.isPushout S T).hom_ext ?_ ?_
    · rw [SSet.Subcomplex.unionProd.ι₁_ι_assoc]
      change _ = SSet.Subcomplex.unionProd.ι₁ S T ≫ SSet.ι₁ ≫ top
      rw [← SSet.ι₁_comp_assoc, htop]
      simp
    · rw [SSet.Subcomplex.unionProd.ι₂_ι_assoc]
      change _ = SSet.Subcomplex.unionProd.ι₂ S T ≫ SSet.ι₁ ≫ top
      rw [← SSet.ι₁_comp_assoc, htop']
      refine Eq.trans ?_ (Eq.symm (((Category.assoc _ _ _).symm.trans (congrArg
        (· ≫ boundaryOneTensorDesc B (SSet.const c)) (show
          (SSet.ι₁ : (S : SSet) ⊗ W ⟶ _) ≫ (α_ _ _ _).hom = (S : SSet) ◁ SSet.ι₁ by
            ext n t <;> rfl))).trans ((whiskerLeft_boundaryOneTensorDesc _ _ _).trans
              (congrArg₂ boundaryOneTensorDesc hB (SSet.comp_const _ _)))))
      rw [boundary_ι_whiskerRight_comp]
      refine congrArg₂ boundaryOneTensorDesc ?_ ?_ <;>
      · rw [pathSpace.incl, lift_fst_assoc]
        exact hh _
  obtain ⟨G, hG, hG₁⟩ := exists_cylinder_of_mono (S.unionProd T).ι top 1 _ he
  have hG' : (α_ _ _ _).inv ≫ ((S.ι ▷ W) ▷ Δ[1]) ≫ G = boundaryOneTensorDesc B (SSet.const c) := by
    rw [← SSet.Subcomplex.unionProd.ι₂_ι S T, comp_whiskerRight, Category.assoc, hG, htop',
      Iso.inv_hom_id_assoc]
  have hb := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq
    (L := (α_ _ _ _).inv ≫ G) ((associator_inv_naturality_left_assoc _ _ _ _).trans hG')
  have hincl : ∀ v, pathSpace.incl W v ▷ (Δ[1] : SSet.{u}) =
      pathSpace.incl (W ⊗ Δ[1]) v ≫ (α_ _ _ _).inv := fun v => by ext n t <;> rfl
  refine ⟨G, ?_, ?_, ?_, hG₁⟩
  · rw [hincl, Category.assoc, hb.1]
  · rw [hincl, Category.assoc, hb.2]
  · rw [show (Δ[1] : SSet.{u}) ◁ T.ι =
        SSet.Subcomplex.unionProd.ι₁ S T ≫ (S.unionProd T).ι by ext n t <;> rfl,
      comp_whiskerRight, Category.assoc, hG, htop]

/-- **Based fillers**: a homotopy of maps to the end of a constant path, still at the base point,
bounds a family of paths whose members at the base point and at the end are one given loop. -/
theorem exists_based_filler {W : SSet.{u}} (B : W ⊗ Δ[1] ⟶ Z) (w₀ : W _⦋0⦌) (c : Z _⦋0⦌)
    (h : Δ[1] ⟶ Z) (h₀ : SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ h =
      (SSet.const c : Δ[0] ⟶ Z))
    (h₁ : SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ h = (SSet.const c : Δ[0] ⟶ Z))
    (hB : SSet.ι₁ ≫ B = SSet.const c)
    (hw : lift (SSet.const w₀) (𝟙 Δ[1]) ≫ B = SSet.const c) :
    ∃ G : (Δ[1] ⊗ W) ⊗ Δ[1] ⟶ Z, pathSpace.incl W 0 ▷ Δ[1] ≫ G = B ∧
      pathSpace.incl W 1 ▷ Δ[1] ≫ G = SSet.const c ∧
      lift (𝟙 Δ[1]) (SSet.const w₀) ▷ Δ[1] ≫ G = fst _ _ ≫ h ∧
      SSet.ι₁ ≫ G = fst _ _ ≫ h := by
  let T := SSet.Subcomplex.ofSimplex w₀
  obtain ⟨G, g₀, g₁, gT, g₂⟩ := exists_filler_of_subcomplex B T c h h₀ h₁ hB (by
    rw [SSet.Subcomplex.ofSimplex_ι, show (SSet.const w₀ : (T : SSet) ⟶ W) ▷ Δ[1] =
      snd _ _ ≫ lift (SSet.const w₀) (𝟙 Δ[1]) by ext n t <;> rfl, Category.assoc, hw,
      SSet.comp_const])
  refine ⟨G, g₀, g₁, ?_, g₂⟩
  let b : (Δ[1] : SSet.{u}) ⟶ (T : SSet) :=
    SSet.const ⟨w₀, SSet.Subcomplex.mem_ofSimplex_obj w₀⟩
  rw [show lift (𝟙 Δ[1]) (SSet.const w₀) = lift (𝟙 Δ[1]) b ≫ (Δ[1] : SSet.{u}) ◁ T.ι by
    ext n t <;> rfl, comp_whiskerRight, Category.assoc, gT]
  simp

/-- **Fillers over a square which agree on its boundary and at the end are homotopic at the
start**, relative to the boundary. -/
theorem exists_homotopy_rel_square (G G' : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Z)
    (hs : ∀ v, pathSpace.incl Δ[1] v ▷ Δ[1] ≫ G = pathSpace.incl Δ[1] v ▷ Δ[1] ≫ G')
    (ht : ∀ v : Fin 2,
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ▷ Δ[1] ≫ G =
        lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ▷ Δ[1] ≫ G')
    (h₁ : SSet.ι₁ ≫ G = SSet.ι₁ ≫ G') :
    ∃ H : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) ⊗ Δ[1] ⟶ Z, SSet.ι₀ ≫ H = SSet.ι₀ ≫ G ∧
      SSet.ι₁ ≫ H = SSet.ι₀ ≫ G' ∧
      (∀ v, pathSpace.incl Δ[1] v ▷ Δ[1] ≫ H =
        fst _ _ ≫ pathSpace.incl Δ[1] v ≫ SSet.ι₀ ≫ G) ∧
      ∀ v : Fin 2, lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ▷ Δ[1] ≫ H =
        fst _ _ ≫ lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v)) ≫ SSet.ι₀ ≫ G := by
  let S := (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
  have key : ∀ {n : SimplexCategoryᵒᵖ} {X : SSet.{u}} (a : (Δ[1] : SSet.{u}).obj n)
      (_ : a ∈ S.obj n) (x : X.obj n), ∃ v : Fin 2,
      a = (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) : X ⟶ Δ[1]).app n x := by
    intro n X a ha x
    refine ⟨SSet.stdSimplex.asOrderHom a 0, ?_⟩
    induction n using Opposite.rec with | _ n => ?_
    induction n using SimplexCategory.rec with | _ n => ?_
    ext k
    exact congrArg Fin.val (boundaryOne_asOrderHom_eq ⟨a, ha⟩ k 0)
  have hA : (S.unionProd S).ι ▷ Δ[1] ≫ G = (S.unionProd S).ι ▷ Δ[1] ≫ G' := by
    ext n ⟨⟨⟨a, b⟩, hab⟩, s⟩
    change G.app n ((a, b), s) = G'.app n ((a, b), s)
    rcases (SSet.Subcomplex.mem_unionProd_iff S S _).1 hab with hb | ha
    · obtain ⟨v, hv⟩ := key b hb a
      obtain rfl : b = _ := hv
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (ht v) n)
        (show ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj n from (a, s))
    · obtain ⟨v, hv⟩ := key a ha b
      obtain rfl : a = _ := hv
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hs v) n)
        (show ((Δ[1] : SSet.{u}) ⊗ Δ[1]).obj n from (b, s))
  obtain ⟨H, h₀, h₁', hH⟩ := exists_homotopy_of_cylinders _ G G' hA h₁
  have hmem : ∀ (v : Fin 2) {n : SimplexCategoryᵒᵖ} {X : SSet.{u}} (x : X.obj n),
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) : X ⟶ Δ[1]).app n x ∈ S.obj n := by
    intro v n X x hsurj
    obtain ⟨a, ha⟩ := hsurj (if v = 0 then 1 else 0)
    change v = _ at ha
    fin_cases v <;> exact absurd ha (by decide)
  refine ⟨H, h₀, h₁', fun v => ?_, fun v => ?_⟩
  · ext n ⟨b, s⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hH n)
      (show ((S.unionProd S : SSet) ⊗ Δ[1]).obj n from
        (⟨((SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) : Δ[1] ⟶ Δ[1]).app n b, b),
        (SSet.Subcomplex.mem_unionProd_iff S S _).2 (Or.inr (hmem v b))⟩, s))
  · ext n ⟨a, s⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hH n)
      (show ((S.unionProd S : SSet) ⊗ Δ[1]).obj n from
        (⟨(a, (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) : Δ[1] ⟶ Δ[1]).app n a),
        (SSet.Subcomplex.mem_unionProd_iff S S _).2 (Or.inl (hmem v a))⟩, s))

end HigherCat
