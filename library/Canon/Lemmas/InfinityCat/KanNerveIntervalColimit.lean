import Canon.Lemmas.InfinityCat.KanNerveConstColimit

/-!
# A space is the colimit of the constant diagram on an edge

Over a point every degenerate edge of the coherent nerve of Kan complexes is coCartesian, so the
restriction of the maps `Δ[1] ⟶ X` with coCartesian edge to the vertex `0` is a trivial fibration.
Hence a family of cocones under the constant diagram on `Δ[1]` at a vertex extends as soon as its
restriction to the vertex `0` does, and the colimit of that diagram is the vertex.

## Main results

* `KanNerveConstColimit.exists_isColimitCocone_interval`.
-/

universe u

open CategoryTheory Limits Simplicial SimplicialCategory MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed Opposite SSet CoherentNerve InfinityCat

noncomputable section

namespace KanNerveConstColimit

/-- A map on a subobject, all of whose vertices go to coCartesian edges, extends to maps of edges
that start at a prescribed map. -/
theorem exists_extension {A B : SSet.{u + 1}} (j : A ⟶ B) [Mono j]
    (f : A ⟶ (ihom Δ[1]).obj kanComplexNerve.{u})
    (hf : ∀ a : A _⦋0⦌, IsCoCartesianEdge toPoint (ihomEdge (f.app _ a)))
    (g : B ⟶ kanComplexNerve.{u})
    (hg : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 A) ≫ uncurry f = j ≫ g) :
    ∃ F : B ⟶ (ihom Δ[1]).obj kanComplexNerve.{u}, j ≫ F = f ∧
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) ≫ uncurry F = g := by
  let i₀ := (Λ[1, 0] : (Δ[1] : SSet.{u + 1}).Subcomplex).ι
  let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i₀ toPoint.{u}
  have hq : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      ((coCartesianArrows toPoint).ι ≫ sq₁₃.π) := by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {t b} sq ↦ ?_⟩
    obtain ⟨l, h₁, h₂⟩ := isCoCartesianFibration_toPoint.exists_lift_boundary sq₁₃ n t b sq.w
    exact ⟨⟨⟨l, h₁, h₂⟩⟩⟩
  let a : (Λ[1, 0] : SSet.{u + 1}) ⊗ B ⟶ kanComplexNerve.{u} := snd _ _ ≫ g
  have hi₀ : ∀ C : SSet.{u + 1}, i₀ ▷ C = snd (Λ[1, 0] : SSet.{u + 1}) C ≫
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 C) := fun C => by
    have h : i₀ = SSet.const (stdSimplex.obj₀Equiv.symm 0) := horn_one_zero_ι
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [whiskerRight_fst, h, comp_const, Category.assoc, lift_fst, comp_const]
    · rw [whiskerRight_snd, Category.assoc, lift_snd, Category.comp_id]
  let bB : B ⟶ sq₁₃.pt := sq₁₃.isPullback.lift (curry a)
    (curry (fst Δ[1] B ≫ SSet.const (nerveEquiv.symm PUnit.unit)))
    (uncurry_injective (hom_oneObj_ext _ _ _))
  let t : A ⟶ (coCartesianArrows toPoint : SSet.{u + 1}) :=
    Subcomplex.lift f (range_le_fullSubcomplex f hf)
  have hw : t ≫ (coCartesianArrows toPoint).ι ≫ sq₁₃.π = j ≫ bB := by
    refine sq₁₃.isPullback.hom_ext ?_ (uncurry_injective (hom_oneObj_ext _ _ _))
    have e₁ : bB ≫ sq₁₃.fst = curry a := sq₁₃.isPullback.lift_fst _ _ _
    refine ((Category.assoc t _ _).trans ?_).trans ((Category.assoc _ _ _).trans
      (congrArg (j ≫ ·) e₁)).symm
    refine (congrArg (t ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg ((coCartesianArrows toPoint).ι ≫ ·) sq₁₃.π_fst))).trans ?_
    refine ((Category.assoc t _ _).symm.trans
      (congrArg (· ≫ (MonoidalClosed.pre i₀).app kanComplexNerve.{u})
        (Subcomplex.lift_ι f _))).trans ?_
    refine Eq.trans ?_ (curry_natural_left _ _)
    refine uncurry_injective ((uncurry_pre_app _ f i₀).trans ?_)
    rw [uncurry_curry, hi₀, Category.assoc, hg, whiskerLeft_snd_assoc]
  have : HasLiftingProperty j ((coCartesianArrows toPoint).ι ≫ sq₁₃.π) :=
    hq _ (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq t j ((coCartesianArrows toPoint).ι ≫ sq₁₃.π) bB := ⟨hw⟩
  let F : B ⟶ (ihom Δ[1]).obj kanComplexNerve.{u} := sq.lift ≫ (coCartesianArrows toPoint).ι
  refine ⟨F, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) sq.fac_left).trans
    (Subcomplex.lift_ι f _)), ?_⟩
  have hl : F ≫ sq₁₃.π = bB := (Category.assoc _ _ _).trans sq.fac_right
  have e₁ : F ≫ (MonoidalClosed.pre i₀).app _ = curry a :=
    (congrArg (F ≫ ·) sq₁₃.π_fst.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ sq₁₃.fst) hl).trans (sq₁₃.isPullback.lift_fst _ _ _)))
  have h' : (i₀ ▷ B) ≫ uncurry F = a :=
    (uncurry_pre_app _ F i₀).symm.trans ((congrArg uncurry e₁).trans (uncurry_curry _))
  have h'' : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 B) =
      lift (SSet.const hornZeroVertex) (𝟙 B) ≫ (i₀ ▷ B) := by
    rw [lift_whiskerRight, const_comp]
    rfl
  rw [h'', Category.assoc, h', lift_snd_assoc, Category.id_comp]

/-- The constant cocone at a vertex under the constant diagram on an edge is a colimit. -/
theorem isColimitCocone_const_interval
    (X : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y) :
    InfinityCat.IsColimitCocone
      (SSet.const (vertexOf X) : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ kanComplexNerve.{u})
      (vertexOf X) := by
  refine ⟨comp_const _ _, fun m σ hσ ↦ ?_⟩
  obtain ⟨G, w, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq σ
  have h₀c : ι₀ ≫ G = SSet.const (vertexOf X) := by rw [h₀, comp_const, comp_const]
  let k₀ : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨hxd, hd⟩ := isColimitCocone_const.{u} (K := (Δ[0] : SSet.{u + 1}))
    stdSimplex.isTerminalObj₀ X
  let p₀ : (Δ[0] : SSet.{u + 1}) ⟶ kanComplexNerve.{u} :=
    ι₀ ≫ (SSet.const (vertexOf X) : (Δ[0] : SSet.{u + 1}) ⊗ Δ[1] ⟶ kanComplexNerve.{u})
  let σ₀ : (∂Δ[m + 1] : SSet.{u + 1}) ⟶ altSlice p₀ :=
    altSlice.lift (((k₀ ▷ _) ▷ Δ[1]) ≫ G) w
      (by
        rw [ι₀_comp_assoc, h₀c, comp_const]
        exact ((congrArg (fst _ _ ≫ ·) (comp_const _ _)).trans (comp_const _ _)).symm)
      (by rw [ι₁_comp_assoc, h₁, whiskerRight_snd_assoc])
  obtain ⟨τ, hτ⟩ := hd m σ₀ (by
    refine altSlice.obj_ext ?_ ?_
    · have hv := congrArg (fun s => s.1.1) hσ
      change ((Δ[1] : SSet.{u + 1}) ◁ SSet.yonedaEquiv.symm (boundaryVertex m 0)) ▷ Δ[1] ≫ G =
        _ at hv
      change ((Δ[0] : SSet.{u + 1}) ◁ SSet.yonedaEquiv.symm (boundaryVertex m 0)) ▷ Δ[1] ≫
        (k₀ ▷ _) ▷ Δ[1] ≫ G = _
      rw [← MonoidalCategory.comp_whiskerRight_assoc, whisker_exchange,
        MonoidalCategory.comp_whiskerRight_assoc, hv]
      rfl
    · exact congrArg (fun s => s.1.2) hσ)
  obtain ⟨G₀, w', e₀, e₁, rfl⟩ := altSlice.exists_lift_eq τ
  rw [altSlice.comp_lift] at hτ
  obtain ⟨hG₀, hw'⟩ := altSlice.eq_of_lift_eq hτ
  let S : (Δ[m + 1] : SSet.{u + 1}).Subcomplex := ∂Δ[m + 1]
  let H : Δ[1] ⊗ ((S : SSet.{u + 1}) ⊗ Δ[1]) ⟶ kanComplexNerve.{u} :=
    (α_ _ _ _).inv ≫ G
  let g₀ : (Δ[m + 1] : SSet.{u + 1}) ⟶ (ihom Δ[1]).obj kanComplexNerve.{u} :=
    curry (SSet.const (vertexOf X))
  let g₁ : (Δ[m + 1] : SSet.{u + 1}) ⟶ (ihom Δ[1]).obj kanComplexNerve.{u} :=
    curry (snd _ _ ≫ w')
  obtain ⟨f, hf₀, hf₁, hfS⟩ := exists_glueEnds S (curry H) g₀ g₁
    (by
      rw [← curry_natural_left, ← curry_natural_left]
      refine congrArg curry ?_
      refine Eq.trans ?_ (comp_const _ _).symm
      ext d x
      exact congrArg (fun φ => φ.app d x) h₀c)
    (by
      rw [← curry_natural_left, ← curry_natural_left, whiskerLeft_snd_assoc, hw']
      refine congrArg curry ?_
      ext d x
      exact congrArg (fun φ => φ.app d x) h₁)
  let U : ((Δ[m + 1] : SSet.{u + 1}) ⊗ Δ[1]).Subcomplex :=
    S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u + 1}).Subcomplex)
  -- the three parts of the union
  let jS : (S : SSet.{u + 1}) ⊗ Δ[1] ⟶ (U : SSet.{u + 1}) :=
    { app := fun d => ↾fun a => ⟨(a.1.1, a.2),
        (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr a.1.2)⟩
      naturality := fun _ _ _ => rfl }
  have hjS : jS ≫ f = curry H := by
    ext d a
    exact hfS d (jS.app d a) a.1.2
  have hmem : ∀ (d : SimplexCategoryᵒᵖ) (z : (Δ[m + 1] : SSet.{u + 1}).obj d) (i : Fin 2),
      (z, endSimplex d i) ∈ U.obj d := fun d z i =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
      ((∂Δ[1] : (Δ[1] : SSet.{u + 1}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  let jE : Fin 2 → ((Δ[m + 1] : SSet.{u + 1}) ⟶ (U : SSet.{u + 1})) := fun i =>
    { app := fun d => ↾fun z => ⟨(z, endSimplex d i), hmem d z i⟩
      naturality := fun d d' φ => by
        ext z
        exact Subtype.ext (Prod.ext rfl (map_endSimplex φ i).symm) }
  have hjE₀ : jE 0 ≫ f = g₀ := by ext d z; exact hf₀ d _ rfl
  have hjE₁ : jE 1 ≫ f = g₁ := by ext d z; exact hf₁ d _ rfl
  have hu₀ : Δ[1] ◁ jE 0 ≫ uncurry f = SSet.const (vertexOf X) := by
    rw [← uncurry_natural_left, hjE₀, uncurry_curry]
  have hu₁ : Δ[1] ◁ jE 1 ≫ uncurry f = snd _ _ ≫ w' := by
    rw [← uncurry_natural_left, hjE₁, uncurry_curry]
  have huS : Δ[1] ◁ jS ≫ uncurry f = H := by
    rw [← uncurry_natural_left, hjS, uncurry_curry]
  have hcase : ∀ {d : SimplexCategoryᵒᵖ} (y : (U : SSet.{u + 1}).obj d),
      (∃ z i, (jE i).app d z = y) ∨ ∃ a, jS.app d a = y := fun {d} y => by
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 y.2 with h | h
    · obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
      exact Or.inl ⟨y.1.1, i, Subtype.ext (Prod.ext rfl hi.symm)⟩
    · exact Or.inr ⟨(⟨y.1.1, h⟩, y.1.2), rfl⟩
  let g : (Δ[m + 1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ kanComplexNerve.{u} :=
    (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)) ▷ Δ[1] ≫ G₀
  have hvert : ∀ y : (U : SSet.{u + 1}) _⦋0⦌,
      IsCoCartesianEdge toPoint (ihomEdge (f.app _ y)) := by
    intro y
    obtain ⟨z, i, rfl⟩ : ∃ z i, (jE i).app _ z = y := by
      obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective y.1.2
      refine ⟨y.1.1, i, Subtype.ext (Prod.ext rfl ?_)⟩
      rw [← hi]
      exact stdSimplex.obj₀Equiv.injective rfl
    have hi : ∀ v : (Δ[m + 1] : SSet.{u + 1}) ⟶ kanComplexNerve.{u},
        IsCoCartesianEdge toPoint (SSet.yonedaEquiv
          (lift (𝟙 Δ[1]) (SSet.const z) ≫ snd Δ[1] _ ≫ v)) := fun v => by
      rw [lift_snd_assoc, const_comp]
      refine (congrArg (IsCoCartesianEdge toPoint) ?_).mpr (isCoCartesianEdge_σ_toPoint (v.app _ z))
      exact congrArg (fun θ => kanComplexNerve.{u}.map (Quiver.Hom.op θ) (v.app _ z))
        (SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.const _ _ 0) _)
    have e := ihomEdge_app (jE i ≫ f) z
    refine (congrArg (IsCoCartesianEdge toPoint) e).mpr ?_
    rw [uncurry_natural_left]
    fin_cases i
    · rw [hu₀, show (SSet.const (vertexOf X) : Δ[1] ⊗ (Δ[m + 1] : SSet.{u + 1}) ⟶ _) =
        snd _ _ ≫ SSet.const (vertexOf X) from (comp_const _ _).symm]
      exact hi _
    · rw [hu₁]
      exact hi _
  have hz : ∀ {d : SimplexCategoryᵒᵖ} (z : (Δ[0] : SSet.{u + 1}).obj d)
      (z' : (Δ[0] : SSet.{u + 1}).obj d), z = z' := fun z z' =>
    stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  have hU : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (U : SSet.{u + 1})) ≫ uncurry f =
      U.ι ≫ g := by
    ext d y
    rcases hcase y with ⟨z, i, rfl⟩ | ⟨a, rfl⟩
    · fin_cases i
      · refine (congrArg (fun φ => φ.app d (endSimplex d 0, z)) hu₀).trans ?_
        exact ((congrArg (fun φ => φ.app d
          ((stdSimplex.isTerminalObj₀.from (Δ[m + 1] : SSet.{u + 1})).app d z, z)) e₀).trans
            (congrArg
              (fun φ : (Δ[0] : SSet.{u + 1}) ⊗ Δ[m + 1] ⟶ kanComplexNerve.{u} => φ.app d _)
              ((congrArg (fst _ _ ≫ ·) (comp_const _ _)).trans (comp_const _ _)))).symm
      · refine (congrArg (fun φ => φ.app d (endSimplex d 0, z)) hu₁).trans ?_
        exact (congrArg (fun φ => φ.app d
          ((stdSimplex.isTerminalObj₀.from (Δ[m + 1] : SSet.{u + 1})).app d z, z)) e₁).symm
    · refine (congrArg (fun φ => φ.app d (endSimplex d 0, a)) huS).trans ?_
      refine ((congrArg (fun φ => φ.app d
        (((stdSimplex.isTerminalObj₀.from (S : SSet.{u + 1})).app d a.1, a.1), a.2)) hG₀).symm.trans
          ?_)
      exact congrArg (fun z => G₀.app d ((z, a.1.1), a.2)) (hz _ _)
  obtain ⟨F, hF, -⟩ := exists_extension U.ι f hvert g hU
  have hFu : ∀ {A : SSet.{u + 1}} (j : A ⟶ (U : SSet.{u + 1})) {φ}, Δ[1] ◁ j ≫ uncurry f = φ →
      Δ[1] ◁ (j ≫ U.ι) ≫ uncurry F = φ := fun j φ h => by
    rw [← h, ← hF, uncurry_natural_left, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  let G' : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[m + 1]) ⊗ Δ[1] ⟶ kanComplexNerve.{u} :=
    (α_ _ _ _).hom ≫ uncurry F
  refine ⟨altSlice.lift G' w' ?_ ?_, ?_⟩
  · rw [comp_const, comp_const]
    ext d x
    exact (congrArg (fun φ => φ.app d (x.1, x.2)) (hFu (jE 0) hu₀)).trans rfl
  · ext d x
    exact congrArg (fun φ => φ.app d (x.1, x.2)) (hFu (jE 1) hu₁)
  · rw [altSlice.comp_lift]
    congr 1
    ext d x
    exact congrArg (fun φ => φ.app d (x.1.1, (x.1.2, x.2))) (hFu jS huS)

/-- A space is the apex of a colimit cocone under the constant diagram at it on an edge. -/
theorem exists_isColimitCocone_interval
    (X : ObjectProperty.FullSubcategory fun Y : SSet.{u} => KanComplex Y) :
    ∃ c : (coconeSpace (SSet.const (vertexOf X) : (Δ[1] : SSet.{u + 1}) ⟶
        kanComplexNerve.{u})) _⦋0⦌,
      SSet.IsColimitCocone c ∧ coconeApex c = vertexOf X := by
  obtain ⟨c, hl, ha⟩ := exists_coconeCylinder_eq
    (p := (SSet.const (vertexOf X) : (Δ[1] : SSet.{u + 1}) ⟶ kanComplexNerve.{u}))
    (SSet.const (vertexOf X)) (vertexOf X) (comp_const _ _) (comp_const _ _)
  refine ⟨c, InfinityCat.IsColimitCocone.sset ?_, ha⟩
  rw [hl, ha]
  exact isColimitCocone_const_interval X

end KanNerveConstColimit

end
