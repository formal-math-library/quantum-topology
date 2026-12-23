import Canon.Lemmas.InfinityCat.PrLDuality.Mate

/-!
# Families given on the simplices of the parameter

A family over a simplicial set `B` is the same as compatible families over its simplices, and so
is a family with a mate.

## Main results

* `InfinityCat.exists_family_of_simplices`, `InfinityCat.family_ext_simplices`.
* `InfinityCat.exists_mate_of_simplices`, `InfinityCat.arrowsTo_ext_simplices`,
  `InfinityCat.isMate_of_simplices`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D B : SSet.{u}}

/-- The top simplex of a standard simplex lies over every simplex. -/
theorem app_top (d : SimplexCategoryᵒᵖ) (b : B.obj d) :
    (SSet.yonedaEquiv.symm b : SSet.stdSimplex.obj d.unop ⟶ B).app d
      (SSet.stdSimplex.objEquiv.symm (𝟙 d.unop)) = b :=
  (SSet.yonedaEquiv_symm_app_objEquiv_symm (X := B) b (𝟙 d.unop)).trans
    (ConcreteCategory.congr_hom (B.map_id d) b)

/-- Operators on simplices act on their maps by precomposition. -/
theorem map_comp_symm {d d' : SimplexCategoryᵒᵖ} (φ : d ⟶ d') (b : B.obj d) :
    SSet.stdSimplex.map φ.unop ≫ (SSet.yonedaEquiv.symm b : SSet.stdSimplex.obj d.unop ⟶ B) =
      SSet.yonedaEquiv.symm (B.map φ b) :=
  SSet.yonedaEquiv_symm_naturality_left φ.unop b

/-- Compatible families over the simplices of `B` come from a family over `B`. -/
theorem exists_family_of_simplices (f : ∀ d, B.obj d → (C ⊗ SSet.stdSimplex.obj d.unop ⟶ D))
    (hf : ∀ ⦃d d'⦄ (φ : d ⟶ d') b, f d' (B.map φ b) = (C ◁ SSet.stdSimplex.map φ.unop) ≫ f d b) :
    ∃ F : C ⊗ B ⟶ D, ∀ d b, (C ◁ SSet.yonedaEquiv.symm b) ≫ F = f d b := by
  let F : C ⊗ B ⟶ D :=
    { app := fun d => ↾ fun p : (C.obj d) × (B.obj d) =>
        (f d p.2).app d (p.1, SSet.stdSimplex.objEquiv.symm (𝟙 d.unop))
      naturality := fun d d' φ => by
        refine ConcreteCategory.hom_ext _ _ fun p => ?_
        change (f d' (B.map φ p.2)).app d' (C.map φ p.1, _) =
          D.map φ ((f d p.2).app d (p.1, _))
        rw [hf φ]
        refine Eq.trans ?_ (NatTrans.naturality_apply (f d p.2) φ _)
        refine congrArg (fun y => (f d p.2).app d' (C.map φ p.1, y)) ?_
        exact congrArg SSet.stdSimplex.objEquiv.symm
          ((Category.id_comp φ.unop).trans (Category.comp_id φ.unop).symm) }
  refine ⟨F, fun d b => ?_⟩
  refine NatTrans.ext (funext fun d' => ConcreteCategory.hom_ext _ _ fun p => ?_)
  obtain ⟨c, t⟩ := p
  have ht : (SSet.yonedaEquiv.symm b : SSet.stdSimplex.obj d.unop ⟶ B).app d' t =
      B.map (SSet.stdSimplex.objEquiv t).op b := rfl
  change (f d' ((SSet.yonedaEquiv.symm b : SSet.stdSimplex.obj d.unop ⟶ B).app d' t)).app d'
    (c, _) = (f d b).app d' (c, t)
  rw [ht, hf (SSet.stdSimplex.objEquiv t).op]
  refine congrArg (fun y => (f d b).app d' (c, y)) ?_
  exact (congrArg SSet.stdSimplex.objEquiv.symm
    (Category.id_comp (SSet.stdSimplex.objEquiv t))).trans (Equiv.symm_apply_apply _ _)

/-- Families over `B` are equal when they are equal over all simplices of `B`. -/
theorem family_ext_simplices {F F' : C ⊗ B ⟶ D}
    (h : ∀ d (b : B.obj d), (C ◁ SSet.yonedaEquiv.symm b) ≫ F =
      (C ◁ SSet.yonedaEquiv.symm b) ≫ F') : F = F' := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
  obtain ⟨c, b⟩ := p
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (h d b) d)
    (show (C ⊗ SSet.stdSimplex.obj d.unop : SSet.{u}).obj d from
      (c, SSet.stdSimplex.objEquiv.symm (𝟙 d.unop)))
  rw [← app_top d b]
  exact e

variable {G : D ⊗ B ⟶ C}

/-- Every simplex of arrows into values of a family over `B` is the image of one over the top
simplex of a standard simplex. -/
theorem exists_map_app_eq {d : SimplexCategoryᵒᵖ} (y : (arrowsTo G).obj d)
    {G' : D ⊗ SSet.stdSimplex.obj d.unop ⟶ C}
    (h : (D ◁ SSet.yonedaEquiv.symm ((arrowsTo.base G).app d y).2) ≫ G = G') :
    ∃ v : (arrowsTo G').obj d,
      ((arrowsTo.base G').app d v).2 = SSet.stdSimplex.objEquiv.symm (𝟙 d.unop) ∧
        (arrowsTo.map _ h).app d v = y := by
  subst h
  let ŷ : SSet.stdSimplex.obj d.unop ⟶ arrowsTo G := SSet.yonedaEquiv.symm y
  let z := lift (ŷ ≫ arrowsTo.base G ≫ fst D B) (𝟙 (SSet.stdSimplex.obj d.unop))
  have hz : z ≫ (D ◁ SSet.yonedaEquiv.symm ((arrowsTo.base G).app d y).2) =
      ŷ ≫ arrowsTo.base G := by
    rw [lift_whiskerLeft, Category.id_comp]
    refine CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst, Category.assoc]) ?_
    rw [lift_snd]
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    rfl
  let v : SSet.stdSimplex.obj d.unop ⟶ arrowsTo
      ((D ◁ SSet.yonedaEquiv.symm ((arrowsTo.base G).app d y).2) ≫ G) :=
    arrowsTo.mk z (arrowsTo.homotopy ŷ) (by
      rw [arrowsTo.ι₁_homotopy, ← Category.assoc z, hz])
  refine ⟨SSet.yonedaEquiv v, ?_, ?_⟩
  · refine (congrArg Prod.snd ((SSet.yonedaEquiv_comp v _).symm.trans
      (congrArg SSet.yonedaEquiv (arrowsTo.mk_base _ _ _)))).trans ?_
    exact congrArg Prod.snd (rfl : SSet.yonedaEquiv z = (_, _))
  have hv : v ≫ arrowsTo.map (D ◁ SSet.yonedaEquiv.symm ((arrowsTo.base G).app d y).2) rfl =
      ŷ := by
    refine arrowsTo.hom_ext ?_ ?_
    · rw [Category.assoc, arrowsTo.map_base, ← Category.assoc v, arrowsTo.mk_base, hz]
    · rw [arrowsTo.homotopy_comp_map, arrowsTo.homotopy_mk]
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv hv).trans (Equiv.apply_symm_apply _ _))

/-- A simplex of arrows over the top simplex is determined by its image. -/
theorem eq_of_map_app_eq {d : SimplexCategoryᵒᵖ} {g : SSet.stdSimplex.obj d.unop ⟶ B}
    {G' : D ⊗ SSet.stdSimplex.obj d.unop ⟶ C} (h : (D ◁ g) ≫ G = G')
    {v v' : (arrowsTo G').obj d}
    (hv : ((arrowsTo.base G').app d v).2 = SSet.stdSimplex.objEquiv.symm (𝟙 d.unop))
    (hv' : ((arrowsTo.base G').app d v').2 = SSet.stdSimplex.objEquiv.symm (𝟙 d.unop))
    (e : (arrowsTo.map _ h).app d v = (arrowsTo.map _ h).app d v') : v = v' := by
  let ŵ : (arrowsTo G').obj d → (SSet.stdSimplex.obj d.unop ⟶ arrowsTo G') :=
    fun w => SSet.yonedaEquiv.symm w
  have e' : ŵ v ≫ arrowsTo.map _ h = ŵ v' ≫ arrowsTo.map _ h := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    exact e
  refine SSet.yonedaEquiv.symm.injective (arrowsTo.hom_ext ?_ ?_)
  · refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    refine Prod.ext ?_ (hv.trans hv'.symm)
    have hb := ConcreteCategory.congr_hom (NatTrans.congr_app (arrowsTo.map_base (D ◁ g) h) d)
    exact (congrArg Prod.fst ((hb v).symm.trans ((congrArg _ e).trans (hb v'))) :)
  · exact (arrowsTo.homotopy_comp_map _ h _).symm.trans ((congrArg arrowsTo.homotopy e').trans
      (arrowsTo.homotopy_comp_map _ h _))

/-- Maps on arrows into values are equal when they are equal over all simplices of `B`. -/
theorem arrowsTo_ext_simplices {X : SSet.{u}} {P : SSet.{u}}
    (G' : ∀ d, B.obj d → (D ⊗ SSet.stdSimplex.obj d.unop ⟶ C))
    (hG : ∀ d b, (D ◁ SSet.yonedaEquiv.symm b) ≫ G = G' d b) {α β : arrowsTo G ⊗ P ⟶ X}
    (h : ∀ d b, (arrowsTo.map _ (hG d b) ▷ P) ≫ α = (arrowsTo.map _ (hG d b) ▷ P) ≫ β) :
    α = β := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_)
  obtain ⟨y, s⟩ := p
  obtain ⟨v, -, hv⟩ := exists_map_app_eq y (hG d ((arrowsTo.base G).app d y).2)
  rw [← hv]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (h d _) d)
    (show (arrowsTo _ ⊗ P : SSet.{u}).obj d from (v, s))

/-- Compatible maps on arrows into values over the simplices of `B` come from one over `B`. -/
theorem exists_mate_of_simplices {X : SSet.{u}} {P : SSet.{u}}
    (G' : ∀ d, B.obj d → (D ⊗ SSet.stdSimplex.obj d.unop ⟶ C))
    (hG : ∀ d b, (D ◁ SSet.yonedaEquiv.symm b) ≫ G = G' d b)
    (m : ∀ d b, arrowsTo (G' d b) ⊗ P ⟶ X)
    (hm : ∀ ⦃d d' : SimplexCategoryᵒᵖ⦄ (φ : d ⟶ d') (b : B.obj d)
      (h : (D ◁ SSet.stdSimplex.map φ.unop) ≫ G' d b = G' d' (B.map φ b)),
      (arrowsTo.map _ h ▷ P) ≫ m d b = m d' (B.map φ b)) :
    ∃ ψ : arrowsTo G ⊗ P ⟶ X, ∀ d b, (arrowsTo.map _ (hG d b) ▷ P) ≫ ψ = m d b := by
  choose v hvt hv using fun (d : SimplexCategoryᵒᵖ) (y : (arrowsTo G).obj d) =>
    exists_map_app_eq y (hG d ((arrowsTo.base G).app d y).2)
  have hsymm : ∀ {d e : SimplexCategoryᵒᵖ} (z : (SSet.stdSimplex.obj e.unop : SSet.{u}).obj d),
      (SSet.yonedaEquiv.symm z : SSet.stdSimplex.obj d.unop ⟶ SSet.stdSimplex.obj e.unop) =
        SSet.stdSimplex.map (SSet.stdSimplex.objEquiv z) := fun z =>
    (Equiv.symm_apply_eq _).2 ((SSet.yonedaEquiv_map _).trans (Equiv.symm_apply_apply _ _)).symm
  have key : ∀ (d : SimplexCategoryᵒᵖ) (y : (arrowsTo G).obj d) (s : P.obj d)
      (e : SimplexCategoryᵒᵖ) (b : B.obj e) (t : (arrowsTo (G' e b)).obj d),
      (arrowsTo.map _ (hG e b)).app d t = y →
        (m d _).app d (v d y, s) = (m e b).app d (t, s) := by
    intro d y s e b t ht
    let φ : e ⟶ d := (SSet.stdSimplex.objEquiv ((arrowsTo.base (G' e b)).app d t).2).op
    have hφ : (D ◁ SSet.stdSimplex.map φ.unop) ≫ G' e b = G' d (B.map φ b) := by
      rw [← hG e b, ← hG d (B.map φ b), ← whiskerLeft_comp_assoc, map_comp_symm]
    obtain ⟨t₀, ht₀, htt⟩ := exists_map_app_eq t
      (show (D ◁ SSet.yonedaEquiv.symm ((arrowsTo.base (G' e b)).app d t).2) ≫ G' e b =
          G' d (B.map φ b) by
        rw [hsymm]; exact hφ)
    have hval : (m e b).app d (t, s) = (m d (B.map φ b)).app d (t₀, s) := by
      rw [← htt]
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (hm φ b hφ) d)
        (show (arrowsTo _ ⊗ P : SSet.{u}).obj d from (t₀, s)))
      refine congrArg (fun q => (m e b).app d (q, s)) ?_
      congr 4
    have hb : ((arrowsTo.base G).app d y).2 = B.map φ b := by
      rw [← ht]
      exact congrArg Prod.snd (ConcreteCategory.congr_hom
        (NatTrans.congr_app (arrowsTo.map_base _ (hG e b)) d) t)
    have hy : (arrowsTo.map _ (hG d (B.map φ b))).app d t₀ = y := by
      rw [← ht, ← htt]
      refine ConcreteCategory.congr_hom (NatTrans.congr_app
        (?_ : arrowsTo.map _ (hG d (B.map φ b)) = arrowsTo.map _ _ ≫ arrowsTo.map _ (hG e b)) d)
        t₀
      rw [arrowsTo.map_comp_map (h'' := by
        rw [← whiskerLeft_comp, hsymm, ← hG d (B.map φ b)]
        exact congrArg (fun q => (D ◁ q) ≫ G) (map_comp_symm φ b))]
      congr 1
      rw [← whiskerLeft_comp, hsymm]
      exact congrArg (D ◁ ·) (map_comp_symm φ b).symm
    rw [hval]
    have := hvt d y
    have hvy := hv d y
    revert this hvy
    generalize hw : v d y = w
    clear hw
    revert w
    rw [hb]
    intro w hwt hwy
    rw [eq_of_map_app_eq (hG d (B.map φ b)) hwt ht₀ (hwy.trans hy.symm)]
  let ψ : arrowsTo G ⊗ P ⟶ X :=
    { app := fun d => ↾ fun p : ((arrowsTo G).obj d) × (P.obj d) => (m d _).app d (v d p.1, p.2)
      naturality := fun d d' φ => by
        refine ConcreteCategory.hom_ext _ _ fun p => ?_
        change (m d' _).app d' (v d' ((arrowsTo G).map φ p.1), P.map φ p.2) =
          X.map φ ((m d _).app d (v d p.1, p.2))
        refine Eq.trans ?_ (NatTrans.naturality_apply (m d _) φ _)
        exact key d' _ _ d _ ((arrowsTo _).map φ (v d p.1))
          ((NatTrans.naturality_apply (arrowsTo.map _ _) φ _).trans
            (congrArg _ (hv d p.1))) }
  refine ⟨ψ, fun d b => ?_⟩
  refine NatTrans.ext (funext fun d' => ConcreteCategory.hom_ext _ _ fun p => ?_)
  exact key d' _ p.2 d b p.1 rfl

/-- A family of arrows that is a mate over every simplex of `B` is a mate. -/
theorem isMate_of_simplices {F : C ⊗ B ⟶ D} {ψ : arrowsTo G ⊗ Δ[1] ⟶ D}
    (h : ∀ d (b : B.obj d), IsMate ((C ◁ SSet.yonedaEquiv.symm b) ≫ F)
      ((D ◁ SSet.yonedaEquiv.symm b) ≫ G) (restrictMate ψ (SSet.yonedaEquiv.symm b))) :
    IsMate F G ψ := by
  have ext₁ : ∀ {α β : arrowsTo G ⟶ D},
      (∀ d (b : B.obj d), arrowsTo.map (D ◁ SSet.yonedaEquiv.symm b) rfl ≫ α =
        arrowsTo.map (D ◁ SSet.yonedaEquiv.symm b) rfl ≫ β) → α = β := fun {α β} hαβ => by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
    obtain ⟨v, -, hv⟩ := exists_map_app_eq y
      (rfl : (D ◁ SSet.yonedaEquiv.symm ((arrowsTo.base G).app d y).2) ≫ G = _)
    rw [← hv]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hαβ d _) d) v
  refine ⟨ext₁ fun d b => ?_, ext₁ fun d b => ?_, fun x => ?_⟩
  · rw [← ι₀_comp_assoc]
    refine (h d b).start.trans ?_
    rw [← Category.assoc (lift _ _) (C ◁ _), ← Category.assoc (arrowsTo.map _ _) (lift _ _)]
    refine congrArg (· ≫ F) ?_
    rw [lift_whiskerLeft, comp_lift, arrowsTo.map_source, Category.assoc,
      ← Category.assoc (arrowsTo.map _ _), arrowsTo.map_base, Category.assoc, whiskerLeft_snd]
  · rw [← ι₁_comp_assoc]
    refine (h d b).finish.trans ?_
    rw [← Category.assoc (arrowsTo.map _ _), arrowsTo.map_base, Category.assoc, whiskerLeft_fst]
  · obtain ⟨y, k⟩ := x
    let o : (SSet.stdSimplex.obj (⦋0⦌ : SimplexCategory) : SSet.{u}).obj (op ⦋0⦌) :=
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
    have hk : (SSet.yonedaEquiv.symm k : SSet.stdSimplex.obj ⦋0⦌ ⟶ B).app _ o = k :=
      app_top (op ⦋0⦌) k
    have ht := (h (op ⦋0⦌) k).terminal
      (show (D ⊗ SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}) _⦋0⦌ from (y, o))
    rw [memberAt_restrict, restrictMate, ← comp_whiskerRight_assoc, arrowsTo.idArrow_map,
      comp_whiskerRight_assoc, homotopyTrace_whiskerRight] at ht
    refine Eq.mpr ?_ ht
    exact congrArg (fun l => IsTerminalArrow (memberAt F l) (G.app _ (y, l))
      (homotopyTrace ((arrowsTo.idArrow G ▷ Δ[1]) ≫ ψ) (y, l))) hk.symm

end InfinityCat
