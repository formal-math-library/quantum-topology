import Canon.Lemmas.InfinityCat.Stable.ArrowMaps
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# Maps of triangles out of an arrow

A triangle `x₀ ⟶ x₁ ⟶ x₁` is the left Kan extension of its first edge: a map of triangles out of
it in the homotopy category is the same as a map of arrows into the first edge of the target.

## Main results

* `InfinityCat.bijective_map_triangleFirstEdge`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SSet Simplicial
  Opposite

noncomputable section

namespace InfinityCat

variable (C : SSet.{u})

/-- The first edge of a triangle. -/
abbrev triangleFirstEdge : (ihom (Δ[2] : SSet.{u})).obj C ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  (pre (SSet.stdSimplex.δ (2 : Fin 3))).app C

/-- The triangle of an arrow with degenerate second edge. -/
abbrev arrowTriangle : (ihom (Δ[1] : SSet.{u})).obj C ⟶ (ihom (Δ[2] : SSet.{u})).obj C :=
  (pre (SSet.stdSimplex.σ (1 : Fin 2))).app C

/-- The contraction of a triangle to its first edge. -/
def firstEdgeCollapse : (Δ[2] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] :=
  mapOfPair ⟨fun a => if a.2 = 1 then a.1 else min a.1 1, by decide⟩

theorem firstEdgeCollapse_ends (i : Fin 2) :
    lift (𝟙 (Δ[2] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ firstEdgeCollapse =
      if i = 1 then 𝟙 _ else SSet.stdSimplex.σ 1 ≫ SSet.stdSimplex.δ 2 := by
  refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun j => ?_)
  fin_cases i <;> fin_cases j <;> rfl

theorem firstEdgeCollapse_σ :
    firstEdgeCollapse ≫ SSet.stdSimplex.σ 1 =
      fst (Δ[2] : SSet.{u}) Δ[1] ≫ SSet.stdSimplex.σ 1 := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  have key : ∀ (a : Fin 3) (b : Fin 2), Fin.predAbove (1 : Fin 2) (if b = 1 then a else min a 1) =
      Fin.predAbove (1 : Fin 2) a := by decide
  exact key _ _

theorem δ_firstEdgeCollapse :
    SSet.stdSimplex.δ 2 ▷ (Δ[1] : SSet.{u}) ≫ firstEdgeCollapse =
      fst (Δ[1] : SSet.{u}) Δ[1] ≫ SSet.stdSimplex.δ 2 := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_)
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  have key : ∀ (a : Fin 2) (b : Fin 2),
      (if b = 1 then Fin.succAbove (2 : Fin 3) a else min (Fin.succAbove (2 : Fin 3) a) 1) =
        Fin.succAbove (2 : Fin 3) a := by decide
  exact key _ _

/-- The homotopy from the triangle of the first edge to a triangle. -/
def triangleHomotopy : (ihom (Δ[2] : SSet.{u})).obj C ⊗ Δ[1] ⟶ (ihom (Δ[2] : SSet.{u})).obj C :=
  curry (lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ firstEdgeCollapse) (snd _ _ ≫ fst _ _) ≫
    (ihom.ev (Δ[2] : SSet.{u})).app C)

theorem ι₀_triangleHomotopy :
    ι₀ ≫ triangleHomotopy C = triangleFirstEdge C ≫ arrowTriangle C := by
  refine uncurry_injective ?_
  rw [triangleHomotopy, ← curry_natural_left, uncurry_curry, triangleFirstEdge, arrowTriangle,
    uncurry_pre_app, ← Category.id_comp ((pre (SSet.stdSimplex.δ (2 : Fin 3))).app C),
    uncurry_pre_app, uncurry_id_eq_ev, ← comp_whiskerRight_assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  have := firstEdgeCollapse_ends.{u} 0
  rw [if_neg (by decide)] at this
  rw [← this]
  rfl

theorem ι₁_triangleHomotopy : ι₁ ≫ triangleHomotopy C = 𝟙 _ := by
  refine uncurry_injective ?_
  rw [triangleHomotopy, ← curry_natural_left, uncurry_curry, uncurry_id_eq_ev, ← Category.assoc]
  conv_rhs => rw [← Category.id_comp ((ihom.ev (Δ[2] : SSet.{u})).app C)]
  refine congrArg (· ≫ _) ?_
  have := firstEdgeCollapse_ends.{u} 1
  rw [if_pos rfl] at this
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · exact congrArg (fst _ _ ≫ ·) this
  · rfl

theorem arrowTriangle_triangleHomotopy :
    arrowTriangle C ▷ Δ[1] ≫ triangleHomotopy C =
      fst ((ihom (Δ[1] : SSet.{u})).obj C) Δ[1] ≫ arrowTriangle C := by
  refine uncurry_injective ?_
  simp only [arrowTriangle, uncurry_pre_app]
  rw [triangleHomotopy, ← curry_natural_left, uncurry_curry, uncurry_eq]
  have h := id_tensor_pre_app_comp_ev (SSet.stdSimplex.σ (1 : Fin 2)) C
  have h₁ : (Δ[2] : SSet.{u}) ◁ (arrowTriangle C ▷ Δ[1]) ≫
      lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ firstEdgeCollapse) (snd _ _ ≫ fst _ _) =
        lift (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ firstEdgeCollapse) (snd _ _ ≫ fst _ _) ≫
          (Δ[2] : SSet.{u}) ◁ arrowTriangle C := rfl
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans
    ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) h).trans ?_
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, Category.assoc, whiskerLeft_fst, whiskerRight_fst, lift_fst_assoc,
      whiskerRight_fst, Category.assoc, firstEdgeCollapse_σ, lift_fst_assoc]
  · rw [Category.assoc, Category.assoc, whiskerLeft_snd, whiskerRight_snd, lift_snd,
      whiskerRight_snd_assoc]

theorem triangleHomotopy_triangleFirstEdge :
    triangleHomotopy C ≫ triangleFirstEdge C =
      fst ((ihom (Δ[2] : SSet.{u})).obj C) Δ[1] ≫ triangleFirstEdge C := by
  refine uncurry_injective ?_
  simp only [triangleFirstEdge, uncurry_pre_app]
  rw [triangleHomotopy, uncurry_curry, uncurry_eq, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, Category.assoc, lift_fst, whiskerLeft_fst, ← Category.assoc,
      whiskerRight_fst]
    exact congrArg (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ ·) δ_firstEdgeCollapse
  · rw [Category.assoc, Category.assoc, lift_snd, whiskerLeft_snd]

theorem arrowTriangle_triangleFirstEdge : arrowTriangle C ≫ triangleFirstEdge C = 𝟙 _ := by
  refine uncurry_injective ?_
  simp only [arrowTriangle, triangleFirstEdge, uncurry_pre_app]
  rw [← Category.id_comp ((pre (SSet.stdSimplex.σ (1 : Fin 2))).app C)]
  simp only [uncurry_pre_app]
  rw [← comp_whiskerRight_assoc]
  have h : SSet.stdSimplex.δ (2 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) =
      (𝟙 (Δ[1] : SSet.{u})) := by
    refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun j => ?_)
    fin_cases j <;> rfl
  rw [h, id_whiskerRight, Category.id_comp]

variable {C} [Quasicategory C]

/-- The class of a degenerate edge between equal vertices. -/
theorem homMk_eq_eqToHom_of_edge_eq {X : SSet.{u}} {x y z : X _⦋0⦌} (e : Edge x y)
    (h : e.edge = (Edge.id z).edge) :
    ∃ hxy : x = y, Truncated.HomotopyCategory.homMk e.toTruncated =
      eqToHom (congrArg hoObj hxy) := by
  obtain rfl : x = z := e.src_eq.symm.trans ((congrArg (X.δ 1) h).trans (Edge.id z).src_eq)
  obtain rfl : y = x := e.tgt_eq.symm.trans ((congrArg (X.δ 0) h).trans (Edge.id _).tgt_eq)
  obtain rfl : e = Edge.id _ := Edge.ext h
  exact ⟨rfl, Truncated.HomotopyCategory.homMk_id _⟩

omit [Quasicategory C] in
/-- The functor of homotopy categories of a map, on the class of an edge. -/
theorem hoMap_homMk {X Y : SSet.{u}} (F : X ⟶ Y) {a b : X _⦋0⦌} (e : Edge a b) :
    (hoFunctor.map F).toFunctor.map
        (Truncated.HomotopyCategory.homMk e.toTruncated :
          (hoObj a : hoFunctor.obj X) ⟶ hoObj b) =
      (Truncated.HomotopyCategory.homMk (e.map F).toTruncated :
          (hoObj (F.app _ a) : hoFunctor.obj Y) ⟶ hoObj (F.app _ b)) :=
  rfl

omit [Quasicategory C] in
/-- A twice mapped class is conjugate to a class on the same simplex. -/
theorem hoMap_section_homMk {X Y : SSet.{u}} (F : X ⟶ Y) (G : Y ⟶ X) (hFG : F ≫ G = 𝟙 X)
    {a b : X _⦋0⦌} (e : Edge a b) :
    ∃ (hu : (hoFunctor.map G).toFunctor.obj ((hoFunctor.map F).toFunctor.obj (hoObj a)) = hoObj a)
      (hv : (hoFunctor.map G).toFunctor.obj ((hoFunctor.map F).toFunctor.obj (hoObj b)) = hoObj b),
      (hoFunctor.map G).toFunctor.map ((hoFunctor.map F).toFunctor.map
        (Truncated.HomotopyCategory.homMk e.toTruncated :
          (hoObj a : hoFunctor.obj X) ⟶ hoObj b)) =
        eqToHom hu ≫ (Truncated.HomotopyCategory.homMk e.toTruncated :
          (hoObj a : hoFunctor.obj X) ⟶ hoObj b) ≫ eqToHom hv.symm := by
  have ha : ∀ {m : SimplexCategoryᵒᵖ} (z : X.obj m), G.app _ (F.app _ z) = z := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hFG _) z
  refine ⟨congrArg hoObj (ha a), congrArg hoObj (ha b), ?_⟩
  rw [hoMap_homMk F e]
  refine (hoMap_homMk G (e.map F)).trans ?_
  exact homMk_eq_conj_of_edge_eq ((e.map F).map G) e (ha e.edge) (ha a) (ha b)

/-- The first edge of the triangle of an arrow, on classes. -/
theorem map_arrowTriangle_triangleFirstEdge {u v : hoFunctor.obj ((ihom (Δ[1] : SSet.{u})).obj C)}
    (n : u ⟶ v) :
    ∃ (hu : (hoFunctor.map (triangleFirstEdge C)).toFunctor.obj
          ((hoFunctor.map (arrowTriangle C)).toFunctor.obj u) = u)
      (hv : (hoFunctor.map (triangleFirstEdge C)).toFunctor.obj
          ((hoFunctor.map (arrowTriangle C)).toFunctor.obj v) = v),
      (hoFunctor.map (triangleFirstEdge C)).toFunctor.map
          ((hoFunctor.map (arrowTriangle C)).toFunctor.map n) =
        eqToHom hu ≫ n ≫ eqToHom hv.symm := by
  obtain ⟨u, rfl⟩ : ∃ w, u = hoObj w := ⟨u.as.as, rfl⟩
  obtain ⟨v, rfl⟩ : ∃ w, v = hoObj w := ⟨v.as.as, rfl⟩
  obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq (E := (ihom (Δ[1] : SSet.{u})).obj C) n
  exact hoMap_section_homMk (arrowTriangle C) (triangleFirstEdge C)
    (arrowTriangle_triangleFirstEdge C) a

variable (C) in
/-- **Maps of triangles out of an arrow are maps of arrows.** -/
theorem bijective_map_triangleFirstEdge (x : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (T : hoFunctor.obj ((ihom (Δ[2] : SSet.{u})).obj C)) :
    Function.Bijective fun m : (hoFunctor.map (arrowTriangle C)).toFunctor.obj (hoObj x) ⟶ T =>
      (hoFunctor.map (triangleFirstEdge C)).toFunctor.map m := by
  obtain ⟨T, rfl⟩ : ∃ w, T = hoObj w := ⟨T.as.as, rfl⟩
  let η : ∀ z, Edge ((triangleFirstEdge C ≫ arrowTriangle C).app _ z) z := fun z =>
    MapEdge.component (triangleHomotopy C) (ι₀_triangleHomotopy C) (ι₁_triangleHomotopy C) z
  let P : Cat.{u, u} := hoFunctor.obj ((ihom (Δ[2] : SSet.{u})).obj C)
  let ηm : ∀ z, (hoFunctor.map (arrowTriangle C)).toFunctor.obj
      ((hoFunctor.map (triangleFirstEdge C)).toFunctor.obj (hoObj z)) ⟶ (hoObj z : P) :=
    fun z => Truncated.HomotopyCategory.homMk (η z).toTruncated
  have hη : ∀ {a b} (e : Edge a b) (m : (hoObj a : P) ⟶ (hoObj b : P)),
      m = Truncated.HomotopyCategory.homMk e.toTruncated →
      (hoFunctor.map (arrowTriangle C)).toFunctor.map
        ((hoFunctor.map (triangleFirstEdge C)).toFunctor.map m)
          ≫ ηm b = ηm a ≫ m := fun e m hm => by
    subst hm
    exact (homMk_component_square (triangleHomotopy C) (ι₀_triangleHomotopy C)
      (ι₁_triangleHomotopy C) e).symm
  have hedge : ∀ z, (η z).edge =
      SSet.yonedaEquiv (lift (SSet.const z) (𝟙 Δ[1]) ≫ triangleHomotopy C) := fun _ => rfl
  let x' := (arrowTriangle C).app _ x
  let ηx : (hoFunctor.map (arrowTriangle C)).toFunctor.obj
      ((hoFunctor.map (triangleFirstEdge C)).toFunctor.obj
        ((hoFunctor.map (arrowTriangle C)).toFunctor.obj (hoObj x))) ⟶
        (hoFunctor.map (arrowTriangle C)).toFunctor.obj (hoObj x) := ηm x'
  have hiso : IsIso ηx := by
    obtain ⟨h, e⟩ := homMk_eq_eqToHom_of_edge_eq (z := x') (η x') (by
      refine Eq.trans ?_ (component_fst_comp (arrowTriangle C) x)
      rw [hedge, ← arrowTriangle_triangleHomotopy, lift_whiskerRight_assoc, SSet.const_comp])
    obtain ⟨h', e'⟩ : ∃ h', ηx = eqToHom h' := ⟨congrArg hoObj h, e⟩
    rw [e']
    infer_instance
  have hF : ∀ z, ∃ h, (hoFunctor.map (triangleFirstEdge C)).toFunctor.map (ηm z) = eqToHom h :=
      fun z => by
    obtain ⟨h, e⟩ := homMk_eq_eqToHom_of_edge_eq (z := (triangleFirstEdge C).app _ z)
      ((η z).map (triangleFirstEdge C)) (by
      refine Eq.trans ?_ (component_fst_comp (triangleFirstEdge C) z)
      rw [Edge.map_edge, hedge, ← SSet.yonedaEquiv_comp, Category.assoc,
        triangleHomotopy_triangleFirstEdge])
    refine ⟨congrArg hoObj h, ?_⟩
    exact (hoMap_homMk (triangleFirstEdge C) (η z)).trans e
  refine ⟨fun m m' h => ?_, fun n => ?_⟩
  · obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
    obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq m'
    refine (cancel_epi ηx).1 ?_
    refine ((hη e _ rfl).symm.trans ?_).trans (hη e' _ rfl)
    refine congrArg (· ≫ ηm T) ?_
    refine congrArg (hoFunctor.map (arrowTriangle C)).toFunctor.map ?_
    exact h
  · obtain ⟨h₁, e₁⟩ : ∃ h, (hoFunctor.map (triangleFirstEdge C)).toFunctor.map ηx = eqToHom h :=
      hF x'
    obtain ⟨h₂, e₂⟩ := hF T
    obtain ⟨hu, hv, hm⟩ := map_arrowTriangle_triangleFirstEdge n
    refine ⟨inv ηx ≫ (hoFunctor.map (arrowTriangle C)).toFunctor.map n ≫ ηm T, ?_⟩
    refine (cancel_epi ((hoFunctor.map (triangleFirstEdge C)).toFunctor.map ηx)).1 ?_
    refine (Functor.map_comp _ _ _).symm.trans ((congrArg _ (IsIso.hom_inv_id_assoc _ _)).trans
      ((Functor.map_comp _ _ _).trans ?_))
    rw [e₁]
    refine ((congrArg (_ ≫ ·) e₂).trans (congrArg (· ≫ eqToHom h₂) hm)).trans ?_
    refine (Category.assoc _ _ _).trans ((congrArg (eqToHom hu ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (n ≫ ·) (eqToHom_trans _ _)).trans ?_))))
    exact (congrArg (n ≫ ·) (eqToHom_refl _ rfl)).trans (Category.comp_id n)

end InfinityCat
