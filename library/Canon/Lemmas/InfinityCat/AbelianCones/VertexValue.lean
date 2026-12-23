import Canon.Lemmas.InfinityCat.AbelianCones.ApexCone
import Canon.Lemmas.InfinityCat.CoreflectiveAnodyne

/-!
# The value of a cone at a vertex

Let `V` be a complex of coherent diagrams of simplicial abelian groups on a category `Q`.  A cone
with parameters in the point has a value at each object of `Q`.  Along a morphism the values of a
cycle differ from the action of the morphism by a boundary, if the values of `V` are fillable.  If
`q` is an initial object, the value at `q` has a section, and a cycle whose value at `q` is a
boundary is a boundary.

## Main definitions and results

* `CoherentNerve.AbDiagram.vertexValue`, `CoherentNerve.AbDiagram.edgeAct`;
* `CoherentNerve.AbComplex.exists_d_eq_δ_zero_sub_δ_one`,
  `CoherentNerve.AbComplex.exists_edgeAct_vertexValue_sub`;
* `CoherentNerve.AbComplex.exists_cycle_vertexValue`;
* `CoherentNerve.AbComplex.exists_primitive_of_vertexValue`.
-/

universe v

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite HomotopicalAlgebra DerivedGeometry

namespace CoherentNerve

variable {P Q : Type v} [Category.{v} P] [Category.{v} Q]

/-- The only simplex of the point of a dimension. -/
noncomputable abbrev pointSimplex (d : SimplexCategoryᵒᵖ) : (Δ[0] : SSet.{v}).obj d :=
  stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from d.unop)

/-- The simplices of the point are unique. -/
theorem eq_pointSimplex {d : SimplexCategoryᵒᵖ} (b : (Δ[0] : SSet.{v}).obj d) :
    b = pointSimplex d :=
  stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The chain from the apex to a vertex of a simplex without intermediate vertices. -/
noncomputable abbrev coneEdge (n : ℕ) (j : Level.{v} n) (d : SimplexCategoryᵒᵖ) :
    (Chains (apex n) (aboveApex n j)).obj d :=
  Chains.edge _ _ (apex_le _) d

/-- In the cone on a vertex there is one chain from the apex. -/
theorem eq_coneEdge {j : Level.{v} 0} {d : SimplexCategoryᵒᵖ}
    (s : (Chains (apex 0) (aboveApex 0 j)).obj d) : s = coneEdge 0 j d := by
  refine Chains.ext fun i => Set.ext fun x => ⟨fun _ => ?_, fun h => ?_⟩
  · rw [Chains.edge_obj]
    rcases eq_apex_or_aboveApex x with rfl | ⟨e, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (congrArg (aboveApex 0) (ULift.ext _ _ (Subsingleton.elim (α := Fin 1) e j.down)))
  · rcases h with rfl | rfl
    · exact (s.obj i).left
    · exact (s.obj i).right

namespace AbDiagram

variable (D : AbDiagram Q)

/-- The value of a cone at an object. -/
noncomputable def vertexValue (q : Q) : D.cones ⊤ Δ[0] →+ (D.obj q).obj (op ⦋0⦌) where
  toFun c := c.1 0 ⟨ComposableArrows.mk₀ q, trivial⟩ ⟨0⟩ _ (pointSimplex _) (coneEdge 0 _ _)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The action of a morphism on vertices. -/
noncomputable def edgeAct {p q : Q} (g : p ⟶ q) :
    (D.obj p).obj (op ⦋0⦌) →+ (D.obj q).obj (op ⦋0⦌) :=
  D.act (ComposableArrows.mk₁ g) ⟨0⟩ ⟨1⟩ _
    (Chains.edge (⟨0⟩ : Level.{v} 1) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :) _)

/-- The action of a morphism in a pulled back diagram. -/
theorem edgeAct_comap (u : P ⥤ Q) {p q : P} (g : p ⟶ q) (x : (D.obj (u.obj p)).obj (op ⦋0⦌)) :
    (D.comap u).edgeAct g x = D.edgeAct (u.map g) x :=
  eq_of_heq (AbDiagram.act_heq (E := D) (ComposableArrows.ext₁ (F := ComposableArrows.mk₁ g ⋙ u)
    (G := ComposableArrows.mk₁ (u.map g)) rfl rfl
      (by change u.map g = 𝟙 _ ≫ u.map g ≫ 𝟙 _; rw [Category.id_comp, Category.comp_id])) _ _ _
        _ HEq.rfl)

end AbDiagram

open AbDiagram

namespace AbComplex

variable {V : AbComplex Q}

/-- A cone that is a cycle has cycles as values. -/
theorem app_val_eq_zero {A : (nerve Q).Subcomplex} {B : SSet.{v}} {e : ℤ}
    {c : (V.obj e).cones A B} (hc : ∀ e'', cones.map (V.d e e'') c = 0) (e'' : ℤ) {n : ℕ}
    (σ : A.obj (op ⦋n⦌)) (j : Level.{v} n) {d : SimplexCategoryᵒᵖ} (b : B.obj d)
    (s : (Chains (apex n) (aboveApex n j)).obj d) :
    ((V.d e e'').app _).app d (c.1 n σ j d b s) = 0 :=
  congrFun (congrFun (congrFun (congrFun (congrFun (congrFun
    (congrArg Subtype.val (hc e'')) n) σ) j) d) b) s

/-- A cycle cone, with values in the cycles. -/
noncomputable def cycleCone {A : (nerve Q).Subcomplex} {B : SSet.{v}} {e : ℤ}
    (c : (V.obj e).cones A B) (hc : ∀ e'', cones.map (V.d e e'') c = 0) :
    (V.cyclesDiagram e).cones A B :=
  ⟨fun n σ j d b s => ⟨c.1 n σ j d b s, AddSubgroup.mem_iInf.2 fun e'' =>
    AddMonoidHom.mem_ker.2 (app_val_eq_zero hc e'' σ j b s)⟩,
    fun _ σ j _ _ θ b s => Subtype.ext (cones.val_map c σ j θ b s),
    fun _ _ f σ j _ b s => Subtype.ext (cones.val_comap c f σ j b s),
    fun _ σ i j _ b s t => Subtype.ext (cones.val_comp c σ i j b s t)⟩

/-- The two ends of an edge of cycles of a fillable value differ by a boundary. -/
theorem exists_d_eq_δ_zero_sub_δ_one (hV : ∀ p, IsFillable (V.valueComplex p)) (e : ℤ) (q : Q)
    (y : ((V.obj e).obj q : SimplicialObject AddCommGrpCat.{v}) _⦋1⦌)
    (hy : ∀ e'', ((V.d e e'').app q).app _ y = 0) :
    ∃ w, ((V.d (e + 1) e).app q).app _ w =
      SimplicialObject.δ ((V.obj e).obj q) 0 y - SimplicialObject.δ ((V.obj e).obj q) 1 y := by
  let W := ((V.obj e).obj q : SimplicialObject AddCommGrpCat.{v})
  let z : W _⦋1⦌ := y - W.σ 0 (W.δ 1 y)
  have hσ : ∀ j : Fin 2, W.δ j (W.σ 0 (W.δ 1 y)) = W.δ 1 y := fun j => by
    rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
    · exact ConcreteCategory.congr_hom (W.δ_comp_σ_self (i := (0 : Fin 1))) _
    · exact ConcreteCategory.congr_hom (W.δ_comp_σ_succ (i := (0 : Fin 1))) _
  obtain ⟨w, -, hw⟩ := (hV q).horn (e + 1) e rfl 0 0 z
    (fun e'' => by
      change ((V.d e e'').app q).app _ (y - W.σ 0 (W.δ 1 y)) = 0
      rw [map_sub, hy, zero_sub, neg_eq_zero]
      have h₁ : ((V.d e e'').app q).app _ (W.σ (0 : Fin 1) (W.δ (1 : Fin 2) y)) =
          SimplicialObject.σ ((V.obj e'').obj q) (0 : Fin 1)
            (((V.d e e'').app q).app _ (W.δ (1 : Fin 2) y)) :=
        ConcreteCategory.congr_hom (((V.d e e'').app q).naturality
          (SimplexCategory.σ (0 : Fin 1)).op) _
      rw [h₁, app_δ ((V.d e e'').app q) (1 : Fin 2) y, hy, map_zero, map_zero])
    fun j hj => by
      obtain rfl : j = 1 := (Fin.exists_fin_two.1 ⟨j, rfl⟩).resolve_left hj
      change W.δ 1 (y - W.σ 0 (W.δ 1 y)) = 0
      rw [map_sub, hσ, sub_self]
  let W' := ((V.obj (e + 1)).obj q : SimplicialObject AddCommGrpCat.{v})
  refine ⟨W'.δ 0 w, ((app_δ ((V.d (e + 1) e).app q) 0 w).trans (congrArg _ hw)).trans ?_⟩
  change W.δ 0 (y - W.σ 0 (W.δ 1 y)) = _
  rw [map_sub, hσ]

/-- Along a morphism the action on the value of a cycle differs from the value at the target by
a boundary. -/
theorem exists_edgeAct_vertexValue_sub (hV : ∀ p, IsFillable (V.valueComplex p)) (e : ℤ)
    (c : (V.obj e).cones ⊤ Δ[0]) (hc : ∀ e'', cones.map (V.d e e'') c = 0) {p q : Q}
    (g : p ⟶ q) :
    ∃ y, ((V.d (e + 1) e).app q).app _ y =
      (V.obj e).edgeAct g ((V.obj e).vertexValue p c) -
        (V.obj e).vertexValue q c := by
  let σ : (⊤ : (nerve Q).Subcomplex).obj (op ⦋1⦌) := ⟨ComposableArrows.mk₁ g, trivial⟩
  let pt1 : Level.{v} 1 := ⟨1⟩
  let long : (SimplicialThickening.mk (apex.{v} 1)) ⟶
      (SimplicialThickening.mk (aboveApex 1 pt1)) :=
    { I := Set.univ
      left := trivial
      right := trivial
      left_le := fun k _ => apex_le k
      le_right := fun k _ => (Fin.le_last k.down :) }
  let short := edgePath (apex.{v} 1) (aboveApex 1 pt1) (apex_le _)
  let H : (Chains (apex.{v} 1) (aboveApex 1 pt1)).obj (op ⦋1⦌) :=
    ComposableArrows.mk₁ (⟨⟨⟨Set.subset_univ _⟩⟩⟩ : short ⟶ long)
  let W := ((V.obj e).obj q : SimplicialObject AddCommGrpCat.{v})
  let y : W _⦋1⦌ := c.1 1 σ pt1 (op ⦋1⦌) (pointSimplex _) H
  have hface : ∀ i : Fin 2, W.δ i y = c.1 1 σ pt1 (op ⦋0⦌) (pointSimplex _)
      ((Chains _ _).map (SimplexCategory.δ i).op H) := fun i => by
    rw [← eq_pointSimplex ((Δ[0] : SSet.{v}).map (SimplexCategory.δ i).op (pointSimplex _))]
    exact (cones.val_map c σ pt1 (SimplexCategory.δ i).op _ H).symm
  have key : ∀ (r : Q) (τ : (⊤ : (nerve Q).Subcomplex).obj (op ⦋0⦌)),
      τ.1 = ComposableArrows.mk₀ r →
        HEq (c.1 0 τ ⟨0⟩ (op ⦋0⦌) (pointSimplex _) (coneEdge 0 _ _))
          ((V.obj e).vertexValue r c) := by
    rintro r ⟨_, _⟩ rfl
    rfl
  have h₁ : W.δ 1 y = (V.obj e).vertexValue q c := by
    rw [hface]
    refine Eq.trans ?_ ((cones.val_comap c (SimplexCategory.δ (0 : Fin 2)) σ ⟨0⟩
      (pointSimplex (op ⦋0⦌)) (coneEdge 0 _ _)).trans
        (eq_of_heq (key q _ (ComposableArrows.ext₀ rfl))))
    refine congrArg (c.1 1 σ pt1 (op ⦋0⦌) (pointSimplex _)) (Chains.ext fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine Eq.trans ?_ (Chains.push_obj _ _ _).symm
    exact (Set.image_pair (coneMap.{v} (SimplexCategory.δ (0 : Fin 2))) (apex 0) (aboveApex 0 ⟨0⟩)).symm
  have h₀ : W.δ 0 y = (V.obj e).edgeAct g ((V.obj e).vertexValue p c) := by
    rw [hface]
    have hs : (Chains _ _).map (SimplexCategory.δ (0 : Fin 2)).op H =
        Chains.comp (coneEdge 1 ⟨0⟩ (op ⦋0⦌)) (Chains.push (aboveApex 1)
          (Chains.edge (⟨0⟩ : Level.{v} 1) pt1 (Fin.zero_le (1 : Fin 2) :) _)) := by
      refine Chains.ext fun i => Set.ext fun x => ⟨fun _ => ?_, fun _ => ?_⟩
      · rw [Chains.comp_obj]
        rcases eq_apex_or_aboveApex x with rfl | ⟨a, rfl⟩
        · exact Or.inl (Or.inl rfl)
        · right
          refine ⟨⟨a⟩, ?_, rfl⟩
          rcases Fin.exists_fin_two.1 ⟨a, rfl⟩ with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
      · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        trivial
    rw [hs, cones.val_comp]
    refine congrArg ((V.obj e).act (ComposableArrows.mk₁ g) (⟨0⟩ : Level.{v} 1) ⟨1⟩ _ _) ?_
    have hs' : Chains.push (coneMap (SimplexCategory.δ (1 : Fin 2))) (coneEdge 0 ⟨0⟩ (op ⦋0⦌)) =
        coneEdge.{v} 1 ⟨0⟩ (op ⦋0⦌) :=
      Chains.ext fun i => (Chains.push_obj _ _ _).trans (Set.image_pair _ _ _)
    exact (congrArg (c.1 1 σ ⟨0⟩ _ _) hs'.symm).trans
      ((cones.val_comap c (SimplexCategory.δ (1 : Fin 2)) σ ⟨0⟩
        (pointSimplex (op ⦋0⦌)) (coneEdge 0 _ _)).trans
          (eq_of_heq (key p _ (ComposableArrows.ext₀ rfl))))
  have hy : ∀ e'', ((V.d e e'').app q).app _ y = 0 := fun e'' =>
    app_val_eq_zero hc e'' σ pt1 (pointSimplex _) H
  obtain ⟨w, hw⟩ := exists_d_eq_δ_zero_sub_δ_one hV e q y hy
  exact ⟨w, hw.trans (congrArg₂ (· - ·) h₀ h₁)⟩

section Initial

variable {q₀ : Q} (hq₀ : IsInitial q₀)

/-- The functor that sends the adjoined initial object to the given one. -/
abbrev toInitial : WithInitial Q ⥤ Q :=
  WithInitial.lift (𝟭 Q) (fun q => hq₀.to q) fun _ _ _ => hq₀.hom_ext _ _

variable (D : AbDiagram Q)

/-- The cone given by a vertex at an initial object. -/
noncomputable def initialCone :
    (D.obj q₀).obj (op ⦋0⦌) →+ D.cones ⊤ (Δ[0] : SSet.{v}) :=
  (D.comap (toInitial hq₀)).apexConeApp (op ⦋0⦌)

/-- The cone given by a vertex has that value at the initial object. -/
theorem vertexValue_initialCone (x : (D.obj q₀).obj (op ⦋0⦌)) :
    D.vertexValue q₀ (initialCone hq₀ D x) = x := by
  let f : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.isTerminalZero.from _
  have e : apexChain (ComposableArrows.mk₀ q₀) ⋙ toInitial hq₀ =
      (ComposableArrows.mk₀ q₀).whiskerLeft (SimplexCategory.toCat.map f).toFunctor :=
    ComposableArrows.ext₁ rfl rfl (hq₀.hom_ext _ _)
  have hx : (D.obj q₀).map (stdSimplex.objEquiv (pointSimplex.{v} (op ⦋0⦌))).op x = x := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom ((D.obj q₀).map_id (op ⦋0⦌)) x)
    exact congrArg (fun r : op ⦋0⦌ ⟶ op ⦋0⦌ => (D.obj q₀).map r x)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  refine eq_of_heq ((AbDiagram.act_heq (E := D) e (apex 0) (aboveApex 0 ⟨0⟩) (op ⦋0⦌)
    (coneEdge 0 ⟨0⟩ _) (heq_of_eq hx)).trans (heq_of_eq ?_))
  refine (DFunLike.congr_fun (D.act_comap f (ComposableArrows.mk₀ q₀) (apex 0)
    (aboveApex 0 ⟨0⟩) _ (coneEdge 0 ⟨0⟩ _)) x).symm.trans ?_
  have hid : (Chains.push (levelMap f) (coneEdge.{v} 0 ⟨0⟩ (op ⦋0⦌)) :
      (Chains (⟨0⟩ : Level.{v} 0) ⟨0⟩).obj _) = Chains.id _ _ :=
    Chains.ext fun i => Set.ext fun y => by
      obtain rfl : y = ⟨0⟩ := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
      exact ⟨fun _ => rfl,
        fun _ => ⟨apex 0, Or.inl rfl, ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)⟩⟩
  exact (congrArg (fun s => D.act (ComposableArrows.mk₀ q₀) ⟨0⟩ ⟨0⟩ _ s x) hid).trans
    (DFunLike.congr_fun (D.act_id _ _ _) x)

variable {D} {D' : AbDiagram Q}

/-- The cone given by a vertex commutes with maps of diagrams. -/
theorem map_initialCone (f : AbDiagram.Hom D D') (x : (D.obj q₀).obj (op ⦋0⦌)) :
    cones.map f (initialCone hq₀ D x) = initialCone hq₀ D' ((f.app q₀).app _ x) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (AbDiagram.apexCone_naturality (D.comap (toInitial hq₀))
      (f.comap (toInitial hq₀))) (op ⦋0⦌)) x

include hq₀

/-- Every cycle at an initial object is the value of a cycle. -/
theorem exists_cycle_vertexValue (e : ℤ) (x : ((V.obj e).obj q₀).obj (op ⦋0⦌))
    (hx : ∀ e'', ((V.d e e'').app q₀).app _ x = 0) :
    ∃ c, (∀ e'', cones.map (V.d e e'') c = 0) ∧ (V.obj e).vertexValue q₀ c = x :=
  ⟨initialCone hq₀ _ x,
    fun e'' => (map_initialCone hq₀ _ x).trans ((congrArg _ (hx e'')).trans (map_zero _)),
    vertexValue_initialCone hq₀ _ x⟩

/-- A cycle whose value at an initial object is a boundary is a boundary. -/
theorem exists_primitive_of_vertexValue (hV : ∀ p, IsFillable (V.valueComplex p)) (e : ℤ)
    (c : (V.obj e).cones ⊤ Δ[0]) (hc : ∀ e'', cones.map (V.d e e'') c = 0)
    (x : ((V.obj (e + 1)).obj q₀).obj (op ⦋0⦌))
    (hx : ((V.d (e + 1) e).app q₀).app _ x = (V.obj e).vertexValue q₀ c) :
    ∃ c', cones.map (V.d (e + 1) e) c' = c := by
  let c₁ := c - cones.map (V.d (e + 1) e) (initialCone hq₀ _ x)
  have hc₁ : ∀ e'', cones.map (V.d e e'') c₁ = 0 := fun e'' => by
    rw [map_sub, hc, map_initialCone, map_initialCone,
      show ((V.d e e'').app q₀).app _ (((V.d (e + 1) e).app q₀).app _ x) = 0 from
        ConcreteCategory.congr_hom (NatTrans.congr_app (V.d_comp_d (e + 1) e e'' q₀) _) x,
      map_zero, sub_zero]
  have hv : (V.obj e).vertexValue q₀ c₁ = 0 := by
    rw [map_sub, map_initialCone, hx, vertexValue_initialCone, sub_self]
  let I := AsSmall.{v} (Discrete PUnit.{1})
  let T : I ⥤ Q := (Functor.const I).obj q₀
  let R : Q ⥤ I := (Functor.const Q).obj (AsSmall.up.obj ⟨PUnit.unit⟩)
  have hTR : T ⋙ R = 𝟭 I :=
    CategoryTheory.Functor.ext (fun i => ULift.ext _ _ (Subsingleton.elim _ _))
      fun _ _ _ => ULift.ext _ _ (Subsingleton.elim _ _)
  let ε : R ⋙ T ⟶ 𝟭 Q :=
    { app := fun p => hq₀.to p
      naturality := fun _ _ _ => hq₀.hom_ext _ _ }
  have hT : SSet.leftAnodyne (nerveMap T) :=
    InfinityCat.leftAnodyne_nerveMap_of_coreflection hTR ε fun _ => hq₀.hom_ext _ _
  have := InfinityCat.mono_nerveMap_of_retraction hTR
  have h_iso : IsIso (Subcomplex.toRange (nerveMap T)) := isIso_of_mono_of_epi _
  let A : (nerve Q).Subcomplex := Subcomplex.range (nerveMap T)
  have hA : SSet.leftAnodyne (Subcomplex.homOfLE (le_top : A ≤ ⊤)) :=
    (SSet.leftAnodyne.arrow_mk_iso_iff (Arrow.isoMk
      (@asIso _ _ _ _ (Subcomplex.toRange (nerveMap T)) h_iso)
      (Subcomplex.topIso _).symm (by rfl))).1 hT
  let b := cycleCone c₁ hc₁
  have hb : ∀ n (σ : A.obj (op ⦋n⦌)) (j : Level.{v} n) (d : SimplexCategoryᵒᵖ)
      (t : (Δ[0] : SSet.{v}).obj d) (s : (Chains (apex n) (aboveApex n j)).obj d),
      c₁.1 n ⟨σ.1, trivial⟩ j d t s = 0 := by
    rintro n ⟨σ, τ, hτ⟩ j d t s
    subst hτ
    let g : ⦋n⦌ ⟶ ⦋0⦌ := SimplexCategory.isTerminalZero.from _
    let σ₀ : (⊤ : (nerve Q).Subcomplex).obj (op ⦋0⦌) := ⟨ComposableArrows.mk₀ q₀, trivial⟩
    refine (cones.val_comap c₁ g σ₀ j t s).symm.trans ?_
    have hgj : levelMap g j = ⟨0⟩ := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
    have key : ∀ (i : Level.{v} 0) (s' : (Chains (apex 0) (aboveApex 0 i)).obj d), i = ⟨0⟩ →
        c₁.1 0 σ₀ i d t s' = 0 := by
      rintro _ s' rfl
      have h := cones.val_map c₁ σ₀ ⟨0⟩ (SimplexCategory.isTerminalZero.from d.unop).op
        (pointSimplex (op ⦋0⦌)) (coneEdge 0 _ _)
      rw [eq_pointSimplex t, eq_coneEdge s']
      refine Eq.trans ?_ (h.trans ((congrArg _ hv).trans (map_zero _)))
      exact congrArg₂ (c₁.1 0 σ₀ ⟨0⟩ d) (eq_pointSimplex _).symm (eq_coneEdge _).symm
    exact key _ _ hgj
  obtain ⟨c', -, -, hc'⟩ := cones.exists_extension_of_leftAnodyne (V.toCyclesHom (e + 1) e)
    (⊥ : (Δ[0] : SSet.{v}).Subcomplex) 0 b (le_top : A ≤ ⊤) 0
    (Subtype.ext (funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
      funext fun t => (False.elim t.2)))
    (Subtype.ext (funext fun n => funext fun σ => funext fun j => funext fun d =>
      funext fun t => funext fun s => Subtype.ext ((map_zero _).trans (hb n σ j d t s).symm)))
    (Subtype.ext (funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
      funext fun t => (False.elim t.2)))
    hA fun p => (hV p).fibration_d rfl
  have hc'' : cones.map (V.d (e + 1) e) c' = c₁ :=
    Subtype.ext (funext fun n => funext fun σ => funext fun j => funext fun d =>
      funext fun t => funext fun s => congrArg Subtype.val (congrFun (congrFun (congrFun (congrFun
        (congrFun (congrFun (congrArg Subtype.val hc') n) σ) j) d) t) s))
  exact ⟨c' + initialCone hq₀ _ x, by rw [map_add, hc'', sub_add_cancel]⟩

end Initial

end AbComplex

end CoherentNerve
