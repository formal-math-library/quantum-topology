import Canon.Lemmas.InfinityCat.CatLimits.ConeSheaf
import Canon.Lemmas.InfinityCat.CatLimits.TopExtension
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# The strict model of a limit of infinity-categories is a quasicategory

Cones extend along inner anodyne inclusions of apexes, cell by cell in the shape.  So the
simplicial set of cones over a diagram of infinity-categories is a quasicategory and the
restriction to a simplicial subset of the shape is an inner fibration.

## Main definitions and results

* `InfinityCat.exists_cone_lift`, `InfinityCat.exists_cone_lift_with`: induction on the cells of
  the shape, the second with a condition at the vertices of the stages.
* `InfinityCat.coneRestrict`: the restriction of cones along a map of shapes.
* `InfinityCat.coneLim.quasicategory`, `InfinityCat.innerFibration_coneRestrict`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

namespace InfinityCat

variable {K : SSet.{u}} {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}

/-- A condition on the families of simplices of an infinity-category indexed by the simplices of
an apex. -/
abbrev LegCondition (B : SSet.{u}) : Type (u + 1) :=
  ∀ X : CatObj.{u}, (∀ d : SimplexCategoryᵒᵖ, B.obj d → X.carrier.obj d) → Prop

/-- A cone satisfies a condition at the vertices of the stages when its values at every vertex
of the stages do. -/
def ConeData.SatisfiesAtVertices {B : SSet.{u}} (Q : LegCondition B) (c : ConeData p B) : Prop :=
  ∀ (e : SimplexCategoryᵒᵖ) (σ : K.obj e) (j : Idx.{u} e) (v : (BotStages e j) _⦋0⦌),
    Q _ fun d t =>
      c.leg σ j ((BotStages e j).map (SimplexCategory.const d.unop ⦋0⦌ 0).op v) t

/-- Cones with the condition `Q` extend along the map of apexes `f` over every cell, under the
condition `R` on the given cone with the smaller apex. -/
def ExtendsOverCellsWith {A B : SSet.{u}} (f : A ⟶ B) (R : LegCondition A)
    (Q : LegCondition B) : Prop :=
  ∀ (n : ℕ) (p : SSet.uliftFunctor.{u + 1, u}.obj (Δ[n] : SSet.{u}) ⟶ CatInfty.{u})
    (M : ConeData (bdDiagram p) B) (N : ConeData p A), M.comap f = N.shapeMap ∂Δ[n].ι →
      M.SatisfiesAtVertices Q → N.SatisfiesAtVertices R →
      ∃ L : ConeData p B, L.shapeMap ∂Δ[n].ι = M ∧ L.comap f = N ∧ L.SatisfiesAtVertices Q

/-- Cones extend along the map of apexes `f` over every cell. -/
def ExtendsOverCells {A B : SSet.{u}} (f : A ⟶ B) : Prop :=
  ∀ (n : ℕ) (p : SSet.uliftFunctor.{u + 1, u}.obj (Δ[n] : SSet.{u}) ⟶ CatInfty.{u})
    (M : ConeData (bdDiagram p) B) (N : ConeData p A), M.comap f = N.shapeMap ∂Δ[n].ι →
      ∃ L : ConeData p B, L.shapeMap ∂Δ[n].ι = M ∧ L.comap f = N

variable (p) in
/-- The cones over the pullbacks of a diagram with a condition at the vertices of the stages. -/
noncomputable def conditionedSheaf {B : SSet.{u}} (Q : LegCondition B) :
    SSet.{u}ᵒᵖ ⥤ Type u where
  obj L := {x : PulledCone p B L.unop // x.cone.SatisfiesAtVertices Q}
  map g := ↾fun x => ⟨(coneSheaf p B).map g x.1, fun e σ => x.2 e (g.unop.app e σ)⟩
  map_id L := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (Functor.map_id_apply (coneSheaf p B) L x.1)
  map_comp g g' := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (Functor.map_comp_apply (coneSheaf p B) g g' x.1)

variable (p) in
/-- The cones over the pullbacks of a diagram with a condition at the vertices of the stages form
a sheaf on simplices. -/
theorem isSheafOnSimplices_conditionedSheaf {B : SSet.{u}} (Q : LegCondition B) :
    IsSheafOnSimplices (conditionedSheaf p Q) := by
  intro L x hx
  obtain ⟨a, ha, ha'⟩ := isSheafOnSimplices_coneSheaf p B L (fun n s => (x n s).1)
    fun m n θ s => congrArg Subtype.val (hx m n θ s)
  have hQ : a.cone.SatisfiesAtVertices Q := fun e σ j v => by
    have h := (x e.unop.len (yonedaEquiv.symm σ)).2
    rw [← ha] at h
    have h' := h e (topSimplex e) j v
    have key : ∀ τ : L.obj e, τ = σ → (Q _ fun d t => a.cone.leg τ j
        ((BotStages e j).map (SimplexCategory.const d.unop ⦋0⦌ 0).op v) t) →
        Q _ fun d t => a.cone.leg σ j
          ((BotStages e j).map (SimplexCategory.const d.unop ⦋0⦌ 0).op v) t := by
      rintro τ rfl h
      exact h
    exact key _ (yonedaEquiv.apply_symm_apply σ) h'
  exact ⟨⟨a, hQ⟩, fun n s => Subtype.ext (ha n s),
    fun b hb => Subtype.ext (ha' _ fun n s => congrArg Subtype.val (hb n s))⟩

/-- If conditioned cones extend along `f` over every cell, they extend along it relatively to
every simplicial subset of the shape. -/
theorem exists_cone_lift_with {A B : SSet.{u}} {f : A ⟶ B} {R : LegCondition A}
    {Q : LegCondition B} (hf : ExtendsOverCellsWith f R Q) {L : SSet.{u}} (q : L ⟶ K)
    (S : L.Subcomplex) (M : ConeData (pullDiagram p (S.ι ≫ q)) B)
    (N : ConeData (pullDiagram p q) A) (h : M.comap f = N.pullback S.ι)
    (hM : M.SatisfiesAtVertices Q) (hN : N.SatisfiesAtVertices R) :
    ∃ c : ConeData (pullDiagram p q) B,
      c.pullback S.ι = M ∧ c.comap f = N ∧ c.SatisfiesAtVertices Q := by
  obtain ⟨⟨⟨q', c⟩, hQ⟩, hR₁, hR₂⟩ := (isSheafOnSimplices_conditionedSheaf p Q).exists_lift
    (isSheafOnSimplices_coneSheaf p A) (fun L x => coneSheafComap f L x.1)
    (fun g z => coneSheafComap_map f g z.1) ⟨q, N⟩ S ⟨⟨S.ι ≫ q, M⟩, hM⟩
    (PulledCone.ext_leg rfl fun e σ j d v t => congrArg
      (fun x => (⟨_, x⟩ : Σ X : CatObj.{u}, X.carrier.obj d))
      (congrArg (fun c : ConeData _ A => c.leg σ j v t) h))
    fun n x _ _ b hb => by
      obtain ⟨⟨q₀, M₀⟩, hM₀⟩ := b
      obtain rfl : q₀ = (∂Δ[n].ι ≫ yonedaEquiv.symm x) ≫ q := congrArg PulledCone.base hb
      let M' : ConeData (bdDiagram (pullDiagram p (yonedaEquiv.symm x ≫ q))) B :=
        { leg := M₀.leg
          leg_map := M₀.leg_map
          leg_comp := M₀.leg_comp
          leg_push := M₀.leg_push
          leg_mem_core := M₀.leg_mem_core }
      obtain ⟨L₀, hL₁, hL₂, hL₃⟩ := hf n _ M' (N.pullback (yonedaEquiv.symm x)) (by
        refine ConeData.ext ?_
        funext e σ j d v t
        exact CatObj.eq_of_sigma_eq (PulledCone.sigma_leg hb σ j v t)) hM₀
        (fun e σ => hN e ((yonedaEquiv.symm x).app e σ))
      refine ⟨⟨⟨yonedaEquiv.symm x ≫ q, L₀⟩, hL₃⟩,
        Subtype.ext (PulledCone.ext_leg (Category.assoc _ _ _).symm fun e σ j d v t => ?_),
        PulledCone.ext_leg rfl fun e σ j d v t => ?_⟩
      · exact congrArg (fun c : ConeData _ B =>
          (⟨_, c.leg σ j v t⟩ : Σ X : CatObj.{u}, X.carrier.obj d)) hL₁
      · exact congrArg (fun c : ConeData _ A =>
          (⟨_, c.leg σ j v t⟩ : Σ X : CatObj.{u}, X.carrier.obj d)) hL₂
  obtain rfl : q' = q := congrArg PulledCone.base hR₂
  refine ⟨c, ?_, ?_, hQ⟩
  · refine ConeData.ext ?_
    funext e σ j d v t
    exact CatObj.eq_of_sigma_eq (PulledCone.sigma_leg (congrArg Subtype.val hR₁) σ j v t)
  · refine ConeData.ext ?_
    funext e σ j d v t
    exact CatObj.eq_of_sigma_eq (PulledCone.sigma_leg hR₂ σ j v t)

/-- If cones extend along `f` over every cell, they extend along it relatively to every
simplicial subset of the shape. -/
theorem exists_cone_lift {A B : SSet.{u}} {f : A ⟶ B} (hf : ExtendsOverCells f) {L : SSet.{u}}
    (q : L ⟶ K) (S : L.Subcomplex) (M : ConeData (pullDiagram p (S.ι ≫ q)) B)
    (N : ConeData (pullDiagram p q) A) (h : M.comap f = N.pullback S.ι) :
    ∃ c : ConeData (pullDiagram p q) B, c.pullback S.ι = M ∧ c.comap f = N :=
  let ⟨c, h₁, h₂, _⟩ := exists_cone_lift_with (R := fun _ _ => True) (Q := fun _ _ => True)
    (fun n p M N h _ _ =>
      let ⟨L, h₁, h₂⟩ := hf n p M N h
      ⟨L, h₁, h₂, fun _ _ _ _ => trivial⟩) q S M N h (fun _ _ _ _ => trivial)
    fun _ _ _ _ => trivial
  ⟨c, h₁, h₂⟩

/-- Cones extend over cells along an inner anodyne inclusion with all the vertices. -/
theorem extendsOverCells_of_innerAnodyne {B : SSet.{u}} (S : B.Subcomplex)
    (hS : innerAnodyneExtensions S.ι) (hS₀ : ∀ t : B _⦋0⦌, t ∈ S.obj (op ⦋0⦌)) :
    ExtendsOverCells S.ι := by
  intro n p M N h
  let X := ((simplexValue p (topSimplex (op ⦋n⦌))).obj ⟨lastIdx n⟩).carrier
  let T := BotStages.{u} (op ⦋n⦌) (lastIdx n)
  let gN : T ⊗ (S : SSet.{u}) ⟶ X :=
    { app := fun d => ↾fun x => N.leg (topSimplex (op ⦋n⦌)) (lastIdx n) x.1 x.2
      naturality := fun d d' θ => by
        ext ⟨v, t⟩
        exact N.leg_map (topSimplex (op ⦋n⦌)) (lastIdx n) θ v t }
  let g₀ : (Subcomplex.unionProd (BotStages.proper n) S : SSet.{u}) ⟶ X :=
    (Subcomplex.unionProd.isPushout (BotStages.proper n) S).desc gN M.properMap (by
      ext d ⟨x, t⟩
      exact (ConeData.properMap_eq_leg S.ι M N h x t).symm)
  obtain ⟨g, hg⟩ := exists_inner_extension
    (innerAnodyneExtensions_unionProd_ι (BotStages.proper n) S hS) g₀
  have hg₁ : ((BotStages.proper n).ι ▷ B) ≫ g = M.properMap := by
    rw [← Subcomplex.unionProd.ι₂_ι, Category.assoc, hg]
    exact (Subcomplex.unionProd.isPushout _ _).inr_desc _ _ _
  have hg₂ : (T ◁ S.ι) ≫ g = gN := by
    rw [← Subcomplex.unionProd.ι₁_ι, Category.assoc, hg]
    exact (Subcomplex.unionProd.isPushout _ _).inl_desc _ _ _
  suffices hcore : _ from
    let ⟨L, h₁, h₂, _⟩ := M.exists_extension S.ι N h g hg₁
      (fun d v t => congrArg (fun φ : T ⊗ (S : SSet.{u}) ⟶ X => φ.app d (v, t)) hg₂) hcore
    ⟨L, h₁, h₂⟩
  intro d v t
  have e := congrArg (fun φ : T ⊗ (S : SSet.{u}) ⟶ X => φ.app d
    (v, (S : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op ⟨t, hS₀ t⟩)) hg₂
  exact e ▸ N.leg_mem_core _ _ v ⟨t, hS₀ t⟩

/-- A horn of dimension at least two contains all the vertices. -/
theorem mem_horn_vertex {n : ℕ} (i : Fin (n + 3)) (t : (Δ[n + 2] : SSet.{u}) _⦋0⦌) :
    t ∈ (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
  rw [mem_horn_iff]
  intro h
  obtain ⟨c, hci, hct⟩ : ∃ c : Fin (n + 3), c ≠ i ∧ c ≠ stdSimplex.asOrderHom t 0 := by
    by_contra hne
    push Not at hne
    have hle := Finset.card_le_card (s := (Finset.univ : Finset (Fin (n + 3))))
      (t := {i, stdSimplex.asOrderHom t 0}) fun c _ => by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact or_iff_not_imp_left.2 (hne c)
    have := hle.trans Finset.card_le_two
    simp at this
  rcases (h ▸ Set.mem_univ c : c ∈ Set.range (stdSimplex.asOrderHom t) ∪ {i}) with ⟨a, ha⟩ | h'
  · obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hct ha.symm
  · exact hci h'

/-- Cones extend over cells along inner horns. -/
theorem extendsOverCells_horn {n : ℕ} {i : Fin (n + 3)} (h0 : 0 < i)
    (hn : i < Fin.last (n + 2)) :
    ExtendsOverCells (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).ι :=
  extendsOverCells_of_innerAnodyne _ (innerAnodyneExtensions.horn_ι h0 hn) (mem_horn_vertex i)

variable (p) in
/-- The restriction of cones along a map of shapes. -/
noncomputable def coneRestrict {L L' : SSet.{u}} (g : L' ⟶ L) (q : L ⟶ K) :
    coneLim (pullDiagram p q) ⟶ coneLim (pullDiagram p (g ≫ q)) where
  app _ := ↾(ConeData.pullback g)
  naturality _ _ _ := rfl

/-- The restriction of cones along an inclusion of shapes is an inner fibration. -/
instance innerFibration_coneRestrict {L : SSet.{u}} (S : L.Subcomplex) (q : L ⟶ K) :
    InnerFibration (coneRestrict p S.ι q) := by
  rw [innerFibration_iff]
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {u v} sq => ?_⟩
  obtain ⟨R, hR₁, hR₂⟩ := exists_cone_lift (extendsOverCells_horn h0 hn) q S
    (coneLimEquiv _ v) (coneLimEquiv _ u) (congrArg (coneLimEquiv _) sq.w).symm
  refine ⟨⟨{ l := (coneLimEquiv _).symm R, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply (coneLimEquiv _).injective
    exact (coneLimEquiv_comp _ _).trans
      ((congrArg (ConeData.comap _) ((coneLimEquiv _).apply_symm_apply R)).trans hR₂)
  · apply (coneLimEquiv _).injective
    exact (congrArg (ConeData.pullback S.ι) ((coneLimEquiv _).apply_symm_apply R)).trans hR₁

variable (p) in
/-- The simplicial set of cones over a diagram of infinity-categories is a quasicategory. -/
instance coneLim.quasicategory : Quasicategory (coneLim p) where
  hornFilling' n i σ h0 hn := by
    let N := coneLimEquiv _ σ
    let N' : ConeData (pullDiagram p (𝟙 K)) (Λ[n + 2, i] : SSet.{u}) :=
      { leg := N.leg
        leg_map := N.leg_map
        leg_comp := N.leg_comp
        leg_push := N.leg_push
        leg_mem_core := N.leg_mem_core }
    let M₀ : ConeData (pullDiagram p ((⊥ : K.Subcomplex).ι ≫ 𝟙 K)) Δ[n + 2] :=
      { leg := fun σ => σ.2.elim
        leg_map := fun σ => σ.2.elim
        leg_comp := fun σ => σ.2.elim
        leg_push := fun _ σ => σ.2.elim
        leg_mem_core := fun σ => σ.2.elim }
    obtain ⟨R, -, hR⟩ := exists_cone_lift (extendsOverCells_horn h0 hn) (𝟙 K) ⊥ M₀ N' (by
      refine ConeData.ext ?_
      funext e σ
      exact σ.2.elim)
    let R' : ConeData p Δ[n + 2] :=
      { leg := R.leg
        leg_map := R.leg_map
        leg_comp := R.leg_comp
        leg_push := R.leg_push
        leg_mem_core := R.leg_mem_core }
    refine ⟨(coneLimEquiv _).symm R', ?_⟩
    apply (coneLimEquiv _).injective
    rw [coneLimEquiv_comp, Equiv.apply_symm_apply]
    refine ConeData.ext ?_
    funext e σ j d v t
    exact (congrArg (fun c : ConeData _ (Λ[n + 2, i] : SSet.{u}) => c.leg σ j v t) hR).symm

end InfinityCat
