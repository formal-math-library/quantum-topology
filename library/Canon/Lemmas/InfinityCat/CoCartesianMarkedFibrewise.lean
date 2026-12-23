import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension

/-!
# A fibrewise criterion for extending coCartesian sections

Let `p : X ⟶ S` be a coCartesian fibration over a quasicategory, `A ⊆ B` and `M` a set of edges
of `B`.  For a map `g : B ⊗ Y ⟶ S`, restricting marked maps from `B ⊗ Y` to `A ⊗ Y`, all edges of
`Y` being marked, is a trivial fibration as soon as it is one over every vertex of `Y`.  With
`A ⊆ B` the inclusion of a Čech diagram in its cone this is descent for coCartesian sections over
an arbitrary family, proved without straightening: on a simplex of `Y` a marked map is transported
from the first vertex and then corrected along a homotopy that exists by induction on dimension.

## Main results

* `InfinityCat.hasMarkedExtensions_unionProd_boundary`: the case of a simplex.
* `InfinityCat.hasMarkedExtensions_unionProd_bot`: extension from `A ⊗ Y` to `B ⊗ Y`.
* `InfinityCat.IsStablyExtendable.of_forall_vertex`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S B Y : SSet.{u}}

/-- The simplices of maps out of `B` that send marked edges, and every edge of the simplex over a
vertex of `B`, to coCartesian edges. -/
def markedHom (p : X ⟶ S) (M : Set (B _⦋1⦌)) : ((ihom B).obj X).Subcomplex where
  obj Δ := {x | ∀ e ∈ markProd M (Set.univ : Set ((Δ[Δ.unop.len] : SSet.{u}) _⦋1⦌)),
    IsCoCartesianEdge p ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm x)).app _ e)}
  map {Δ Δ'} θ x hx e he := by
    have hθ : SSet.yonedaEquiv.symm (((ihom B).obj X).map θ x) =
        stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm x :=
      (SSet.yonedaEquiv_symm_naturality_left _ _).symm
    rw [hθ, MonoidalClosed.uncurry_natural_left]
    refine hx ((B ◁ stdSimplex.map θ.unop).app _ e) ?_
    rcases he with ⟨h, t, ht⟩ | ⟨-, h⟩
    · refine Or.inl ⟨h, (stdSimplex.map θ.unop).app _ t, ?_⟩
      exact (congrArg (fun w => (stdSimplex.map θ.unop).app _ w) ht).trans
        (σ_naturality_apply (stdSimplex.map θ.unop) 0 t)
    · exact Or.inr ⟨Set.mem_univ _, h⟩

/-- A map sends marked edges to coCartesian ones exactly when its curried form lands in
`markedHom`. -/
theorem range_le_markedHom_iff (p : X ⟶ S) (M : Set (B _⦋1⦌)) {K : SSet.{u}}
    (k : K ⟶ (ihom B).obj X) :
    Subcomplex.range k ≤ markedHom p M ↔
      ∀ e ∈ markProd M (Set.univ : Set (K _⦋1⦌)),
        IsCoCartesianEdge p ((MonoidalClosed.uncurry k).app _ e) := by
  have hz : ∀ {m : ℕ} (z : K _⦋m⦌), MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (k.app _ z)) =
      B ◁ SSet.yonedaEquiv.symm z ≫ MonoidalClosed.uncurry k := fun z => by
    rw [← yonedaEquiv_symm_comp, MonoidalClosed.uncurry_natural_left]
  constructor
  · intro h e he
    obtain ⟨b, z⟩ := e
    rcases he with ⟨hb, y, rfl⟩ | ⟨-, hb⟩
    · have h' := h _ ⟨y, rfl⟩ (b, (Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0))
        (Or.inl ⟨hb, _, rfl⟩)
      rw [hz] at h'
      change IsCoCartesianEdge p ((MonoidalClosed.uncurry k).app _ (b,
        (SSet.yonedaEquiv.symm y).app _
          ((Δ[0] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm 0)))) at h'
      rw [σ_naturality_apply] at h'
      refine (congrArg (fun w => IsCoCartesianEdge p
        ((MonoidalClosed.uncurry k).app _ (b, K.σ 0 w))) ?_).mp h'
      exact (congrArg (fun w => (SSet.yonedaEquiv.symm y).app _ w)
        (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))).trans
        (yonedaEquiv_symm_app_id y)
    · have h' := h _ ⟨z, rfl⟩ (b, stdSimplex.objEquiv.symm (𝟙 _))
        (Or.inr ⟨Set.mem_univ _, hb⟩)
      rw [hz] at h'
      change IsCoCartesianEdge p ((MonoidalClosed.uncurry k).app _ (b,
        (SSet.yonedaEquiv.symm z).app _ (stdSimplex.objEquiv.symm (𝟙 _)))) at h'
      exact (congrArg (fun w => IsCoCartesianEdge p ((MonoidalClosed.uncurry k).app _ (b, w)))
        (yonedaEquiv_symm_app_id z)).mp h'
  · rintro h Δ _ ⟨z, rfl⟩ e he
    rw [hz]
    refine h ((B ◁ SSet.yonedaEquiv.symm z).app _ e) ?_
    rcases he with ⟨hb, t, ht⟩ | ⟨-, hb⟩
    · refine Or.inl ⟨hb, (SSet.yonedaEquiv.symm z).app _ t, ?_⟩
      exact (congrArg (fun w => (SSet.yonedaEquiv.symm z).app _ w) ht).trans
        (σ_naturality_apply (SSet.yonedaEquiv.symm z) 0 t)
    · exact Or.inr ⟨Set.mem_univ _, hb⟩

/-- The simplices of `Y` degenerate on a vertex. -/
def vertexPart (Y : SSet.{u}) : Y.Subcomplex where
  obj Δ := {x | ∃ y, x = Y.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op y}
  map {Δ Δ'} θ _ := fun ⟨y, hy⟩ => ⟨y, by
    rw [hy, ← Functor.map_comp_apply, ← Quiver.Hom.op_unop θ, ← op_comp]
    rfl⟩

/-- A simplex degenerate on a vertex is degenerate on its first vertex. -/
theorem vertexPart_vertex {Δ : SimplexCategoryᵒᵖ} {x : Y.obj Δ} {y : Y _⦋0⦌}
    (hx : x = Y.map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op y) (k : Fin (Δ.unop.len + 1)) :
    Y.map (SimplexCategory.const ⦋0⦌ Δ.unop k).op x = y := by
  rw [hx, ← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (_ ≫ _) (𝟙 ⦋0⦌), op_id,
    Functor.map_id_apply]

/-- Marked maps extend from `A ⊗ Y` to `B ⊗ Y`, all edges of `Y` being marked, if they do over
each vertex, and over each nondegenerate simplex of `Y` given its boundary. -/
theorem hasMarkedExtensions_unionProd_bot_of_cells [Quasicategory S] (p : X ⟶ S) [InnerFibration p]
    (A : B.Subcomplex) (M : Set (B _⦋1⦌)) (g : B ⊗ Y ⟶ S)
    (hvertex : ∀ y : Y _⦋0⦌, IsStablyExtendable p A M (lift (𝟙 B) (const y) ≫ g))
    (hfill : ∀ (n : ℕ) (b : Y _⦋n + 1⦌), b ∈ Y.nonDegenerate (n + 1) →
      HasMarkedExtensions p (A.unionProd ∂Δ[n + 1])
        (markProd M (Set.univ : Set ((Δ[n + 1] : SSet.{u}) _⦋1⦌)))
        (B ◁ SSet.yonedaEquiv.symm b ≫ g)) :
    HasMarkedExtensions p (A.unionProd (⊥ : Y.Subcomplex))
      (markProd M (Set.univ : Set (Y _⦋1⦌))) g := by
  intro f hf hfM
  have hp : InnerFibration p := inferInstance
  let fA : (A : SSet.{u}) ⊗ Y ⟶ X := Subcomplex.unionProd.ι₂ A ⊥ ≫ f
  have hfA : fA ≫ p = A.ι ▷ Y ≫ g := by
    rw [Category.assoc, hf, Subcomplex.unionProd.ι₂_ι_assoc]
  -- the values at the vertices
  have hval : ∀ y : Y _⦋0⦌, ∃ F : B ⊗ (Δ[0] : SSet.{u}) ⟶ X,
      F ≫ p = B ◁ SSet.yonedaEquiv.symm y ≫ g ∧
      A.ι ▷ _ ≫ F = (A : SSet.{u}) ◁ SSet.yonedaEquiv.symm y ≫ fA ∧
      ∀ e ∈ markProd M (Set.univ : Set ((Δ[0] : SSet.{u}) _⦋1⦌)),
        IsCoCartesianEdge p (F.app _ e) := by
    intro y
    have hy : fst B Δ[0] ≫ lift (𝟙 B) (const y) = B ◁ SSet.yonedaEquiv.symm y := by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      have hc : SSet.yonedaEquiv.symm y = const y := SSet.yonedaEquiv.injective (by
        rw [Equiv.apply_symm_apply]
        exact (SSet.yonedaEquiv_const y).symm)
      rw [Category.assoc, lift_snd, comp_const, whiskerLeft_snd, hc, comp_const]
    let r : ((A.unionProd (⊥ : (Δ[0] : SSet.{u}).Subcomplex)) : SSet.{u}) ⟶
        (A.unionProd (⊥ : Y.Subcomplex) : SSet.{u}) :=
      Subcomplex.lift ((A.unionProd ⊥).ι ≫ B ◁ SSet.yonedaEquiv.symm y) (by
        rintro Δ _ ⟨x, rfl⟩
        refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ?_)
        exact ((Subcomplex.mem_unionProd_iff _ _ _).1 x.2).resolve_left fun h => h)
    obtain ⟨F, hF, hFp, hFM⟩ := hvertex y Δ[0] ⊥ (r ≫ f)
      (by rw [Category.assoc, hf, ← Category.assoc (fst B Δ[0]), hy]; rfl)
      (fun e he => hfM _ (by
        rcases he with ⟨h, t, ht⟩ | h
        · refine Or.inl ⟨h, (SSet.yonedaEquiv.symm y).app _ t, ?_⟩
          exact (congrArg (fun w => (SSet.yonedaEquiv.symm y).app _ w) ht).trans
            (σ_naturality_apply (SSet.yonedaEquiv.symm y) 0 t)
        · exact absurd h.1 (Set.notMem_empty _)))
    refine ⟨F, by rw [hFp, ← Category.assoc, hy], ?_, fun e he => ?_⟩
    · have h := Subcomplex.unionProd.ι₂ A (⊥ : (Δ[0] : SSet.{u}).Subcomplex) ≫= hF
      rw [Subcomplex.unionProd.ι₂_ι_assoc] at h
      exact h
    · obtain ⟨b, t⟩ := e
      rcases he with h | ⟨-, b', rfl⟩
      · exact hFM _ (Or.inl h)
      · obtain ⟨t', rfl⟩ : ∃ t', t = (Δ[0] : SSet.{u}).σ 0 t' :=
          ⟨stdSimplex.obj₀Equiv.symm 0,
            stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _⟩
        exact isCoCartesianEdge_app_σ hp F (b', t')
  choose W hW₁ hW₂ hW₃ using hval
  have hWmem : ∀ y, SSet.yonedaEquiv (MonoidalClosed.curry (W y)) ∈
      (markedHom p M).obj (op ⦋0⦌) := fun y e he => by
    rw [Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry]
    exact hW₃ y e he
  let π : (markedHom p M : SSet.{u}) ⟶ (ihom (A : SSet.{u})).obj X ⊗ (ihom B).obj S :=
    (markedHom p M).ι ≫ lift ((MonoidalClosed.pre A.ι).app X) ((ihom B).map p)
  let v : Y ⟶ (ihom (A : SSet.{u})).obj X ⊗ (ihom B).obj S :=
    lift (MonoidalClosed.curry fA) (MonoidalClosed.curry g)
  -- a family of marked maps over a pair
  have hπ : ∀ {K : SSet.{u}} (a : K ⟶ (markedHom p M : SSet.{u})) (j : K ⟶ Y),
      a ≫ π = j ≫ v ↔
        A.ι ▷ K ≫ MonoidalClosed.uncurry (a ≫ (markedHom p M).ι) =
            (A : SSet.{u}) ◁ j ≫ fA ∧
          MonoidalClosed.uncurry (a ≫ (markedHom p M).ι) ≫ p = B ◁ j ≫ g := by
    intro K a j
    constructor
    · intro h
      have h₁ := h =≫ fst _ _
      have h₂ := h =≫ snd _ _
      simp only [π, v, Category.assoc, lift_fst, lift_snd] at h₁ h₂
      refine ⟨?_, ?_⟩
      · rw [← MonoidalClosed.uncurry_pre_app, Category.assoc, h₁,
          MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      · rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, h₂,
          MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    · rintro ⟨h₁, h₂⟩
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [π, v, Category.assoc, lift_fst]
        apply MonoidalClosed.uncurry_injective
        rw [← Category.assoc, MonoidalClosed.uncurry_pre_app, h₁,
          MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      · simp only [π, v, Category.assoc, lift_snd]
        apply MonoidalClosed.uncurry_injective
        rw [← Category.assoc, MonoidalClosed.uncurry_natural_right, h₂,
          MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  let w : Y _⦋0⦌ → (markedHom p M : SSet.{u}) _⦋0⦌ := fun y => ⟨_, hWmem y⟩
  let first : ∀ {Δ : SimplexCategoryᵒᵖ}, Y.obj Δ → Y _⦋0⦌ := fun {Δ} x =>
    Y.map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op x
  let f₀ : (vertexPart Y : SSet.{u}) ⟶ (markedHom p M : SSet.{u}) :=
    { app Δ := ↾fun x => (markedHom p M : SSet.{u}).map (SimplexCategory.const Δ.unop ⦋0⦌ 0).op
        (w (first x.1))
      naturality Δ Δ' θ := by
        ext x
        obtain ⟨y, hy⟩ := x.2
        have h₁ : first x.1 = y := vertexPart_vertex hy 0
        have h₂ : first (Y.map θ x.1) = y := by
          refine vertexPart_vertex (x := Y.map θ x.1) ?_ 0
          rw [hy, ← Functor.map_comp_apply, ← Quiver.Hom.op_unop θ, ← op_comp]
          rfl
        change (markedHom p M : SSet.{u}).map _ (w (first (Y.map θ x.1))) =
          (markedHom p M : SSet.{u}).map θ ((markedHom p M : SSet.{u}).map _ (w (first x.1)))
        rw [h₁, h₂, ← Functor.map_comp_apply, ← Quiver.Hom.op_unop θ, ← op_comp]
        rfl }
  have hwv : ∀ y, SSet.yonedaEquiv.symm (w y) ≫ π = SSet.yonedaEquiv.symm y ≫ v := by
    intro y
    refine (hπ _ _).2 ?_
    have : SSet.yonedaEquiv.symm (w y) ≫ (markedHom p M).ι = MonoidalClosed.curry (W y) := by
      rw [yonedaEquiv_symm_comp]
      exact SSet.yonedaEquiv.symm_apply_apply _
    rw [this, MonoidalClosed.uncurry_curry]
    exact ⟨hW₂ y, hW₁ y⟩
  have hA₀ : ∀ y : Y _⦋0⦌, y ∈ (vertexPart Y).obj (op ⦋0⦌) := fun y => ⟨y, by
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _)]
    simp⟩
  obtain ⟨F, hF₀, hFv⟩ := SSet.EdgeExtension.exists_lift_of_boundaries π hA₀ f₀ v
    (by
      refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
      obtain ⟨y, hy⟩ := x.2
      have h₁ : first x.1 = y := vertexPart_vertex hy 0
      change π.app Δ ((markedHom p M : SSet.{u}).map _ (w (first x.1))) = v.app Δ x.1
      rw [h₁, hy, NatTrans.naturality_apply, NatTrans.naturality_apply]
      refine congrArg _ ?_
      have h := congrArg (fun φ => φ.app _ (stdSimplex.objEquiv.symm (𝟙 _))) (hwv y)
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      exact ((congrArg (fun a => π.app _ a) (yonedaEquiv_symm_app_id (w y))).symm.trans h).trans
        (congrArg (fun a => v.app _ a) (yonedaEquiv_symm_app_id y)))
    (fun n b hb _ a ha _ => by
      obtain ⟨ha₁, ha₂⟩ := (hπ a _).1 (by rw [Category.assoc]; exact ha)
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc] at ha₁ ha₂
      have haM := (range_le_markedHom_iff p M (a ≫ (markedHom p M).ι)).1
        (by rintro Δ _ ⟨z, rfl⟩; exact (a.app Δ z).2)
      let u := (Subcomplex.unionProd.isPushout A ∂Δ[n + 1]).desc
        (MonoidalClosed.uncurry (a ≫ (markedHom p M).ι))
        ((A : SSet.{u}) ◁ SSet.yonedaEquiv.symm b ≫ fA) ha₁
      obtain ⟨G, hG, hGp, hGM⟩ := hfill n b hb u
        (by
          apply (Subcomplex.unionProd.isPushout A ∂Δ[n + 1]).hom_ext
          · rw [IsPushout.inl_desc_assoc, ha₂, Subcomplex.unionProd.ι₁_ι_assoc]
          · rw [IsPushout.inr_desc_assoc, Category.assoc, hfA, Subcomplex.unionProd.ι₂_ι_assoc,
              whisker_exchange_assoc])
        (by
          rintro ⟨⟨b', t⟩, h⟩ he
          rcases (Subcomplex.mem_unionProd_iff A ∂Δ[n + 1] (b', t)).1 h with ht | hb'
          · have key : u.app _ ⟨(b', t), h⟩ =
                (MonoidalClosed.uncurry (a ≫ (markedHom p M).ι)).app _ (b', ⟨t, ht⟩) :=
              ConcreteCategory.congr_hom (NatTrans.congr_app
                ((Subcomplex.unionProd.isPushout A ∂Δ[n + 1]).inl_desc _ _ ha₁) _)
                ((b', ⟨t, ht⟩) : (B ⊗ (∂Δ[n + 1] : SSet.{u})) _⦋1⦌)
            rw [key]
            refine haM _ ?_
            rcases he with ⟨hm, s, hs⟩ | ⟨-, hd⟩
            · refine Or.inl ⟨hm, ⟨s, ?_⟩, Subtype.ext hs⟩
              have : s = (Δ[n + 1] : SSet.{u}).δ 0 t := by
                rw [show t = _ from hs]
                exact (δ_comp_σ_self_apply (i := 0) s).symm
              rw [this]
              exact (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).map _ ht
            · exact Or.inr ⟨Set.mem_univ _, hd⟩
          · have key : u.app _ ⟨(b', t), h⟩ =
                ((A : SSet.{u}) ◁ SSet.yonedaEquiv.symm b ≫ fA).app _ (⟨b', hb'⟩, t) :=
              ConcreteCategory.congr_hom (NatTrans.congr_app
                ((Subcomplex.unionProd.isPushout A ∂Δ[n + 1]).inr_desc _ _ ha₁) _)
                (((⟨b', hb'⟩ : (A : SSet.{u}) _⦋1⦌), t) :
                  ((A : SSet.{u}) ⊗ Δ[n + 1]) _⦋1⦌)
            rw [key]
            refine hfM _ ?_
            rcases he with ⟨hm, s, hs⟩ | ⟨-, hd⟩
            · refine Or.inl ⟨hm, (SSet.yonedaEquiv.symm b).app _ s, ?_⟩
              exact (congrArg (fun w => (SSet.yonedaEquiv.symm b).app _ w) hs).trans
                (σ_naturality_apply (SSet.yonedaEquiv.symm b) 0 s)
            · exact Or.inr ⟨Set.mem_univ _, hd⟩)
      let τ : Δ[n + 1] ⟶ (markedHom p M : SSet.{u}) := Subcomplex.lift (MonoidalClosed.curry G)
        ((range_le_markedHom_iff p M _).2 (by rw [MonoidalClosed.uncurry_curry]; exact hGM))
      refine ⟨τ, ?_, ?_⟩
      · rw [← cancel_mono (markedHom p M).ι, Category.assoc, Subcomplex.lift_ι]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
          ← Subcomplex.unionProd.ι₁_ι_assoc, hG, IsPushout.inl_desc]
      · refine (hπ τ _).2 ?_
        rw [Subcomplex.lift_ι, MonoidalClosed.uncurry_curry]
        refine ⟨?_, hGp⟩
        rw [← Subcomplex.unionProd.ι₂_ι_assoc, hG, IsPushout.inr_desc])
  obtain ⟨h₁, h₂⟩ := (hπ F (𝟙 Y)).1 (by rw [Category.id_comp]; exact hFv)
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h₁ h₂
  refine ⟨MonoidalClosed.uncurry (F ≫ (markedHom p M).ι), ?_, h₂,
    (range_le_markedHom_iff p M _).1 (by rintro Δ _ ⟨z, rfl⟩; exact (F.app Δ z).2)⟩
  ext Δ ⟨⟨b, y⟩, h⟩
  have hb : b ∈ A.obj Δ :=
    ((Subcomplex.mem_unionProd_iff A ⊥ (b, y)).1 h).resolve_left fun h => h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ Δ)
    (((⟨b, hb⟩ : (A : SSet.{u}).obj Δ), y) : ((A : SSet.{u}) ⊗ Y).obj Δ)

/-- The nerve of the codiscrete category on two objects. -/
abbrev twoPoints : SSet.{u} := nerve (Codiscrete (ULift.{u} Bool))

/-- A point of `twoPoints`. -/
noncomputable def twoPoint (b : Bool) : twoPoints.{u} _⦋0⦌ :=
  Codiscrete.equivFun.symm fun _ => ⟨b⟩

/-- The edge of `twoPoints` between two of its points. -/
noncomputable def pointEdge (a b : Bool) : Edge (twoPoint.{u} a) (twoPoint b) :=
  Edge.mk (Codiscrete.equivFun.symm ![⟨a⟩, ⟨b⟩])
    (Codiscrete.equivFun.injective (funext fun i => by fin_cases i; rfl))
    (Codiscrete.equivFun.injective (funext fun i => by fin_cases i; rfl))

/-- The edge between two points is invertible. -/
theorem nonempty_invStruct_pointEdge (a b : Bool) :
    Nonempty (pointEdge.{u} a b).InvStruct :=
  ⟨{ inv := pointEdge b a
     homInvId := Edge.CompStruct.mk (Codiscrete.equivFun.symm ![⟨a⟩, ⟨b⟩, ⟨a⟩])
       (Codiscrete.equivFun.injective (funext fun i => by fin_cases i <;> rfl))
       (Codiscrete.equivFun.injective (funext fun i => by fin_cases i <;> rfl))
       (Codiscrete.equivFun.injective (funext fun i => by fin_cases i <;> rfl))
     invHomId := Edge.CompStruct.mk (Codiscrete.equivFun.symm ![⟨b⟩, ⟨a⟩, ⟨b⟩])
       (Codiscrete.equivFun.injective (funext fun i => by fin_cases i <;> rfl))
       (Codiscrete.equivFun.injective (funext fun i => by fin_cases i <;> rfl))
       (Codiscrete.equivFun.injective (funext fun i => by fin_cases i <;> rfl)) }⟩

/-- The map from `(B ⊗ twoPoints) ⊗ D` to `(A ⊗ Y) ∪ (B ⊗ D)` that forgets the points. -/
noncomputable def forgetPoints (A : B.Subcomplex) (D : Y.Subcomplex) :
    (B ⊗ twoPoints.{u}) ⊗ (D : SSet.{u}) ⟶ (A.unionProd D : SSet.{u}) :=
  Subcomplex.lift (lift (fst _ _ ≫ fst B _) (snd _ _ ≫ D.ι)) (by
    rintro Δ _ ⟨x, rfl⟩
    exact (Subcomplex.mem_unionProd_iff A D _).2 (Or.inl x.2.2))

/-- No simplex lies on both points. -/
theorem notMem_point_true {Δ : SimplexCategoryᵒᵖ} {j : twoPoints.{u}.obj Δ}
    (h : j ∈ (Subcomplex.ofSimplex (twoPoint.{u} false)).obj Δ) :
    j ∉ (Subcomplex.ofSimplex (twoPoint.{u} true)).obj Δ := fun h' =>
  Bool.false_ne_true (congrArg ULift.down (congrFun (Codiscrete.equivFun.symm.injective
    ((vertex_of_mem_ofSimplex_vertex _ h (SimplexCategory.const ⦋0⦌ Δ.unop 0)).symm.trans
      (vertex_of_mem_ofSimplex_vertex _ h' (SimplexCategory.const ⦋0⦌ Δ.unop 0)))) 0))

/-- If marked maps extend over the product with the two points relative to them, two marked maps
on `B ⊗ D` that agree on `A ⊗ D` are joined by a marked family over the two points; the marking
`M'` of the product is any one that forgetting the points sends into the marking `N`. -/
theorem exists_twoPoints_family (p : X ⟶ S) (A : B.Subcomplex) (N : Set ((B ⊗ Y) _⦋1⦌))
    (g : B ⊗ Y ⟶ S) (D : Y.Subcomplex) (M' : Set (((B ⊗ twoPoints.{u}) ⊗ (D : SSet.{u})) _⦋1⦌))
    (hmark : ∀ x ∈ M', ((forgetPoints A D).app _ x).1 ∈ N)
    (hext : HasMarkedExtensions p
      ((A.unionProd (Subcomplex.ofSimplex (twoPoint false) ⊔ Subcomplex.ofSimplex (twoPoint true))).unionProd
        (⊥ : (D : SSet.{u}).Subcomplex)) M'
      (forgetPoints A D ≫ (A.unionProd D).ι ≫ g))
    (f : (A.unionProd D : SSet.{u}) ⟶ X) (hf : f ≫ p = (A.unionProd D).ι ≫ g)
    (hfM : ∀ e, e.1 ∈ N → IsCoCartesianEdge p (f.app _ e))
    (F : B ⊗ Y ⟶ X) (hF : F ≫ p = g)
    (hFM : ∀ e ∈ N, IsCoCartesianEdge p (F.app _ e))
    (hagree : ∀ (Δ : SimplexCategoryᵒᵖ) (x : (A.unionProd D : SSet.{u}).obj Δ),
      x.1.1 ∈ A.obj Δ → F.app Δ x.1 = f.app Δ x) :
    ∃ H : (B ⊗ twoPoints) ⊗ (D : SSet.{u}) ⟶ X,
      H ≫ p = forgetPoints A D ≫ (A.unionProd D).ι ≫ g ∧
      ∀ (Δ : SimplexCategoryᵒᵖ) (x : ((B ⊗ twoPoints.{u}) ⊗ (D : SSet.{u})).obj Δ),
        (x.1.2 ∈ (Subcomplex.ofSimplex (twoPoint false)).obj Δ →
          H.app Δ x = F.app Δ ((forgetPoints A D).app Δ x).1) ∧
        (x.1.2 ∈ (Subcomplex.ofSimplex (twoPoint true)).obj Δ →
          H.app Δ x = f.app Δ ((forgetPoints A D).app Δ x)) ∧
        (x.1.1 ∈ A.obj Δ → H.app Δ x = f.app Δ ((forgetPoints A D).app Δ x)) := by
  let ends := Subcomplex.ofSimplex (twoPoint.{u} false) ⊔ Subcomplex.ofSimplex (twoPoint.{u} true)
  let π := forgetPoints A D
  let Z := (⊥ : (D : SSet.{u}).Subcomplex)
  let R₀ := (A.unionProd (Subcomplex.ofSimplex (twoPoint.{u} false))).unionProd Z
  let R₁ := ((⊥ : B.Subcomplex).unionProd (Subcomplex.ofSimplex (twoPoint.{u} true))).unionProd Z
  have hZ : ∀ {C : SSet.{u}} (W : C.Subcomplex) {Δ : SimplexCategoryᵒᵖ}
      {x : (C ⊗ (D : SSet.{u})).obj Δ}, x ∈ (W.unionProd Z).obj Δ ↔ x.1 ∈ W.obj Δ :=
    fun W Δ x => ⟨fun h => ((Subcomplex.mem_unionProd_iff W Z x).1 h).resolve_left fun h => h,
      fun h => (Subcomplex.mem_unionProd_iff W Z x).2 (Or.inr h)⟩
  have hmem : ∀ {C T : SSet.{u}} (W : C.Subcomplex) (V : T.Subcomplex) {Δ : SimplexCategoryᵒᵖ}
      {x : (C ⊗ T).obj Δ}, x ∈ (W.unionProd V).obj Δ ↔ x.2 ∈ V.obj Δ ∨ x.1 ∈ W.obj Δ :=
    fun W V Δ x => Subcomplex.mem_unionProd_iff W V x
  obtain ⟨k, hk₀, hk₁⟩ := exists_desc_sup R₀ R₁ (R₀.ι ≫ π ≫ (A.unionProd D).ι ≫ F)
    (R₁.ι ≫ π ≫ f) (fun Δ x h₀ h₁ => hagree Δ (π.app Δ x) (by
      rcases (hmem A _).1 ((hZ _).1 h₀) with hj | hb
      · exact absurd (((hmem (⊥ : B.Subcomplex) _).1 ((hZ _).1 h₁)).resolve_right fun h => h)
          (notMem_point_true hj)
      · exact hb))
  have hR : (A.unionProd ends).unionProd Z ≤ R₀ ⊔ R₁ := fun Δ x hx => by
    rcases (hmem A ends).1 ((hZ _).1 hx) with (h | h) | h
    · exact Or.inl ((hZ _).2 ((hmem A _).2 (Or.inl h)))
    · exact Or.inr ((hZ _).2 ((hmem (⊥ : B.Subcomplex) _).2 (Or.inl h)))
    · exact Or.inl ((hZ _).2 ((hmem A _).2 (Or.inr h)))
  obtain ⟨H, hH, hHp, -⟩ := hext (Subcomplex.homOfLE hR ≫ k)
    (by
      refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ => ?_)
      change p.app Δ (k.app Δ ⟨x, hR Δ hx⟩) = g.app Δ (π.app Δ x).1
      rcases hR Δ hx with h | h
      · rw [hk₀ Δ x h]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hF Δ) (π.app Δ x).1
      · rw [hk₁ Δ x h]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hf Δ) (π.app Δ x))
    (by
      rintro ⟨x, hx⟩ he
      change IsCoCartesianEdge p (k.app _ ⟨x, hR _ hx⟩)
      rcases hR _ hx with h | h
      · rw [hk₀ _ x h]
        exact hFM _ (hmark x he)
      · rw [hk₁ _ x h]
        exact hfM _ (hmark x he))
  refine ⟨H, hHp, fun Δ x => ?_⟩
  have key : ∀ hx, H.app Δ x = k.app Δ ⟨x, hR Δ hx⟩ := fun hx =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hH Δ) ⟨x, hx⟩
  refine ⟨fun hj => ?_, fun hj => ?_, fun hb => ?_⟩
  · exact (key ((hZ _).2 ((hmem A ends).2 (Or.inl (Or.inl hj))))).trans
      (hk₀ Δ x ((hZ _).2 ((hmem A _).2 (Or.inl hj))))
  · exact (key ((hZ _).2 ((hmem A ends).2 (Or.inl (Or.inr hj))))).trans
      (hk₁ Δ x ((hZ _).2 ((hmem (⊥ : B.Subcomplex) _).2 (Or.inl hj))))
  · exact ((key ((hZ _).2 ((hmem A ends).2 (Or.inr hb)))).trans
      (hk₀ Δ x ((hZ _).2 ((hmem A _).2 (Or.inr hb))))).trans (hagree Δ (π.app Δ x) hb)

/-- A family over the two points gives a homotopy on `(A ⊗ Y) ∪ (B ⊗ D)` from one map to the
other, constant on `A ⊗ Y`, with coCartesian components. -/
theorem exists_homotopy_of_family [Quasicategory S] (p : X ⟶ S) (hp : InnerFibration p)
    (A : B.Subcomplex) (g : B ⊗ Y ⟶ S) (D : Y.Subcomplex)
    (f : (A.unionProd D : SSet.{u}) ⟶ X) (hf : f ≫ p = (A.unionProd D).ι ≫ g)
    (F : B ⊗ Y ⟶ X)
    (hagree : ∀ (Δ : SimplexCategoryᵒᵖ) (x : (A.unionProd D : SSet.{u}).obj Δ),
      x.1.1 ∈ A.obj Δ → F.app Δ x.1 = f.app Δ x)
    (H : (B ⊗ twoPoints) ⊗ (D : SSet.{u}) ⟶ X)
    (hH : H ≫ p = forgetPoints A D ≫ (A.unionProd D).ι ≫ g)
    (hHval : ∀ (Δ : SimplexCategoryᵒᵖ) (x : ((B ⊗ twoPoints.{u}) ⊗ (D : SSet.{u})).obj Δ),
      (x.1.2 ∈ (Subcomplex.ofSimplex (twoPoint false)).obj Δ →
        H.app Δ x = F.app Δ ((forgetPoints A D).app Δ x).1) ∧
      (x.1.2 ∈ (Subcomplex.ofSimplex (twoPoint true)).obj Δ →
        H.app Δ x = f.app Δ ((forgetPoints A D).app Δ x)) ∧
      (x.1.1 ∈ A.obj Δ → H.app Δ x = f.app Δ ((forgetPoints A D).app Δ x))) :
    ∃ G : Δ[1] ⊗ (A.unionProd D : SSet.{u}) ⟶ X,
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ G = (A.unionProd D).ι ≫ F ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ G = f ∧
      G ≫ p = Δ[1] ◁ (A.unionProd D).ι ≫ snd _ _ ≫ g ∧
      ∀ q : (A.unionProd D : SSet.{u}) _⦋0⦌,
        IsCoCartesianEdge p
          (G.app _ (stdSimplex.objEquiv.symm (𝟙 _), (A.unionProd D : SSet.{u}).σ 0 q)) := by
  let P := A.unionProd D
  let Q₀ : (Δ[1] ⊗ (P : SSet.{u})).Subcomplex :=
    A.preimage (snd _ _ ≫ P.ι ≫ fst _ _)
  let Q₁ : (Δ[1] ⊗ (P : SSet.{u})).Subcomplex :=
    D.preimage (snd _ _ ≫ P.ι ≫ snd _ _)
  let jmap : (Δ[1] : SSet.{u}) ⟶ twoPoints := SSet.yonedaEquiv.symm (pointEdge false true).edge
  let toH : (Q₁ : SSet.{u}) ⟶ (B ⊗ twoPoints) ⊗ (D : SSet.{u}) :=
    lift (lift (Q₁.ι ≫ snd _ _ ≫ P.ι ≫ fst _ _) (Q₁.ι ≫ fst _ _ ≫ jmap))
      (Subcomplex.lift (Q₁.ι ≫ snd _ _ ≫ P.ι ≫ snd _ _) (by
        rintro Δ _ ⟨x, rfl⟩
        exact x.2))
  have hπ : ∀ (Δ : SimplexCategoryᵒᵖ) (x : (Q₁ : SSet.{u}).obj Δ),
      (forgetPoints A D).app Δ (toH.app Δ x) = x.1.2 := fun _ _ => rfl
  obtain ⟨G', hG'₀, hG'₁⟩ := exists_desc_sup Q₀ Q₁ (Q₀.ι ≫ snd _ _ ≫ f) (toH ≫ H)
    (fun Δ x h₀ h₁ => (((hHval Δ (toH.app Δ ⟨x, h₁⟩)).2.2 h₀).trans
      (congrArg (fun w => f.app Δ w) (hπ Δ ⟨x, h₁⟩))).symm)
  have hQ : ∀ {Δ : SimplexCategoryᵒᵖ} (x : (Δ[1] ⊗ (P : SSet.{u})).obj Δ),
      x ∈ (Q₀ ⊔ Q₁).obj Δ := fun {Δ} x => by
    rcases (Subcomplex.mem_unionProd_iff A D _).1 x.2.2 with h | h
    · exact Or.inr h
    · exact Or.inl h
  let G : Δ[1] ⊗ (P : SSet.{u}) ⟶ X :=
    Subcomplex.lift (𝟙 _) (fun Δ x _ => hQ x) ≫ G'
  have h₀ : ∀ (Δ : SimplexCategoryᵒᵖ) (x : (Δ[1] ⊗ (P : SSet.{u})).obj Δ)
      (h : x ∈ Q₀.obj Δ), G.app Δ x = f.app Δ x.2 := fun Δ x h => hG'₀ Δ x h
  have h₁ : ∀ (Δ : SimplexCategoryᵒᵖ) (x : (Δ[1] ⊗ (P : SSet.{u})).obj Δ)
      (h : x ∈ Q₁.obj Δ), G.app Δ x = H.app Δ (toH.app Δ ⟨x, h⟩) := fun Δ x h => hG'₁ Δ x h
  have hend : ∀ (ε : Fin 2) (c : Bool),
      jmap.app _ (stdSimplex.obj₀Equiv.symm ε) = twoPoint c →
      ∀ (Δ : SimplexCategoryᵒᵖ) (x : (P : SSet.{u}).obj Δ)
        (h : (lift (const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 _)).app Δ x ∈ Q₁.obj Δ),
        (toH.app Δ ⟨_, h⟩).1.2 ∈ (Subcomplex.ofSimplex (twoPoint.{u} c)).obj Δ := by
    intro ε c hc Δ x h
    have hcomp : (const (stdSimplex.obj₀Equiv.symm ε) : (P : SSet.{u}) ⟶ Δ[1]) ≫ jmap =
        const (twoPoint c) := by
      rw [const_comp, hc]
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp Δ) x
    change jmap.app Δ ((const (stdSimplex.obj₀Equiv.symm ε) :
      (P : SSet.{u}) ⟶ Δ[1]).app Δ x) ∈ _
    exact (congrArg (fun w => w ∈ (Subcomplex.ofSimplex (twoPoint.{u} c)).obj Δ) h').mpr
      ((Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩)
  refine ⟨G, ?_, ?_, ?_, fun q => ?_⟩
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
    rcases hQ ((lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)).app Δ x) with h | h
    · exact (h₀ Δ _ h).trans (hagree Δ x h).symm
    · refine (h₁ Δ _ h).trans ?_
      exact (hHval Δ _).1
        (hend 0 false ((yonedaEquiv_symm_app_zero _).trans (pointEdge false true).src_eq) Δ x h)
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
    rcases hQ ((lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)).app Δ x) with h | h
    · exact h₀ Δ _ h
    · refine (h₁ Δ _ h).trans ?_
      exact (hHval Δ _).2.1
        (hend 1 true ((yonedaEquiv_symm_app_one _).trans (pointEdge false true).tgt_eq) Δ x h)
  · refine NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => ?_)
    change p.app Δ (G.app Δ x) = g.app Δ x.2.1
    rcases hQ x with h | h
    · rw [h₀ Δ x h]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hf Δ) x.2
    · rw [h₁ Δ x h]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hH Δ) (toH.app Δ ⟨x, h⟩)
  · let k : (Δ[1] ⊗ (P : SSet.{u})) _⦋1⦌ :=
      (stdSimplex.objEquiv.symm (𝟙 _), (P : SSet.{u}).σ 0 q)
    by_cases hq : q.1.2 ∈ D.obj (op ⦋0⦌)
    swap
    · have hk : k ∈ Q₀.obj _ :=
        A.map _ (((Subcomplex.mem_unionProd_iff A D _).1 q.2).resolve_left hq)
      rw [h₀ _ k hk]
      exact isCoCartesianEdge_app_σ hp f q
    have hk : k ∈ Q₁.obj _ := D.map _ hq
    let i₀ : (D : SSet.{u}) _⦋0⦌ := ⟨q.1.2, hq⟩
    let ψ : twoPoints ⟶ X := lift (lift (const q.1.1) (𝟙 _)) (const i₀) ≫ H
    obtain ⟨I⟩ := nonempty_invStruct_pointEdge.{u} false true
    refine (congrArg (IsCoCartesianEdge p) ?_).mp (isCoCartesianEdge_of_isInvertibleEdge hp
      ((pointEdge false true).map ψ) ⟨(I.map ψ).ofEq rfl⟩)
    refine Eq.trans ?_ (h₁ _ k hk).symm
    refine congrArg (fun w => H.app _ w) (Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_))
    · exact const_app_one (A := twoPoints.{u}) q.1.1 (pointEdge false true).edge
    · exact (yonedaEquiv_symm_app_id _).symm
    · exact congrArg Subtype.val
        (const_app_one (K := (D : SSet.{u})) i₀ (pointEdge false true).edge)

/-- Marked maps extend from `(A ⊗ Δ[n]) ∪ (B ⊗ ∂Δ[n])` to `B ⊗ Δ[n]`, every edge of `Δ[n]` being
marked, if they extend stably over every vertex. -/
theorem hasMarkedExtensions_unionProd_boundary [Quasicategory S] {p : X ⟶ S}
    (hp : IsCoCartesianFibration p) (n : ℕ) :
    ∀ {B : SSet.{u}} (A : B.Subcomplex) (M : Set (B _⦋1⦌)) (g : B ⊗ Δ[n + 1] ⟶ S),
      (∀ y : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
        IsStablyExtendable p A M (lift (𝟙 B) (const y) ≫ g)) →
      HasMarkedExtensions p (A.unionProd ∂Δ[n + 1])
        (markProd M (Set.univ : Set ((Δ[n + 1] : SSet.{u}) _⦋1⦌))) g := by
  induction n using Nat.strong_induction_on with
  | _ n ih => ?_
  intro B A M g hA f hf hfM
  have := hp.1
  let z : (Δ[n + 1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let bd : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  have hvert : ∀ i : (Δ[n + 1] : SSet.{u}) _⦋0⦌, i ∈ bd.obj (op ⦋0⦌) := fun i => by
    rw [show bd.obj (op ⦋0⦌) = Set.univ from boundary_obj_eq_univ 0 (n + 1) (by omega)]
    trivial
  have hle : A.unionProd (Subcomplex.ofSimplex z) ≤ A.unionProd bd := fun Δ x hx => by
    refine (Subcomplex.mem_unionProd_iff A bd x).2 ?_
    rcases (Subcomplex.mem_unionProd_iff A _ x).1 hx with h | h
    · exact Or.inl ((Subcomplex.ofSimplex_le_iff _ _).2 (hvert z) Δ h)
    · exact Or.inr h
  obtain ⟨F', hF'₀, hF'p, hF'M⟩ := exists_transport_from_vertex_zero hp (n + 1) A M g
    (Subcomplex.homOfLE hle ≫ f) (by rw [Category.assoc, hf]; rfl) (fun e he => hfM _ he)
  have hagree : ∀ (Δ : SimplexCategoryᵒᵖ) (x : (A.unionProd bd : SSet.{u}).obj Δ),
      x.1.1 ∈ A.obj Δ → F'.app Δ x.1 = f.app Δ x := fun Δ x hx =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hF'₀ Δ)
      ⟨x.1, (Subcomplex.mem_unionProd_iff A _ _).2 (Or.inr hx)⟩
  -- the hypothesis over the two points
  let g' := forgetPoints A bd ≫ (A.unionProd bd).ι ≫ g
  have hH : ∀ y : (bd : SSet.{u}) _⦋0⦌, IsStablyExtendable p
      (A.unionProd (Subcomplex.ofSimplex (twoPoint false) ⊔ Subcomplex.ofSimplex (twoPoint true)))
      (markProd M (∅ : Set (twoPoints.{u} _⦋1⦌))) (lift (𝟙 _) (const y) ≫ g') := fun y => by
    have hy : lift (𝟙 (B ⊗ twoPoints)) (const y) ≫ g' =
        fst B twoPoints ≫ lift (𝟙 B) (const y.1) ≫ g := by ext; rfl
    rw [hy]
    exact (hA y.1).unionProd _
  obtain ⟨H, hHp, hHval⟩ := exists_twoPoints_family p A (markProd M Set.univ) g bd
    (markProd (markProd M (∅ : Set (twoPoints.{u} _⦋1⦌))) Set.univ)
    (by
      rintro ⟨⟨b, j⟩, i⟩ (⟨⟨hm, -⟩ | h, t, ht⟩ | ⟨-, c, hc⟩)
      · exact Or.inl ⟨hm, t.1, congrArg Subtype.val ht⟩
      · exact absurd h.1 (Set.notMem_empty _)
      · exact Or.inr ⟨Set.mem_univ _, c.1, congrArg Prod.fst hc⟩)
    (hasMarkedExtensions_unionProd_bot_of_cells p _ _ g' hH fun m b hb => by
      have hm : m < n := by
        have := dim_lt_of_nonDegenerate _ ⟨b, hb⟩ (n + 1)
        omega
      refine ih m hm _ _ _ fun y => ?_
      rw [lift_whiskerLeft_assoc, const_comp]
      exact hH _)
    f hf hfM F' hF'p hF'M hagree
  obtain ⟨G, hG₀, hG₁, hGp, hcomp⟩ :=
    exists_homotopy_of_family p hp.1 A g bd f hf F' hagree H hHp hHval
  obtain ⟨l, hlP, hl₀, hlp⟩ := exists_lift_homotopy_zero (p := p) (A.unionProd bd)
    (fun w => (Subcomplex.mem_unionProd_iff A bd w).2 (Or.inl (hvert _)))
    G F' (snd _ _ ≫ g) hG₀ hGp
    (by rw [lift_snd_assoc, Category.id_comp, hF'p])
    (fun m b _ _ => by
      rw [SSet.yonedaEquiv_comp]
      refine (congrArg (fun w => IsCoCartesianEdge p (G.app _ w))
        (yonedaEquiv_lift_id_const _)).mpr ?_
      exact hcomp _)
  refine ⟨lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l, ?_, ?_, fun e he => ?_⟩
  · rw [← hG₁, ← hlP]
    exact NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => rfl)
  · rw [Category.assoc, hlp, lift_snd_assoc, Category.id_comp]
  · have h := isCoCartesianEdge_end_one hp.1 l e
      (fun i => by
        let q : (A.unionProd bd : SSet.{u}) _⦋0⦌ :=
          ⟨(B ⊗ Δ[n + 1]).δ i e, (Subcomplex.mem_unionProd_iff A bd _).2 (Or.inl (hvert _))⟩
        refine (congrArg (IsCoCartesianEdge p) ?_).mp (hcomp q)
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hlP _)
          ((stdSimplex.objEquiv.symm (𝟙 _), (A.unionProd bd : SSet.{u}).σ 0 q) :
            (Δ[1] ⊗ (A.unionProd bd : SSet.{u})) _⦋1⦌)).symm)
      (by
        refine (congrArg (IsCoCartesianEdge p) ?_).mp (hF'M e he)
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app hl₀ _) e).symm.trans ?_
        refine congrArg (fun w => l.app _ w) (Prod.ext ?_ rfl)
        exact const_app_one (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) e)
    refine (congrArg (fun w => IsCoCartesianEdge p (l.app _ w)) (Prod.ext ?_ rfl)).mp h
    exact (const_app_one (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) e).symm

/-- Marked maps extend from `A ⊗ Y` to `B ⊗ Y`, every edge of `Y` being marked, if they extend
stably over every vertex of `Y`. -/
theorem hasMarkedExtensions_unionProd_bot [Quasicategory S] {p : X ⟶ S}
    (hp : IsCoCartesianFibration p) (A : B.Subcomplex) (M : Set (B _⦋1⦌)) (g : B ⊗ Y ⟶ S)
    (H : ∀ y : Y _⦋0⦌, IsStablyExtendable p A M (lift (𝟙 B) (const y) ≫ g)) :
    HasMarkedExtensions p (A.unionProd (⊥ : Y.Subcomplex))
      (markProd M (Set.univ : Set (Y _⦋1⦌))) g := by
  have := hp.1
  refine hasMarkedExtensions_unionProd_bot_of_cells p A M g H fun n b _ =>
    hasMarkedExtensions_unionProd_boundary hp n A M _ fun y => ?_
  rw [lift_whiskerLeft_assoc, const_comp]
  exact H _

/-- **Fibrewise criterion.** Restriction of marked sections from `B ⊗ Y` to `A ⊗ Y`, every edge
of `Y` being marked, is a trivial fibration if it is one over every vertex of `Y`. -/
theorem IsStablyExtendable.of_forall_vertex [Quasicategory S] {p : X ⟶ S}
    (hp : IsCoCartesianFibration p) {A : B.Subcomplex} {M : Set (B _⦋1⦌)} {g : B ⊗ Y ⟶ S}
    (H : ∀ y : Y _⦋0⦌, IsStablyExtendable p A M (lift (𝟙 B) (const y) ≫ g)) :
    IsStablyExtendable p (A.unionProd (⊥ : Y.Subcomplex))
      (markProd M (Set.univ : Set (Y _⦋1⦌))) g := by
  intro T T'
  refine HasMarkedExtensions.of_inverse
    (lift (lift (fst _ _ ≫ fst B Y) (snd _ _)) (fst _ _ ≫ snd B Y))
    (lift (lift (fst _ _ ≫ fst B T) (snd _ _)) (fst _ _ ≫ snd B T)) ?_ ?_ ?_ (fun e => ?_) ?_
    (hasMarkedExtensions_unionProd_bot hp (A.unionProd T') (markProd M (∅ : Set (T _⦋1⦌)))
      (lift (fst _ _ ≫ fst B T) (snd _ _) ≫ g) fun y => ?_)
  · ext <;> rfl
  · ext <;> rfl
  · ext Δ ⟨⟨b, y⟩, t⟩
    refine (Subcomplex.mem_unionProd_iff (A.unionProd ⊥) T' ((b, y), t)).trans ?_
    refine Iff.trans ?_ (Subcomplex.mem_unionProd_iff (A.unionProd T') ⊥ ((b, t), y)).symm
    refine (or_congr Iff.rfl (Subcomplex.mem_unionProd_iff A ⊥ (b, y))).trans ?_
    refine Iff.trans ?_ (or_congr Iff.rfl (Subcomplex.mem_unionProd_iff A T' (b, t))).symm
    exact or_left_comm
  · obtain ⟨⟨b, y⟩, t⟩ := e
    constructor
    · rintro (⟨⟨hm, hy⟩ | ⟨-, c, hc⟩, ht⟩ | h)
      · exact Or.inl ⟨Or.inl ⟨hm, ht⟩, hy⟩
      · exact Or.inr ⟨Set.mem_univ _, (c, ht.choose), Prod.ext hc ht.choose_spec⟩
      · exact absurd h.1 (Set.notMem_empty _)
    · rintro (⟨⟨hm, ht⟩ | h, hy⟩ | ⟨-, ⟨c, s⟩, hcs⟩)
      · exact Or.inl ⟨Or.inl ⟨hm, hy⟩, ht⟩
      · exact absurd h.1 (Set.notMem_empty _)
      · exact Or.inl ⟨Or.inr ⟨Set.mem_univ _, c, congrArg Prod.fst hcs⟩, s, congrArg Prod.snd hcs⟩
  · rfl
  · exact (by ext; rfl : lift (𝟙 (B ⊗ T)) (const y) ≫ lift (fst _ _ ≫ fst B T) (snd _ _) ≫ g =
      fst B T ≫ lift (𝟙 B) (const y) ≫ g) ▸ (H y).unionProd T'

end InfinityCat
