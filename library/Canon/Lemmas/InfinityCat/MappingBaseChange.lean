import Canon.InfinityCat.MappingFibration
import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart

/-!
# Mapping objects along a map of bases with unique lifts

For a map of bases `s : S' ⟶ S` with unique lifts from the first vertex, arrows of `S` out of the
image of a point of `S'` are arrows of `S'` out of the point.  So a map from the pullback of `N`
to `N'` turns maps from `N'` to the pullback of `W` into maps from `N` to `W`, over `s`.

## Main definitions

* `InfinityCat.mappingFibration.pushBase`: this map of mapping objects.
* `InfinityCat.mappingFibration.comap_pushBase`: restriction to the old base followed by it is
  restriction to the new base.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.mappingFibration

variable {S S' : SSet.{u}} {s : S' ⟶ S} (hs : IsDiscreteLeftFibration s) {N : Over S}
  {N' : Over S'}

/-- The lifted arrow of a triple over the old base. -/
def liftedArrow (N : Over S) {K : SSet.{u}} (σ : K ⟶ S') (τ : K ⟶ S) (h : σ ≫ s = τ) :
    pullback (pullback.snd τ (arrowSource S) ≫ arrowTarget S) N.hom ⟶
      (ihom (Δ[1] : SSet.{u})).obj S' :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst τ (arrowSource S) ≫ σ)
    (pullback.fst _ _ ≫ pullback.snd τ (arrowSource S))
    (by simp only [Category.assoc, h, pullback.condition]) ≫ hs.arrowsLift

theorem liftedArrow_source (N : Over S) {K : SSet.{u}} (σ : K ⟶ S') (τ : K ⟶ S)
    (h : σ ≫ s = τ) :
    liftedArrow hs N σ τ h ≫ arrowSource S' =
      (pullback.fst _ _ ≫ pullback.fst τ (arrowSource S)) ≫ σ := by
  rw [liftedArrow, Category.assoc, hs.arrowsLift_source, pullback.lift_fst, Category.assoc]

theorem liftedArrow_target (N : Over S) {K : SSet.{u}} (σ : K ⟶ S') (τ : K ⟶ S)
    (h : σ ≫ s = τ) :
    (liftedArrow hs N σ τ h ≫ arrowTarget S') ≫ s = pullback.snd _ _ ≫ N.hom := by
  rw [Category.assoc, show arrowTarget S' ≫ s = (ihom (Δ[1] : SSet.{u})).map s ≫ arrowTarget S
    from (map_evalAt s _).symm, liftedArrow, Category.assoc,
    reassoc_of% hs.arrowsLift_map, pullback.lift_snd_assoc, Category.assoc]
  exact pullback.condition

/-- The map of triples from the old base to the new one. -/
def triplesLift (g : (Over.pullback s).obj N ⟶ N') {K : SSet.{u}} (σ : K ⟶ S') (τ : K ⟶ S)
    (h : σ ≫ s = τ) :
    pullback (pullback.snd τ (arrowSource S) ≫ arrowTarget S) N.hom ⟶
      pullback (pullback.snd σ (arrowSource S') ≫ arrowTarget S') N'.hom :=
  pullback.lift
    (pullback.lift (pullback.fst _ _ ≫ pullback.fst τ (arrowSource S)) (liftedArrow hs N σ τ h)
      (liftedArrow_source hs N σ τ h).symm)
    (pullback.lift (pullback.snd _ _) (liftedArrow hs N σ τ h ≫ arrowTarget S')
      (liftedArrow_target hs N σ τ h).symm ≫ g.left)
    (by
      rw [pullback.lift_snd_assoc, Category.assoc]
      erw [Over.w g]
      exact (pullback.lift_snd _ _ _).symm)

theorem triplesLift_snd (g : (Over.pullback s).obj N ⟶ N') {K : SSet.{u}} (σ : K ⟶ S')
    (τ : K ⟶ S) (h : σ ≫ s = τ) :
    triplesLift hs g σ τ h ≫ pullback.snd _ _ ≫ N'.hom =
      liftedArrow hs N σ τ h ≫ arrowTarget S' := by
  rw [triplesLift, pullback.lift_snd_assoc, Category.assoc]
  erw [Over.w g]
  exact pullback.lift_snd _ _ _

theorem triplesLift_natural (g : (Over.pullback s).obj N ⟶ N') {K K' : SSet.{u}} (t : K' ⟶ K)
    (σ : K ⟶ S') (τ : K ⟶ S) (h : σ ≫ s = τ) :
    triplesMap N t τ ≫ triplesLift hs g σ τ h =
      triplesLift hs g (t ≫ σ) (t ≫ τ) (by rw [Category.assoc, h]) ≫ triplesMap N' t σ := by
  have e : triplesMap N t τ ≫ liftedArrow hs N σ τ h =
      liftedArrow hs N (t ≫ σ) (t ≫ τ) (by rw [Category.assoc, h]) := by
    rw [liftedArrow, liftedArrow, ← Category.assoc]
    refine congrArg (· ≫ hs.arrowsLift) (pullback.hom_ext ?_ ?_) <;>
      simp only [triplesMap, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc]
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
  · simp only [triplesLift, triplesMap, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  · simp only [triplesLift, triplesMap, Category.assoc, pullback.lift_snd, pullback.lift_fst,
      pullback.lift_fst_assoc]
    exact e
  · simp only [triplesLift, Category.assoc, pullback.lift_snd]
    rw [← Category.assoc (triplesMap N t τ)]
    conv_rhs => rw [triplesMap, pullback.lift_snd]
    rw [pullback.lift_snd]
    refine congrArg (· ≫ g.left) (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, triplesMap, pullback.lift_snd]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc, e]

variable {W : Over S} {W' : Over S'}

/-- A simplex of the mapping object over the new base, moved to the old one. -/
def pushSimplex (g : (Over.pullback s).obj N ⟶ N') (w : (Over.map s).obj W' ⟶ W)
    {n : SimplexCategoryᵒᵖ} (x : MappingSimplex N' W' n) : MappingSimplex N W n :=
  MappingSimplex.mk (x.base ≫ s) <| Over.homMk
    (triplesLift hs g x.base _ rfl ≫ x.map.left ≫ w.left)
    (by
      rw [Category.assoc, Category.assoc]
      erw [Over.w w]
      change triplesLift hs g x.base _ rfl ≫ x.map.left ≫ W'.hom ≫ s = _
      erw [Over.w_assoc x.map]
      change triplesLift hs g x.base _ rfl ≫ (pullback.snd _ _ ≫ N'.hom) ≫ s = _
      rw [← Category.assoc, triplesLift_snd]
      exact liftedArrow_target hs N x.base _ rfl)

/-- The map of mapping objects over a map of bases with unique lifts from the first vertex. -/
def pushBase (g : (Over.pullback s).obj N ⟶ N') (w : (Over.map s).obj W' ⟶ W) :
    (Over.map s).obj (mappingFibration N' W') ⟶ mappingFibration N W :=
  Over.homMk
    { app n := ↾fun x : MappingSimplex N' W' n => pushSimplex hs g w x
      naturality n m θ := ConcreteCategory.hom_ext _ _ fun x => by
        refine congrArg (fun f => (⟨_, f⟩ : MappingSimplex N W m)) (Over.OverMorphism.ext ?_)
        change _ = triplesMap N (SSet.stdSimplex.map θ.unop) (Sigma.fst x ≫ s) ≫
          triplesLift hs g (Sigma.fst x) _ rfl ≫ (Sigma.snd x).left ≫ w.left
        refine Eq.trans ?_ (Category.assoc _ _ _)
        rw [triplesLift_natural]
        rfl }
    (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
      SSet.yonedaEquiv_comp _ _))

/-- Along the identity of the base and identities of the families the map is the identity. -/
theorem pushBase_id {s' : S' ⟶ S'} (hs' : IsDiscreteLeftFibration s')
    (h : s' = 𝟙 S') (g : (Over.pullback s').obj N' ⟶ N') (hg : g.left = pullback.fst _ _)
    (w : (Over.map s').obj W' ⟶ W') (hw : w.left = 𝟙 _) :
    (pushBase hs' g w).left = 𝟙 _ := by
  subst h
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine MappingSimplex.eq_of_map_eq (Category.comp_id _) (Over.OverMorphism.ext ?_)
  change triplesLift hs' g (Sigma.fst x) _ rfl ≫ (Sigma.snd x).left ≫ w.left =
    ((arrowsOut N').map (Over.homMk (U := Over.mk (Sigma.fst x ≫ 𝟙 S'))
      (V := Over.mk (Sigma.fst x)) (𝟙 _) (by simp))).left ≫ (Sigma.snd x).left
  rw [hw]
  refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_
  refine congrArg (· ≫ (Sigma.snd x).left) ?_
  have e : liftedArrow hs' N' (Sigma.fst x) (Sigma.fst x ≫ 𝟙 _) rfl =
      pullback.fst _ _ ≫ pullback.snd _ _ := by
    refine hs'.arrows_hom_ext ?_ ?_
    · rw [liftedArrow_source, Category.assoc, Category.assoc]
      rw [← pullback.condition, Category.comp_id]
    · rw [liftedArrow, Category.assoc, hs'.arrowsLift_map, pullback.lift_snd]
      rw [(ihom (Δ[1] : SSet.{u})).map_id]
      exact (Category.comp_id _).symm
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
  · simp only [triplesLift, Category.assoc, pullback.lift_fst]
    repeat' first | rfl | erw [pullback.lift_fst_assoc] | erw [pullback.lift_fst] | simp
  · simp only [triplesLift, Category.assoc, pullback.lift_snd, pullback.lift_fst, e]
    repeat' first | rfl | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd] | simp
  · simp only [triplesLift, pullback.lift_snd, hg, pullback.lift_fst]
    repeat' first | rfl | erw [pullback.lift_snd]

section Comp

variable {S'' : SSet.{u}} {N'' W'' : Over S''} {s₁ : S'' ⟶ S'} {s₃ : S'' ⟶ S}
  (hs₁ : IsDiscreteLeftFibration s₁) (hs₃ : IsDiscreteLeftFibration s₃)

/-- The map of triples along a composite of maps of bases is the composite. -/
theorem triplesLift_comp (h : s₃ = s₁ ≫ s) (g₁ : (Over.pullback s₁).obj N' ⟶ N'')
    (g₂ : (Over.pullback s).obj N ⟶ N') (g₃ : (Over.pullback s₃).obj N ⟶ N'')
    (hg : g₃.left = pullback.lift
      (pullback.lift (pullback.fst N.hom s₃) (pullback.snd N.hom s₃ ≫ s₁)
        (by rw [Category.assoc, ← h]; exact pullback.condition) ≫ g₂.left)
      (pullback.snd N.hom s₃)
      (by rw [Category.assoc]; erw [Over.w g₂]; exact pullback.lift_snd _ _ _) ≫ g₁.left)
    {K : SSet.{u}} (σ : K ⟶ S'') (σ' : K ⟶ S') (τ : K ⟶ S) (h₁ : σ ≫ s₁ = σ') (h₂ : σ' ≫ s = τ)
    (h₃ : σ ≫ s₃ = τ) :
    triplesLift hs₃ g₃ σ τ h₃ = triplesLift hs g₂ σ' τ h₂ ≫ triplesLift hs₁ g₁ σ σ' h₁ := by
  subst h
  have e₂ : liftedArrow hs N σ' τ h₂ =
      liftedArrow hs₃ N σ τ h₃ ≫ (ihom (Δ[1] : SSet.{u})).map s₁ := by
    refine hs.arrows_hom_ext ?_ ?_
    · rw [liftedArrow_source, Category.assoc _ ((ihom (Δ[1] : SSet.{u})).map s₁),
        show (ihom (Δ[1] : SSet.{u})).map s₁ ≫ arrowSource S' = arrowSource S'' ≫ s₁ from
          map_evalAt s₁ _, ← Category.assoc _ (arrowSource S''), liftedArrow_source]
      simp only [Category.assoc, h₁]
    · rw [Category.assoc, ← (ihom (Δ[1] : SSet.{u})).map_comp, liftedArrow, liftedArrow,
        Category.assoc, Category.assoc, hs.arrowsLift_map, hs₃.arrowsLift_map, pullback.lift_snd,
        pullback.lift_snd]
  have e₁ : triplesLift hs g₂ σ' τ h₂ ≫ liftedArrow hs₁ N' σ σ' h₁ =
      liftedArrow hs₃ N σ τ h₃ := by
    refine hs₁.arrows_hom_ext ?_ ?_
    · simp only [Category.assoc, liftedArrow_source, triplesLift, pullback.lift_fst_assoc]
    · rw [← e₂]
      simp only [Category.assoc, triplesLift, liftedArrow, hs₁.arrowsLift_map, pullback.lift_snd,
        pullback.lift_fst_assoc]
  have e₁' := e₁
  simp only [triplesLift] at e₁'
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
  · simp only [triplesLift, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
  · simp only [triplesLift, Category.assoc, pullback.lift_snd, pullback.lift_fst]
    exact e₁'.symm
  · simp only [triplesLift, Category.assoc, pullback.lift_snd, hg]
    simp only [← Category.assoc]
    refine congrArg (· ≫ g₁.left) (pullback.hom_ext ?_ ?_)
    · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd]
      simp only [← Category.assoc]
      refine congrArg (· ≫ g₂.left) (pullback.hom_ext ?_ ?_)
      · simp only [Category.assoc, pullback.lift_fst]
      · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
        rw [show arrowTarget S'' ≫ s₁ = (ihom (Δ[1] : SSet.{u})).map s₁ ≫ arrowTarget S' from
          (map_evalAt s₁ _).symm, ← Category.assoc, ← e₂]
    · simp only [Category.assoc, pullback.lift_snd]
      exact (congrArg (· ≫ arrowTarget S'') e₁').symm.trans (Category.assoc _ _ _)

/-- Along a composite of maps of bases the map is the composite of the maps. -/
theorem pushBase_comp (h : s₃ = s₁ ≫ s) (g₁ : (Over.pullback s₁).obj N' ⟶ N'')
    (g₂ : (Over.pullback s).obj N ⟶ N') (g₃ : (Over.pullback s₃).obj N ⟶ N'')
    (hg : g₃.left = pullback.lift
      (pullback.lift (pullback.fst N.hom s₃) (pullback.snd N.hom s₃ ≫ s₁)
        (by rw [Category.assoc, ← h]; exact pullback.condition) ≫ g₂.left)
      (pullback.snd N.hom s₃)
      (by rw [Category.assoc]; erw [Over.w g₂]; exact pullback.lift_snd _ _ _) ≫ g₁.left)
    (w₁ : (Over.map s₁).obj W'' ⟶ W') (w₂ : (Over.map s).obj W' ⟶ W)
    (w₃ : (Over.map s₃).obj W'' ⟶ W) (hw : w₃.left = w₁.left ≫ w₂.left) :
    (pushBase hs₃ g₃ w₃).left = (pushBase hs₁ g₁ w₁).left ≫ (pushBase hs g₂ w₂).left := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine MappingSimplex.eq_of_map_eq
    (((congrArg (Sigma.fst x ≫ ·) h)).trans (Category.assoc _ _ _).symm)
    (Over.OverMorphism.ext ?_)
  have key : ∀ (τ τ' : SSet.stdSimplex.obj n.unop ⟶ S) (e : τ = τ')
      (h₂ : (Sigma.fst x ≫ s₁) ≫ s = τ') (h₃ : Sigma.fst x ≫ s₃ = τ),
      triplesLift hs₃ g₃ (Sigma.fst x) τ h₃ =
        ((arrowsOut N).map (Over.homMk (U := Over.mk τ) (V := Over.mk τ') (𝟙 _)
          (by simp [e]))).left ≫
          triplesLift hs g₂ (Sigma.fst x ≫ s₁) τ' h₂ ≫
            triplesLift hs₁ g₁ (Sigma.fst x) _ rfl := by
    intro τ τ' e h₂ h₃
    subst e
    rw [← triplesLift_comp hs hs₁ hs₃ h g₁ g₂ g₃ hg (Sigma.fst x) _ τ rfl h₂ h₃]
    exact ((congrArg (· ≫ triplesLift hs₃ g₃ (Sigma.fst x) τ h₃)
      (congrArg CommaMorphism.left ((arrowsOut N).map_id (Over.mk τ)))).trans
        (Category.id_comp _)).symm
  change triplesLift hs₃ g₃ (Sigma.fst x) _ rfl ≫ (Sigma.snd x).left ≫ w₃.left =
    ((arrowsOut N).map (Over.homMk (U := Over.mk (Sigma.fst x ≫ s₃))
      (V := Over.mk ((Sigma.fst x ≫ s₁) ≫ s)) (𝟙 _) (by simp [h]))).left ≫
      triplesLift hs g₂ (Sigma.fst x ≫ s₁) _ rfl ≫
        (triplesLift hs₁ g₁ (Sigma.fst x) _ rfl ≫ (Sigma.snd x).left ≫ w₁.left) ≫ w₂.left
  rw [hw, key _ ((Sigma.fst x ≫ s₁) ≫ s) (by rw [h, Category.assoc]) rfl rfl]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm)))

end Comp

section Restriction

variable {B : SSet.{u}} {t : S ⟶ B} {t' : S' ⟶ B} {M V : Over B}

/-- The map of triples to the new base followed by the map to the common base. -/
theorem triplesLift_triplesAlong (ht : t' = s ≫ t) (g : (Over.pullback s).obj N ⟶ N')
    (q : (Over.map t).obj N ⟶ M) (q' : (Over.map t').obj N' ⟶ M)
    (hq : g.left ≫ q'.left = pullback.fst N.hom s ≫ q.left)
    {K : SSet.{u}} (σ : K ⟶ S') (τ : K ⟶ S) (T : K ⟶ B) (h : σ ≫ s = τ) (h₁ : τ ≫ t = T)
    (h₂ : σ ≫ t' = T) :
    triplesLift hs g σ τ h ≫ triplesAlong t' q' σ T h₂ = triplesAlong t q τ T h₁ := by
  subst ht
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_
  · simp only [triplesLift, triplesAlong, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc]
  · simp only [triplesLift, triplesAlong, Category.assoc, pullback.lift_snd,
      pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.lift_fst]
    rw [(ihom (Δ[1] : SSet.{u})).map_comp, liftedArrow, Category.assoc,
      reassoc_of% hs.arrowsLift_map, pullback.lift_snd_assoc, Category.assoc]
  · simp only [triplesLift, triplesAlong, Category.assoc, pullback.lift_snd,
      pullback.lift_snd_assoc]
    refine (congrArg (_ ≫ ·) hq).trans ?_
    simp only [← Category.assoc, pullback.lift_fst]

/-- Restriction along the old base followed by the map of mapping objects is restriction along
the new base. -/
theorem comap_pushBase (ht : t' = s ≫ t) (g : (Over.pullback s).obj N ⟶ N')
    (q : (Over.map t).obj N ⟶ M) (q' : (Over.map t').obj N' ⟶ M)
    (hq : g.left ≫ q'.left = pullback.fst N.hom s ≫ q.left)
    (w : (Over.map s).obj ((Over.pullback t').obj V) ⟶ (Over.pullback t).obj V)
    (hw : w.left = pullback.lift (pullback.fst V.hom t') (pullback.snd V.hom t' ≫ s)
      (by rw [Category.assoc, ← ht]; exact pullback.condition)) :
    (comap t' q' V).left ≫ (pushBase hs g w).left =
      pullback.lift (pullback.fst (mappingFibration M V).hom t') (pullback.snd _ t' ≫ s)
        (by rw [Category.assoc, ← ht]; exact pullback.condition) ≫ (comap t q V).left := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun p => ?_)
  let σ := SSet.yonedaEquiv.symm ((pullback.snd (mappingFibration M V).hom t').app n p)
  let x : MappingSimplex M V n := (pullback.fst (mappingFibration M V).hom t').app n p
  have hσ : σ ≫ t' = x.base := pairBase_comp t' p
  have hσ' : (σ ≫ s) ≫ t = x.base := by rw [Category.assoc, ← ht, hσ]
  have e : pushSimplex hs g w (comapSimplex t' q' σ x hσ) = comapSimplex t q (σ ≫ s) x hσ' := by
    refine congrArg (MappingSimplex.mk _) (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
    · change (triplesLift hs g σ (σ ≫ s) rfl ≫ pullback.lift
          (triplesAlong t' q' σ x.base hσ ≫ x.map.left) (pullback.snd _ _ ≫ N'.hom) _ ≫ w.left) ≫
        pullback.fst V.hom t =
        pullback.lift (triplesAlong t q (σ ≫ s) x.base hσ' ≫ x.map.left) _ _ ≫
          pullback.fst V.hom t
      simp only [hw, Category.assoc, pullback.lift_fst]
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ x.map.left) (triplesLift_triplesAlong hs ht g q q' hq σ _ _ rfl hσ' hσ))
    · change (triplesLift hs g σ (σ ≫ s) rfl ≫ pullback.lift
          (triplesAlong t' q' σ x.base hσ ≫ x.map.left) (pullback.snd _ _ ≫ N'.hom) _ ≫ w.left) ≫
        pullback.snd V.hom t =
        pullback.lift (triplesAlong t q (σ ≫ s) x.base hσ' ≫ x.map.left)
          (pullback.snd _ _ ≫ N.hom) _ ≫ pullback.snd V.hom t
      simp only [hw, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
      rw [reassoc_of% triplesLift_snd]
      exact (Category.assoc _ _ _).symm.trans (liftedArrow_target hs N σ _ rfl)
  refine e.trans (comapSimplex_congr t q ?_ ?_)
  · refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_snd
      (f := (mappingFibration M V).hom) (g := t) (pullback.fst (mappingFibration M V).hom t')
      (pullback.snd (mappingFibration M V).hom t' ≫ s) _) n) p).symm
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst
      (f := (mappingFibration M V).hom) (g := t) (pullback.fst (mappingFibration M V).hom t')
      (pullback.snd (mappingFibration M V).hom t' ≫ s) _) n) p).symm

end Restriction

end InfinityCat.mappingFibration
