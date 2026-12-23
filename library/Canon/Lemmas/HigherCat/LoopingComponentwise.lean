import Canon.Lemmas.HigherCat.LoopingSlice

/-!
# Loopings of componentwise inclusions

A map of simplicial sets is a componentwise inclusion when it is injective and its image contains
every simplex with one of its vertices in it. If a map of multi-simplicial spaces is one at every
level and its image contains the cells of multi-index `(1, …, 1, K)` whose faces in the first `k`
directions it contains, then the `k`-fold looping of the map is an isomorphism: paths to the base
object never leave the image.

## Main definitions and results

* `HigherCat.IsComponentwiseMono f`, `HigherCat.IsFull k f`.
* `HigherCat.bijective_iteratedLoopingMap_app`: the loopings of the map are bijective.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- An injective map of simplicial sets whose image contains every simplex with a vertex in it. -/
def IsComponentwiseMono {A B : SSet.{u}} (f : A ⟶ B) : Prop :=
  (∀ L, Function.Injective (f.app L)) ∧
    ∀ (L : SimplexCategory) (s : B.obj (op L)) (v : ⦋0⦌ ⟶ L),
      B.map v.op s ∈ Set.range (f.app (op ⦋0⦌)) → s ∈ Set.range (f.app (op L))

/-- An injective map of simplicial sets is a monomorphism. -/
theorem IsComponentwiseMono.eq_of_comp {A B W : SSet.{u}} {f : A ⟶ B}
    (hf : IsComponentwiseMono f) {g g' : W ⟶ A} (h : g ≫ f = g' ≫ f) : g = g' :=
  SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun w =>
    hf.1 L (congrArg (fun t => t.app L w) h)

/-- A map all of whose vertices lie in the image of a componentwise inclusion factors through
it. -/
theorem IsComponentwiseMono.exists_lift {A B W : SSet.{u}} {f : A ⟶ B}
    (hf : IsComponentwiseMono f) (g : W ⟶ B)
    (hg : ∀ w : W _⦋0⦌, g.app (op ⦋0⦌) w ∈ Set.range (f.app (op ⦋0⦌))) :
    ∃ g' : W ⟶ A, g' ≫ f = g := by
  have h : ∀ L (w : W.obj L), g.app L w ∈ Set.range (f.app L) := fun L w =>
    hf.2 L.unop _ (SimplexCategory.const ⦋0⦌ L.unop 0) (by
      rw [← NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ L.unop 0).op w]
      exact hg _)
  choose r hr using h
  refine ⟨{ app := fun L => TypeCat.ofHom (r L), naturality := fun L L' φ => ?_ }, ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun w => hf.1 L' ?_
    change f.app L' (r L' (W.map φ w)) = f.app L' (A.map φ (r L w))
    rw [hr, NatTrans.naturality_apply f φ, hr]
    exact NatTrans.naturality_apply g φ w
  · exact SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun w => hr L w

/-- Pairs of componentwise inclusions. -/
theorem IsComponentwiseMono.tensorHom {A B A' B' : SSet.{u}} {f : A ⟶ B} {g : A' ⟶ B'}
    (hf : IsComponentwiseMono f) (hg : IsComponentwiseMono g) :
    IsComponentwiseMono (f ⊗ₘ g) := by
  refine ⟨fun L p q h => Prod.ext (hf.1 L (congrArg Prod.fst h))
    (hg.1 L (congrArg Prod.snd h)), fun L s v h => ?_⟩
  obtain ⟨p, hp⟩ := h
  obtain ⟨a, ha⟩ := hf.2 L s.1 v ⟨p.1, congrArg Prod.fst hp⟩
  obtain ⟨b, hb⟩ := hg.2 L s.2 v ⟨p.2, congrArg Prod.snd hp⟩
  exact ⟨(a, b), Prod.ext ha hb⟩

/-- Paths that end in the image of a componentwise inclusion stay in it. -/
theorem IsComponentwiseMono.exists_lift_homotopy {A B W : SSet.{u}} {f : A ⟶ B}
    (hf : IsComponentwiseMono f) (γ : Δ[1] ⊗ W ⟶ B) (b : W ⟶ A)
    (hb : pathSpace.incl W 1 ≫ γ = b ≫ f) : ∃ γ' : Δ[1] ⊗ W ⟶ A, γ' ≫ f = γ := by
  have h₁ : ∀ w : W _⦋0⦌,
      γ.app (op ⦋0⦌) ((pathSpace.incl W 1).app (op ⦋0⦌) w) ∈ Set.range (f.app (op ⦋0⦌)) :=
    fun w => ⟨b.app (op ⦋0⦌) w, (congrArg (fun t => t.app (op ⦋0⦌) w) hb).symm⟩
  have hv : ∀ (i : Fin 2) (w : W _⦋0⦌),
      (pathSpace.incl W i).app (op ⦋0⦌) w = (SSet.stdSimplex.obj₀Equiv.symm i, w) :=
    fun i w => Prod.ext (const_app_vertex (SSet.stdSimplex.obj₀Equiv.symm i) w) rfl
  refine hf.exists_lift γ fun q => ?_
  obtain ⟨a, w⟩ := q
  obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective a
  fin_cases i
  · -- the edge from the start to the end of the path through `w`
    let e : (Δ[1] ⊗ W : SSet.{u}) _⦋1⦌ :=
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), W.map (SimplexCategory.σ 0).op w)
    have he : ∀ i : Fin 2, (Δ[1] ⊗ W : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op e =
        (SSet.stdSimplex.obj₀Equiv.symm i, w) := fun i => by
      refine Prod.ext ?_ ?_
      · apply SSet.stdSimplex.ext
        intro j
        fin_cases j
        rfl
      · change W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op (W.map (SimplexCategory.σ 0).op w) = w
        rw [← Functor.map_comp_apply, ← op_comp,
          show SimplexCategory.const ⦋0⦌ ⦋1⦌ i ≫ SimplexCategory.σ (n := 0) 0 = 𝟙 _ from
            Subsingleton.elim _ _]
        simp
    have hend : γ.app (op ⦋1⦌) e ∈ Set.range (f.app (op ⦋1⦌)) := by
      refine hf.2 _ _ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ?_
      rw [← NatTrans.naturality_apply γ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e, he, ← hv]
      exact h₁ w
    obtain ⟨t, ht⟩ := hend
    refine ⟨A.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op t, ?_⟩
    rw [NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op t, ht,
      ← NatTrans.naturality_apply γ (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e, he]
    rfl
  · rw [← hv]
    exact h₁ w

/-- The image of the map of a simplex is the map of its image. -/
theorem yonedaEquiv_symm_comp {A B : SSet.{u}} {l : ℕ} (a : A _⦋l⦌) (f : A ⟶ B) :
    SSet.yonedaEquiv.symm a ≫ f = SSet.yonedaEquiv.symm (f.app (op ⦋l⦌) a) :=
  SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
    ((congrArg (f.app (op ⦋l⦌)) (Equiv.apply_symm_apply _ _)).trans
      (Equiv.apply_symm_apply _ _).symm))

namespace NUpleSimplicialSpace

variable {n : ℕ}

section Step

variable {X' X : NUpleSimplicialSpace.{u} (n + 1)} (f : X' ⟶ X)
  (hf : ∀ M, IsComponentwiseMono (f.app M)) {x' : X'.Obj} {x : X.Obj} (hx : objMap f x' = x)
  (L : (Fin n → SimplexCategory)ᵒᵖ)

include hf

/-- A family of points of a space of arrows whose arrows lie in the image comes from the
subspace. -/
theorem exists_lift_homSpace {W : SSet.{u}} (g : W ⟶ (X.homSpace x x).obj L)
    (a : W ⟶ (X'.curry _⦋1⦌).obj L)
    (ha : g ≫ hoPullback.fst _ _ = a ≫ ((curryMap f).app (op ⦋1⦌)).app L) :
    ∃ g' : W ⟶ (X'.homSpace x' x').obj L, g' ≫ (homSpaceMapOfEq f hx hx).app L = g := by
  have h2 : IsComponentwiseMono
      (((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)).app L) :=
    IsComponentwiseMono.tensorHom (hf _) (hf _)
  let f₂ := ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)).app L
  let base' := SSet.stdSimplex.isTerminalObj₀.from W ≫
    (lift (X'.objPoint x') (X'.objPoint x')).app L
  have hbase : (lift (X'.objPoint x') (X'.objPoint x')).app L ≫ f₂ =
      (lift (X.objPoint x) (X.objPoint x)).app L := by
    refine congrArg (fun t => t.app L) (show lift (X'.objPoint x') (X'.objPoint x') ≫
      ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)) = _ from ?_)
    subst hx
    ext : 1 <;> simp [objPoint_comp_curryMap]
  let p : W ⟶ pathSpace ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj L) := g ≫ hoPullback.path _ _
  have hp₁ : pathSpace.incl W 1 ≫ MonoidalClosed.uncurry p = base' ≫ f₂ := by
    refine (pathSpace.comp_ev p 1).symm.trans ?_
    refine ((Category.assoc _ _ _).trans
      (congrArg (g ≫ ·) (hoPullback.condition₁ _ _).symm)).trans ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hbase)).symm
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  obtain ⟨γ, hγ⟩ := h2.exists_lift_homotopy (MonoidalClosed.uncurry p) base' hp₁
  have hmap : MonoidalClosed.curry γ ≫ (ihom Δ[1]).map f₂ = p := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry]
    exact hγ
  have hev : ∀ i : Fin 2, (MonoidalClosed.curry γ ≫ pathSpace.ev _ i) ≫ f₂ =
      p ≫ pathSpace.ev _ i := fun i => by
    rw [← hmap, Category.assoc, Category.assoc, ← pathSpace.map_ev]
  have h₀ : a ≫ X'.ends.app L = MonoidalClosed.curry γ ≫ pathSpace.ev _ 0 := by
    refine h2.eq_of_comp ?_
    refine ((Category.assoc _ _ _).trans (congrArg (a ≫ ·)
      (congrArg (fun t => t.app L) (ends_comp_tensorHom f)))).trans ?_
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ha.symm)).trans ?_
    refine Eq.trans ?_ (hev 0).symm
    exact ((Category.assoc _ _ _).trans
      (congrArg (g ≫ ·) (hoPullback.condition₀ _ _))).trans (Category.assoc _ _ _).symm
  have h₁ : base' = MonoidalClosed.curry γ ≫ pathSpace.ev _ 1 :=
    h2.eq_of_comp ((hp₁.symm.trans (pathSpace.comp_ev p 1).symm).trans (hev 1).symm)
  refine ⟨hoPullback.mk a (SSet.stdSimplex.isTerminalObj₀.from _) (MonoidalClosed.curry γ) h₀ h₁,
    hoPullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_⟩
  · refine ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (homSpaceMapOfEq_app_fst f hx L))).trans ?_
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (hoPullback.mk_fst _ _ _ _ _))).trans ha.symm
  · refine ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (homSpaceMapOfEq_app_path f hx L))).trans ?_
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (hoPullback.mk_path _ _ _ _ _))).trans hmap

/-- A point of a space of arrows lies in the image exactly when its arrow does. -/
theorem mem_range_homSpaceMapOfEq_iff (q : SimplexCategory)
    (z : ((X.homSpace x x).obj L).obj (op q)) :
    z ∈ Set.range (((homSpaceMapOfEq f hx hx).app L).app (op q)) ↔
      (hoPullback.fst _ _).app (op q) z ∈
        Set.range ((((curryMap f).app (op ⦋1⦌)).app L).app (op q)) := by
  constructor
  · rintro ⟨z', rfl⟩
    exact ⟨(hoPullback.fst _ _).app (op q) z',
      (congrArg (fun t => t.app (op q) z') (homSpaceMapOfEq_app_fst f hx L)).symm⟩
  · rintro ⟨a, ha⟩
    induction q using SimplexCategory.rec with | _ l => ?_
    obtain ⟨g', hg'⟩ := exists_lift_homSpace f hf hx L (SSet.yonedaEquiv.symm z)
      (SSet.yonedaEquiv.symm a) ((yonedaEquiv_symm_comp z _).trans
        ((congrArg SSet.yonedaEquiv.symm ha.symm).trans (yonedaEquiv_symm_comp a _).symm))
    refine ⟨SSet.yonedaEquiv g', (SSet.yonedaEquiv_comp g' _).symm.trans ?_⟩
    exact (congrArg SSet.yonedaEquiv hg').trans (Equiv.apply_symm_apply _ _)

/-- The map of spaces of arrows of a componentwise inclusion is one. -/
theorem isComponentwiseMono_homSpaceMapOfEq :
    IsComponentwiseMono ((homSpaceMapOfEq f hx hx).app L) := by
  have h2 : IsComponentwiseMono
      (((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)).app L) :=
    IsComponentwiseMono.tensorHom (hf _) (hf _)
  have h₁ : IsComponentwiseMono (((curryMap f).app (op ⦋1⦌)).app L) := hf _
  refine ⟨fun q z z' h => ?_, fun q z v hv => ?_⟩
  · obtain ⟨q⟩ := q
    induction q using SimplexCategory.rec with | _ l => ?_
    apply SSet.yonedaEquiv.symm.injective
    have h' : SSet.yonedaEquiv.symm z ≫ (homSpaceMapOfEq f hx hx).app L =
        SSet.yonedaEquiv.symm z' ≫ (homSpaceMapOfEq f hx hx).app L :=
      (yonedaEquiv_symm_comp z _).trans
        ((congrArg SSet.yonedaEquiv.symm h).trans (yonedaEquiv_symm_comp z' _).symm)
    refine hoPullback.hom_ext (h₁.eq_of_comp ?_) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    · refine ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (homSpaceMapOfEq_app_fst f hx L).symm)).trans ?_
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h')).trans ?_
      exact ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (homSpaceMapOfEq_app_fst f hx L))).trans (Category.assoc _ _ _).symm
    · apply MonoidalClosed.uncurry_injective
      refine h2.eq_of_comp ?_
      refine (MonoidalClosed.uncurry_natural_right _ _).symm.trans ?_
      refine Eq.trans ?_ (MonoidalClosed.uncurry_natural_right _ _)
      refine congrArg MonoidalClosed.uncurry ?_
      refine ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (homSpaceMapOfEq_app_path f hx L).symm)).trans ?_
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h')).trans ?_
      exact ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (homSpaceMapOfEq_app_path f hx L))).trans (Category.assoc _ _ _).symm
  · rw [mem_range_homSpaceMapOfEq_iff f hf hx L]
    refine h₁.2 q _ v ?_
    rw [← NatTrans.naturality_apply (hoPullback.fst _ _) v.op z]
    exact (mem_range_homSpaceMapOfEq_iff f hf hx L _ _).1 hv

end Step

/-- The image contains every cell of multi-index `(1, …, 1, K)`, with `k` entries `1`, whose
faces in the first `k` directions it contains. -/
def IsFull (k : ℕ) {X' X : NUpleSimplicialSpace.{u} (n + k)} (f : X' ⟶ X) : Prop :=
  ∀ (K : Fin n → SimplexCategory) (q : SimplexCategory)
    (c : (X.obj (op (loopIndex k K))).obj (op q)),
    (∀ (M : Fin (n + k) → SimplexCategory) (φ : M ⟶ loopIndex k K) (i : Fin (n + k)),
      (i : ℕ) < k → (∀ a b, (φ i).toOrderHom a = (φ i).toOrderHom b) →
        (X.map φ.op).app (op q) c ∈ Set.range ((f.app (op M)).app (op q))) →
    c ∈ Set.range ((f.app (op (loopIndex k K))).app (op q))

/-- The map of spaces of arrows of a full componentwise inclusion is full, one direction less. -/
theorem IsFull.homSpaceMapOfEq {k : ℕ} {X' X : NUpleSimplicialSpace.{u} (n + k + 1)} {f : X' ⟶ X}
    (hk : IsFull (k + 1) f) (hf : ∀ M, IsComponentwiseMono (f.app M)) {x' : X'.Obj} {x : X.Obj}
    (hx : objMap f x' = x) : IsFull k (homSpaceMapOfEq f hx hx) := by
  intro K q z hz
  induction q using SimplexCategory.rec with | _ l => ?_
  rw [mem_range_homSpaceMapOfEq_iff f hf hx]
  refine hk K ⦋l⦌ _ fun M φ i hi hφ => ?_
  -- the ends in the first direction
  have hend : ∀ j : Fin 2,
      ((X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op (loopIndex k K))).app (op ⦋l⦌)
          ((hoPullback.fst _ _).app (op ⦋l⦌) z) ∈
        Set.range ((f.app (op ((consFunctor (n + k)).obj (⦋0⦌, loopIndex k K)))).app (op ⦋l⦌)) := by
    let g : Δ[l] ⟶ (X.homSpace x x).obj (op (loopIndex k K)) := SSet.yonedaEquiv.symm z
    let f₂ := ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)).app (op (loopIndex k K))
    let base' := SSet.stdSimplex.isTerminalObj₀.from Δ[l] ≫
      (lift (X'.objPoint x') (X'.objPoint x')).app (op (loopIndex k K))
    have hp₁ : pathSpace.incl Δ[l] 1 ≫ MonoidalClosed.uncurry (g ≫ hoPullback.path _ _) =
        base' ≫ f₂ := by
      refine (pathSpace.comp_ev _ 1).symm.trans ?_
      refine ((Category.assoc _ _ _).trans
        (congrArg (g ≫ ·) (hoPullback.condition₁ _ _).symm)).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).trans
        (congrArg (_ ≫ ·) ?_)
      refine congrArg (fun t => t.app (op (loopIndex k K))) (show _ = lift (X'.objPoint x')
        (X'.objPoint x') ≫ ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌)) from ?_)
      subst hx
      ext : 1 <;> simp [objPoint_comp_curryMap]
    obtain ⟨γ, hγ⟩ := (IsComponentwiseMono.tensorHom (hf _) (hf _)).exists_lift_homotopy
      (MonoidalClosed.uncurry (g ≫ hoPullback.path _ _)) base' hp₁
    have h₀ : g ≫ hoPullback.fst _ _ ≫ X.ends.app (op (loopIndex k K)) =
        (pathSpace.incl Δ[l] 0 ≫ γ) ≫ f₂ := by
      refine (congrArg (g ≫ ·) (hoPullback.condition₀ _ _)).trans ?_
      refine ((Category.assoc _ _ _).symm.trans (pathSpace.comp_ev _ 0)).trans ?_
      exact (congrArg (_ ≫ ·) hγ.symm).trans (Category.assoc _ _ _).symm
    have h₀' := congrArg SSet.yonedaEquiv h₀
    replace h₀' := ((SSet.yonedaEquiv_comp g _).trans (congrArg _ (Equiv.apply_symm_apply _ z))
      ).symm.trans (h₀'.trans (SSet.yonedaEquiv_comp _ _))
    exact Fin.forall_fin_two.2 ⟨⟨_, (congrArg Prod.fst h₀').symm⟩,
      ⟨_, (congrArg Prod.snd h₀').symm⟩⟩
  have key : ∀ (M' : Fin (n + k + 1) → SimplexCategory) (d : M' ⟶ loopIndex (k + 1) K)
      (ψ : M ⟶ M'), φ = ψ ≫ d →
      (X.map d.op).app (op ⦋l⦌) ((hoPullback.fst _ _).app (op ⦋l⦌) z) ∈
        Set.range ((f.app (op M')).app (op ⦋l⦌)) →
      (X.map φ.op).app (op ⦋l⦌) ((hoPullback.fst _ _).app (op ⦋l⦌) z) ∈
        Set.range ((f.app (op M)).app (op ⦋l⦌)) := by
    rintro M' d ψ rfl ⟨w, hw⟩
    refine ⟨(X'.map ψ.op).app (op ⦋l⦌) w, ?_⟩
    rw [op_comp, X.map_comp]
    refine (congrArg (fun t => t.app (op ⦋l⦌) w) (f.naturality ψ.op)).trans ?_
    exact congrArg ((X.map ψ.op).app (op ⦋l⦌)) hw
  induction i using Fin.cases with
  | zero =>
    refine key _ _ (fun a => Fin.cases
      (motive := fun a => M a ⟶ (consFunctor (n + k)).obj (⦋0⦌, loopIndex k K) a)
      ((M 0).const ⦋0⦌ 0) (fun j => φ j.succ) a) ?_ (hend ((φ 0).toOrderHom 0))
    funext a
    induction a using Fin.cases with
    | zero =>
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
      exact hφ x 0
    | succ j => exact (Category.comp_id _).symm
  | succ j =>
    refine key _ ((consFunctor (n + k)).map
      ((𝟙 ⦋1⦌, fun a => φ a.succ) :
        ((⦋1⦌, fun a => M a.succ) : SimplexCategory × (Fin (n + k) → SimplexCategory)) ⟶
          (⦋1⦌, loopIndex k K)))
      (fun a => Fin.cases
        (motive := fun a => M a ⟶ (consFunctor (n + k)).obj (⦋1⦌, fun a => M a.succ) a)
        (φ 0) (fun j => 𝟙 (M j.succ)) a) ?_ ?_
    · funext a
      induction a using Fin.cases with
      | zero => exact (Category.comp_id _).symm
      | succ j => exact (Category.id_comp _).symm
    · have h' := (mem_range_homSpaceMapOfEq_iff f hf hx _ ⦋l⦌ _).1
        (hz _ (fun a => φ a.succ) j (Nat.lt_of_succ_lt_succ hi) hφ)
      obtain ⟨w, hw⟩ := h'
      refine ⟨w, hw.trans ?_⟩
      exact congrArg (fun t => t.app (op ⦋l⦌) z) (homSpace_map_fst x x
        (L := op (loopIndex k K)) (L' := op fun a => M a.succ)
        (Quiver.Hom.op fun a => φ a.succ))

/-- The loopings of a full componentwise inclusion are bijective. -/
theorem bijective_iteratedLoopingMap_app : ∀ (k : ℕ) {n : ℕ}
    {X' X : NUpleSimplicialSpace.{u} (n + k)} (f : X' ⟶ X)
    (_ : ∀ M, IsComponentwiseMono (f.app M)) (_ : IsFull k f) {x' : X'.Obj} {x : X.Obj}
    (hx : objMap f x' = x) (K : Fin n → SimplexCategory) (q : SimplexCategory),
    Function.Bijective (((iteratedLoopingMap k f hx).app (op K)).app (op q))
  | 0, _, _, _, _, hf, hk, _, _, _, K, q =>
      ⟨(hf (op K)).1 _, fun c => hk K q c fun _ _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, _, _, _, f, hf, hk, _, _, hx, K, q =>
      bijective_iteratedLoopingMap_app k (homSpaceMapOfEq f hx hx)
        (fun M => isComponentwiseMono_homSpaceMapOfEq f hf hx M)
        (hk.homSpaceMapOfEq hf hx) (objMap_homSpaceMapOfEq_idHom f hx) K q

end NUpleSimplicialSpace

end HigherCat
