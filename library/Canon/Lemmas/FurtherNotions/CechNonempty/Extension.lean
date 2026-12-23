/-
Extension of maps of simplicial presheaves over objects where the target is contractible.
-/
import Canon.Lemmas.SimplicialPresheaf.MappingSpaceInvariance

/-!
# Extension over objects with contractible values

Let `P` be a class of objects of a small category that contains the source of every map to one of
its members, and let `Z` be an injectively fibrant simplicial presheaf with contractible values on
`P`.  Then every map to `Z` extends along every monomorphism that is an isomorphism away from `P`.
So restriction along such a monomorphism is a weak equivalence of the mapping spaces to `Z`.

## Main results

* `FurtherNotions.CechNonempty.exists_extension_of_isIso`: the extension.
* `FurtherNotions.CechNonempty.isWeakEquivalence_precomp_of_isIso`: the mapping spaces.
-/

open CategoryTheory HigherCat Limits MonoidalCategory Opposite Simplicial SimplicialPresheaf

noncomputable section

universe u

namespace FurtherNotions.CechNonempty

variable {C : Type u} [SmallCategory C] (Z : Cᵒᵖ ⥤ SSet.{u})

/-- A simplex of degree `n` over `W` of the presheaf of families: for every map to `W` and every
simplicial operator an optional simplex of `Z`. -/
abbrev Family (W : Cᵒᵖ) (n : SimplexCategoryᵒᵖ) : Type u :=
  ∀ (W' : Cᵒᵖ) (_ : W ⟶ W') (k : SimplexCategoryᵒᵖ), (n ⟶ k) → Option ((Z.obj W').obj k)

/-- The family of the restrictions of a simplex. -/
def restrictions {W : Cᵒᵖ} {n : SimplexCategoryᵒᵖ} (z : (Z.obj W).obj n) : Family Z W n :=
  fun W' w _ θ => some ((Z.obj W').map θ ((Z.map w).app n z))

/-- A simplex is determined by its restrictions. -/
theorem restrictions_injective (W : Cᵒᵖ) (n : SimplexCategoryᵒᵖ) :
    Function.Injective (restrictions Z : (Z.obj W).obj n → Family Z W n) := fun z z' h => by
  have := Option.some_injective _ (congrFun (congrFun (congrFun (congrFun h W) (𝟙 W)) n) (𝟙 n))
  simpa using this

/-- The restrictions of a face or degeneracy. -/
theorem restrictions_map {W : Cᵒᵖ} {n n' : SimplexCategoryᵒᵖ} (φ : n ⟶ n')
    (z : (Z.obj W).obj n) :
    restrictions Z ((Z.obj W).map φ z) = fun W' w k θ => restrictions Z z W' w k (φ ≫ θ) := by
  funext W' w k θ
  exact congrArg some ((congrArg ((Z.obj W').map θ) (NatTrans.naturality_apply (Z.map w) φ z)).trans
    (Functor.map_comp_apply (Z.obj W') φ θ _).symm)

/-- The restrictions of a restriction. -/
theorem restrictions_app {W W' : Cᵒᵖ} (v : W ⟶ W') {n : SimplexCategoryᵒᵖ}
    (z : (Z.obj W).obj n) :
    restrictions Z ((Z.map v).app n z) = fun W'' w k θ => restrictions Z z W'' (v ≫ w) k θ := by
  funext W'' w k θ
  refine congrArg some ?_
  rw [Functor.map_comp]
  rfl

variable {P : C → Prop} (hP : ∀ {X Y : C}, (X ⟶ Y) → P Y → P X)

/-- The presheaf of the families that are the restrictions of a simplex of `Z` or live over `P`. -/
def hull : Cᵒᵖ ⥤ SSet.{u} where
  obj W :=
    { obj n := {s : Family Z W n // P W.unop ∨ ∃ z, restrictions Z z = s}
      map φ := ↾fun s => ⟨fun W' w k θ => s.1 W' w k (φ ≫ θ), s.2.imp_right fun ⟨z, hz⟩ =>
        ⟨(Z.obj W).map φ z, (restrictions_map Z φ z).trans (hz ▸ rfl)⟩⟩
      map_id _ := by
        refine ConcreteCategory.hom_ext _ _ fun s => Subtype.ext ?_
        funext W' w k θ
        exact congrArg (s.1 W' w k) (Category.id_comp θ)
      map_comp φ ψ := by
        refine ConcreteCategory.hom_ext _ _ fun s => Subtype.ext ?_
        funext W' w k θ
        exact congrArg (s.1 W' w k) (Category.assoc φ ψ θ) }
  map v :=
    { app n := ↾fun s => ⟨fun W'' w k θ => s.1 W'' (v ≫ w) k θ, s.2.imp (hP v.unop)
        fun ⟨z, hz⟩ => ⟨(Z.map v).app n z, (restrictions_app Z v z).trans (hz ▸ rfl)⟩⟩
      naturality _ _ _ := rfl }
  map_id _ := by
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun s => Subtype.ext ?_)
    funext W' w k θ
    exact congrArg (s.1 W' · k θ) (Category.id_comp w)
  map_comp v v' := by
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun s => Subtype.ext ?_)
    funext W' w k θ
    exact congrArg (s.1 W' · k θ) (Category.assoc v v' w)

/-- The embedding of `Z` in the hull. -/
def toHull : Z ⟶ hull Z hP where
  app W :=
    { app n := ↾fun z => ⟨restrictions Z z, Or.inr ⟨z, rfl⟩⟩
      naturality n n' φ := by ext z; exact Subtype.ext (restrictions_map Z φ z) }
  naturality W W' v := by ext n z; exact Subtype.ext (restrictions_app Z v z)

/-- Over an object of `P` every map to the hull extends along every monomorphism. -/
theorem exists_extension_hull {W : Cᵒᵖ} (hW : P W.unop) {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    (u : A ⟶ (hull Z hP).obj W) : ∃ v : B ⟶ (hull Z hP).obj W, i ≫ v = u := by
  classical
  have hi : ∀ k, Function.Injective (i.app k) := fun k => (mono_iff_injective _).1 inferInstance
  let G : ∀ (W' : Cᵒᵖ) (_ : W ⟶ W') (k : SimplexCategoryᵒᵖ), B.obj k → Option ((Z.obj W').obj k) :=
    fun W' w k b => if h : ∃ a, i.app k a = b then (u.app k h.choose).1 W' w k (𝟙 k) else none
  have hG : ∀ W' w k a, G W' w k (i.app k a) = (u.app k a).1 W' w k (𝟙 k) := by
    intro W' w k a
    have h : ∃ a', i.app k a' = i.app k a := ⟨a, rfl⟩
    exact (dif_pos h).trans (by rw [hi k h.choose_spec])
  refine ⟨⟨fun n => ↾fun b => ⟨fun W' w k θ => G W' w k (B.map θ b), Or.inl hW⟩,
    fun n n' φ => ConcreteCategory.hom_ext _ _ fun b => Subtype.ext ?_⟩,
    NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun a => Subtype.ext ?_)⟩
  · funext W' w k θ
    exact congrArg (G W' w k) (Functor.map_comp_apply B φ θ b).symm
  · funext W' w k θ
    refine (congrArg (G W' w k) (NatTrans.naturality_apply i θ a).symm).trans ((hG _ _ _ _).trans
      ((congrArg (fun s => s.1 W' w k (𝟙 k)) (NatTrans.naturality_apply u θ a)).trans ?_))
    exact congrArg ((u.app n a).1 W' w k) (Category.comp_id θ)

variable {Z} in
/-- The embedding is a weak equivalence where the value of `Z` is contractible or the object is
not in `P`. -/
theorem isWeakEquivalence_toHull_app
    (hZ : ∀ W, P W → IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (Z.obj (op W))))
    (W : Cᵒᵖ) : IsWeakEquivalence ((toHull Z hP).app W) := by
  by_cases hW : P W.unop
  · refine IsWeakEquivalence.of_comp_right (g := SSet.stdSimplex.isTerminalObj₀.from _)
      (isWeakEquivalence_of_rlp_monomorphisms fun A B i (hi : Mono i) => ⟨fun {u v} sq => ?_⟩) ?_
    · obtain ⟨l, hl⟩ := exists_extension_hull Z hP hW i u
      exact ⟨⟨l, hl, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
    · rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (SSet.stdSimplex.isTerminalObj₀.from _)]
      exact hZ W.unop hW
  · have : ∀ n, IsIso (((toHull Z hP).app W).app n) := fun n =>
      (isIso_iff_bijective _).2 ⟨fun z z' h =>
        restrictions_injective Z W n (congrArg Subtype.val h), fun s =>
          have ⟨z, hz⟩ := s.2.resolve_left hW
          ⟨z, Subtype.ext hz⟩⟩
    have : IsIso ((toHull Z hP).app W) := NatIso.isIso_of_isIso_app _
    exact isWeakEquivalence_of_isIso _

variable {Z} {A B : Cᵒᵖ ⥤ SSet.{u}}

/-- A map of simplicial presheaves commutes with restrictions and simplicial operators. -/
theorem app_map_map (i : A ⟶ B) {W W' : Cᵒᵖ} (w : W ⟶ W') {n k : SimplexCategoryᵒᵖ} (θ : n ⟶ k)
    (a : (A.obj W).obj n) :
    (i.app W').app k ((A.obj W').map θ ((A.map w).app n a)) =
      (B.obj W').map θ ((B.map w).app n ((i.app W).app n a)) :=
  (NatTrans.naturality_apply (i.app W') θ _).trans (congrArg ((B.obj W').map θ)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (i.naturality w) n) a))

variable (i : A ⟶ B) [Mono i] (hi : ∀ W, ¬ P W → IsIso (i.app (op W)))

include hi in
/-- A map to `Z` extends to a map to the hull. -/
theorem exists_comp_toHull (g : A ⟶ Z) : ∃ β : B ⟶ hull Z hP, i ≫ β = g ≫ toHull Z hP := by
  classical
  have hi' : ∀ W k, Function.Injective ((i.app W).app k) := fun W k =>
    (mono_iff_injective _).1 inferInstance
  let G : ∀ W k, (B.obj W).obj k → Option ((Z.obj W).obj k) :=
    fun W k b => if h : ∃ a, (i.app W).app k a = b then some ((g.app W).app k h.choose) else none
  have hG : ∀ W k a, G W k ((i.app W).app k a) = some ((g.app W).app k a) := by
    intro W k a
    have h : ∃ a', (i.app W).app k a' = (i.app W).app k a := ⟨a, rfl⟩
    exact (dif_pos h).trans (by rw [hi' W k h.choose_spec])
  let F : ∀ W n, (B.obj W).obj n → Family Z W n :=
    fun W n b W' w k θ => G W' k ((B.obj W').map θ ((B.map w).app n b))
  have hF : ∀ W n a, F W n ((i.app W).app n a) = restrictions Z ((g.app W).app n a) := by
    intro W n a
    funext W' w k θ
    exact (congrArg (G W' k) (app_map_map i w θ a).symm).trans ((hG _ _ _).trans
      (congrArg some (app_map_map g w θ a)))
  have hmem : ∀ W n b, P W.unop ∨ ∃ z, restrictions Z z = F W n b := by
    intro W n b
    refine (em (P W.unop)).imp_right fun hW => ?_
    have := hi W.unop hW
    have hb : Function.Surjective ((i.app W).app n) := ((isIso_iff_bijective _).1
      (inferInstanceAs (IsIso ((i.app (op W.unop)).app n)))).2
    obtain ⟨a, rfl⟩ := hb b
    exact ⟨_, (hF W n a).symm⟩
  refine ⟨⟨fun W => ⟨fun n => ↾fun b => ⟨F W n b, hmem W n b⟩, fun n n' φ => ?_⟩, fun W W' v => ?_⟩,
    NatTrans.ext (funext fun W => NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _
      fun a => Subtype.ext (hF W n a)))⟩
  · refine ConcreteCategory.hom_ext _ _ fun b => Subtype.ext ?_
    funext W' w k θ
    refine congrArg (G W' k) ?_
    exact (congrArg ((B.obj W').map θ) (NatTrans.naturality_apply (B.map w) φ b)).trans
      (Functor.map_comp_apply (B.obj W') φ θ _).symm
  · refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun b => Subtype.ext ?_)
    funext W'' w k θ
    refine congrArg (fun x => G W'' k ((B.obj W'').map θ x)) ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (B.map_comp v w) n) b).symm

include hP hi in
/-- **Extension.**  A map to an injectively fibrant presheaf that is contractible on `P` extends
along every monomorphism that is an isomorphism away from `P`. -/
theorem exists_extension_of_isIso (hZ : injectiveFibrations Cᵒᵖ (terminal.from Z))
    (hP' : ∀ W, P W → IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (Z.obj (op W))))
    (g : A ⟶ Z) : ∃ h : B ⟶ Z, i ≫ h = g := by
  have : Mono (toHull Z hP) := by
    have : ∀ W, Mono ((toHull Z hP).app W) := fun W => by
      have : ∀ n, Mono (((toHull Z hP).app W).app n) := fun n => (mono_iff_injective _).2
        fun z z' h => restrictions_injective Z W n (congrArg Subtype.val h)
      exact NatTrans.mono_of_mono_app _
    exact NatTrans.mono_of_mono_app _
  obtain ⟨r, hr⟩ := exists_extension hZ (toHull Z hP) (isWeakEquivalence_toHull_app hP hP') (𝟙 Z)
  obtain ⟨β, hβ⟩ := exists_comp_toHull hP i hi g
  exact ⟨β ≫ r, by rw [← Category.assoc, hβ, Category.assoc, hr, Category.comp_id]⟩

include hP hi in
/-- **Mapping spaces.**  Restriction along a monomorphism that is an isomorphism away from `P` is a
weak equivalence of the mapping spaces to an injectively fibrant presheaf contractible on `P`. -/
theorem isWeakEquivalence_precomp_of_isIso (hZ : injectiveFibrations Cᵒᵖ (terminal.from Z))
    (hP' : ∀ W, P W → IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (Z.obj (op W)))) :
    IsWeakEquivalence (mappingSpacePrecomp i Z) := by
  refine isWeakEquivalence_of_rlp_monomorphisms fun K L j (hj : Mono j) => ?_
  have := mono_box i j
  refine hasLiftingProperty_of_box i j fun u =>
    exists_extension_of_isIso hP (box i j) (fun W hW => ?_) hZ hP' u
  have := hi W hW
  let q : A ⋙ tensorRight L ⟶ boxObj i j := pushout.inl _ _
  have hq : IsIso ((q ≫ box i j).app (op W)) := by
    rw [box, pushout.inl_desc]
    exact inferInstanceAs (IsIso (i.app (op W) ▷ L))
  have : IsSplitEpi ((box i j).app (op W)) :=
    ⟨⟨⟨inv ((q ≫ box i j).app (op W)) ≫ q.app (op W), by
      rw [Category.assoc, ← NatTrans.comp_app, IsIso.inv_hom_id]⟩⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

end FurtherNotions.CechNonempty
