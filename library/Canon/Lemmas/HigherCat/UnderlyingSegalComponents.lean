import Canon.Lemmas.HigherCat.UnderlyingSegalArrows
import Canon.Lemmas.HigherCat.UnderlyingSegalIdempotent
import Canon.Lemmas.Supplements.HigherCat.RelLooping

/-!
# The underlying n-fold Segal space of a union of path components

Let `Z` be a part of an n-uple simplicial space `X` that is a union of path components at every
level.  If `Z` contains the image of the underlying n-fold Segal space of `X`, it has the same
underlying n-fold Segal space.

## Main results

* `HigherCat.isIso_underlyingSegal_map`
* `HigherCat.exists_mk_map_underlyingSegalCounit`: the cells of `X` that come from the underlying
  n-fold Segal space are globular.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The powers of a componentwise inclusion by the vertices of a simplex are componentwise
inclusions. -/
theorem IsComponentwiseMono.vertexPower {A B : SSet.{u}} {f : A ⟶ B} (hf : IsComponentwiseMono f)
    (a : SimplexCategoryᵒᵖ) : IsComponentwiseMono ((vertexPower.obj a).map f) := by
  refine ⟨fun L s t h => funext fun v => hf.1 L (congrFun h v), fun L s θ h => ?_⟩
  obtain ⟨t, ht⟩ := h
  choose r hr using fun v => hf.2 L (s v) θ ⟨t v, congrFun ht v⟩
  exact ⟨r, funext hr⟩

/-- A map of simplicial sets that is bijective on simplices is an isomorphism. -/
theorem isIso_of_bijective_app {A B : SSet.{u}} (f : A ⟶ B)
    (h : ∀ L, Function.Bijective (f.app L)) : IsIso f :=
  have : ∀ L, IsIso (f.app L) := fun L => (isIso_iff_bijective _).2 (h L)
  NatIso.isIso_of_isIso_app _

section Step

variable {n : ℕ} {S T : SimplicialObject (NUpleSimplicialSpace.{u} n)} (σ : T ⟶ S)
  (hσ : ∀ a K, IsComponentwiseMono ((σ.app a).app K)) (a : SimplexCategoryᵒᵖ)

include hσ

/-- The step in the first direction keeps componentwise inclusions. -/
theorem isComponentwiseMono_restrictObjects_map (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsComponentwiseMono ((((restrictObjects n).map σ).app a).app K) := by
  obtain ⟨hf, hg, e⟩ := restrictObjects_map_app_app S σ a K
  rw [e]
  exact Supplements.isComponentwiseMono_hoPullbackMap hf hg ((hσ _ _).vertexPower a) (hσ _ _)
    ((hσ _ _).vertexPower a)

/-- If a union of path components contains all objects, a point of the step in the first direction
lies in it as soon as the point below does. -/
theorem mem_range_restrictObjects_map (K : (Fin n → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (h : ∀ L, Function.Surjective (((σ.app (op ⦋0⦌)).app (op (zeroIndex n))).app L))
    (x : ((((restrictObjects n).obj S).obj a).obj K).obj L)
    (hx : ((((restrictObjectsι n).app S).app a).app K).app L x ∈
      Set.range (((σ.app a).app K).app L)) :
    x ∈ Set.range (((((restrictObjects n).map σ).app a).app K).app L) := by
  obtain ⟨hf, hg, e⟩ := restrictObjects_map_app_app S σ a K
  rw [e]
  choose r hr using h L
  exact (Supplements.mem_range_hoPullbackMap_iff hf hg ((hσ _ _).vertexPower a) L.unop x).2
    ⟨hx, fun v => r _, funext fun v => hr _⟩

omit hσ in
/-- The point below a point of the underlying n-fold Segal space of a level of the step comes from
the underlying n-fold Segal space. -/
theorem restrictObjectsι_underlyingSegalCounit_mem_range {X : NUpleSimplicialSpace.{u} (n + 1 + 1)}
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
    (x : (((underlyingSegal (n + 1)).obj
      (((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj X)).obj a)).obj K).obj L) :
    ((((restrictObjectsι (n + 1)).app ((splitFirst (n + 1)).obj X)).app a).app K).app L
        ((((underlyingSegalCounit (n + 1)).app _).app K).app L x) ∈
      Set.range ((((underlyingSegalCounit (n + 1 + 1)).app X).app
        (op ((consFunctor (n + 1)).obj (a.unop, K.unop)))).app L) := by
  obtain ⟨e, he⟩ := exists_iso_splitFirst_map_underlyingSegalCounit n X
  have h := congrArg (fun t => e.inv ≫ t) he
  simp only [Iso.inv_hom_id_assoc] at h
  exact ⟨((e.inv.app a).app K).app L x, congrArg (fun t => ((t.app a).app K).app L x) h⟩

end Step

/-- A union of path components that contains the underlying n-fold Segal space has the same
underlying n-fold Segal space, at every level. -/
theorem isIso_underlyingSegal_map_app : ∀ (n : ℕ) {Z X : NUpleSimplicialSpace.{u} n} (ι : Z ⟶ X),
    (∀ K, IsComponentwiseMono (ι.app K)) →
    (∀ K L, Set.range ((((underlyingSegalCounit n).app X).app K).app L) ⊆
      Set.range ((ι.app K).app L)) →
    ∀ K, IsIso (((underlyingSegal n).map ι).app K)
  | 0, Z, X, ι, hι, h, K => isIso_of_bijective_app _ fun L => ⟨(hι K).1 L, fun x => h K L ⟨x, rfl⟩⟩
  | 1, Z, X, ι, hι, h, K => isIso_of_bijective_app _ fun L => ⟨(hι K).1 L, fun x => h K L ⟨x, rfl⟩⟩
  | n + 2, Z, X, ι, hι, h, K => by
    have hσ : ∀ a κ, IsComponentwiseMono ((((splitFirst (n + 1)).map ι).app a).app κ) :=
      fun a κ => hι (op ((consFunctor (n + 1)).obj (a.unop, κ.unop)))
    refine isIso_underlyingSegal_map_app (n + 1)
      (((restrictObjects (n + 1)).map ((splitFirst (n + 1)).map ι)).app (op (K.unop 0)))
      (isComponentwiseMono_restrictObjects_map _ hσ _) (fun κ L => ?_) (op fun j => K.unop j.succ)
    rintro - ⟨x, rfl⟩
    refine mem_range_restrictObjects_map _ hσ _ κ L (fun L x => ?_) _
      (h _ L (restrictObjectsι_underlyingSegalCounit_mem_range _ κ L x))
    obtain ⟨s, hs⟩ := exists_section_underlyingSegalCounit_cons (n + 1) X ⦋0⦌
    exact h _ L ⟨s.app L x, congrArg (fun t => t.app L x) hs⟩

/-- **A union of path components that contains the underlying n-fold Segal space has the same
underlying n-fold Segal space.** -/
theorem isIso_underlyingSegal_map (n : ℕ) {Z X : NUpleSimplicialSpace.{u} n} (ι : Z ⟶ X)
    (hι : ∀ K, IsComponentwiseMono (ι.app K))
    (h : ∀ K L, Set.range ((((underlyingSegalCounit n).app X).app K).app L) ⊆
      Set.range ((ι.app K).app L)) : IsIso ((underlyingSegal n).map ι) :=
  have := isIso_underlyingSegal_map_app n ι hι h
  NatIso.isIso_of_isIso_app _

/-- **The cells of the underlying n-fold Segal space are globular.**  A face in one direction of the
cell of `X` below a cell of the underlying n-fold Segal space is joined by a path to a cell that is
degenerate in all later directions. -/
theorem exists_mk_map_underlyingSegalCounit {n : ℕ} {X : NUpleSimplicialSpace.{u} n}
    (hX : ∀ K, SSet.KanComplex (X.obj K)) (d : Fin n) {J K L : Fin n → SimplexCategory}
    (φ : (freezeFunctor d J).obj L ⟶ K) (x : (((underlyingSegal n).obj X).obj (op K)) _⦋0⦌) :
    ∃ y : (X.obj (op ((freezeFunctor d J).obj (zeroIndex n)))) _⦋0⦌,
      SSet.π₀.mk ((X.map φ.op).app (op ⦋0⦌)
          ((((underlyingSegalCounit n).app X).app (op K)).app (op ⦋0⦌) x)) =
        SSet.π₀.mk ((X.map ((freezeFunctor d J).map (toZero L)).op).app (op ⦋0⦌) y) := by
  let U := (underlyingSegal n).obj X
  let ε : U ⟶ X := (underlyingSegalCounit n).app X
  obtain ⟨c, hc⟩ := (isEssentiallyConstant_freezeFunctor_underlyingSegal n X hX d J
    L).bijective_mapπ₀.2 (SSet.π₀.mk ((U.map φ.op).app (op ⦋0⦌) x))
  obtain ⟨y, rfl⟩ := c.mk_surjective
  refine ⟨(ε.app _).app (op ⦋0⦌) y, ?_⟩
  have h := congrArg (SSet.mapπ₀ (ε.app _)) hc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · exact congrArg (fun t => SSet.π₀.mk (t.app (op ⦋0⦌) x)) (ε.naturality φ.op).symm
  · exact congrArg (fun t => SSet.π₀.mk (t.app (op ⦋0⦌) y)) (ε.naturality _)

end HigherCat
