import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.CoherentQuasicategory
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# The mapping spaces of `PrL` are unions of components

Preservation of small colimits is invariant under natural equivalence of maps of quasicategories.
So the cocontinuous maps between two presentable infinity-categories are the vertices of a union
of components of the core of the infinity-category of maps, and this union is the mapping space
of `PrL`. Such a union is a Kan complex with the core, and `PrL` is therefore a quasicategory.

## Main results

* `FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent`
* `FoundationalLemmas.PrL.mem_mappingSpace_iff_exists`
* `FoundationalLemmas.PrL.kanComplex_mappingSpace`
* `FoundationalLemmas.PrL.quasicategory_prL`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet InfinityCat

namespace FoundationalLemmas.PrL

/-- Naturally equivalent maps of quasicategories preserve small colimits together; the target
need not have any colimits. -/
theorem preservesSmallColimits_iff_of_areNaturallyEquivalent {X Y : SSet.{u}} [Quasicategory Y]
    {f g : X ⟶ Y} (e : AreNaturallyEquivalent f g) :
    PreservesSmallColimits.{w} f ↔ PreservesSmallColimits.{w} g := by
  refine forall₄_congr fun K hK p c => forall_congr' fun _ => ?_
  rw [mapsToColimit_iff_isColimitCocone, mapsToColimit_iff_isColimitCocone]
  exact IsColimitCocone.comp_iff_of_areNaturallyEquivalent e (ι₁_coconeCylinder c)

/-- An invertible edge between two vertices of the simplicial set of maps into a quasicategory
makes the two maps naturally equivalent. -/
theorem areNaturallyEquivalent_of_isInvertibleEdge {X Y : SSet.{u}} [Quasicategory Y]
    {f g : (sHom X Y) _⦋0⦌} {e : SSet.Edge f g} (he : InfinityCat.IsInvertibleEdge e) :
    AreNaturallyEquivalent ((homEquiv' X Y).symm f) ((homEquiv' X Y).symm g) := by
  have hv : ∀ v : (sHom X Y) _⦋0⦌, MapEdge.mapVertex ((homEquiv' X Y).symm v) = v := fun v => by
    refine Eq.trans ?_ ((homEquiv' X Y).apply_symm_apply v)
    apply Functor.functorHom_ext
    intro d p
    rfl
  let ε := e.ofEq (hv f).symm (hv g).symm
  have hε : InfinityCat.IsInvertibleEdge ε := isInvertibleEdge_of_edge_eq (f := e) rfl he
  have := (SSet.isInvertibleEdge_iff_isIso_homMk ε).1 ((isInvertibleEdge_iff_edge ε).1 hε)
  exact areNaturallyEquivalent_of_iso (asIso (Truncated.HomotopyCategory.homMk ε.toTruncated))

/-- An invertible edge of the infinity-category of maps has a cocontinuous end exactly when its
other end is cocontinuous. -/
theorem preservesSmallColimits_iff_of_isInvertibleEdge {X Y : SSet.{u}} [Quasicategory Y]
    {f g : (sHom X Y) _⦋0⦌} {e : SSet.Edge f g} (he : InfinityCat.IsInvertibleEdge e) :
    PreservesSmallColimits.{w} ((homEquiv' X Y).symm f) ↔
      PreservesSmallColimits.{w} ((homEquiv' X Y).symm g) :=
  preservesSmallColimits_iff_of_areNaturallyEquivalent
    (areNaturallyEquivalent_of_isInvertibleEdge he)

/-- For a property of vertices that is invariant under invertible edges, a simplex of the core
has all its vertices with the property as soon as it has one. -/
theorem mem_fullSubcomplex_of_mem_core {X : SSet.{u}} {P : Set (X _⦋0⦌)}
    (hP : ∀ {a b : X _⦋0⦌} (e : SSet.Edge a b), InfinityCat.IsInvertibleEdge e → (a ∈ P ↔ b ∈ P))
    {Δ : SimplexCategoryᵒᵖ} {s : X.obj Δ} (hs : s ∈ (core X).obj Δ) {v₀ : ⦋0⦌ ⟶ Δ.unop}
    (h₀ : X.map v₀.op s ∈ P) : s ∈ (InfinityCat.fullSubcomplex X P).obj Δ := by
  have key : ∀ (i j : Fin (Δ.unop.len + 1)), i ≤ j →
      (X.map (SimplexCategory.const ⦋0⦌ Δ.unop i).op s ∈ P ↔
        X.map (SimplexCategory.const ⦋0⦌ Δ.unop j).op s ∈ P) := fun i j h => by
    let e : ⦋1⦌ ⟶ Δ.unop := SimplexCategory.mkOfLe i j h
    have hi : X.δ 1 (X.map e.op s) = X.map (SimplexCategory.const ⦋0⦌ Δ.unop i).op s := by
      rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
      exact congrArg (fun φ : ⦋0⦌ ⟶ Δ.unop => X.map φ.op s)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => by fin_cases x; rfl)))
    have hj : X.δ 0 (X.map e.op s) = X.map (SimplexCategory.const ⦋0⦌ Δ.unop j).op s := by
      rw [SimplicialObject.δ, ← Functor.map_comp_apply, ← op_comp]
      exact congrArg (fun φ : ⦋0⦌ ⟶ Δ.unop => X.map φ.op s)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => by fin_cases x; rfl)))
    exact hP ((SSet.Edge.mk' (X.map e.op s)).ofEq hi hj)
      (isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' (X.map e.op s)) rfl (hs e))
  intro v
  obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.const ⦋0⦌ Δ.unop i :=
    ⟨_, SimplexCategory.eq_const_of_zero v⟩
  obtain ⟨j, rfl⟩ : ∃ j, v₀ = SimplexCategory.const ⦋0⦌ Δ.unop j :=
    ⟨_, SimplexCategory.eq_const_of_zero v₀⟩
  rcases le_total i j with h | h
  · exact (key i j h).2 h₀
  · exact (key j i h).1 h₀

/-- A simplex of the core of the infinity-category of maps lies in the mapping space of `PrL` as
soon as one of its vertices is cocontinuous. -/
theorem mem_mappingSpace_of_mem_core {X Y : PresentableObj.{w, u}} {Δ : SimplexCategoryᵒᵖ}
    {s : (sHom X.carrier Y.carrier).obj Δ} (hs : s ∈ (core (sHom X.carrier Y.carrier)).obj Δ)
    {v : ⦋0⦌ ⟶ Δ.unop} (hv : PreservesSmallColimits.{w}
      ((homEquiv' X.carrier Y.carrier).symm ((sHom X.carrier Y.carrier).map v.op s))) :
    s ∈ (PresentableObj.mappingSpace X Y).obj Δ :=
  ⟨hs, mem_fullSubcomplex_of_mem_core
    (P := {f | PreservesSmallColimits.{w} ((homEquiv' X.carrier Y.carrier).symm f)})
    (fun _ he => preservesSmallColimits_iff_of_isInvertibleEdge he) hs hv⟩

/-- The mapping space of `PrL` is the union of the components of the core of the
infinity-category of maps at the cocontinuous maps. -/
theorem mem_mappingSpace_iff_exists {X Y : PresentableObj.{w, u}} {Δ : SimplexCategoryᵒᵖ}
    {s : (sHom X.carrier Y.carrier).obj Δ} :
    s ∈ (PresentableObj.mappingSpace X Y).obj Δ ↔
      s ∈ (core (sHom X.carrier Y.carrier)).obj Δ ∧
        ∃ v : ⦋0⦌ ⟶ Δ.unop, PreservesSmallColimits.{w}
          ((homEquiv' X.carrier Y.carrier).symm ((sHom X.carrier Y.carrier).map v.op s)) :=
  ⟨fun h => ⟨h.1, SimplexCategory.const _ _ 0, h.2 _⟩,
    fun ⟨hs, _, hv⟩ => mem_mappingSpace_of_mem_core hs hv⟩

/-- The mapping spaces of `PrL` are Kan complexes. -/
theorem kanComplex_mappingSpace (X Y : PresentableObj.{w, u}) :
    KanComplex (PresentableObj.mappingSpace X Y : SSet.{u}) := by
  have := kanComplex_core_of_innerHorns (sHom X.carrier Y.carrier)
  rw [KanComplex.iff]
  intro n i f hf
  let ι : (PresentableObj.mappingSpace X Y : SSet.{u}) ⟶
      (core (sHom X.carrier Y.carrier) : SSet.{u}) :=
    Subcomplex.homOfLE inf_le_left
  obtain ⟨φ, hφ'⟩ := KanComplex.hornFilling (hf.desc ≫ ι)
  have hφ : ∀ j hj, stdSimplex.δ j ≫ φ = f j hj ≫ ι := fun j hj => by
    rw [← horn.ι_ι i j hj, Category.assoc, ← hφ', horn.IsCompatible.ι_desc_assoc]
  obtain ⟨j, hj⟩ := exists_ne i
  let s := SSet.yonedaEquiv φ
  let v : ⦋0⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.const ⦋0⦌ ⦋n⦌ 0 ≫ SimplexCategory.δ j
  have hs : (core (sHom X.carrier Y.carrier) : SSet.{u}).map (SimplexCategory.δ j).op s =
      ι.app _ (SSet.yonedaEquiv (f j hj)) := by
    rw [← SSet.yonedaEquiv_comp, ← hφ j hj]
    exact SSet.yonedaEquiv_naturality (SimplexCategory.δ j) φ
  have hmem : s.1 ∈ (PresentableObj.mappingSpace X Y).obj (op ⦋n + 1⦌) := by
    refine mem_mappingSpace_of_mem_core s.2 (v := v) ?_
    rw [op_comp, Functor.map_comp_apply]
    have hv := (SSet.yonedaEquiv (f j hj)).2.2 (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)
    have e : (sHom X.carrier Y.carrier).map (SimplexCategory.δ j).op s.1 =
        (SSet.yonedaEquiv (f j hj)).1 :=
      congrArg Subtype.val hs
    rw [e]
    exact hv
  refine ⟨SSet.yonedaEquiv.symm ⟨s.1, hmem⟩, fun k hk => ?_⟩
  have : Mono ι := mono_of_mono_fac (Subcomplex.homOfLE_ι _)
  rw [← cancel_mono ι, Category.assoc, ← hφ k hk]
  refine congrArg (stdSimplex.δ k ≫ ·) (SSet.yonedaEquiv.injective ?_)
  rw [SSet.yonedaEquiv_comp]
  exact congrArg (ι.app _) (Equiv.apply_symm_apply _ _)

/-- `PrL` is a quasicategory. -/
theorem quasicategory_prL : Quasicategory InfinityCat.PrL.{w, u} := by
  have : ∀ X Y : PresentableObj.{w, u}, KanComplex (sHom X Y) := kanComplex_mappingSpace
  exact CoherentNerve.quasicategory_simplicialNerve (C := PresentableObj.{w, u})

end FoundationalLemmas.PrL
