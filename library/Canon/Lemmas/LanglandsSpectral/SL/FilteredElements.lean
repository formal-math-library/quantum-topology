import Canon.Lemmas.InfinityCat.CompactObjects.Components
import Canon.Lemmas.InfinityCat.CompactObjects.HomotopyCocone
import Canon.Lemmas.InfinityCat.ElementsOverCone
import Canon.Lemmas.InfinityCat.Filtered.DiscreteColimit
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.InfinityCat.NerveSlice
import Mathlib.CategoryTheory.EssentiallySmall
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Filtered colimits and elements

Let `r : S ⟶ N(B)` carry a cocone on a small filtered diagram to a colimit, and let `F` be a
set-valued functor on `B` whose elements over a filtered colimit are those of a stage, equal ones
being equal at a later stage.  Then the elements of `F` over `S` take the cocone to a colimit: a
colimit in a nerve is a colimit over the homotopy category of the diagram, which is filtered and
essentially small (Lurie, *Higher topos theory*, Proposition 5.3.3.3).

## Main results

* `LanglandsSpectral.exists_edge_elementsOverVertex`: edges of elements.
* `LanglandsSpectral.nonempty_isColimit_indexFunctor`: colimits over the homotopy category.
* `LanglandsSpectral.isColimitCocone_comp_nerveMap`: functors preserving filtered colimits.
* `LanglandsSpectral.isWeakEquivalence_start_nerveElements`: the criterion.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {B : Type (u + 1)} [Category.{u} B] {S K : SSet.{u + 1}} (r : S ⟶ nerve B)
  (F : B ⥤ Type (u + 1))

/-- An edge of the base carries an element to its image. -/
theorem exists_edge_elementsOverVertex {s s' : S _⦋0⦌} (e : Edge s s')
    (a : F.obj (baseObject r s)) :
    ∃ E : Edge (elementsOverVertex r F s a) (elementsOverVertex r F s' (F.map (baseHom r e) a)),
      (nerveElements r F).hom.app _ E.edge = e.edge := by
  obtain ⟨y, ⟨hy, hy₀⟩, -⟩ := isDiscreteLeftFibration_nerveElements r F 1 e.edge
    (elementsOverVertex r F s a)
    ((hom_elementsOverVertex r F s a).trans ((vertexOf_zero_one _).trans e.src_eq).symm)
  obtain ⟨a', ha'⟩ := exists_eq_elementsOverVertex r F (vertexOf y (1 : Fin 2))
    ((vertexOf_app (nerveElements r F).hom y 1).symm.trans
      ((congrArg (vertexOf · (1 : Fin 2)) hy).trans ((vertexOf_edge_one _).trans e.tgt_eq)))
  obtain rfl := map_eq_of_elementsOver_edge r F e y hy hy₀ ha'
  exact ⟨Edge.mk y ((vertexOf_zero_one y).symm.trans hy₀) ((vertexOf_edge_one y).symm.trans ha'),
    hy⟩

/-- The element at the end of an edge is the image of the one at its start. -/
theorem map_eq_of_edge_elementsOverVertex {s s' : S _⦋0⦌} (e : Edge s s')
    {a : F.obj (baseObject r s)} {a' : F.obj (baseObject r s')}
    (E : Edge (elementsOverVertex r F s a) (elementsOverVertex r F s' a'))
    (hE : (nerveElements r F).hom.app _ E.edge = e.edge) : F.map (baseHom r e) a = a' :=
  map_eq_of_elementsOver_edge r F e E.edge hE ((vertexOf_zero_one _).trans E.src_eq)
    ((vertexOf_edge_one _).trans E.tgt_eq)

/-- The homotopy category of a small quasicategory is essentially small. -/
theorem essentiallySmall_homotopyCategory [SSet.Quasicategory K] [∀ n, Small.{u} (K.obj n)] :
    EssentiallySmall.{u} ((truncation 2).obj K).HomotopyCategory := by
  have : Small.{u} ((truncation 2).obj K).HomotopyCategory :=
    small_of_surjective (f := fun v : K _⦋0⦌ => HomotopyCategory.mk (V := (truncation 2).obj K) v)
      HomotopyCategory.mk_surjective
  have : LocallySmall.{u} ((truncation 2).obj K).HomotopyCategory := ⟨fun i j => by
    obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective i
    obtain ⟨w, rfl⟩ := HomotopyCategory.mk_surjective j
    have : Small.{u} (Edge (X := K) v w) :=
      small_of_injective (f := fun e : Edge (X := K) v w => e.edge) fun e e' he => Edge.ext he
    exact small_of_surjective
      (f := fun e : Edge (X := K) v w => HomotopyCategory.homMk e.toTruncated)
      TwoCells.exists_homMk_eq⟩
  exact essentiallySmall_of_small_of_locallySmall _

/-- **A colimit in a nerve is a colimit over the homotopy category of the diagram.** -/
theorem nonempty_isColimit_indexFunctor (p : K ⟶ nerve B) {h : K ⊗ Δ[1] ⟶ nerve B} {a : B}
    (hp : ι₀ ≫ h = p) (hh : InfinityCat.IsColimitCocone h (nerveEquiv.symm a))
    {α : ∀ v : K _⦋0⦌, nerveEquiv (p.app _ v) ⟶ a}
    (hα : ∀ v, h.app _ ((K.σ 0 v, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) :
      (K ⊗ Δ[1]) _⦋1⦌) = ComposableArrows.mk₁ (α v)) :
    ∃ d : Cocone (indexFunctor p), ∃ _ : d.pt = a, Nonempty (IsColimit d) ∧
      ∀ v, d.ι.app (HomotopyCategory.mk v) ≍ α v := by
  obtain ⟨a', α', ha, hα', hcomp⟩ := exists_legs_of_cocone.{u, u + 1} h hp _ hh.1
  obtain rfl : a = a' := nerveEquiv.symm.injective ha
  obtain rfl : α = α' := funext fun v => mk₁_injective ((hα v).symm.trans (hα' v))
  have U := (isColimitCocone_nerve_iff_of_legs.{u, u + 1} h hp hh.1 hα).1 hh
  let d : Cocone (indexFunctor p) :=
    { pt := a
      ι := HomotopyCategory.mkNatTrans (fun v => α v) fun v w e =>
        ((congrArg (· ≫ α w) (indexFunctor_map p (Edge.ofTruncated e))).trans
          (hcomp (Edge.ofTruncated e))).trans (Category.comp_id _).symm }
  have hcone : ∀ (s : Cocone (indexFunctor p)) {v w : K _⦋0⦌} (e : Edge v w),
      nerve.homEquiv (e.map p) ≫ s.ι.app (HomotopyCategory.mk w) =
        s.ι.app (HomotopyCategory.mk v) := fun s v w e =>
    (congrArg (· ≫ s.ι.app (HomotopyCategory.mk w)) (indexFunctor_map p e).symm).trans (s.w _)
  exact ⟨d, rfl, ⟨
    { desc := fun s => (U s.pt (fun v => s.ι.app (HomotopyCategory.mk v)) (hcone s)).choose
      fac := fun s j => by
        obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective j
        exact (U s.pt _ (hcone s)).choose_spec.1 v
      uniq := fun s m hm => (U s.pt _ (hcone s)).choose_spec.2 m fun v =>
        hm (HomotopyCategory.mk v) }⟩, fun v => HEq.rfl⟩

/-- The homotopy category of a filtered quasicategory is filtered. -/
theorem isFiltered_homotopyCategory {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (hK : SSet.IsCardinalFiltered.{u} κ K) :
    IsFiltered ((truncation 2).obj K).HomotopyCategory :=
  have := isFilteredOrEmpty_homotopyCategory (K := K) (show
    SSet.IsCardinalFiltered.{u} Cardinal.aleph0 K from
    ⟨hK.1, fun A q hA => hK.2 A q (hA.trans_le (Cardinal.lift_le.2 hκ))⟩)
  { nonempty := (hK.nonempty_vertex hκ).map HomotopyCategory.mk }

/-- **A functor that preserves filtered colimits preserves them in the nerves.** -/
theorem isColimitCocone_comp_nerveMap [∀ n, Small.{u} (K.obj n)] {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hK : SSet.IsCardinalFiltered.{u} κ K) {B' : Type (u + 1)}
    [Category.{u} B'] (Φ : B ⥤ B')
    (hΦ : ∀ (J : Type u) [SmallCategory J] [IsFiltered J] (G : J ⥤ B) (d : Cocone G),
      IsColimit d → Nonempty (IsColimit (Φ.mapCocone d)))
    {h : K ⊗ Δ[1] ⟶ nerve B} {x : (nerve B) _⦋0⦌} (hh : InfinityCat.IsColimitCocone h x) :
    InfinityCat.IsColimitCocone (h ≫ nerveMap Φ) ((nerveMap Φ).app _ x) := by
  have := hK.1
  have := isFiltered_homotopyCategory hκ hK
  have := essentiallySmall_homotopyCategory (K := K)
  let ε := equivSmallModel.{u} ((truncation 2).obj K).HomotopyCategory
  have := IsFiltered.of_equivalence ε
  obtain ⟨a, α, rfl, hl, -⟩ := exists_legs_of_cocone.{u, u + 1} h (p := ι₀ ≫ h) rfl x hh.1
  obtain ⟨⟨a₀, ι⟩, rfl, ⟨hd⟩, hdα⟩ := nonempty_isColimit_indexFunctor (ι₀ ≫ h) rfl hh hl
  obtain ⟨hd'⟩ := hΦ _ _ _ (hd.whiskerEquivalence ε.symm)
  have hd'' : IsColimit (Φ.mapCocone (Cocone.mk a₀ ι)) :=
    IsColimit.ofWhiskerEquivalence ε.symm hd'
  have hv : (nerveMap Φ).app (op ⦋0⦌) (nerveEquiv.symm a₀) = nerveEquiv.symm (Φ.obj a₀) :=
    nerveEquiv.injective rfl
  have hx' : ι₁ ≫ h ≫ nerveMap Φ = const (nerveEquiv.symm (Φ.obj a₀)) :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ nerveMap Φ) hh.1)).trans
      ((const_comp _ _).trans (congrArg const hv))
  rw [hv]
  refine (isColimitCocone_nerve_iff_of_legs.{u, u + 1} (p := (ι₀ ≫ h) ≫ nerveMap Φ)
    (h ≫ nerveMap Φ) (Category.assoc _ _ _).symm hx' (α := fun v => Φ.map (α v))
    (fun v => (congrArg ((nerveMap Φ).app _) (hl v)).trans (nerveMap_app_mk₁ Φ (α v)))).2 ?_
  intro b β hβ
  let β' : ∀ v : K _⦋0⦌, (indexFunctor (ι₀ ≫ h) ⋙ Φ).obj (HomotopyCategory.mk v) ⟶ b := β
  let t : Cocone (indexFunctor (ι₀ ≫ h) ⋙ Φ) :=
    { pt := b
      ι := HomotopyCategory.mkNatTrans β' fun v w e =>
        ((congrArg (fun φ => Φ.map φ ≫ β' w) (indexFunctor_map _ (Edge.ofTruncated e))).trans
          ((congrArg (· ≫ β w) (homEquiv_map_comp_nerveMap.{u, u + 1} _ _ _)).symm.trans
            (hβ (Edge.ofTruncated e)))).trans (Category.comp_id _).symm }
  have hι : ∀ v, ι.app (HomotopyCategory.mk v) = α v := fun v => eq_of_heq (hdα v)
  refine ⟨hd''.desc t, fun v => ?_, fun f hf => hd''.uniq t f fun j => ?_⟩
  · exact (congrArg (fun φ => Φ.map φ ≫ hd''.desc t) (hι v)).symm.trans
      (hd''.fac t (HomotopyCategory.mk v))
  · obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective j
    exact (congrArg (fun φ => Φ.map φ ≫ f) (hι v)).trans (hf v)

variable {J : Type (u + 1)} [Category.{u + 1} J] [IsFiltered J] [EssentiallySmall.{u} J]

/-- **Finitely many elements with one image in a filtered colimit become equal at a stage.** -/
theorem exists_stage_forall_map_eq {G : J ⥤ B} {d : Cocone G} (hd : IsColimit d)
    (hF : ∀ (J : Type u) [SmallCategory J] [IsFiltered J] (G : J ⥤ B) (d : Cocone G),
      IsColimit d → (∀ a : F.obj d.pt, ∃ (j : J) (b : F.obj (G.obj j)), F.map (d.ι.app j) b = a) ∧
        ∀ (j : J) (b b' : F.obj (G.obj j)), F.map (d.ι.app j) b = F.map (d.ι.app j) b' →
          ∃ (j' : J) (f : j ⟶ j'), F.map (G.map f) b = F.map (G.map f) b')
    (a : F.obj d.pt) (i : J) {N : Set (F.obj (G.obj i))} (hN : N.Finite)
    (hNa : ∀ b ∈ N, F.map (d.ι.app i) b = a) :
    ∃ (j : J) (f : i ⟶ j) (c : F.obj (G.obj j)),
      F.map (d.ι.app j) c = a ∧ ∀ b ∈ N, F.map (G.map f) b = c := by
  let ε := equivSmallModel.{u} J
  have := IsFiltered.of_equivalence ε
  obtain ⟨hs, he⟩ := hF _ _ _ (hd.whiskerEquivalence ε.symm)
  have hw : ∀ {l m : J} (g : l ⟶ m) (c : F.obj (G.obj l)),
      F.map (d.ι.app m) (F.map (G.map g) c) = F.map (d.ι.app l) c := fun g c => by
    rw [← ConcreteCategory.comp_apply, ← F.map_comp, d.w]
  have he' : ∀ (l : J) (b b' : F.obj (G.obj l)),
      F.map (d.ι.app l) b = F.map (d.ι.app l) b' →
        ∃ (j : J) (f : l ⟶ j), F.map (G.map f) b = F.map (G.map f) b' := by
    intro l b b' hb
    obtain ⟨j, f, hf⟩ := he (ε.functor.obj l) (F.map (G.map (ε.unit.app l)) b)
      (F.map (G.map (ε.unit.app l)) b')
      (((hw (ε.unit.app l) b).trans hb).trans (hw (ε.unit.app l) b').symm)
    refine ⟨_, ε.unit.app l ≫ ε.inverse.map f, ?_⟩
    rw [G.map_comp, F.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    exact hf
  induction N, hN using Set.Finite.induction_on with
  | empty =>
    obtain ⟨m, c, hc⟩ := hs a
    exact ⟨_, IsFiltered.leftToMax i (ε.inverse.obj m),
      F.map (G.map (IsFiltered.rightToMax i (ε.inverse.obj m))) c,
      (hw (IsFiltered.rightToMax i (ε.inverse.obj m)) c).trans hc,
      fun b hb => hb.elim⟩
  | @insert b₀ N' _ _ IH =>
    obtain ⟨j, f, c, hc, hfc⟩ := IH fun b hb => hNa b (Set.mem_insert_of_mem _ hb)
    obtain ⟨j', g, hg⟩ := he' j (F.map (G.map f) b₀) c
      (((hw f b₀).trans (hNa b₀ (Set.mem_insert _ _))).trans hc.symm)
    refine ⟨j', f ≫ g, F.map (G.map g) c, (hw g c).trans hc, fun b hb => ?_⟩
    rw [G.map_comp, F.map_comp, ConcreteCategory.comp_apply]
    rcases Set.mem_insert_iff.1 hb with rfl | hb
    · exact hg
    · exact congrArg (F.map (G.map g)) (hfc b hb)

omit [Category.{u + 1} J] [IsFiltered J] [EssentiallySmall.{u} J] in
/-- **The elements of a finitary functor take filtered colimits to colimits.** -/
theorem isWeakEquivalence_start_nerveElements [∀ n, Small.{u} (K.obj n)] {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hK : SSet.IsCardinalFiltered.{u} κ K) {h : K ⊗ Δ[1] ⟶ S}
    {x : S _⦋0⦌} (hx : ι₁ ≫ h = const x) (hh : InfinityCat.IsColimitCocone (h ≫ r) (r.app _ x))
    (hF : ∀ (J : Type u) [SmallCategory J] [IsFiltered J] (G : J ⥤ B) (d : Cocone G),
      IsColimit d → (∀ a : F.obj d.pt, ∃ (j : J) (b : F.obj (G.obj j)), F.map (d.ι.app j) b = a) ∧
        ∀ (j : J) (b b' : F.obj (G.obj j)), F.map (d.ι.app j) b = F.map (d.ι.app j) b' →
          ∃ (j' : J) (f : j ⟶ j'), F.map (G.map f) b = F.map (G.map f) b') :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (nerveElements r F).hom
      (snd (Δ[0] : SSet.{u + 1}) K ▷ Δ[1] ≫ h)) ι₀) := by
  have := hK.1
  have := isFiltered_homotopyCategory hκ hK
  have := essentiallySmall_homotopyCategory (K := K)
  -- the diagram in `B` and its cocone
  let leg : ∀ v : K _⦋0⦌, Edge ((ι₀ ≫ h).app _ v) x := fun v =>
    Edge.mk (homotopyEdge h v).edge (homotopyEdge h v).src_eq
      ((homotopyEdge h v).tgt_eq.trans ((ConcreteCategory.congr_hom
        (NatTrans.congr_app hx _) v).trans (SSet.const_app_vertex _ _)))
  obtain ⟨⟨a₀, ι⟩, rfl, ⟨hd⟩, hdα⟩ := nonempty_isColimit_indexFunctor (ι₀ ≫ h ≫ r)
    (h := h ≫ r) (a := baseObject r x) (α := fun v => baseHom r (leg v)) rfl
    ((Equiv.symm_apply_apply nerveEquiv (r.app _ x)).symm ▸ hh)
    (fun v => ((mk₁_homEquiv_map.{u, u + 1} r (leg v)).trans rfl).symm)
  refine Eventual.isWeakEquivalence_start_of_discrete
    (isDiscreteLeftFibration_nerveElements r F) (leftFibrations_elementsOver r F) hx
    (fun A _ s => hK.exists_homotopy_const hκ A s) fun y hy v M hM hgM => ?_
  obtain ⟨a, rfl⟩ := exists_eq_elementsOverVertex r F y hy
  -- the finitely many origins become equal at a stage
  have hα : ∀ v, ι.app (HomotopyCategory.mk v) = baseHom r (leg v) := fun v => eq_of_heq (hdα v)
  obtain ⟨j, f, c, hc, hfc⟩ := exists_stage_forall_map_eq F hd hF a (HomotopyCategory.mk v)
    (N := elementsOverVertex r F ((ι₀ ≫ h).app _ v) ⁻¹' M)
    (hM.preimage (elementsOverVertex_injective r F _).injOn) (fun b hb => by
      obtain ⟨E, hE⟩ := hgM _ hb
      exact (congrArg (fun φ => F.map φ b) (hα v)).trans
        (map_eq_of_edge_elementsOverVertex r F (leg v) E hE))
  obtain ⟨w, rfl⟩ := HomotopyCategory.mk_surjective j
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  replace hc := (congrArg (fun φ => F.map φ c) (hα w)).symm.trans hc
  refine ⟨w, e, elementsOverVertex r F _ c, hc ▸ exists_edge_elementsOverVertex r F (leg w) c,
    fun g hg => ?_⟩
  obtain ⟨E, hE⟩ := hgM g hg
  obtain ⟨b, rfl⟩ := exists_eq_elementsOverVertex r F (s := (ι₀ ≫ h).app _ v) g (by
    rw [← E.src_eq, δ_naturality_apply, hE]
    exact (homotopyEdge h v).src_eq)
  have hb := (congrArg (fun φ => F.map φ b) (indexFunctor_map (ι₀ ≫ h ≫ r) e)).symm.trans (hfc b hg)
  exact hb ▸ exists_edge_elementsOverVertex r F (e.map (ι₀ ≫ h)) b

end LanglandsSpectral

end
