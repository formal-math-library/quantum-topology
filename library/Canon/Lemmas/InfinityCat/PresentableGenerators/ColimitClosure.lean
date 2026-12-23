import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.ColimitFamilyUnique
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp
import Canon.Lemmas.InfinityCat.PresentableGenerators.Shapes
import Canon.Lemmas.InfinityCat.PresentableLimits.FinalVertex
import Canon.Lemmas.IntegralTransform.BaseChange.Colimits
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Small sets of objects closed under colimits of diagrams with fewer than `κ` cells

In a quasicategory with small fillers and small colimits a small set of objects with a property
stable under colimits of diagrams with fewer than `κ` cells lies in a small set with the property
that contains a colimit of each such diagram in it.  Diagrams with values at a stage deform into
its small model, so a small set of colimits suffices at each stage, and `κ` stages suffice.

## Main results

* `InfinityCat.exists_isColimitCocone_of_relHomotopic`: a colimit vertex serves homotopic
  diagrams.
* `InfinityCat.exists_small_colimitClosed`: the small closed set.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open MapEdge (cls mapVertex)

variable {K C : SSet.{u}}

/-- A homotopy relative to all vertices is an invertible transformation. -/
theorem isInvertibleTransformation_of_relative [Quasicategory C] (A : K.Subcomplex)
    (hA : ∀ k : K _⦋0⦌, k ∈ A.obj (op ⦋0⦌)) {f : K ⟶ C} (H : K ⊗ Δ[1] ⟶ C)
    (hH : A.ι ▷ Δ[1] ≫ H = fst _ _ ≫ A.ι ≫ f) : IsInvertibleTransformation H := fun k => by
  have hk : CartesianMonoidalCategory.lift (SSet.const k) (𝟙 Δ[1]) ≫ H =
      SSet.const (f.app _ k) := by
    ext d t
    exact (congrArg (fun ψ : (A : SSet.{u}) ⊗ Δ[1] ⟶ C =>
      ψ.app d ((SSet.const (⟨k, hA k⟩ : (A : SSet.{u}) _⦋0⦌) : Δ[1] ⟶ _).app d t, t)) hH).trans
      (NatTrans.naturality_apply f _ k)
  exact isInvertibleEdge_of_edge_eq (f := Edge.id (f.app _ k))
    (((congrArg SSet.yonedaEquiv hk).trans (SSet.yonedaEquiv_const_one _)).symm)
    (isInvertibleEdge_id _)

/-- A colimit vertex of one diagram is one of every diagram homotopic to it relative to all
vertices. -/
theorem exists_isColimitCocone_of_relHomotopic [Quasicategory C] (hK : HasColimitsOfShape K C)
    {A : K.Subcomplex} (hA : ∀ k : K _⦋0⦌, k ∈ A.obj (op ⦋0⦌)) {p q : K ⟶ C}
    (hpq : RelHomotopic A p q) {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hh : IsColimitCocone h x)
    (hq : ι₀ ≫ h = q) : ∃ c : K ⊗ Δ[1] ⟶ C, ι₀ ≫ c = p ∧ IsColimitCocone c x := by
  obtain ⟨H, H₀, H₁, hH⟩ := hpq
  have := MapEdge.isIso_cls H H₀ H₁ (isInvertibleTransformation_of_relative A hA H hH)
  obtain ⟨h', x', h'₀, hh'⟩ := hK p
  obtain ⟨i⟩ := hh'.nonempty_iso_of_isIso hh h'₀ hq (asIso (cls H H₀ H₁))
  obtain ⟨a, ha⟩ := TwoCells.exists_homMk_eq i.hom
  have haI : IsInvertibleEdge a := by
    obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk a (by rw [ha]; infer_instance)
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  obtain ⟨c, hc₀, hc₁, hc⟩ :=
    MapEdge.exists_cls_eq (cls h' h'₀ hh'.choose ≫ constCls K a)
  exact ⟨c, hc₀, hh'.of_cls_comp_constCls_eq h'₀ hh'.choose hc₀ hc₁ a haI hc.symm⟩

/-- The maps from a simplicial set with fewer than `κ` nondegenerate simplices to one with small
sets of simplices form a small type. -/
theorem small_hom_of_hasCardinalLT {κ : Cardinal.{w}}
    (hK : HasCardinalLT (Σ n, K.nonDegenerate n) κ) (h : ∀ d, Small.{w} (C.obj d)) :
    Small.{w} (K ⟶ C) := by
  have := hK.small
  have := fun s : Σ n, K.nonDegenerate n => h (op ⦋s.1⦌)
  exact small_of_injective (f := fun (σ : K ⟶ C) (s : Σ n, K.nonDegenerate n) => σ.app _ s.2.1)
    fun f g hfg => hom_ext_of_nonDegenerate fun s =>
      congrFun hfg ⟨s.dim, s.simplex, s.nonDegenerate⟩

/-- **Small colimit closed sets.** -/
theorem exists_small_colimitClosed [Quasicategory C] {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (hfill : HasSmallFillers.{w} C)
    (hcolim : ∀ K : SSet.{u}, (∀ d, Small.{w} (K.obj d)) → HasColimitsOfShape K C)
    (P : Set (C _⦋0⦌)) (hP : ∀ (N : SSet.{u}), HasCardinalLT (Σ n, N.nonDegenerate n) κ →
      ∀ (h : N ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), IsColimitCocone h x →
        (∀ k, (ι₀ ≫ h).app _ k ∈ P) → x ∈ P)
    (G₀ : Set (C _⦋0⦌)) [Small.{w} G₀] (hG₀ : G₀ ⊆ P) :
    ∃ S : Set (C _⦋0⦌), Small.{w} S ∧ G₀ ⊆ S ∧ S ⊆ P ∧
      ∀ (N : SSet.{u}), HasCardinalLT (Σ n, N.nonDegenerate n) κ →
        ∀ p : N ⟶ C, (∀ k, p.app _ k ∈ S) →
          ∃ (h : N ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), ι₀ ≫ h = p ∧ IsColimitCocone h x ∧ x ∈ S := by
  obtain ⟨ι, T, hT, hTiso⟩ := exists_small_shapes.{w, u} κ
  choose c a hc₀ hc using fun i => hcolim (T i) (small_obj_of_hasCardinalLT (hT i))
  -- one step: colimits of the shapes in the small model
  let Stage := {S : Set (C _⦋0⦌) // Small.{w} S ∧ S ⊆ P}
  have hstep : ∀ S : Stage, ∃ S' : Stage, ∀ (N : SSet.{u}),
      HasCardinalLT (Σ n, N.nonDegenerate n) κ → ∀ p : N ⟶ C, (∀ k, p.app _ k ∈ S.1) →
        ∃ (h : N ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), ι₀ ≫ h = p ∧ IsColimitCocone h x ∧ x ∈ S'.1 := by
    rintro ⟨S, hS, hSP⟩
    obtain ⟨J, hJ, hJS, hmodel⟩ := hfill.exists_smallModel_of_vertices S
    have := fun i => small_hom_of_hasCardinalLT (C := (J : SSet.{u})) (hT i) hJ
    let apex : (Σ i, T i ⟶ (J : SSet.{u})) → C _⦋0⦌ := fun s => a s.1 (s.2 ≫ J.ι)
    have hapex : Set.range apex ⊆ P := by
      rintro _ ⟨⟨i, f⟩, rfl⟩
      refine hP _ (hT i) _ _ (hc i (f ≫ J.ι)) fun k => hSP ?_
      rw [hc₀]
      exact (hJS _).1 (f.app _ k).2
    refine ⟨⟨Set.range apex, small_range _, hapex⟩, fun N hN p hp => ?_⟩
    obtain ⟨g, hg, hrel⟩ := hmodel N (constantSimplices N) mem_constantSimplices p
      (range_constantSimplices_le _ _ fun k => (hJS _).2 (hp k))
    obtain ⟨i, ⟨e⟩⟩ := hTiso N hN
    let f : T i ⟶ (J : SSet.{u}) := e.inv ≫ Subcomplex.lift g hg
    obtain ⟨h, hh₀, hh⟩ := exists_isColimitCocone_of_relHomotopic
      (hcolim N (small_obj_of_hasCardinalLT hN)) mem_constantSimplices hrel
      ((hc i (f ≫ J.ι)).iso_comp e)
      (by rw [ι₀_comp_assoc, hc₀, Category.assoc, e.hom_inv_id_assoc, Subcomplex.lift_ι])
    exact ⟨h, _, hh₀, hh, ⟨i, f⟩, rfl⟩
  choose next hnext using hstep
  let I := κ.ord.ToType
  let union : ∀ i : I, (∀ j, j < i → Stage) → Stage := fun i S =>
    ⟨G₀ ∪ ⋃ j : Set.Iio i, (next (S j.1 j.2)).1, by
      have := fun j : Set.Iio i => (next (S j.1 j.2)).2.1
      have := small_iUnion.{w} fun j : Set.Iio i => (next (S j.1 j.2)).1
      exact small_union _ _, Set.union_subset hG₀ (Set.iUnion_subset fun j => (next _).2.2)⟩
  let stage : I → Stage := wellFounded_lt.fix union
  have hfix : ∀ i, (stage i).1 = G₀ ∪ ⋃ j : Set.Iio i, (next (stage j.1)).1 := fun i =>
    congrArg Subtype.val (wellFounded_lt.fix_eq union i)
  refine ⟨G₀ ∪ ⋃ i, (next (stage i)).1, ?_, Set.subset_union_left,
    Set.union_subset hG₀ (Set.iUnion_subset fun i => (next _).2.2), fun N hN p hp => ?_⟩
  · have := fun i => (next (stage i)).2.1
    have := small_iUnion.{w} fun i => (next (stage i)).1
    exact small_union _ _
  have := Fact.mk hκ
  have := Cardinal.noMaxOrder hκ.aleph0_le
  have : Nonempty I := Ordinal.nonempty_toType_iff.2 fun h => hκ.pos.ne' (Cardinal.ord_eq_zero.1 h)
  have hmem : ∀ k : N _⦋0⦌, ∃ i : I, p.app _ k ∈ G₀ ∪ (next (stage i)).1 := fun k => by
    obtain h | h := hp k
    · exact ⟨Classical.arbitrary I, Or.inl h⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h
      exact ⟨i, Or.inr hi⟩
  choose i hi using hmem
  have hN₀ : HasCardinalLT (N _⦋0⦌) κ := hN.of_injective
    (fun k => ⟨0, k, by simp⟩) fun k k' h => congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
  let m := IsCardinalFiltered.max i hN₀
  obtain ⟨l, hl⟩ := exists_gt m
  obtain ⟨h, x, h₀, hh, hx⟩ := hnext (stage l) N hN p fun k => by
    rw [hfix]
    obtain h | h := hi k
    · exact Or.inl h
    · exact Or.inr (Set.mem_iUnion.2
        ⟨⟨i k, (leOfHom (IsCardinalFiltered.toMax i hN₀ k)).trans_lt hl⟩, h⟩)
  exact ⟨h, x, h₀, hh, Or.inr (Set.mem_iUnion.2 ⟨l, hx⟩)⟩

end InfinityCat
