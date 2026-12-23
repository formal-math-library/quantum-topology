import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# Coproducts in a quasicategory detected in the homotopy category

Where the colimit of a discrete diagram exists, a cocone on it is a colimit cocone exactly when
its edges form a coproduct in the homotopy category.  A finite simplicial set of dimension less
than one is discrete on a finite set.

## Main results

* `InfinityCat.DiscreteDiagram.isColimitCocone_of_isColimit_cofan`: the criterion.
* `InfinityCat.DiscreteDiagram.exists_iso_sset_fin`: finite simplicial sets of dimension zero.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.DiscreteDiagram

open MapEdge (cls)

variable {S : Type u} {C : SSet.{u}} [Quasicategory C]

/-- A cocone on a discrete diagram with a colimit is a colimit cocone if its edges form a
coproduct in the homotopy category. -/
theorem isColimitCocone_of_isColimit_cofan {h : sset S ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌}
    (hh : IsColimitCocone h x) {c : sset S ⊗ Δ[1] ⟶ C} {z : C _⦋0⦌} (c₀ : ι₀ ≫ c = ι₀ ≫ h)
    (c₁ : ι₁ ≫ c = SSet.const z)
    (L : IsColimit (Cofan.mk (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) z)
      fun s : (sset S) _⦋0⦌ => Truncated.HomotopyCategory.homMk
        (edgeAt c s (a := (ι₀ ≫ h).app _ s) (b := z) (by rw [c₀])
          (by rw [c₁, SSet.const_app_vertex])).toTruncated)) :
    IsColimitCocone c z := by
  obtain ⟨v, hv⟩ := hh.exists_cls_comp_constCls_eq rfl hh.1 (cls c c₀ c₁)
  obtain ⟨L'⟩ := nonempty_isColimit_cofan hh
  have hev : ∀ s, edgeAt (constEdge (sset S) v) s
      (by rw [ι₀_constEdge, SSet.const_app_vertex]) (by rw [ι₁_constEdge, SSet.const_app_vertex]) =
        v := fun s => by
    refine SSet.Edge.ext ((congrArg SSet.yonedaEquiv ?_).trans
      (Equiv.apply_symm_apply SSet.yonedaEquiv v.edge))
    rw [constEdge, ← Category.assoc, lift_snd, Category.id_comp]
  have key : ∀ s : (sset S) _⦋0⦌, Truncated.HomotopyCategory.homMk (leg hh s).toTruncated ≫
      Truncated.HomotopyCategory.homMk v.toTruncated =
        Truncated.HomotopyCategory.homMk (edgeAt c s (a := (ι₀ ≫ h).app _ s) (b := z)
          (by rw [c₀]) (by rw [c₁, SSet.const_app_vertex])).toTruncated := fun s => by
    refine Eq.trans ?_ (homMk_edgeAt_comp (x := (ι₀ ≫ h).app _ s) (y := x) (z := z) hv s rfl
      (by rw [hh.1, SSet.const_app_vertex])
      (by rw [ι₀_constEdge, SSet.const_app_vertex]) (by rw [ι₁_constEdge, SSet.const_app_vertex])
      (by rw [c₀]) (by rw [c₁, SSet.const_app_vertex]))
    rw [hev]
  have hiso : IsIso (Truncated.HomotopyCategory.homMk v.toTruncated) :=
    Iso.isIso_hom ⟨Truncated.HomotopyCategory.homMk v.toTruncated,
      L.desc (Cofan.mk _ fun s => Truncated.HomotopyCategory.homMk (leg hh s).toTruncated),
      L'.hom_ext fun ⟨s⟩ => by
        refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (key s)).trans
          (L.fac _ ⟨s⟩))).trans (Category.comp_id _).symm,
      L.hom_ext fun ⟨s⟩ => by
        refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (L.fac _ ⟨s⟩)).trans
          (key s))).trans (Category.comp_id _).symm⟩
  obtain ⟨e, he⟩ := altSlice.exists_edge_of_cls_comp_constCls_eq rfl hh.1 c₀ c₁ v hv
  refine (hh.iff_isInvertibleEdge hh.1 c₀ c₁ e).2 ?_
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk v hiso
  exact isInvertibleEdge_of_edge_eq (f := v) he.symm ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

omit [Quasicategory C]

/-- In a simplicial set of dimension less than one every simplex is degenerate on a vertex. -/
theorem exists_eq_map_const {K : SSet.{u}} [K.HasDimensionLT 1] (n : ℕ) (x : K _⦋n⦌) :
    ∃ v : K _⦋0⦌, K.map ((⦋n⦌ : SimplexCategory).const ⦋0⦌ 0).op v = x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih, x with
    | 0, _, x =>
      exact ⟨x, by rw [show (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _,
        op_id, Functor.map_id_apply]⟩
    | n + 1, ih, x =>
      have h : x ∈ K.degenerate (n + 1) := by
        rw [K.degenerate_eq_univ_of_hasDimensionLT 1 (n + 1) (Nat.le_add_left 1 n)]
        trivial
      rw [mem_degenerate_iff] at h
      obtain ⟨m, hm, f, _, y, rfl⟩ := h
      obtain ⟨v, rfl⟩ := ih m hm y
      refine ⟨v, ?_⟩
      rw [← Functor.map_comp_apply, ← op_comp]
      rfl

/-- A finite simplicial set of dimension less than one is discrete on a finite set. -/
theorem exists_iso_sset_fin (K : SSet.{u}) [K.Finite] [K.HasDimensionLT 1] :
    ∃ n : ℕ, Nonempty (sset (ULift.{u} (Fin n)) ≅ K) := by
  obtain ⟨n, ⟨φ⟩⟩ := Finite.exists_equiv_fin (K _⦋0⦌)
  let f : sset (ULift.{u} (Fin n)) ⟶ K := hom fun i => φ.symm i.down
  have : ∀ d, IsIso (f.app d) := fun d => by
    obtain ⟨⟨m⟩⟩ := d
    refine (isIso_iff_bijective _).2 ⟨fun a b hab => ?_, fun x => ?_⟩
    · have key : ∀ a : ULift.{u} (Fin n),
          K.map ((⦋0⦌ : SimplexCategory).const ⦋m⦌ 0).op (f.app (op ⦋m⦌) a) = φ.symm a.down :=
        fun a => (NatTrans.naturality_apply f ((⦋0⦌ : SimplexCategory).const ⦋m⦌ 0).op a).symm.trans
          (hom_app_zero _ a)
      exact ULift.ext _ _ (φ.symm.injective ((key a).symm.trans
        ((congrArg _ hab).trans (key b))))
    · obtain ⟨v, rfl⟩ := exists_eq_map_const m x
      exact ⟨⟨φ v⟩, congrArg (K.map _) (φ.symm_apply_apply v)⟩
  have : IsIso f := NatIso.isIso_of_isIso_app f
  exact ⟨n, ⟨asIso f⟩⟩

end InfinityCat.DiscreteDiagram
