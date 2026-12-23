import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.RelativelyInitial
import Canon.Lemmas.InfinityCat.Stable.InitialOverCalculus

/-!
# Invertible edges between initial vertices

Between two vertices that are initial over a map, every invertible edge of the base between their
images lifts to an invertible edge: the lifts of an edge and of its inverse compose to identities
by uniqueness.

## Main results

* `InfinityCat.IsInitialOver.isInvertibleEdge`: edges between initial vertices over invertible
  edges are invertible.
* `InfinityCat.IsInitialOver.exists_invertible_lift`: the lift.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {Z Y : SSet.{u}} {π : Z ⟶ Y}

/-- An edge of the base between the images of vertices that are initial over a map lifts. -/
theorem IsInitialOver.exists_edge {z z' : Z _⦋0⦌} (hz : IsInitialOver π z)
    (b : Edge (π.app _ z) (π.app _ z')) : ∃ E : Edge z z', π.app _ E.edge = b.edge := by
  obtain ⟨σ, h₀, h₁⟩ := exists_boundary_one (X := Z) z z'
  obtain ⟨l, hl, hlπ⟩ := hz 0 σ (SSet.yonedaEquiv.symm b.edge) (by
    refine ((boundary_ι_comp_eq_iff (σ ≫ π) _).2 fun i => ?_).symm
    rw [Equiv.apply_symm_apply, yonedaEquiv_zero, comp_app, ConcreteCategory.comp_apply,
      boundary_ι_app_vertex, comp_app, ConcreteCategory.comp_apply]
    fin_cases i
    · exact b.tgt_eq.trans (congrArg (π.app _) h₁).symm
    · exact b.src_eq.trans (congrArg (π.app _) h₀).symm) h₀
  refine ⟨Edge.mk (SSet.yonedaEquiv l) ?_ ?_, ?_⟩
  · rw [δ_one_yonedaEquiv, ← h₀, ← hl]
    rfl
  · rw [δ_zero_yonedaEquiv, ← h₁, ← hl]
    rfl
  · exact (SSet.yonedaEquiv_comp l π).symm.trans
      ((congrArg SSet.yonedaEquiv hlπ).trans (Equiv.apply_symm_apply _ _))

/-- An edge out of a vertex that is initial over a map has a right inverse over any given one. -/
theorem IsInitialOver.exists_right_inverse {z z' : Z _⦋0⦌} (hz : IsInitialOver π z)
    (hz' : IsInitialOver π z') (E : Edge z z') {c : Edge (π.app _ z') (π.app _ z)}
    (t : Edge.CompStruct (E.map π) c (Edge.id (π.app _ z))) :
    ∃ E' : Edge z' z, π.app _ E'.edge = c.edge ∧ Nonempty (Edge.CompStruct E E' (Edge.id z)) := by
  obtain ⟨E', hE'⟩ := hz'.exists_edge c
  obtain ⟨σ, hσ⟩ := boundary.exists_desc (X := Z) (n := 0)
    ![SSet.yonedaEquiv.symm E'.edge, SSet.yonedaEquiv.symm (Edge.id z).edge,
      SSet.yonedaEquiv.symm E.edge] (by
    intro j k hjk
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp]
    fin_cases j <;> fin_cases k <;> first
      | exact absurd hjk (by decide)
      | (simp; done)
      | (simp; exact (Edge.id z).tgt_eq.symm)
      | (simp; exact (Edge.id z).src_eq))
  have hface : ∀ i, SSet.yonedaEquiv (boundary.ι i ≫ σ) =
      ![E'.edge, (Edge.id z).edge, E.edge] i := fun i => by
    rw [hσ]
    fin_cases i <;> exact Equiv.apply_symm_apply _ _
  obtain ⟨l, hl, hlπ⟩ := hz 1 σ (SSet.yonedaEquiv.symm t.simplex) (by
    refine ((boundary_ι_comp_eq_iff _ _).2 fun i => ?_).symm
    rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, hface]
    fin_cases i
    · exact t.d₀.trans hE'.symm
    · exact t.d₁.trans (congrArg Edge.edge (Edge.map_id z π)).symm
    · exact t.d₂) (by
    have h := boundary_two_src σ 2
    rw [hface] at h
    exact h.symm.trans E.src_eq)
  have hd := (boundary_ι_comp_eq_iff σ l).1 hl
  exact ⟨E', hE', ⟨Edge.CompStruct.mk (SSet.yonedaEquiv l) ((hd 2).trans (hface 2))
    ((hd 0).trans (hface 0)) ((hd 1).trans (hface 1))⟩⟩

/-- An edge between vertices that are initial over a map is invertible when its image is. -/
theorem IsInitialOver.isInvertibleEdge [Quasicategory Z] {z z' : Z _⦋0⦌}
    (hz : IsInitialOver π z) (hz' : IsInitialOver π z') (E : Edge z z') (I : (E.map π).InvStruct) :
    Z.IsInvertibleEdge E.edge := by
  obtain ⟨E', hE', ⟨s⟩⟩ := hz.exists_right_inverse hz' E (c := I.inv) I.homInvId
  have hEb' : E'.map π = I.inv := Edge.ext hE'
  obtain ⟨E'', -, ⟨s'⟩⟩ := hz'.exists_right_inverse hz E' (c := E.map π) (hEb' ▸ I.invHomId)
  let f := Truncated.HomotopyCategory.homMk E.toTruncated
  let g := Truncated.HomotopyCategory.homMk E'.toTruncated
  let h := Truncated.HomotopyCategory.homMk E''.toTruncated
  have hfg : f ≫ g = 𝟙 _ := (Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated).trans
    (Truncated.HomotopyCategory.homMk_id _)
  have hgh : g ≫ h = 𝟙 _ := (Truncated.HomotopyCategory.homMk_comp_homMk s'.toTruncated).trans
    (Truncated.HomotopyCategory.homMk_id _)
  have : IsIso f := ⟨g, hfg, by
    rw [show f = h by rw [← Category.comp_id f, ← hgh, ← Category.assoc, hfg, Category.id_comp]]
    exact hgh⟩
  obtain ⟨J⟩ := nonempty_invStruct_of_isIso_homMk E this
  exact ⟨J.ofEq rfl⟩

/-- **An invertible edge of the base between the images of vertices that are initial over a map
lifts to an invertible edge.** -/
theorem IsInitialOver.exists_invertible_lift [Quasicategory Z] {z z' : Z _⦋0⦌}
    (hz : IsInitialOver π z) (hz' : IsInitialOver π z') (b : Edge (π.app _ z) (π.app _ z'))
    (I : b.InvStruct) :
    ∃ E : Edge z z', π.app _ E.edge = b.edge ∧ Z.IsInvertibleEdge E.edge := by
  obtain ⟨E, hE⟩ := hz.exists_edge b
  exact ⟨E, hE, hz.isInvertibleEdge hz' E ((Edge.ext hE : E.map π = b) ▸ I)⟩

end InfinityCat
