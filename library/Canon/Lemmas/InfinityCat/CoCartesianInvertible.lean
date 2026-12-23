import Canon.Lemmas.InfinityCat.CoCartesianThree
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.InvertibleEdge

/-!
# CoCartesian edges over degenerate edges are invertible

An edge of a fibre of an inner fibration that is coCartesian in the total space is invertible in
the fibre, so invertible in the total space (Lurie, *Higher topos theory*, Proposition 2.4.1.5).
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- An edge of a fibre that is coCartesian in the total space is coCartesian for the map of the
fibre to a point. -/
theorem IsCoCartesianEdge.fibre_terminal {s : S _⦋0⦌} {e : (fibre p s : SSet.{u}) _⦋1⦌}
    (he : IsCoCartesianEdge p e.1) :
    IsCoCartesianEdge (Limits.terminal.from (fibre p s : SSet.{u})) e := by
  intro n σ₀ τ _ hd
  obtain ⟨σ, hσ, hσp⟩ := he n (σ₀ ≫ (fibre p s).ι) (const s)
    (by rw [Category.assoc, fibre_ι_comp, comp_const, comp_const]) (congrArg Subtype.val hd)
  refine ⟨Subcomplex.lift σ (range_le_fibre p s _ hσp), ?_, Limits.terminal.hom_ext _ _⟩
  rw [← cancel_mono (fibre p s).ι, Category.assoc, Subcomplex.lift_ι, hσ]

/-- **An edge of a fibre that is coCartesian in the total space is invertible in the fibre.** -/
theorem IsCoCartesianEdge.invStruct_fibre [InnerFibration p] {s : S _⦋0⦌}
    {x y : (fibre p s : SSet.{u}) _⦋0⦌} (e : Edge x y) (he : IsCoCartesianEdge p e.edge.1) :
    Nonempty e.InvStruct := by
  have hc := he.fibre_terminal
  have hT : ∀ {d : SimplexCategoryᵒᵖ} (a b : (⊤_ SSet.{u}).obj d), a = b := fun {d} a b =>
    (SSet.yonedaEquiv (n := d.unop)).symm.injective (Limits.terminal.hom_ext _ _)
  obtain ⟨σ, h₂, h₁, -⟩ := hc.exists_two_simplex (Edge.id x).edge
    ((Edge.id x).src_eq.trans e.src_eq.symm)
    (SSet.yonedaEquiv (Limits.terminal.from Δ[2])) (hT _ _) (hT _ _)
  let g : Edge y x := Edge.mk ((fibre p s : SSet.{u}).δ 0 σ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).symm.trans
      ((congrArg ((fibre p s : SSet.{u}).δ 0) h₂).trans e.tgt_eq))
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).trans
      ((congrArg ((fibre p s : SSet.{u}).δ 0) h₁).trans (Edge.id x).tgt_eq))
  let c : Edge.CompStruct e g (Edge.id x) := Edge.CompStruct.mk σ h₂ rfl h₁
  let a := Edge.CompStruct.idComp e
  let b := Edge.CompStruct.compId e
  obtain ⟨ρ, hρ₁, hρ₂, hρ₃, -⟩ := hc.exists_three_simplex a.simplex b.simplex σ h₂
    (b.d₂.trans h₂.symm) (a.d₂.trans h₁.symm) (a.d₁.trans b.d₁.symm)
    (SSet.yonedaEquiv (Limits.terminal.from Δ[3])) (hT _ _) (hT _ _) (hT _ _)
  let d : Edge.CompStruct g e (Edge.id y) := Edge.CompStruct.mk ((fibre p s : SSet.{u}).δ 0 ρ)
    ((δ_comp_δ_apply (i := (0 : Fin 3)) (j := 2) (by decide) ρ).symm.trans
      (congrArg ((fibre p s : SSet.{u}).δ 0) hρ₃))
    ((δ_comp_δ_self_apply (i := (0 : Fin 3)) ρ).trans
      ((congrArg ((fibre p s : SSet.{u}).δ 0) hρ₁).trans a.d₀))
    ((δ_comp_δ_apply (i := (0 : Fin 3)) (j := 1) (by decide) ρ).symm.trans
      ((congrArg ((fibre p s : SSet.{u}).δ 0) hρ₂).trans b.d₀))
  exact ⟨{ inv := g, homInvId := c, invHomId := d }⟩

/-- An edge that is coCartesian over a degenerate edge is invertible. -/
theorem IsCoCartesianEdge.invStruct_of_degenerate [InnerFibration p] {e : X _⦋1⦌}
    (he : IsCoCartesianEdge p e) {s : S _⦋0⦌} (h : p.app _ e = S.σ 0 s) :
    Nonempty (Edge.mk' e).InvStruct := by
  have hmem : e ∈ (fibre p s).obj (op ⦋1⦌) :=
    (Subcomplex.mem_ofSimplex_obj_iff s _).2 ⟨SimplexCategory.σ 0, h.symm⟩
  let e' : (fibre p s : SSet.{u}) _⦋1⦌ := ⟨e, hmem⟩
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre (Edge.mk' e') he
  exact ⟨(I.map (fibre p s).ι).ofEq rfl⟩

end InfinityCat
