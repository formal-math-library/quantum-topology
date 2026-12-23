import Canon.Lemmas.BordismPresentation.StringNet.Cells.ChartDisc
import Canon.Lemmas.FurtherTheorems.AnnularNets.StackExists

/-!
# Nets on the annulus without legs

The nets without boundary points are the coloured graphs in the open annulus, so their space is the
string-net space of the open annulus.

## Main results

* `FurtherTheorems.AnnularNets.closedEquiv`: nets without legs as coloured graphs.
* `FurtherTheorems.AnnularNets.netSpaceEquiv`: the isomorphism with the string-net space.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets

universe w v u

/-- The empty family of boundary points. -/
instance {C : Type u} : EmptyCollection (CirclePoints C) :=
  ⟨⟨[], .nil, by simp⟩⟩

/-- The open annulus. -/
def openAnnulus : Set Cylinder :=
  {x | height x ∈ Ioo 0 1}

section Graphs

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]

/-- A net without legs lies in the open annulus. -/
theorem Net.exists_closed (N : Net (∅ : CirclePoints C) ∅) :
    ∃ G : ColouredGraph C orientation openAnnulus, G.toGraphData = N.toGraphData := by
  obtain ⟨G, hG⟩ := exists_graph_inter N.toColouredGraph (O := openAnnulus)
    (isOpen_Ioo.preimage continuous_snd) fun x hx => by
      rcases N.exists_of_mem_support hx with h | ⟨p, hp, -⟩ | ⟨p, hp, -⟩
      exacts [h, (List.not_mem_nil hp).elim, (List.not_mem_nil hp).elim]
  exact ⟨G.ofSubset inter_subset_right, hG⟩

/-- A graph in the open annulus is a net without legs. -/
theorem exists_net_closed (G : ColouredGraph C orientation openAnnulus) :
    ∃ N : Net (∅ : CirclePoints C) ∅, N.toGraphData = G.toGraphData := by
  have hc : Continuous height := continuous_snd
  obtain ⟨ε, hε, h⟩ := (isCompact_support G).exists_forall_le' (a := 0)
    (f := fun x => min (height x) (1 - height x)) (by fun_prop) fun x hx =>
      have hx := support_subset_part G hx
      lt_min hx.1 (sub_pos.2 hx.2)
  refine ⟨⟨G.ofSubset (subset_univ _), ε, hε, agreeOutside_of_support_subset (fun x hx => ?_)
    fun x hx => ?_⟩, rfl⟩
  · obtain ⟨h1, h2⟩ := le_min_iff.1 (h x hx)
    exact ⟨h1, by linarith⟩
  · obtain ⟨p, hp, -⟩ := exists_of_mem_support_segments hx
    exact (List.not_mem_nil hp).elim

/-- Nets with the same graph data are equal. -/
theorem Net.ext_toGraphData {V W : CirclePoints C} {N N' : Net V W}
    (h : N.toGraphData = N'.toGraphData) : N = N' := by
  obtain ⟨G, hG⟩ := N
  obtain ⟨G', hG'⟩ := N'
  obtain rfl := colouredGraph_ext h
  rfl

/-- The nets without legs as graphs in the open annulus. -/
noncomputable def closedEquiv :
    Net (∅ : CirclePoints C) ∅ ≃ ColouredGraph C orientation openAnnulus where
  toFun N := N.exists_closed.choose
  invFun G := (exists_net_closed G).choose
  left_inv N := Net.ext_toGraphData
    ((exists_net_closed N.exists_closed.choose).choose_spec.trans N.exists_closed.choose_spec)
  right_inv G := colouredGraph_ext
    ((exists_net_closed G).choose.exists_closed.choose_spec.trans (exists_net_closed G).choose_spec)

/-- A net and its graph have the same data. -/
theorem toGraphData_closedEquiv (N : Net (∅ : CirclePoints C) ∅) :
    (closedEquiv N).toGraphData = N.toGraphData :=
  N.exists_closed.choose_spec

end Graphs

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

/-- Null combinations of nets without legs are those of the graphs. -/
theorem isNullGraph_closedEquiv (c : Net (∅ : CirclePoints C) ∅ →₀ k) :
    IsNullGraph k C orientation openAnnulus (c.mapDomain closedEquiv) ↔ IsNullNet k c := by
  constructor
  · rintro ⟨n, a, G, L, h, y, hd, hv, ha, hy, hc⟩
    have hG : ∀ i, (closedEquiv.symm (G i)).toGraphData = (G i).toGraphData := fun i => by
      rw [← toGraphData_closedEquiv, Equiv.apply_symm_apply]
    refine ⟨n, a, fun i => closedEquiv.symm (G i), L, h, y, hd, fun i => hG i ▸ hv i,
      fun i j => hG i ▸ hG j ▸ ha i j, hy, ?_⟩
    apply Finsupp.mapDomain_injective closedEquiv.injective
    rw [hc, Finsupp.mapDomain_finsetSum]
    simp
  · rintro ⟨n, a, G, L, h, y, hd, hv, ha, hy, rfl⟩
    refine ⟨n, a, fun i => closedEquiv (G i), L, h, y, hd,
      fun i => toGraphData_closedEquiv (G i) ▸ hv i,
      fun i j => toGraphData_closedEquiv (G i) ▸ toGraphData_closedEquiv (G j) ▸ ha i j, hy, ?_⟩
    rw [Finsupp.mapDomain_finsetSum]
    simp

/-- **The space of nets without legs** is the string-net space of the open annulus. -/
noncomputable def netSpaceEquiv :
    NetHom k (∅ : CirclePoints C) ∅ ≃ₗ[k] NetSpace k C orientation openAnnulus :=
  Submodule.Quotient.equiv _ _ (Finsupp.domLCongr closedEquiv) (by
    have he : ∀ c : Net (∅ : CirclePoints C) ∅ →₀ k,
        Finsupp.domLCongr (R := k) closedEquiv c = c.mapDomain closedEquiv :=
      Finsupp.equivMapDomain_eq_mapDomain _
    refine (Submodule.map_span _ _).trans (congrArg _ (Set.ext fun x => ⟨?_, fun hx => ?_⟩))
    · rintro ⟨c, hc, rfl⟩
      exact (he c).symm ▸ (isNullGraph_closedEquiv k c).2 hc
    · refine ⟨(Finsupp.domLCongr (R := k) closedEquiv).symm x, ?_, LinearEquiv.apply_symm_apply _ _⟩
      refine (isNullGraph_closedEquiv k _).1 ?_
      rw [← he, LinearEquiv.apply_symm_apply]
      exact hx)

/-- A net goes to the class of its graph. -/
theorem netSpaceEquiv_mk (N : Net (∅ : CirclePoints C) ∅) :
    netSpaceEquiv k (NetHom.mk k N) =
      netClass k orientation (Finsupp.single (closedEquiv N) 1) :=
  congrArg (netClass k orientation) (Finsupp.domLCongr_single _ _ _)

end FurtherTheorems.AnnularNets
