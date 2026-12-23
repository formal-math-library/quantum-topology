import Canon.Jacobi.MarkedOpenDiagram

/-!
# The order of the legs of a marked open diagram

A marked open diagram stands for a series of open Jacobi diagrams, whose legs are listed in some
order.  The class of such a diagram in the space of open diagrams is the same for all lists.

## Main results

* `Jacobi.MarkedOpenDiagram.of_eq_term`: the order of the legs does not matter.
-/

namespace Jacobi.MarkedOpenDiagram

variable {k : Type*} [CommRing k] (M : MarkedOpenDiagram k)

/-- The term of a marked open diagram with `n e` legs along each edge `e` is the class of every open
diagram whose graph is that of `M` with these legs attached, in whichever order its legs are
listed. -/
theorem of_eq_term {n : M.E → ℕ} (h : M.HasLegs n) (D : TangleDiagram Unit)
    (f : D.V ≃ (M.attach n h).V) (g : D.L ≃ (M.attach n h).L)
    (hD : M.attachGraph n =
      D.graph.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g)) :
    TangleSpace.of k (fun _ : Unit => SiteKind.asterisk) D = M.term n := by
  rw [term, dif_pos h, eq_comm, ← sub_eq_zero, TangleSpace.of, TangleSpace.of, ← map_sub]
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (.inl (.inl (.inl (.inl
    ⟨D, M.attach n h, ⟨f, g, hD, fun s => ?_⟩, rfl⟩)))))
  refine (List.perm_ext_iff_of_nodup ((M.attach n h).legs_nodup s)
    ((D.legs_nodup s).map g.injective)).2 fun l => iff_of_true ?_ ?_
  · obtain ⟨t, ht⟩ := (M.attach n h).legs_cover l
    exact ht
  · obtain ⟨t, ht⟩ := D.legs_cover (g.symm l)
    exact List.mem_map.2 ⟨_, ht, g.apply_symm_apply l⟩

end Jacobi.MarkedOpenDiagram
