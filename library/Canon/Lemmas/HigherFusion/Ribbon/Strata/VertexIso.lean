import Canon.Lemmas.HigherFusion.Ribbon.Strata.FibreIso

/-!
# Isomorphisms of bundles over the vertices of the simplex

An isomorphism of bundles over the simplex is over each vertex an isomorphism of the fibres.
Bundles over the point are just their fibres.

## Main definitions

* `HigherFusion.Region.BundleChain.vertexIso`: the isomorphisms of the fibres.

## Main results

* `HigherFusion.Region.BundleChain.ext_vertex`: isomorphisms of bundles over the point are those of
  the fibres.
-/

open CategoryTheory Set
open scoped ContDiff

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube IsSmooth)

variable {P : ParameterSpace} {q n : ℕ}

namespace BundleChain

variable (c : BundleChain P q n)

/-- An isomorphism of bundles, over the vertices. -/
theorem isFramedMap_vertex (a b : Fin (q + 1)) (j : Fin (n + 1)) :
    IsFramedMap ((c.bundle a).fibre j) ((c.bundle b).fibre j) ((c.bundle a).fibre j).space
      (fun x => c.iso a b j (x.1, x.2, 1)) fun x => c.isoFrame a b j (x.1, x.2, 1) := by
  have hg : IsSmooth (P := P) (Q := P.prod (cube j)) fun s => (s, 1) :=
    P.contDiff_vec_retract.prodMk contDiff_const
  have h := Map.isFramedMap_pull ⟨_, _, _, c.isFramedMap a b j⟩ hg
  have hU (a : Fin (q + 1)) : {x : P.Space | (x.1, x.2, 1) ∈ (c.bundle a).U j} =
      ((c.bundle a).fibre j).space := Set.ext fun x =>
    ⟨fun hx => ((c.bundle a).subset j _ hx).1, fun hx =>
      (c.bundle a).generic j (x.1, x.2, 1) hx fun _ => ⟨zero_lt_one, le_rfl⟩⟩
  have hR (a : Fin (q + 1)) : (resolved ((c.bundle a).fibre j) ((c.bundle a).U j)).pull
      (fun s : P.Point => ((s, 1) : (P.prod (cube j)).Point)) = (c.bundle a).fibre j :=
    Region.ext (inter_eq_left.2 (hU a).ge) rfl rfl
  rw [hR, hR] at h
  exact hU a ▸ h

/-- The point of a resolution over the vertex. -/
theorem vertex_mem (a : Fin (q + 1)) (j : Fin (n + 1)) {x : P.Space}
    (hx : x ∈ ((c.bundle a).fibre j).space) : (x.1, x.2, (1 : Fin j → ℝ)) ∈ (c.bundle a).U j :=
  (c.bundle a).generic j (x.1, x.2, 1) hx fun _ => ⟨zero_lt_one, le_rfl⟩

/-- The map of the fibres. -/
def vertexMap (a b : Fin (q + 1)) (j : Fin (n + 1)) : (c.bundle a).fibre j ⟶ (c.bundle b).fibre j :=
  ⟨_, _, _, c.isFramedMap_vertex a b j⟩

/-- The maps of the fibres compose. -/
theorem vertexMap_comp (a b d : Fin (q + 1)) (j : Fin (n + 1)) :
    c.vertexMap a b j ≫ c.vertexMap b d j = c.vertexMap a d j := by
  have hx : ∀ x ∈ ((c.bundle a).fibre j).space,
      x ∈ Map.compSet (c.vertexMap a b j) (c.vertexMap b d j) := fun x hx =>
    ⟨hx, (c.isFramedMap_vertex a b j).mapsTo x hx⟩
  refine Map.ext_of_mem (Set.ext fun x => ⟨fun h => h.1, hx x⟩) (fun x h => ?_) fun x h t => ?_
  · exact (Map.comp_ψ _ _ h).trans (c.trans a b d j _ (c.vertex_mem a j h.1)).1
  · exact (Map.comp_frame _ _ h t).trans ((c.trans a b d j _ (c.vertex_mem a j h.1)).2 t)

/-- The map of a fibre to itself. -/
theorem vertexMap_self (a : Fin (q + 1)) (j : Fin (n + 1)) : c.vertexMap a a j = 𝟙 _ := by
  refine Map.ext_of_mem rfl (fun x h => ?_) fun x h t => ?_
  · exact (c.refl a j _ (c.vertex_mem a j h)).1.trans (Map.id_ψ h).symm
  · exact ((c.refl a j _ (c.vertex_mem a j h)).2 t).trans (Map.id_frame h t).symm

/-- The isomorphisms of the fibres. -/
@[simps]
def vertexIso (a b : Fin (q + 1)) (j : Fin (n + 1)) :
    (c.bundle a).fibre j ≅ (c.bundle b).fibre j where
  hom := c.vertexMap a b j
  inv := c.vertexMap b a j
  hom_inv_id := (c.vertexMap_comp a b a j).trans (c.vertexMap_self a j)
  inv_hom_id := (c.vertexMap_comp b a b j).trans (c.vertexMap_self b j)

end BundleChain

/-- The cube over the only stratum of the point is a point. -/
theorem cube_zero_eq {j : Fin (0 + 1)} (u v : Fin j → ℝ) : u = v :=
  funext fun k => absurd (k.2.trans_le (Nat.lt_succ_iff.1 j.2)) (Nat.not_lt_zero _)

/-- Bundles over the point are their fibres. -/
theorem SimplexBundle.ext_fibre {b d : SimplexBundle P 0} (h : b.fibre = d.fibre) : b = d := by
  have hU (b : SimplexBundle P 0) (j : Fin 1) :
      b.U j = {x | (x.1, x.2.1) ∈ (b.fibre j).space} := Set.ext fun x =>
    ⟨fun hx => (b.subset j x hx).1, fun hx => b.generic j x hx fun k =>
      absurd (k.2.trans_le (Nat.lt_succ_iff.1 j.2)) (Nat.not_lt_zero _)⟩
  refine ext_of_mem h (funext fun j => by rw [hU, hU, h]) fun i j hij x hx _ => ?_
  obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
  have h₁ := b.refl i x hx
  have h₂ := d.refl i x (by rwa [hU, ← h, ← hU])
  exact ⟨h₁.1.trans h₂.1.symm, funext fun t => (h₁.2 t).trans (h₂.2 t).symm⟩

/-- Isomorphisms of bundles over the point are those of the fibres. -/
theorem BundleChain.ext_vertex {c d : BundleChain P q 0}
    (h : ∀ a, (c.bundle a).fibre = (d.bundle a).fibre)
    (h' : ∀ a b j, ∀ x ∈ ((c.bundle a).fibre j).space, c.iso a b j (x.1, x.2, 1) =
      d.iso a b j (x.1, x.2, 1) ∧ c.isoFrame a b j (x.1, x.2, 1) =
        d.isoFrame a b j (x.1, x.2, 1)) : c = d := by
  refine ext_of_mem (funext fun a => SimplexBundle.ext_fibre (h a)) fun a b j x hx => ?_
  have e : x = (x.1, x.2.1, 1) := Prod.ext rfl (Prod.ext rfl (cube_zero_eq _ _))
  rw [e]
  exact h' a b j (x.1, x.2.1) ((c.bundle a).subset j x hx).1

end HigherFusion.Region

end
