import Canon.Lemmas.GroupTheory.TreeAction.Fold
import Canon.Lemmas.GroupTheory.TreeAction.Refine
import Canon.Lemmas.GroupTheory.TreeSpelling.SimpleGraphTree

/-!
# One-relator quotients of groups acting on trees do not split

A group acts freely on the edges of a tree with finitely generated locally indicable vertex
stabilisers, and `r` fixes no vertex. If `r`, with the elements of a peripheral set, is elliptic in
no such action unless the whole group is, then the quotient by `r` has no action with free orbits
of edges and elliptic peripheral elements but the trivial ones: the group fixes a vertex in each
tree on which only the normal closure of `r` keeps an edge and `r` moves nothing.

This is the algebraic core of the handle addition lemma, after Przytycki: the Freiheitssatz makes
the vertex stabilisers inject, and a fold finishes.

## Main results

* `TreeAction.IsFreeOnEdges.isLocallyIndicable`
* `TreeAction.IsFreeOnEdges.stabilizer_inf_normalClosure`
* `TreeAction.IsFreeOnEdges.exists_smul_eq_of_oneRelator`
-/

open MulAction SimpleGraph TreeSpelling

universe u v

namespace TreeAction

namespace IsFreeOnEdges

variable {G : Type u} [Group G] {V : Type v} [MulAction G V] {T : SimpleGraph V}
  (hT : IsFreeOnEdges G T)
include hT

/-- No element exchanges the ends of an edge. -/
theorem smul_ne_of_smul_eq (g : G) (a b : V) (hab : T.Adj a b) (ha : g • a = b) : g • b ≠ a :=
  fun hb => hab.ne <| by
    have hg : g = 1 := hT.eq_one hab (by rw [ha, hb, Sym2.eq_swap])
    rwa [hg, one_smul] at ha

/-- An element fixing both ends of an edge is trivial. -/
theorem eq_one_of_smul_eq (g : G) (a b : V) (hab : T.Adj a b) (ha : g • a = a) (hb : g • b = b) :
    g = 1 :=
  hT.eq_one hab (by rw [ha, hb])

/-- Local indicability passes from the vertex stabilisers to the group. -/
theorem isLocallyIndicable (hloc : ∀ v : V, IsLocallyIndicable (stabilizer G v)) :
    IsLocallyIndicable G :=
  isLocallyIndicable_of_isTree T hT.isTree hT.adj hT.smul_ne_of_smul_eq hT.eq_one_of_smul_eq hloc

/-- The Freiheitssatz for a tree with free edges. -/
theorem stabilizer_inf_normalClosure (hloc : ∀ v : V, IsLocallyIndicable (stabilizer G v)) {r : G}
    (hr : ∀ v : V, r • v ≠ v) (v : V) :
    stabilizer G v ⊓ Subgroup.normalClosure ({r} : Set G) = ⊥ :=
  stabilizer_inf_normalClosure_of_isTree T hT.isTree hT.adj hT.smul_ne_of_smul_eq
    hT.eq_one_of_smul_eq hloc hr v

end IsFreeOnEdges

variable {G : Type u} [Group G]

/-- A trivial group is locally indicable. -/
theorem isLocallyIndicable_bot : IsLocallyIndicable (⊥ : Subgroup G) :=
  fun H _ hH => absurd (Subsingleton.elim H ⊥) hH

/-- A peripherally indecomposable one-relator quotient does not split. -/
theorem IsFreeOnEdges.exists_smul_eq_of_oneRelator {V W : Type u} [MulAction G V] [MulAction G W]
    {T : SimpleGraph V} {T' : SimpleGraph W} (hT : IsFreeOnEdges G T) (R : List (V × V))
    (hR : ∀ ⦃x y⦄, T.Adj x y → ∃ p ∈ R, ∃ g : G, s(g • p.1, g • p.2) = s(x, y))
    (hfg : ∀ v : V, (stabilizer G v).FG) (hloc : ∀ v : V, IsLocallyIndicable (stabilizer G v))
    {r : G} (hr : ∀ v : V, r • v ≠ v) (Per : Set G) (hPer : ∀ g ∈ Per, ∃ v : V, g • v = v)
    (hT' : T'.IsTree) (hadj' : ∀ (g : G) ⦃x y⦄, T'.Adj x y → T'.Adj (g • x) (g • y))
    (hrW : ∀ w : W, r • w = w)
    (hedge' : ∀ ⦃g : G⦄ ⦃x y⦄, T'.Adj x y → s(g • x, g • y) = s(x, y) →
      g ∈ Subgroup.normalClosure ({r} : Set G))
    (hPer' : ∀ g ∈ Per, ∃ w : W, g • w = w)
    (hbind : ∀ (Y : Type u) [MulAction G Y] (S : SimpleGraph Y), IsFreeOnEdges G S →
      (∀ g ∈ Per, ∃ y : Y, g • y = y) → ∀ y : Y, r • y = y → ∃ z : Y, ∀ g : G, g • z = z) :
    ∃ w : W, ∀ g : G, g • w = w := by
  set N := Subgroup.normalClosure ({r} : Set G)
  have hNW : ∀ n ∈ N, ∀ w : W, n • w = w := fun n hn w => by
    have h : N ≤ (toPermHom G W).ker := Subgroup.normalClosure_le_normal
      (Set.singleton_subset_iff.2 (Equiv.ext hrW))
    exact Equiv.ext_iff.1 (MonoidHom.mem_ker.1 (h hn)) w
  obtain ⟨U, _, S, R₂, π₁, π₂, hS, hπ₁, hπ₂, hR₂, hfix⟩ := hT.exists_refinement R hR hfg hT' hadj'
    hedge' fun v => hT.stabilizer_inf_normalClosure hloc hr v
  have hle : ∀ z : U, stabilizer G z ≤ stabilizer G (π₁ z) := fun z g hg => by
    rw [mem_stabilizer_iff, ← hπ₁, mem_stabilizer_iff.1 hg]
  have hP : ∀ z : U, IsLocallyIndicable (stabilizer G z) := fun z =>
    (hloc (π₁ z)).of_injective (Subgroup.inclusion (hle z)) (Subgroup.inclusion_injective (hle z))
  refine exists_smul_eq_of_forall_inf_eq_bot (G := G) (W := W) (T' := T') (N := N) (r := r)
    (fun A : Subgroup G => IsLocallyIndicable A) (V := U) (T := S)
    (Subgroup.subset_normalClosure rfl) isLocallyIndicable_bot ?_ ?_ ?_ hS hP R₂ hR₂ hT' hadj'
    hNW hedge' π₂ hπ₂
  · intro A Y _ SY hSY hY
    exact hSY.isLocallyIndicable fun y => (hY y).of_injective
      ((stabilizer A y).equivMapOfInjective A.subtype A.subtype_injective).toMonoidHom
      ((stabilizer A y).equivMapOfInjective A.subtype A.subtype_injective).injective
  · exact fun Y _ SY hSY hY hrY y => hSY.stabilizer_inf_normalClosure hY hrY y
  · intro Y _ SY hSY σ hσ y hy
    refine hbind Y SY hSY (fun g hg => ?_) y hy
    obtain ⟨v, hv⟩ := hPer g hg
    obtain ⟨w, hw⟩ := hPer' g hg
    obtain ⟨z, hz⟩ := hfix g v w hv hw
    exact ⟨σ z, by rw [← hσ, hz]⟩

end TreeAction
