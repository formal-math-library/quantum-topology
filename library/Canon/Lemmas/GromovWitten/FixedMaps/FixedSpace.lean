/-
The space of fixed maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.GluedTopology
import Canon.Lemmas.GromovWitten.FixedMaps.Renumbering

/-!
# The space of fixed maps

The stable maps to the sphere that the circle fixes form a space.  It is covered by the products of
the moduli spaces of the curves at the vertices of their graphs, and has the finest topology for
which the gluing maps are continuous.  These maps are open, and the space is Hausdorff.

## Main definitions

* `GromovWitten.FixedMaps.NumberedGraph`: the numbered graphs with their marked points.
* `GromovWitten.FixedMaps.FixedSpace`: the space of fixed maps.
* `GromovWitten.FixedMaps.NumberedGraph.glue`: the gluing maps.

## Main results

* `GromovWitten.FixedMaps.NumberedGraph.isOpenMap_glue`
-/

open Function Set Topology GromovWitten.TorusKnotBrane StableMappingClass.Moduli
open scoped OnePoint

noncomputable section

namespace GromovWitten.FixedMaps

open StableNodalCurve (Moduli)

variable {g d h n a b e : ℕ}

/-- The first `h` marked points of an assembled map lie over `0`. -/
theorem IsAssembly.toFun_mark {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
    {N : Fin a ⊕ Fin b → ℕ} {C : ∀ v, StableNodalCurve (Γ.genus v) (N v)}
    {f : StableMap g (h + n) d} {i : ∀ v, (C v).carrier → f.curve.carrier}
    {j : Fin e → OnePoint ℂ → f.curve.carrier} (hA : IsAssembly Γ m C f i j) (y : Fin (h + n)) :
    f.toFun (f.curve.mark y) = endPoint (slotVertex Γ m (.inr y)).isRight := by
  by_cases hv : IsPoint Γ m (slotVertex Γ m (.inr y))
  · obtain ⟨s, hs⟩ := hA.exists_slotVertex_eq hv
    rw [hA.mark_cover y s hs.symm (hs ▸ hv), hA.toFun_cover_eq_iff, ← hs, isRight_slotVertex]
  · obtain ⟨x, hx, hy⟩ := exists_getElem?_slots (Γ := Γ) (m := m) (.inr y)
    rw [hA.length_slots _ hv] at hx
    rw [hA.mark_curve _ ⟨x, hx⟩ y hv hy, (hA.curve _ hv).2.2]

/-- A numbered graph of degree `d` has at most `d` covers, and at most one vertex more than these. -/
theorem card_le_of_fixedGraph (Γ : FixedGraph g d h a b e) : e ≤ d ∧ a + b ≤ e + 1 := by
  constructor
  · calc e = ∑ _ : Fin e, 1 := by simp
      _ ≤ ∑ i, (Γ.degree i : ℕ) := Finset.sum_le_sum fun i _ => Γ.degree_pos i
      _ = d := Γ.degree_sum
  · have h := Γ.connected.card_vert_le_card_edgeSet_add_one
    have hs : (incidenceGraph Γ.ends).edgeSet ⊆ range fun i =>
        s(Sum.inl (Γ.ends i).1, Sum.inr (Γ.ends i).2) := fun z hz => by
      induction z with
      | _ u v =>
        obtain ⟨-, ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1
          ((SimpleGraph.mem_edgeSet _).1 hz)
        exacts [⟨i, rfl⟩, ⟨i, Sym2.eq_swap⟩]
    have h' := (Nat.card_mono (finite_range _) hs).trans (Finite.card_range_le _)
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin] at h h'
    omega

/-- A **numbered graph** of fixed maps of genus `g` and degree `d` with `n` marked points on its
vertices, and `h` more on those over `0`. -/
structure NumberedGraph (g h n d : ℕ) where
  /-- The number of vertices over `0`. -/
  {a : ℕ}
  /-- The number of vertices over `∞`. -/
  {b : ℕ}
  /-- The number of covers. -/
  {e : ℕ}
  /-- The graph. -/
  graph : FixedGraph g d h a b e
  /-- The vertices at which the marked points lie. -/
  mark : Fin n → Fin a ⊕ Fin b
  exists_slot : ∀ v, IsPoint graph mark v → ∃ s, slotVertex graph mark (.inl s) = v

/-- There are finitely many numbered graphs. -/
instance : Finite (NumberedGraph g h n d) := by
  refine .of_surjective (fun p : Σ (e : Fin (d + 1)) (a b : Fin (d + 2)),
    {p : FixedGraph g d h a b e × (Fin n → Fin a ⊕ Fin b) //
      ∀ v, IsPoint p.1 p.2 v → ∃ s, slotVertex p.1 p.2 (.inl s) = v} =>
    ⟨p.2.2.2.1.1, p.2.2.2.1.2, p.2.2.2.2⟩) fun ⟨Γ, m, hpt⟩ => ?_
  have := card_le_of_fixedGraph Γ
  exact ⟨⟨⟨_, by omega⟩, ⟨_, by omega⟩, ⟨_, by omega⟩, ⟨(Γ, m), hpt⟩⟩, rfl⟩

/-- The **space of fixed maps**: the isomorphism classes of the stable maps that the circle fixes
and whose first `h` marked points lie over `0`. -/
def FixedSpace (g h n d : ℕ) : Type 1 :=
  {x : fixedLocus g (h + n) d // ∃ f : StableMap g (h + n) d, f.toModuli = x ∧
    ∀ i : Fin h, f.toFun (f.curve.mark (i.castAdd n)) = ((0 : ℂ) : OnePoint ℂ)}

namespace NumberedGraph

variable (Γ Γ' : NumberedGraph g h n d)

/-- The curves at the vertices, up to isomorphism. -/
abbrev Space : Type 1 :=
  ∀ v, Moduli (Γ.graph.genus v) (numPoints Γ.graph Γ.mark v)

/-- The **gluing map** of a numbered graph. -/
def glue (x : Γ.Space) : FixedSpace g h n d :=
  ⟨glueMap Γ.exists_slot x, by
    obtain ⟨f, i, j, hA⟩ := exists_isAssembly (N := numPoints Γ.graph Γ.mark)
      (fun _ hv => (if_neg hv).symm) Γ.exists_slot fun v => (x v).out
    refine ⟨f, ?_, fun k => (hA.toFun_mark _).trans (by simp [slotVertex, endPoint])⟩
    rw [← glueMap_mk Γ.exists_slot hA]
    exact congrArg (fun x => (glueMap Γ.exists_slot x : StableMap.Moduli g (h + n) d))
      (funext fun v => Quot.out_eq _)⟩

variable {Γ Γ'}

/-- Two families of curves are glued to the same map exactly when one of finitely many
homeomorphisms carries one to the other. -/
theorem exists_finite_glue_eq_iff (Γ Γ' : NumberedGraph g h n d) :
    ∃ S : Set (Γ.Space ≃ₜ Γ'.Space), S.Finite ∧
      ∀ x x', Γ.glue x = Γ'.glue x' ↔ ∃ F ∈ S, F x = x' := by
  obtain ⟨Γ, m, hpt⟩ := Γ
  obtain ⟨Γ', m', hpt'⟩ := Γ'
  rename_i a b e a' b' e'
  by_cases hab : a = a' ∧ b = b' ∧ e = e'
  · obtain ⟨rfl, rfl, rfl⟩ := hab
    refine ⟨range fun ρ : {ρ // IsRenumbering ρ Γ m Γ' m'} => ρ.2.homeomorph, finite_range _,
      fun x x' => Subtype.ext_iff.trans ((glueMap_eq_iff hpt hpt').trans ?_)⟩
    simp
  · exact ⟨∅, finite_empty, fun x x' => iff_of_false (fun hx => hab (eq_of_glueMap_eq
      (hpt := hpt) (hpt' := hpt')
      (Subtype.ext_iff.1 hx))) (by simp)⟩

end NumberedGraph

/-- The space of fixed maps has the finest topology for which the gluing maps are continuous. -/
instance : TopologicalSpace (FixedSpace g h n d) :=
  ⨆ Γ : NumberedGraph g h n d, .coinduced Γ.glue inferInstance

theorem isOpen_fixedSpace_iff {U : Set (FixedSpace g h n d)} :
    IsOpen U ↔ ∀ Γ : NumberedGraph g h n d, IsOpen (Γ.glue ⁻¹' U) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

namespace NumberedGraph

variable (Γ : NumberedGraph g h n d)

/-- The gluing maps are continuous. -/
theorem continuous_glue : Continuous Γ.glue :=
  continuous_def.2 fun _ hU => isOpen_fixedSpace_iff.1 hU Γ

/-- The gluing maps are open. -/
theorem isOpenMap_glue : IsOpenMap Γ.glue := by
  choose S hS h using exists_finite_glue_eq_iff (g := g) (h := h) (n := n) (d := d)
  exact isOpenMap_of_exists_homeomorph (fun _ => isOpen_fixedSpace_iff) h Γ

end NumberedGraph

end GromovWitten.FixedMaps
