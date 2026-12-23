/-
Generators that span the homology on their windows.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.JoinedWindows
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Windows

/-!
# Generators that span the homology on their windows

Sets in a based manifold single out generators at every vertex, those with a point in each of the
sets.  A generator may span the homology of the subcomplex on them, for all orientations.  Moves
that join the families of windows at two vertices carry this property to a generator of the second
vertex, if there is no other one with a point in each set of the whole family.

## Main definitions

* `FurtherProofs.ContactClass.SpansWindows W n x`: the generator `x` spans the homology.

## Main results

* `FurtherProofs.ContactClass.JoinsWindows.comp`: a part of the windows.
* `FurtherProofs.ContactClass.JoinsWindows.spansWindows`: generators that span.
-/

open FarFloer.ContactIndependence FloerAnalysis HeegaardFloer OrderDual Set StatementNotions

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {s : X.SpinClass} {κ κ' : Type*}
  {n n' : FloerVertex X Flavour.hat s} {W W' : κ → Set X.carrier} {x : n.diagram.Generator}
  {x' : n'.diagram.Generator}

/-- The generator `x` lies in the structure of the vertex `n` and spans, for all orientations, the
homology of the subcomplex on the generators with a point in each of the sets `W k`. -/
def SpansWindows (W : κ → Set X.carrier) (n : FloerVertex X Flavour.hat s)
    (x : n.diagram.Generator) : Prop :=
  ∃ hx : x ∈ n.diagram.spinGenerators s, ∀ o : n.diagram.Orientations,
    Spans (orientedCount o n.path) (windows W n (toDual univ)) (hatChain ⟨x, hx⟩)

theorem windows_comp (W : κ → Set X.carrier) (n : FloerVertex X Flavour.hat s) (j : κ' → κ)
    (J : Set κ') : windows (W ∘ j) n (toDual J) = windows W n (toDual (j '' J)) := by
  refine Subset.antisymm (fun x hx => ?_) fun x hx k => hx ⟨j k, k, k.2, rfl⟩
  rintro ⟨_, k, hk, rfl⟩
  exact hx ⟨k, hk⟩

/-- Windows that are joined stay so for every part of the family. -/
theorem JoinsWindows.comp (h : JoinsWindows (windows W n) (windows W' n')) (j : κ' → κ) :
    JoinsWindows (windows (W ∘ j) n) (windows (W' ∘ j) n') := by
  rw [show windows (W ∘ j) n = _ from funext (windows_comp W n j),
    show windows (W' ∘ j) n' = _ from funext (windows_comp W' n' j)]
  exact h.comp_monotone (r := fun J => toDual (j '' ofDual J)) fun _ _ h => image_mono h

/-- **Joined windows.**  If `x` spans the homology on some of the windows, so does the only
generator at the second vertex that has a point in each window. -/
theorem JoinsWindows.spansWindows (h : JoinsWindows (windows W n) (windows W' n')) {j : κ' → κ}
    (hx : SpansWindows (W ∘ j) n x) (hxW : x ∈ meeting n.diagram W)
    (hW' : meeting n'.diagram W' ⊆ {x'}) : SpansWindows (W' ∘ j) n' x' := by
  obtain ⟨hxs, hx⟩ := hx
  have hij : toDual (univ : Set κ) ≤ toDual (j '' univ) := subset_univ _
  have key : ∀ o' : n'.diagram.Orientations, ∃ (o : n.diagram.Orientations)
      (e : n.diagram.integralHomology o n.path Flavour.hat (n.diagram.spinGenerators s) ≃ₗ[
        Polynomial ℤ] n'.diagram.integralHomology o' n'.path Flavour.hat
          (n'.diagram.spinGenerators s)), RestrictsTo (windows W n) (windows W' n') e := by
    intro o'
    obtain ⟨o, e, -, hT⟩ := h.2 o'
    exact ⟨o, e.symm, hT.symm⟩
  have hcyc : ∀ o, hatChain ⟨x, hxs⟩ ∈ cyclesOn (orientedCount o n.path)
      (windows W n (toDual univ)) := fun o =>
    ⟨Finsupp.single_mem_supported ℤ 1 fun k => hxW k, (hx o).mem.2⟩
  have hsub : ∀ y ∈ windows W' n' (toDual univ), y.1 = x' := fun y hy =>
    hW' fun k => hy ⟨k, trivial⟩
  have hsp : ∀ o, Spans (orientedCount o n.path) (windows W n (toDual (j '' univ)))
      (hatChain ⟨x, hxs⟩) := fun o => windows_comp W n j univ ▸ hx o
  have hnon : ∀ o', ∃ w ∈ cyclesOn (orientedCount o' n'.path) (windows W' n' (toDual univ)),
      w ≠ 0 ∧ ∃ y ∈ windows W' n' (toDual univ), y.1 = x' := fun o' => by
    obtain ⟨o, e, he⟩ := key o'
    obtain ⟨w, hw, hwj, -⟩ := he.exists_spans hij (hsp o) (hcyc o)
    have h0 : w ≠ 0 := fun h0 => one_ne_zero (hwj.eq_zero 1 (by simp [h0]))
    obtain ⟨p, hp⟩ := Finsupp.support_nonempty_iff.2 h0
    exact ⟨w, hw, h0, p.1, hw.1 hp, hsub p.1 (hw.1 hp)⟩
  obtain ⟨o'⟩ := n'.diagram.nonempty_orientations
  obtain ⟨-, -, -, y, hy, rfl⟩ := hnon o'
  refine ⟨y.2, fun o' => ?_⟩
  obtain ⟨o, e, he⟩ := key o'
  obtain ⟨w, hw, h0, -⟩ := hnon o'
  have hT' : windows W' n' (toDual univ) ⊆ {y} := fun z hz => Subtype.ext (hsub z hz)
  rw [windows_comp]
  refine he.spans_hatChain hij (hsp o) (hcyc o) hT' (cyclesOn_mono (monotone_windows W' n' hij)
    ⟨Finsupp.single_mem_supported ℤ 1 hy, ?_⟩)
  obtain ⟨k, rfl⟩ := exists_eq_smul_hatChain hw.1 hT'
  exact (smul_eq_zero.1 ((map_smul _ k _).symm.trans hw.2)).resolve_left fun hk =>
    h0 (by rw [hk, zero_smul])

end FurtherProofs.ContactClass

end
