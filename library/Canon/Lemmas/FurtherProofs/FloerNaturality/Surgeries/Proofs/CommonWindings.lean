/-
Windings that die in two handlebodies.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.BodySurgeries

/-!
# Windings that die in two handlebodies

The windings that die in two handlebodies with the same boundary may come from those that die in a
third or in a fourth handlebody, too.  So it is when the four have a handle more, over which a
circle or a dual circle bounds.

## Main definitions

* `FurtherProofs.FloerNaturality.Body.CommonFrom`: where common windings come from.

## Main results

* `FurtherProofs.FloerNaturality.Cut.commonFrom_addDual`: with one more handle.
-/

open Set Canon

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface}

namespace Body

/-- Windings that die in `V` and in `X` are sums of two such windings, of which one dies in `Y` and
the other one in `Z`. -/
def CommonFrom (V X Y Z : Body F) : Prop :=
  V.windings ⊓ X.windings ≤
    V.windings ⊓ X.windings ⊓ Y.windings ⊔ V.windings ⊓ X.windings ⊓ Z.windings

variable {V X Y Z : Body F}

/-- Windings that die in `V` and in `X` die in `Z`. -/
theorem CommonFrom.of_le (h : V.windings ⊓ X.windings ≤ Z.windings) : V.CommonFrom X Y Z :=
  le_sup_of_le_right (le_inf le_rfl h)

/-- Windings that two handlebodies have in common are carried along. -/
theorem inf_windings_map_le (h : V.windings ⊓ X.windings ≤ Y.windings) (g : Diffeo F F') :
    windings (V.map g.loops) ⊓ windings (X.map g.loops) ≤ windings (Y.map g.loops) := by
  rintro L ⟨hV, hX⟩
  obtain ⟨L₀, h₀, rfl⟩ := mem_windings_map.1 hV
  obtain ⟨L₁, h₁, e⟩ := mem_windings_map.1 hX
  obtain rfl := (LinearMap.cancel_right g.pullback_surjective).1 e
  exact mem_windings_map.2 ⟨L₁, h ⟨h₀, h₁⟩, rfl⟩

/-- Diffeomorphisms carry the sources of common windings along. -/
theorem CommonFrom.map (h : V.CommonFrom X Y Z) (g : Diffeo F F') :
    CommonFrom (V.map g.loops) (X.map g.loops) (Y.map g.loops) (Z.map g.loops) := by
  rintro L ⟨hV, hX⟩
  obtain ⟨L₀, h₀, rfl⟩ := mem_windings_map.1 hV
  obtain ⟨L₁, h₁, e⟩ := mem_windings_map.1 hX
  obtain rfl := (LinearMap.cancel_right g.pullback_surjective).1 e
  obtain ⟨A, hA, B, hB, rfl⟩ := Submodule.mem_sup.1 (h ⟨h₀, h₁⟩)
  have mem {V : Body F} {A} (hA : A ∈ V.windings) : A ∘ₗ g.pullback ∈ windings (V.map g.loops) :=
    mem_windings_map.2 ⟨A, hA, rfl⟩
  rw [LinearMap.add_comp]
  exact Submodule.add_mem_sup ⟨⟨mem hA.1.1, mem hA.1.2⟩, mem hA.2⟩
    ⟨⟨mem hB.1.1, mem hB.1.2⟩, mem hB.2⟩

end Body

/-- The windings that die over a handle on the circle of a cut and over one on a dual circle. -/
theorem Cut.inf_windings_addDual_le {K : Cut F} (e : K.Dual) (V X : Body K.base) :
    (K.addCut V).windings ⊓ (K.addDual e X).windings ≤
      (K.addCut X).windings ⊓ (K.addDual e V).windings := by
  rintro L ⟨hV, hX⟩
  obtain ⟨L₀, h₀, h⟩ := Cut.mem_windings_addCut.1 hV
  obtain ⟨h₁, h'⟩ := h.of_mem_addDual hX
  exact ⟨Cut.mem_windings_addCut.2 ⟨L₀, h₁, h⟩, h'.mem_addDual h₀⟩

/-- **Common windings with one more handle**, over which a dual circle bounds in three of the
handlebodies. -/
theorem Cut.commonFrom_addDual {K : Cut F} (e : K.Dual) (V X Z : Body K.base) :
    (K.addDual e V).CommonFrom (K.addDual e X) (K.addCut V) (K.addDual e Z) := by
  rintro L ⟨hV, hX⟩
  obtain ⟨L₀, h₀, L₁, h₁, m, rfl⟩ := mem_windings_addDual.1 hV
  have he (W : Body K.base) := Submodule.smul_mem _ m (bounds_add (some e) W).degree_mem
  have hX₁ := (add_mem_cancel_right (he X)).1 hX
  exact Submodule.add_mem_sup ⟨⟨h₁.mem_addDual h₀, hX₁⟩,
    mem_windings_addCut.2 ⟨L₀, h₀, h₁.mono subset_union_left⟩⟩ ⟨⟨he V, he X⟩, he Z⟩

end FurtherProofs.FloerNaturality

end
