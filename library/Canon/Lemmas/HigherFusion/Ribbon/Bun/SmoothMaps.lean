import Canon.Lemmas.HigherFusion.Ribbon.Bun.Basic

/-!
# Smooth maps of open parts of spaces over the simplex

A smooth map of an open part of a space over the simplex and one of an open part of its target have
a composite, on the points of the first part that go to the second.

## Main results

* `HigherFusion.SmoothSpace.IsSmoothMap.isOpen_inter_preimage`: the composite is defined on an open
  set.
* `HigherFusion.SmoothSpace.IsSmoothMap.comp_inter`: it is smooth.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.SmoothSpace

variable {P : ParameterSpace} {n : ℕ} {X Y Z : SmoothSpace P n} {O O' : Set (P.Places n)}
  {f g : P.Places n → Place}

/-- The restriction of a smooth map to a smaller set is smooth. -/
theorem restrict_mem_smooth {j : Fin (n + 1)} {k : ℕ} {c : Plot P j k} (hc : c ∈ X.smooth j k)
    {S : Set (Fin k → ℝ)} (hS : S ⊆ c.domain) :
    ⟨S, c.base, c.place, c.contDiffOn.mono hS⟩ ∈ X.smooth j k :=
  X.mem_smooth j k _ fun _ _ => ⟨c, hc, eventually_mem_nhdsWithin.mono fun _ hw =>
    ⟨hS hw, rfl, rfl⟩⟩

/-- The points of an open part that a smooth map takes to an open set are an open set. -/
theorem IsSmoothMap.isOpen_inter_preimage (hf : (X.inter O).IsSmoothMap Y f) (hO : X.IsOpen O)
    (hO' : Y.IsOpen O') : X.IsOpen (O ∩ {x | (x.1, f x) ∈ O'}) := by
  intro j k c hc v hv h
  have hV := hO j k c hc v hv h.1
  have H := hO' j k _ (hf.map_mem j k _ ⟨restrict_mem_smooth hc
    (inter_subset_left (t := {w | c.point w ∈ O})), fun w hw => hw.2⟩) v ⟨hv, h.1⟩ h.2
  exact hV.and ((nhdsWithin_inter_of_mem' hV).symm.le H)

open Classical in
/-- The composite of two maps of places, on the set `S`. -/
def compOn (S : Set (P.Places n)) (f g : P.Places n → Place) (x : P.Places n) : Place :=
  if x ∈ S then g (x.1, f x) else default

/-- The composite on the set. -/
theorem compOn_of_mem {S : Set (P.Places n)} {x : P.Places n} (hx : x ∈ S) :
    compOn S f g x = g (x.1, f x) :=
  if_pos hx

/-- **The composite of smooth maps** of open parts of spaces. -/
theorem IsSmoothMap.comp_inter (hf : (X.inter O).IsSmoothMap Y f)
    (hg : (Y.inter O').IsSmoothMap Z g) : (X.inter (O ∩ {x | (x.1, f x) ∈ O'})).IsSmoothMap Z
      (compOn (X.space ∩ (O ∩ {x | (x.1, f x) ∈ O'})) f g) := by
  have h (x) (hx : x ∈ X.space ∩ (O ∩ {x | (x.1, f x) ∈ O'})) :=
    (compOn_of_mem (f := f) (g := g) hx).symm
  refine ⟨fun x hx => if_neg hx, fun x hx => ?_, fun x hx => ?_, fun j k c hc => ?_⟩
  · exact h x hx ▸ hg.mapsTo _ ⟨hf.mapsTo x ⟨hx.1, hx.2.1⟩, hx.2.2⟩
  · exact h x ⟨X.wall_subset hx.1, hx.2⟩ ▸
      hg.mapsTo_wall _ ⟨hf.mapsTo_wall x ⟨hx.1, hx.2.1⟩, hx.2.2⟩
  · exact Z.mem_smooth j k _ fun _ _ =>
      ⟨_, hg.map_mem j k _ ⟨hf.map_mem j k c ⟨hc.1, fun w hw => (hc.2 w hw).1⟩,
        fun w hw => (hc.2 w hw).2⟩, eventually_mem_nhdsWithin.mono fun w hw =>
          ⟨hw, rfl, h _ ⟨X.mem_space j k c hc.1 w hw, hc.2 w hw⟩⟩⟩

end HigherFusion.SmoothSpace

end
