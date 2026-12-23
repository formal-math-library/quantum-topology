import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.MapStratum
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Straighten

/-!
# Maps to the last stratum of a constructible bundle slide to the last vertex

Let `b` be a constructible bundle over the `n`-simplex with given fibres.  A framed map from an open
part of the product of a family with the cube to the unzip of the last stratum of `b` slides to a
map that is the same over the whole cube, its value at the last vertex.

## Main definitions

* `HigherFusion.FibredBundle.constMap`: the maps that are the same over the whole cube.
* `HigherFusion.FibredBundle.cornerMap`: the value of a map at the last vertex.
* `HigherFusion.FibredBundle.slideMap`: the slide.

## Main results

* `HigherFusion.FibredBundle.slideMap_zero`, `HigherFusion.FibredBundle.slideMap_one`
-/

open Set

noncomputable section

namespace HigherFusion.FibredBundle

open FramedFamily (PartialMap)
open ParameterSpace (cube IsSmooth isSmooth_fst)
open Region (Progress toVertex isSmooth_toVertex toVertex_pos)

variable {P : ParameterSpace} {n : ℕ} {D : Fin (n + 1) → FramedFamily P} {b : FibredBundle D}
  {E : FramedFamily P}

/-- The unzips are stable under the motion towards the vertex. -/
theorem toVertex_mem (b : FibredBundle D) (κ : Progress P) {j : Fin (n + 1)}
    {x : (P.prod (cube j)).Points (D j).dim} (hx : x ∈ b.U j) :
    (x.1, toVertex κ.time x.2) ∈ b.U j := by
  obtain ⟨hD, hu⟩ := b.mem_cubeSpace hx
  by_cases hκ : κ.time x.2.1 = 0
  · have h : toVertex κ.time x.2 = x.2 :=
      Prod.ext rfl (funext fun k => by simp [toVertex, hκ])
    exact h.symm ▸ hx
  · exact b.generic j _ hD (toVertex_pos (fun s => (κ.mem s).1) (fun s => (κ.mem s).2) hu
      fun h => absurd h hκ)

/-- The frames of the unzips. -/
theorem frame_part (b : FibredBundle D) {j : Fin (n + 1)} {x : (P.prod (cube j)).Points (D j).dim}
    (hx : x ∈ b.U j) : ((D j).part (b.U j)).frame x = (D j).frame (x.1, x.2.1) :=
  indicator_of_mem hx ((D j).pull Prod.fst).frame

variable (hE : E.wall ⊆ E.space) (hD : (D (Fin.last n)).wall ⊆ (D (Fin.last n)).space)

/-- A map to the last stratum that has moved to its value at the last vertex. -/
def slideMap (g : b.LastMap E) (κ : Progress P) : b.LastMap E :=
  ((g.pull (fun _ h => hE h) (toVertex κ.time) (isSmooth_toVertex κ.isSmooth n)).cut
    (V := b.U (Fin.last n)) (fun _ h => hE h) (fun _ h => ⟨hD h.1, h.2⟩)
      (fun _ h => Region.toVertex_mem (fun s => (κ.mem s).1) (fun s => (κ.mem s).2) h)
        (by
          obtain ⟨O, hO, h⟩ := b.exists_isOpen (Fin.last n)
          exact ⟨O, hO, Set.ext fun x => ⟨fun hx =>
            ⟨(h.le hx).1, ⟨(b.mem_cubeSpace hx).1, b.toVertex_mem κ hx⟩, (b.mem_cubeSpace hx).2⟩,
              fun hx => h.ge ⟨hx.1, hx.2.1.1, hx.2.2⟩⟩⟩)).congr
    (fun _ h => hE h) rfl
    (Set.ext fun x => ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, b.toVertex_mem κ hx.2⟩, hx.2⟩⟩)
    (Set.ext fun x => ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx => ⟨⟨hx.1, b.toVertex_mem κ hx.2⟩, hx.2⟩⟩)
    fun _ hx => (indicator_of_mem hx.2 _).trans
      ((b.frame_part (b.toVertex_mem κ hx.2)).trans (b.frame_part hx.2).symm)

/-- The map to the last stratum that is the same over the whole cube. -/
def constMap (f : E.PartialMap (D (Fin.last n)) univ) : b.LastMap E :=
  (f.pull (R := P.prod (cube n)) hE Prod.fst isSmooth_fst).cut (fun _ h => hE h) (fun _ h => hD h)
    (fun _ _ => trivial) (b.exists_isOpen (Fin.last n))

/-- Everything over the last vertex belongs to the unzips. -/
theorem mem_vertex (b : FibredBundle D) {j : Fin (n + 1)} {x : P.Points (D j).dim}
    (hx : x ∈ (D j).space) : (x.1, x.2, 1) ∈ b.U j :=
  b.generic j _ hx fun _ => ⟨zero_lt_one, le_rfl⟩

/-- The value of a map to the last stratum at the last vertex. -/
def cornerMap (g : b.LastMap E) : E.PartialMap (D (Fin.last n)) univ :=
  (g.pull (R := P) (fun _ h => hE h) (fun s => (s, 1))
    (P.contDiff_vec_retract.prodMk contDiff_const)).congr hE
      (eq_univ_of_forall fun _ _ => ⟨zero_le_one, le_rfl⟩)
      (Set.ext fun _ => and_iff_left_of_imp b.mem_vertex)
      (Set.ext fun _ => and_iff_left_of_imp fun hx => b.mem_vertex (hD hx))
      fun _ hx => b.frame_part (b.mem_vertex hx)

/-- At time zero nothing has moved. -/
theorem slideMap_zero (g : b.LastMap E) (κ : Progress P) (h : ∀ s, κ.time s = 0) :
    slideMap hE hD g κ = g := by
  have e (w : (P.prod (cube n)).Points E.dim) : (w.1, toVertex κ.time w.2) = w :=
    Prod.ext rfl (Prod.ext rfl (funext fun k => by simp [toVertex, h]))
  have hU : ∀ w, w ∈ (slideMap hE hD g κ).U ↔ w ∈ g.U := fun w => by
    simp only [slideMap, PartialMap.cut, PartialMap.pull, PartialMap.congr, mem_ofPred_eq, e]
    exact and_iff_left_of_imp fun hw => (g.mapsTo hw).2
  exact PartialMap.ext_of_mem hU fun w hw =>
    ⟨(indicator_of_mem (s := (slideMap hE hD g κ).U) hw _).trans (congrArg g.map (e w)),
      (indicator_of_mem (s := (slideMap hE hD g κ).U) hw _).trans (congrArg g.frame (e w))⟩

/-- At time one the map is the same over the whole cube. -/
theorem slideMap_one (g : b.LastMap E) (κ : Progress P) (h : ∀ s, κ.time s = 1) :
    slideMap hE hD g κ = constMap hE hD (cornerMap hE hD g) := by
  have e : toVertex κ.time = (fun s => (s.1, 1) : (P.prod (cube n)).Point → _) := funext fun s =>
    Prod.ext rfl (funext fun k => show (1 - κ.time s.1) * s.2 k + κ.time s.1 = 1 by rw [h]; ring)
  refine PartialMap.ext ?_ ?_ ?_ <;>
  · simp only [slideMap, constMap, PartialMap.cut, PartialMap.pull, PartialMap.congr, e]
    rfl

end HigherFusion.FibredBundle

end
