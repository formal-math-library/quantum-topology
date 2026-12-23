/-
Data at the levels of any coloured slab foam between fillable colourings.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.EventPaths
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidLevelEvents
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelFitting

/-!
# Levels of fillable colourings

A fillable coloured web has as many splits of either sense as merges, so it is a level of events.
Between fillable colourings the surfaces of a coloured slab foam have the parity of the circles at
the two ends.

* `FoamCat.exists_eventLevel`: a list of events at a fillable colouring.
* `FoamCat.even_eulerChar_add_circlesOf`: the parities.
-/

open GlFoam Triangulation

namespace FoamCat

variable {N : ℕ} {Γ Γ' : PlaneWeb}

open Classical in
/-- A list of events from points that are as many on both sides. -/
theorem isEventLevel_of_card {U V : Finset (ℝ × ℝ)} (h : U.card = V.card) :
    IsEventLevel (U.toList.map (fun x => (true, x)) ++ V.toList.map fun x => (false, x))
      {x | x ∈ U} {x | x ∈ V} := by
  have hmap : ∀ (b b' : Bool) (l : List (ℝ × ℝ)),
      eventPoints b (l.map fun x => (b', x)) = if b' = b then l else [] := fun b b' l => by
    induction l with
    | nil => simp [eventPoints]
    | cons x l ih => cases b <;> cases b' <;> simp_all [eventPoints]
  have hU : eventPoints true
      (U.toList.map (fun x => (true, x)) ++ V.toList.map fun x => (false, x)) = U.toList := by
    simp [eventPoints_append, hmap]
  have hV : eventPoints false
      (U.toList.map (fun x => (true, x)) ++ V.toList.map fun x => (false, x)) = V.toList := by
    simp [eventPoints_append, hmap]
  refine ⟨by simp [hU, hV, h], fun b => ?_, ?_⟩
  · cases b
    · rw [hV]; exact V.nodup_toList
    · rw [hU]; exact U.nodup_toList
  · have k := isLevelReference_zip (U := U.toList) (D := V.toList) (by simp [h]) U.nodup_toList
      V.nodup_toList
    simp only [Finset.mem_toList] at k
    unfold eventRefs
    rw [hU, hV]
    convert k using 2

open Classical in
/-- **A fillable colouring is a level of events.** -/
theorem exists_eventLevel {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : FoamBetween.IsFillable γ)
    (i j : Fin N) :
    ∃ L, IsEventLevel L (Γ.upCrossings γ i j) (Γ.downCrossings γ i j) := by
  obtain ⟨F, G₀, c₀, e₀⟩ := id hγ
  have hx : F.toSlab.topPigments (F.lowerColouring G₀ c₀) = γ := e₀
  set x : Colouring N F.toSlab.toFoam := F.lowerColouring G₀ c₀
  have hc : x.IsOpenArcs i j := SlabFoam.isOpenArcs_lower (F := F.toSlab) (G := G₀.toSlab)
    (c := c₀) (c₀.isOpenArcs_of_isClosed i j (FoamBetween.isClosed_stack F G₀))
  obtain ⟨b₀, b₁⟩ := SlabFoam.startsAt_endsAt_of_empty_bottom F.toSlab x i j
  obtain ⟨t₀, t₁⟩ := F.toSlab.endsAt_startsAt_top x (i := i) (j := j)
  rw [hx] at t₀ t₁
  set T := (Finset.univ : Finset (x.PositiveSides i j)).image fun a => tail F.toSlab.vertex a.1
  set H := (Finset.univ : Finset (x.PositiveSides i j)).image fun a => head F.toSlab.vertex a.1
  have htail : ∀ v ∈ T, v.2 ≠ 1 → v ∈ H ∧ 0 < v.2 ∧ v.2 < 1 := by
    intro v hv h1
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
    have hz := F.toSlab.height_mem a.1.1 a.1.2
    rcases eq_or_lt_of_le hz.1 with h0 | h0
    · exact ((Set.ext_iff.1 b₁ (tail F.toSlab.vertex a.1).1).1 ⟨a, Prod.ext rfl h0.symm⟩).elim
    · have hlt := lt_of_le_of_ne hz.2 h1
      obtain ⟨b, hb⟩ := hc.next a ⟨h0, hlt⟩
      exact ⟨Finset.mem_image.2 ⟨b, Finset.mem_univ _, hb⟩, h0, hlt⟩
  have hhead : ∀ v ∈ H, v.2 ≠ 1 → v ∈ T ∧ 0 < v.2 ∧ v.2 < 1 := by
    intro v hv h1
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hv
    have hz := F.toSlab.height_mem a.1.1 (a.1.2 + 1)
    rcases eq_or_lt_of_le hz.1 with h0 | h0
    · exact ((Set.ext_iff.1 b₀ (head F.toSlab.vertex a.1).1).1 ⟨a, Prod.ext rfl h0.symm⟩).elim
    · have hlt := lt_of_le_of_ne hz.2 h1
      obtain ⟨b, hb⟩ := hc.prev a ⟨h0, hlt⟩
      exact ⟨Finset.mem_image.2 ⟨b, Finset.mem_univ _, hb⟩, h0, hlt⟩
  have hcard : T.card = H.card := by
    rw [Finset.card_image_of_injective _ hc.end_injective,
      Finset.card_image_of_injective _ hc.start_injective]
  have hinner : T.filter (fun v => ¬ v.2 = 1) = H.filter fun v => ¬ v.2 = 1 := by
    ext v
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨(htail v h.1 h.2).1, h.2⟩, fun h => ⟨(hhead v h.1 h.2).1, h.2⟩⟩
  set U := (T.filter fun v => v.2 = 1).image Prod.fst
  set V := (H.filter fun v => v.2 = 1).image Prod.fst
  have hUV : U.card = V.card := by
    have eT := Finset.card_filter_add_card_filter_not (s := T) (fun v => v.2 = 1)
    have eH := Finset.card_filter_add_card_filter_not (s := H) (fun v => v.2 = 1)
    rw [hinner] at eT
    have inj : ∀ S : Finset ((ℝ × ℝ) × ℝ),
        ((S.filter fun v => v.2 = 1).image Prod.fst).card = (S.filter fun v => v.2 = 1).card :=
      fun S => Finset.card_image_of_injOn fun a ha b hb e =>
        Prod.ext e ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
    rw [inj, inj]
    omega
  refine ⟨U.toList.map (fun u => (true, u)) ++ V.toList.map fun u => (false, u), ?_⟩
  have hU : {u | u ∈ U} = Γ.upCrossings γ i j := by
    rw [← t₀]
    ext u
    simp only [U, T, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, ⟨⟨a, rfl⟩, h1⟩, rfl⟩
      exact ⟨a, Prod.ext rfl h1⟩
    · rintro ⟨a, ha⟩
      exact ⟨(u, 1), ⟨⟨a, ha⟩, rfl⟩, rfl⟩
  have hV : {u | u ∈ V} = Γ.downCrossings γ i j := by
    rw [← t₁]
    ext u
    simp only [V, H, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, ⟨⟨a, rfl⟩, h1⟩, rfl⟩
      exact ⟨a, Prod.ext rfl h1⟩
    · rintro ⟨a, ha⟩
      exact ⟨(u, 1), ⟨⟨a, ha⟩, rfl⟩, rfl⟩
  rw [← hU, ← hV]
  exact isEventLevel_of_card hUV

variable {W : SlabFoam Γ Γ'} {y : Colouring N W.toFoam}

/-- **The parity.**  The monochrome and bichrome surfaces between fillable colourings have the
parity of the circles at the two ends. -/
theorem even_eulerChar_add_circlesOf (hb : FoamBetween.IsFillable (W.bottomPigments y))
    (ht : FoamBetween.IsFillable (W.topPigments y)) :
    (∀ i, Even (eulerChar W.vertex (y.monochrome i) +
      Γ.circlesOf (Finset.univ.filter fun e => i ∈ W.bottomPigments y e) +
      Γ'.circlesOf (Finset.univ.filter fun e => i ∈ W.topPigments y e))) ∧
    ∀ i j, Even (eulerChar W.vertex (y.bichrome i j) +
      Γ.circlesOf (Finset.univ.filter fun e =>
        ¬ (i ∈ W.bottomPigments y e ↔ j ∈ W.bottomPigments y e)) +
      Γ'.circlesOf (Finset.univ.filter fun e =>
        ¬ (i ∈ W.topPigments y e ↔ j ∈ W.topPigments y e))) := by
  obtain ⟨F, G₀, c₀, e₀⟩ := id hb
  obtain ⟨F₁, G, c₁, e₁⟩ := id ht
  have e : F.toSlab.topPigments (F.lowerColouring G₀ c₀) = W.bottomPigments y := e₀
  set x := F.lowerColouring G₀ c₀
  set x₁ := F₁.lowerColouring G c₁
  set z := F₁.upperColouring G c₁
  obtain ⟨hxl, hy⟩ := SlabFoam.restrict_glueColouring F.toSlab W x y e
  set p := F.toSlab.glueColouring W x y e
  have htop : (F.toSlab.stack W).topPigments p = G.toSlab.bottomPigments z := by
    rw [SlabFoam.topPigments_stack, hy]
    exact e₁.symm.trans (F₁.topPigments_lowerColouring G c₁)
  obtain ⟨hpl, hzu⟩ := SlabFoam.restrict_glueColouring (F.toSlab.stack W) G.toSlab p z htop
  set c := (F.toSlab.stack W).glueColouring G.toSlab p z htop
  have hclosed : ((F.toSlab.stack W).stack G.toSlab).toFoam.IsClosed :=
    SlabFoam.isClosed_of_empty _
  have hF := FoamBetween.isClosed_stack F₁ G
  have hcol := F₁.isColouring_topPigments x₁
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · obtain ⟨a, ha⟩ := c.even_eulerChar_monochrome hclosed i
    obtain ⟨a₁, ha₁⟩ := F.even_eulerChar_monochrome_add_circlesOf x e₀ hb i
    obtain ⟨a₂, ha₂⟩ := F₁.even_eulerChar_monochrome_add_circlesOf x₁ e₁ ht i
    obtain ⟨a₃, ha₃⟩ := c₁.even_eulerChar_monochrome hF i
    rw [F₁.eulerChar_monochrome_stack G, hcol.eulerOf_monochrome] at ha₃
    rw [SlabFoam.eulerChar_monochrome_stack, hpl, hzu,
      PlaneWeb.IsColouring.eulerOf_monochrome ((F.toSlab.stack W).isColouring_topPigments p),
      SlabFoam.eulerChar_monochrome_stack, hxl, hy,
      PlaneWeb.IsColouring.eulerOf_monochrome (F.toSlab.isColouring_topPigments x)] at ha
    refine ⟨a - a₁ - a₃ + a₂ + (Γ.circlesOf
      (Finset.univ.filter fun e => i ∈ W.bottomPigments y e) : ℤ), ?_⟩
    simp only [sub_zero] at ha ha₃
    simp only [x₁, z] at ha ha₂
    omega
  · obtain ⟨a, ha⟩ := c.even_eulerChar_bichrome hclosed i j
    obtain ⟨a₁, ha₁⟩ := F.even_eulerChar_bichrome_add_circlesOf x e₀ hb i j
    obtain ⟨a₂, ha₂⟩ := F₁.even_eulerChar_bichrome_add_circlesOf x₁ e₁ ht i j
    obtain ⟨a₃, ha₃⟩ := c₁.even_eulerChar_bichrome hF i j
    rw [F₁.eulerChar_bichrome_stack G] at ha₃
    rw [SlabFoam.eulerChar_bichrome_stack, hpl, hzu, SlabFoam.eulerChar_bichrome_stack, hxl, hy]
      at ha
    have h₀ := PlaneWeb.eulerOf_bichrome (F.toSlab.isColouring_topPigments x) i j
    have h₁ := PlaneWeb.eulerOf_bichrome ((F.toSlab.stack W).isColouring_topPigments p) i j
    have h₂ := PlaneWeb.eulerOf_bichrome hcol i j
    refine ⟨a - a₁ - a₃ + a₂ + (Γ.circlesOf (Finset.univ.filter fun e =>
      ¬ (i ∈ W.bottomPigments y e ↔ j ∈ W.bottomPigments y e)) : ℤ), ?_⟩
    have e₂ : eulerChar F.toSlab.vertex (x.bichrome i j) = eulerChar F.vertex (x.bichrome i j) :=
      rfl
    have e₃ : eulerChar G.toSlab.vertex (z.bichrome i j) = eulerChar G.vertex (z.bichrome i j) :=
      rfl
    simp only [x₁, z] at ha ha₂ h₂ e₃
    omega

end FoamCat
