/-
Boundary conditions of the two parts of a field that is cut at a height.
-/
import Canon.Lemmas.StatementNotions.PLBoundaryConditions.Existence

/-!
# Cutting fields on cylinders and collars

Let a field on a cylinder, or on a manifold with a collar, have a product field on its side, and let
it split at a height.  Then both parts have product fields on their sides.

## Main results

* `PLBlob.SystemOfFields.restricts_cylinder`, `PLBlob.SystemOfFields.restricts_collar_right`,
  `PLBlob.SystemOfFields.restricts_collar_left`.
-/

open Set PLTopology

noncomputable section

namespace PLBlob

theorem Manifold.isPL_cylinderSide {k : ℕ} (Y : Manifold k) (J : OneBall) :
    IsPL (Y.cylinderSide J) :=
  (SystemOfFields.isBoundaryCover_cylinder Y J).isPL_side

namespace SystemOfFields

open OneBall

variable {n k : ℕ} {S : SystemOfFields n} {M : Manifold (k + 1)} {Y : Manifold k}
  {d : S.Field Y.bdry}

section Part

variable {X W : Manifold (k + 1)} {B : Manifold k} {J L : OneBall} {i : X → W} {β : B → X}
  {τ : Y → X} {σ : Y.bdry.cylinder J → X} {ρ : Y.bdry.cylinder L → W} {w : S.Field W}
  {u : S.Field X}

/-- A part of a field with a product field on its side has a product field on its side. -/
theorem exists_restricts_side (hσ : IsPL σ) (hk : k - 1 < n) (h : J.carrier ⊆ L.carrier)
    (hi : ρ ∘ Y.bdry.cylinderIncl h = i ∘ σ) (hu : S.Restricts i w u)
    (hw : ∃ z, S.Restricts (Y.bdry.cylinderProj L) d z ∧ S.Restricts ρ w z) :
    ∃ z, S.Restricts (Y.bdry.cylinderProj J) d z ∧ S.Restricts σ u z := by
  obtain ⟨z, hz, hwz⟩ := hw
  obtain ⟨z', hz'⟩ := S.exists_restricts_product hk (.inl (Y.bdry.isProduct_cylinderProj J)) d
  exact ⟨z', hz', S.restricts_of_comp hσ hu (hi ▸ S.restricts_comp hwz
    (S.restricts_of_comp (Y.bdry.isPL_cylinderIncl h) hz hz'))⟩

/-- A field restricts to `d` where a part of the boundary meets an end of the side. -/
theorem restricts_end {s : Y.bdry → Y.bdry.cylinder J} (hs : IsEnd s) {ι : Y.bdry → B}
    (hι : IsPL ι) {b : S.Field B} (hb : S.Restricts β u b)
    (hw : ∃ z, S.Restricts (Y.bdry.cylinderProj J) d z ∧ S.Restricts σ u z) (h : β ∘ ι = σ ∘ s) :
    S.Restricts ι b d := by
  obtain ⟨z, hz, hu⟩ := hw
  have hzd := S.restricts_of_comp hs.isPL hz
    ((funext hs.proj : Y.bdry.cylinderProj J ∘ s = id) ▸ S.restricts_id d)
  exact S.restricts_of_comp hι hb (h ▸ S.restricts_comp hu hzd)

theorem bd_mem_iff (hβ : IsPL β) (hτ : IsPL τ) (hσ : IsPL σ)
    (h : ∀ q, q ∈ range β ∨ q ∈ range τ ∨ q ∈ range σ → q ∈ range X.incl) {b : S.Field B}
    {a : S.Field Y} :
    S.bd u ∈ S.boundaryConditions J β τ σ b a d ↔ S.Restricts β u b ∧ S.Restricts τ u a ∧
      ∃ z, S.Restricts (Y.bdry.cylinderProj J) d z ∧ S.Restricts σ u z := by
  simp only [boundaryConditions, mem_ofPred_eq, restrictsBd_bd_iff hβ, restrictsBd_bd_iff hτ,
    restrictsBd_bd_iff hσ, fun q => h _ (.inl ⟨q, rfl⟩), fun q => h _ (.inr (.inl ⟨q, rfl⟩)),
    fun q => h _ (.inr (.inr ⟨q, rfl⟩)), implies_true, true_and]

end Part

variable {J : OneBall}

theorem bd_mem_cylinder_iff {u : S.Field (Y.cylinder J)} {a b : S.Field Y} :
    S.bd u ∈ S.boundaryConditions J (Y.cylinderStart J) (Y.cylinderEnd J) (Y.cylinderSide J) b a d ↔
      S.Restricts (Y.cylinderStart J) u b ∧ S.Restricts (Y.cylinderEnd J) u a ∧
        ∃ z, S.Restricts (Y.bdry.cylinderProj J) d z ∧ S.Restricts (Y.cylinderSide J) u z :=
  bd_mem_iff (Y.isPL_cylinderStart J) (Y.isPL_cylinderEnd J) (Y.isPL_cylinderSide J)
    fun _ => Y.mem_range_cylinder_incl.2

variable (p : BoundaryPart M Y) {r : S.Field p.rest} {a : S.Field Y}

theorem bd_mem_collar_right_iff {u : S.Field (p.collar J J.1.fst (.inl rfl))} :
    S.bd u ∈ S.boundaryConditions J (p.collarRest J (.inl rfl))
      (p.collarCylinder J (.inl rfl) ∘ Y.cylinderEnd J)
      (p.collarCylinder J (.inl rfl) ∘ Y.cylinderSide J) r a d ↔
      S.Restricts (p.collarRest J (.inl rfl)) u r ∧
        S.Restricts (p.collarCylinder J (.inl rfl) ∘ Y.cylinderEnd J) u a ∧
          ∃ z, S.Restricts (Y.bdry.cylinderProj J) d z ∧
            S.Restricts (p.collarCylinder J (.inl rfl) ∘ Y.cylinderSide J) u z :=
  bd_mem_iff (p.isPL_collarRest J _) ((p.isPL_collarCylinder J _).comp (Y.isPL_cylinderEnd J))
    ((p.isPL_collarCylinder J _).comp (Y.isPL_cylinderSide J))
    fun _ => p.mem_range_collar_right_incl.2

theorem bd_mem_collar_left_iff {u : S.Field (p.collar J J.1.snd (.inr rfl))} :
    S.bd u ∈ S.boundaryConditions J (p.collarRest J (.inr rfl))
      (p.collarCylinder J (.inr rfl) ∘ Y.cylinderStart J)
      (p.collarCylinder J (.inr rfl) ∘ Y.cylinderSide J) r a d ↔
      S.Restricts (p.collarRest J (.inr rfl)) u r ∧
        S.Restricts (p.collarCylinder J (.inr rfl) ∘ Y.cylinderStart J) u a ∧
          ∃ z, S.Restricts (Y.bdry.cylinderProj J) d z ∧
            S.Restricts (p.collarCylinder J (.inr rfl) ∘ Y.cylinderSide J) u z :=
  bd_mem_iff (p.isPL_collarRest J _) ((p.isPL_collarCylinder J _).comp (Y.isPL_cylinderStart J))
    ((p.isPL_collarCylinder J _).comp (Y.isPL_cylinderSide J))
    fun _ => p.mem_range_collar_left_incl.2

section Cut

variable {a b c : ℝ} (hab : a < b) (hbc : b < c) {x y z : S.Field Y}

/-- Cutting a field on a cylinder. -/
theorem restricts_cylinder (hk : k - 1 < n) {w : S.Field (Y.cylinder (.mk (hab.trans hbc)))}
    {w₁ : S.Field (Y.cylinder (.mk hab))} {w₂ : S.Field (Y.cylinder (.mk hbc))}
    (h₁ : S.Restricts (Y.cylinderIncl (subset_left hab hbc)) w w₁)
    (h₂ : S.Restricts (Y.cylinderIncl (subset_right hab hbc)) w w₂)
    (hw : S.bd w ∈ S.boundaryConditions _ (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _)
      x z d) (hy : S.Restricts (Y.cylinderEnd (.mk hab)) w₁ y) :
    S.Restricts Y.bdryIncl y d ∧
      S.bd w₁ ∈ S.boundaryConditions _ (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _)
        x y d ∧
      S.bd w₂ ∈ S.boundaryConditions _ (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _)
        y z d := by
  obtain ⟨hx, hz, hs⟩ := bd_mem_cylinder_iff.1 hw
  have hs₁ := exists_restricts_side (Y.isPL_cylinderSide (.mk hab)) hk (subset_left hab hbc) rfl
    h₁ hs
  exact ⟨restricts_end (s := Y.bdry.cylinderEnd _) (.inr rfl) Y.isPL_bdryIncl hy hs₁ rfl,
    bd_mem_cylinder_iff.2 ⟨S.restricts_of_comp (Y.isPL_cylinderStart _) h₁ hx, hy, hs₁⟩,
    bd_mem_cylinder_iff.2
      ⟨S.restricts_of_comp (Y.isPL_cylinderStart _) h₂ (S.restricts_comp h₁ hy :),
        S.restricts_of_comp (Y.isPL_cylinderEnd _) h₂ hz,
        exists_restricts_side (Y.isPL_cylinderSide _) hk (subset_right hab hbc) rfl h₂ hs⟩⟩

/-- Cutting a field on a manifold with a collar at the right. -/
theorem restricts_collar_right (hk : k - 1 < n)
    {w : S.Field (p.collar (.mk (hab.trans hbc)) a (.inl rfl))}
    {w₁ : S.Field (p.collar (.mk hab) a (.inl rfl))} {w₂ : S.Field (Y.cylinder (.mk hbc))}
    (h₁ : S.Restricts (p.collarIncl (hm' := .inl rfl) (subset_left hab hbc)) w w₁)
    (h₂ : S.Restricts (p.collarCylinder _ (.inl rfl) ∘ Y.cylinderIncl (subset_right hab hbc)) w w₂)
    (hw : S.bd w ∈ S.boundaryConditions _ (p.collarRest _ (.inl rfl))
      (p.collarCylinder _ (.inl rfl) ∘ Y.cylinderEnd _)
      (p.collarCylinder _ (.inl rfl) ∘ Y.cylinderSide _) r z d)
    (hy : S.Restricts (p.collarCylinder _ (.inl rfl) ∘ Y.cylinderEnd (.mk hab)) w₁ y) :
    S.Restricts Y.bdryIncl y d ∧
      S.bd w₁ ∈ S.boundaryConditions _ (p.collarRest _ (.inl rfl))
        (p.collarCylinder _ (.inl rfl) ∘ Y.cylinderEnd _)
        (p.collarCylinder _ (.inl rfl) ∘ Y.cylinderSide _) r y d ∧
      S.bd w₂ ∈ S.boundaryConditions _ (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _)
        y z d := by
  obtain ⟨hr, hz, hs⟩ := (bd_mem_collar_right_iff p).1 hw
  have hs₁ := exists_restricts_side ((p.isPL_collarCylinder (.mk hab) (.inl rfl)).comp
    (Y.isPL_cylinderSide _)) hk (subset_left hab hbc) rfl h₁ hs
  exact ⟨restricts_end (s := Y.bdry.cylinderEnd _) (.inr rfl) Y.isPL_bdryIncl hy hs₁ rfl,
    (bd_mem_collar_right_iff p).2 ⟨S.restricts_of_comp (p.isPL_collarRest _ _) h₁ hr, hy, hs₁⟩,
    bd_mem_cylinder_iff.2
      ⟨S.restricts_of_comp (Y.isPL_cylinderStart _) h₂ (S.restricts_comp h₁ hy :),
        S.restricts_of_comp (Y.isPL_cylinderEnd _) h₂ hz,
        exists_restricts_side (Y.isPL_cylinderSide _) hk (subset_right hab hbc) rfl h₂ hs⟩⟩

/-- Cutting a field on a manifold with a collar at the left. -/
theorem restricts_collar_left (hk : k - 1 < n)
    {w : S.Field (p.collar (.mk (hab.trans hbc)) c (.inr rfl))}
    {w₁ : S.Field (Y.cylinder (.mk hab))} {w₂ : S.Field (p.collar (.mk hbc) c (.inr rfl))}
    (h₁ : S.Restricts (p.collarCylinder _ (.inr rfl) ∘ Y.cylinderIncl (subset_left hab hbc)) w w₁)
    (h₂ : S.Restricts (p.collarIncl (hm' := .inr rfl) (subset_right hab hbc)) w w₂)
    (hw : S.bd w ∈ S.boundaryConditions _ (p.collarRest _ (.inr rfl))
      (p.collarCylinder _ (.inr rfl) ∘ Y.cylinderStart _)
      (p.collarCylinder _ (.inr rfl) ∘ Y.cylinderSide _) r x d)
    (hy : S.Restricts (Y.cylinderEnd (.mk hab)) w₁ y) :
    S.Restricts Y.bdryIncl y d ∧
      S.bd w₁ ∈ S.boundaryConditions _ (Y.cylinderStart _) (Y.cylinderEnd _) (Y.cylinderSide _)
        x y d ∧
      S.bd w₂ ∈ S.boundaryConditions _ (p.collarRest _ (.inr rfl))
        (p.collarCylinder _ (.inr rfl) ∘ Y.cylinderStart _)
        (p.collarCylinder _ (.inr rfl) ∘ Y.cylinderSide _) r y d := by
  obtain ⟨hr, hx, hs⟩ := (bd_mem_collar_left_iff p).1 hw
  have hs₁ := exists_restricts_side (Y.isPL_cylinderSide (.mk hab)) hk (subset_left hab hbc) rfl
    h₁ hs
  have h₃ := p.isPL_collarCylinder (.mk hbc) (.inr rfl)
  exact ⟨restricts_end (s := Y.bdry.cylinderEnd _) (.inr rfl) Y.isPL_bdryIncl hy hs₁ rfl,
    bd_mem_cylinder_iff.2 ⟨S.restricts_of_comp (Y.isPL_cylinderStart _) h₁ hx, hy, hs₁⟩,
    (bd_mem_collar_left_iff p).2
      ⟨S.restricts_of_comp (p.isPL_collarRest _ _) h₂ hr,
        S.restricts_of_comp (h₃.comp (Y.isPL_cylinderStart _)) h₂ (S.restricts_comp h₁ hy :),
        exists_restricts_side (h₃.comp (Y.isPL_cylinderSide _)) hk (subset_right hab hbc) rfl h₂
          hs⟩⟩

end Cut

end SystemOfFields

end PLBlob
