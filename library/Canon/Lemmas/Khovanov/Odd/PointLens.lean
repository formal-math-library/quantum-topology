/-
Odd homology of a code with a lens and of the code with the lens smoothed.
-/
import Canon.Lemmas.Khovanov.ResolveTwoFace
import Canon.Lemmas.Khovanov.Odd.LensLevels
import Canon.Lemmas.Khovanov.Odd.PointHomology

/-!
# The odd cube of a code with a lens

Let four crossings of the oriented code `D` form a lens with a strand through it and let `Y` be a
relabelling of `D` with the two crossings of the lens smoothed along the braid.  The eight
families of the lens cancel, what is left is the face of these smoothings, and this face has the
homology of the cube of `Y`.  So the two codes have the same odd homology when `D` has one
positive and one negative crossing more.  This is the step of the third Reidemeister move.

## Main results

* `KhovanovOdd.Lens.nonempty_homologyEquiv_face`: the cancellations, with the face that is left.
* `KhovanovOdd.isPointRelated_lens`: the comparison of the two oriented codes.
-/

namespace KhovanovOdd

open Diagram Function KhovanovB

universe u

variable {D : PD} {k : D.Crossing → ZMod 4} {ty : Bool} {ε : D.State → D.Crossing → ℤˣ}

namespace Lens

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {mirror : Bool} {a : Fin 4 → D.Dart}
  {f : ι → D.Crossing} {ext : (ι → Bool) → D.State}

/-- The smoothing of the lens on the face along the braid. -/
theorem lensVertex_face (h : D.IsLensAt mirror a) {v : D.State} :
    (D.lensVertex a v 0 = false ∧ D.lensVertex a v 3 = false) ↔
      v (a 0).1 = mirror ∧ v (a 3).1 = !mirror := by
  unfold Diagram.PD.lensVertex
  rw [KhovanovB.Lens.isOver_eq_over h, KhovanovB.Lens.isOver_eq_over h]
  cases mirror <;> cases v (a 0).1 <;> cases v (a 3).1 <;>
    simp [KhovanovB.Lens.over]

omit [DecidableEq ι] in
/-- A face on which the crossings outside are the two of the lens has weight one more. -/
theorem weight_face (hf : Injective f) (hpf : (a 0).1 ∉ Set.range f) (hqf : (a 3).1 ∉ Set.range f)
    (hcases : ∀ c', c' = (a 0).1 ∨ c' = (a 3).1 ∨ ∃ c, f c = c')
    (ext_apply : ∀ w c, ext w (f c) = w c) (hσp : ∀ w, ext w (a 0).1 = mirror)
    (hσq : ∀ w, ext w (a 3).1 = !mirror) (w : ι → Bool) :
    ModCube.weight (ext w) = ModCube.weight w + 1 := by
  set x := if mirror then (a 0).1 else (a 3).1 with hx
  have hxf : ∀ c, f c ≠ x := by
    intro c hc
    cases mirror
    · exact hqf ⟨c, hc⟩
    · exact hpf ⟨c, hc⟩
  have e : (Finset.univ.filter fun c => ext w c = true) =
      insert x ((Finset.univ.filter fun c => w c = true).image f) := by
    ext c
    rcases hcases c with rfl | rfl | ⟨c₀, rfl⟩
    · have h0 : ∀ c₀, f c₀ ≠ (a 0).1 := fun c₀ h => hpf ⟨c₀, h⟩
      cases mirror
      · have hne : (a 0).1 ≠ x := fun h => by
          have := hσp w
          rw [h, hx] at this
          simp [hσq] at this
        simp [hσp, hne, h0]
      · simp [hσp, hx]
    · have h3 : ∀ c₀, f c₀ ≠ (a 3).1 := fun c₀ h => hqf ⟨c₀, h⟩
      cases mirror
      · simp [hσq, hx]
      · have hne : (a 3).1 ≠ x := fun h => by
          have := hσq w
          rw [h, hx] at this
          simp [hσp] at this
        simp [hσq, hne, h3]
    · simp [ext_apply, hxf, hf.eq_iff]
  rw [ModCube.weight, ModCube.weight, e, Finset.card_insert_of_notMem (by simp [hxf]),
    Finset.card_image_of_injective _ hf]
  push_cast
  rfl

/-- **The cancellations of a lens leave the face along the braid.** -/
theorem nonempty_homologyEquiv_face (R : Type u) [CommRing R] (h : D.IsLensAt mirror a)
    (hε : IsPointSign D k ty ε) (hf : Injective f) (hpf : (a 0).1 ∉ Set.range f)
    (hqf : (a 3).1 ∉ Set.range f)
    (hcases : ∀ c', c' = (a 0).1 ∨ c' = (a 3).1 ∨ ∃ c, f c = c')
    (ext_apply : ∀ w c, ext w (f c) = w c)
    (ext_update : ∀ w c b, ext (update w c b) = update (ext w) (f c) b)
    (hσp : ∀ w, ext w (a 0).1 = mirror) (hσq : ∀ w, ext w (a 3).1 = !mirror) (i j : ℤ) :
    Nonempty (pointHomology R hε (i + 1) j ≃ₗ[R]
      (circleCube ((isPointCube_marks D k).restrict ext_apply ext_update)
        (fun w => D.circleOf_surjective (ext w))
        ((hε.isOddSign R).restrict hf ext_apply ext_update) (j - 1)).Homology i) := by
  have hm : IsMarking D (tailMark D k) (headMark D k) := fun c => ⟨k c, rfl, rfl⟩
  obtain ⟨hQ, hK, hs⟩ := relAcyclic_lens h hm (isPointCube_marks D k) (hε.isOddSign R) j
  have hweight := weight_face hf hpf hqf hcases ext_apply hσp hσq
  have hinj : Injective ext := fun v w e =>
    funext fun c => by rw [← ext_apply v, e, ext_apply]
  -- the two families on the face and off it
  have hon : ∀ w, upperPart R D mirror a j (ext w) =
        pointPiece R (D.circleOf (ext w)) (ModCube.weight (ext w)) j ∧
      lowerPart R D mirror a j (ext w) = ⊥ := by
    intro w
    obtain ⟨e2, e0⟩ := (level_facts mirror (D.lensVertex a (ext w))).2.2.2.2.1
      ((lensVertex_face h).2 ⟨hσp w, hσq w⟩)
    simp [upperPart, lowerPart, levelPart, stateLevel, e2, e0]
  have hpiece : ∀ w, pointPiece R (D.circleOf (ext w)) (ModCube.weight (ext w)) j =
      pointPiece R (D.circleOf (ext w)) (ModCube.weight w) (j - 1) := fun w =>
    le_antisymm (pointPiece_le le_rfl (by rw [hweight]; ring))
      (pointPiece_le le_rfl (by rw [hweight]; ring))
  refine ModCube.nonempty_homologyEquiv_of_face (N := upperPart R D mirror a j)
    (K := lowerPart R D mirror a j) (fun v => levelPart_le _ j _ v) hs ?_ hQ hK ext hinj f hf
    ext_apply ext_update 1 hweight ?_ ?_ (fun _ => LinearMap.id) ?_ ?_ ?_ ?_ i
  · intro v
    exact levelPart_mono (level_facts mirror _).2.2.2.1
  · intro v hv
    refine le_of_eq ?_
    have hne : ¬(D.lensVertex a v 0 = false ∧ D.lensVertex a v 3 = false) := by
      intro e
      obtain ⟨ep, eq⟩ := (lensVertex_face h).1 e
      refine hv ⟨v ∘ f, funext fun c => ?_⟩
      rcases hcases c with rfl | rfl | ⟨c₀, rfl⟩
      · rw [hσp, ep]
      · rw [hσq, eq]
      · rw [ext_apply]; rfl
    simp only [upperPart, lowerPart, levelPart, stateLevel,
      (level_facts mirror (D.lensVertex a v)).2.2.2.2.2.1 hne]
    rfl
  · intro w c hc hcf
    obtain ⟨i', hi', rfl⟩ : ∃ i' : Fin 4, (i' = 0 ∨ i' = 3) ∧ (a i').1 = c := by
      rcases hcases c with rfl | rfl | hr
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨3, Or.inr rfl, rfl⟩
      · exact absurd hr hcf
    have hov : KhovanovB.Lens.over mirror i' = false := by
      rcases hi' with rfl | rfl
      · rw [hσp] at hc
        simp [KhovanovB.Lens.over, hc]
      · rw [hσq] at hc
        simp_all [KhovanovB.Lens.over]
    have hup := (KhovanovB.Lens.lensVertex_update h (update (ext w) (a i').1 false) i'
      (update_self ..)).1
    rw [update_idem, update_eq_self_iff.2 hc.symm] at hup
    obtain ⟨g0, g3⟩ := (lensVertex_face h).2 ⟨hσp w, hσq w⟩
    have hlev := (level_facts mirror (D.lensVertex a (ext w))).2.2.2.2.2.2 i' hi' g0 g3 hov
    have hflip : KhovanovB.Lens.flip (D.lensVertex a (ext w)) (some i') =
        D.lensVertex a (update (ext w) (a i').1 false) := by
      rw [hup, KhovanovB.Lens.flip, KhovanovB.Lens.flip, update_idem, update_self, Bool.not_not,
        update_eq_self]
    rw [hflip] at hlev
    simp [upperPart, levelPart, stateLevel, hlev]
  · intro w x hx
    rw [(hon w).1, hpiece w] at hx
    exact hx
  · intro w y hy
    refine ⟨y, ?_, rfl⟩
    rw [(hon w).1, hpiece w]
    exact hy
  · intro w x _
    rw [(hon w).2, Submodule.mem_bot, LinearMap.id_apply]
  · intro w c _ x _
    rfl

end Lens

/-- **A lens and its smoothing.**  Let four crossings of the oriented code `D` form a lens with a
strand through it, let `Y` be a relabelling of `D` with the two crossings of the lens smoothed
along the braid, and let `D` have one positive and one negative crossing more.  Then signs of
`D` with the prescribed products give signs of `Y` with the same homology. -/
theorem isPointRelated_lens (R : Type u) [CommRing R] {oD : D.Orientation} {Y : PD}
    {oY : Y.Orientation} {mirror : Bool} {a : Fin 4 → D.Dart} (h : D.IsLensAt mirror a)
    (hpq : (a 3).1 ≠ (a 0).1)
    (hiso : (D.lensSmoothed mirror (a 0).1 (a 3).1 hpq).Iso Y)
    (hp : (Finset.univ.filter fun c => D.sign oD c = 1).card =
      (Finset.univ.filter fun c => Y.sign oY c = 1).card + 1)
    (hn : (Finset.univ.filter fun c => D.sign oD c = -1).card =
      (Finset.univ.filter fun c => Y.sign oY c = -1).card + 1)
    (hε : IsPointSign D k ty ε) (hk : ∀ c, D.isOver (c, k c) = false) :
    IsPointRelated R ⟨D, oD⟩ ⟨Y, oY⟩ := by
  obtain ⟨f, r, σ, φ, hF, hσp, hσq, hcases, hpf, hqf, hdart, hover⟩ :=
    CubeFace.exists_isFace_of_iso_resolve_resolve (a 0).1 (a 3).1 hpq mirror (!mirror) hiso.symm
  refine ⟨k, ty, ε, hε, _, ty, _, hε.restrict hF hdart, hk, isOver_pullArrows hover hk,
    fun i j => ?_⟩
  obtain ⟨e⟩ := Lens.nonempty_homologyEquiv_face R h hε hF.inj hpf hqf hcases hF.ext_apply
    hF.ext_update (fun w => (Burnside.Cube.face_obj_apply_of_notMem f σ ⟨w⟩ hpf).trans hσp)
    (fun w => (Burnside.Cube.face_obj_apply_of_notMem f σ ⟨w⟩ hqf).trans hσq)
    (rawHeight ⟨Y, oY⟩ i) (rawDegree ⟨Y, oY⟩ j + 1)
  obtain ⟨e'⟩ := nonempty_homologyEquiv_pointHomology_face R hε hF hdart
    ((isPointCube_marks D k).restrict hF.ext_apply hF.ext_update)
    ((hε.isOddSign R).restrict hF.inj hF.ext_apply hF.ext_update)
    (rawHeight ⟨Y, oY⟩ i) (rawDegree ⟨Y, oY⟩ j + 1 - 1)
  have hh : rawHeight ⟨D, oD⟩ i = rawHeight ⟨Y, oY⟩ i + 1 := by
    simp only [rawHeight, hn]
    push_cast
    ring
  have hd : rawDegree ⟨D, oD⟩ j = rawDegree ⟨Y, oY⟩ j + 1 := by
    simp only [rawDegree, hp, hn]
    push_cast
    ring
  rw [hh, hd]
  rw [add_sub_cancel_right] at e' e
  exact ⟨e.trans e'⟩

end KhovanovOdd
