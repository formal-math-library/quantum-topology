/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cone.Extend
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Push

/-!
# Signs of the triangles at a vertex

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Star.HasSigns`: the signs of the triangles at a vertex.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Star.HasSigns.across`: the sign changes across every edge at the
  vertex.
-/

open Function Set DefectTQFT DefectTQFT.SurgeryHQFT FieldTheoryResults.DeltaSurface FieldTheoryResults.RimSystem
open FieldTheoryResults.Orbifold (faceMapping)

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region.Star

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {w : P.around.W} {l : Fin 3}
  {ι α β : Type} (K : P.Star w l ι α β) {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- **The signs of the triangles at the vertex** in the systems of tetrahedra in the region. -/
def HasSigns (φ : FundamentalGroup.Concat X x ≃* G) (positive : ι → Bool) : Prop :=
  ∀ (S : P.System φ) (i : ι) (a : Fin S.system.card × Fin 4), S.system.mate a = none →
    (∀ q, S.place (faceMapping S.system a q) = P.face (K.tri i) q) →
      S.system.outgoing a = positive i

variable {K} {positive : ι → Bool}

/-- **The sign changes across every edge** at the vertex. -/
theorem HasSigns.across (hp : K.HasSigns φ positive) (hP : P.IsRegular) {n : ℕ}
    {e : Fin n ≃ P.Index} {pos : Fin n → Bool} {mate : Fin n × Fin 3 → Fin n × Fin 3}
    (h : IsClosedPattern (fun i => P.rimFace (e i)) pos mate) (i : ι) (j : Fin 2) :
    positive (K.across h i j) = !positive i := by
  obtain ⟨D⟩ := hP.nonempty_model
  obtain ⟨S, -⟩ := hP.exists_system φ
  choose slot hfree hslot using fun i => S.exists_faceMapping_eq hP.isProper (e i)
  have hj : ∀ y, D.place (D.bordism.inEnd (D.endHomeomorph.symm y)) = y := fun y =>
    congrArg Subtype.val (D.endHomeomorph.apply_symm_apply y)
  have hplace : ∀ i q, faceMapping (S.onModel D) (slot i) q =
      D.bordism.inEnd (D.endHomeomorph.symm (P.rimFace (e i) q)) := fun i q =>
    D.injective_place ((S.place_toModel D _).trans
      ((hslot i q).trans (hj (P.rimFace (e i) q)).symm))
  have h' := isClosedPattern_freeSigns h (S.onModel D) (j := ⟨fun y => D.bordism.inEnd
      (D.endHomeomorph.symm y), D.bordism.inEnd.continuous.comp D.endHomeomorph.symm.continuous⟩)
    (fun y y' hy => Subtype.ext ((hj y).symm.trans ((congrArg D.place hy).trans (hj y')))) slot
    hfree (fun i => ContinuousMap.ext (hplace i)) fun a ha => by
      obtain ⟨i, hi⟩ := (S.mem_freeFaces_onModel D _).1 ⟨a, ha, rfl⟩
      refine ⟨e.symm i, (eq_of_faceMapping_eq ha (D.injective_place ?_)).symm⟩
      rw [hi, hplace, hj, Equiv.apply_symm_apply]
      rfl
  have hd := h'.direction (e.symm (K.tri i), l.succAbove j)
  have key : ∀ i, (S.onModel D).outgoing (slot (e.symm (K.tri i))) = positive i := fun i =>
    hp S i _ (hfree _) fun q => (hslot _ q).trans (by rw [Equiv.apply_symm_apply])
  rw [K.mate_tri h] at hd
  dsimp only at hd
  rw [key, key] at hd
  revert hd
  cases positive i <;> cases positive (K.across h i j) <;> cases decide (l.succAbove j = 1) <;>
    decide

end FurtherTheorems.GraphHQFT.Region.Star

end
