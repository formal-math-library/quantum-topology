/-
Births of nodes of Morse functions which add a pair to a diagram read on a node.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.OneTwo
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.TwoThree
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.ReadingMoves
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.AtPoint
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.GenericPoint
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.MiddleBirth
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.MoveCut

/-!
# Births realised by nodes

A birth is put into a Morse function at a generic point of the level of a node, off a guard.  The
new function has a node which is one birth and isotopies away from the old one, so an isotopic
diagram with a cancelling pair, or with a distant unknot, added is read on it.

## Main results

* `HandleCalculus.exists_node_reading_cancellingPair`: the cancelling pair;
* `HandleCalculus.exists_node_reading_unknotAddition`: the distant unknot.
-/

noncomputable section

open Set Filter Metric Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Cerf

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 4) M} {D : KirbyDiagram}
  {f : M → ℝ} {N : Cerf.Node M}

/-- A reading stays one along isotopies of tubes, in either direction. -/
theorem IsReading.of_eqvGen_isTubeIsotopy {A B : Cerf.Node M}
    (h : Relation.EqvGen (fun A B : Cerf.Node M => A.IsMove B ∧ A.IsTubeIsotopy B) A B) :
    IsReading A o D ↔ IsReading B o D := by
  induction h with
  | rel A B h =>
    exact ⟨fun hD => hD.of_isTubeIsotopy h.1.1 h.1.2.1 h.2,
      fun hD => hD.of_isTubeIsotopy h.1.2.1 h.1.1 h.2.symm⟩
  | refl A => exact Iff.rfl
  | symm A B _ ih => exact ih.symm
  | trans A B C _ _ ih ih' => exact ih.trans ih'

variable [CompactSpace M] [ConnectedSpace M]

/-- A node with the same reading whose cut is the function less a constant near a point off its
guard. -/
theorem exists_reading_birthSite (hf : IsMorseFunction (𝓡 4) f) (hN : Cerf.IsNodeOf f N)
    (hD : IsReading N o D) :
    ∃ (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M) (N₁ : Cerf.Node M)
      (c : Fin N₁.count → ℂ × ℂ → M) (T r : ℝ) (x : M),
      IsPseudoGradient f X ∧ IsFieldNode X φ N₁ ∧ IsGuard X φ N₁ c T r ∧ IsReading N₁ o D ∧
        x ∉ guardSet φ c T r ∧ ¬IsCriticalPoint (𝓡 4) f x ∧
        N₁.cut =ᶠ[𝓝 x] fun y => f y - f x := by
  obtain ⟨X, φ, hX, hN⟩ := hN
  obtain ⟨x, hxc, hxq⟩ := (dense_setOf_crossed hN hf hX).nonempty
  obtain ⟨g, hg, hzg, hge⟩ := hN.exists_cut_eq_sub hf hX hxc
  have hN₁ := hN.recut hf hX hg hzg
  obtain ⟨c, T, r, hgd, hxgd⟩ := exists_isGuard hN₁ hxq
  exact ⟨X, φ, N.recut φ g, c, T, r, x, hX, hN₁, hgd,
    hD.of_isAmbient hN.isRegular hN₁.isRegular (Node.isAmbient_recut hX hf hN hg hzg), hxgd,
    fun hc => hN.isFlowCut.field_ne_zero hX.contMDiff_field hN.isFlow hxc (hX.eq_zero x hc), hge⟩

/-- **A cancelling pair is realised by a node**: some node of some Morse function reads a diagram
with a cancelling pair added to one isotopic to a diagram read on a given node. -/
theorem exists_node_reading_cancellingPair (hf : IsMorseFunction (𝓡 4) f)
    (hN : Cerf.IsNodeOf f N) (hD : IsReading N o D) :
    ∃ (f₂ : M → ℝ) (N₂ : Cerf.Node M) (D₁ D₂ : KirbyDiagram), IsMorseFunction (𝓡 4) f₂ ∧
      Cerf.IsNodeOf f₂ N₂ ∧ D.IsIsotopic D₁ ∧ D₁.IsCancellingPair D₂ ∧ IsReading N₂ o D₂ := by
  obtain ⟨X, φ, N₁, c, T, r, x, hX, hN₁, hgd, hD₁, hxgd, hxc, hev⟩ :=
    exists_reading_birthSite hf hN hD
  obtain ⟨a, ψ, G', hb, hG', hsub, -⟩ := exists_isBirth_of_not_isCriticalPoint hf hxc
    (inter_mem ((hgd.isCompact_guardSet hN₁.isFlow).isClosed.isOpen_compl.mem_nhds hxgd) hev)
    (j := 1) (by norm_num)
  have hflat : ∀ y ∈ ψ.source, N₁.cut y = a * BirthModel.flat (morseSign 1) (ψ y) := fun y hy => by
    rw [show N₁.cut y = f y - f x from (hsub hy).2, hb.eq_flat y hy]
    ring
  obtain ⟨Y, φ', N', hY, -, -, hN', -, A, B, hA, hA', hB, hbirth, hiso⟩ :=
    hgd.exists_move_oneTwo hN₁ hX hb hf hG'.1 (fun y hy => (hsub hy).1) hflat
      fun _ hY _ => exists_isFlowOf hY
  obtain ⟨N'', D₁, D₂, hN'', htub, hD₂, hDD, hpair⟩ :=
    exists_isReading_of_isBirthOneTwo hB.1 hB.2.1 hbirth (hD₁.of_isTubeIsotopy hA.1 hA.2.1 hA')
  exact ⟨G', N', D₁, D₂, hG', ⟨Y, φ', hY, hN'⟩, hDD, hpair,
    (IsReading.of_eqvGen_isTubeIsotopy hiso).1
      (hD₂.of_isTubeIsotopy hN'' hB.2.1 htub.symm)⟩

/-- **A distant unknot is realised by a node**: some node of some Morse function reads a diagram
with a distant unknot added to one isotopic to a diagram read on a given node. -/
theorem exists_node_reading_unknotAddition (hf : IsMorseFunction (𝓡 4) f)
    (hN : Cerf.IsNodeOf f N) (hD : IsReading N o D) :
    ∃ (f₂ : M → ℝ) (N₂ : Cerf.Node M) (D₁ D₂ : KirbyDiagram), IsMorseFunction (𝓡 4) f₂ ∧
      Cerf.IsNodeOf f₂ N₂ ∧ D.IsIsotopic D₁ ∧ D₁.IsUnknotAddition D₂ ∧ IsReading N₂ o D₂ := by
  obtain ⟨X, φ, N₁, c, T, r, x, hX, hN₁, hgd, hD₁, hxgd, hxc, hev⟩ :=
    exists_reading_birthSite hf hN hD
  obtain ⟨ε, hε, hεk⟩ :=
    Metric.eventually_nhds_iff.1 (eventually_isFlowCut_add_const hN₁ hgd)
  have hnear : ∀ᶠ y in 𝓝 x, |f y - f x| < ε :=
    (continuous_abs.comp (hf.1.continuous.sub continuous_const)).continuousAt
      (eventually_lt_nhds (show |f x - f x| < ε by simpa))
  obtain ⟨a, ψ, G', hb, hG', hsub, -⟩ := exists_isBirth_of_not_isCriticalPoint hf hxc
    (inter_mem (inter_mem
      ((hgd.isCompact_guardSet hN₁.isFlow).isClosed.isOpen_compl.mem_nhds hxgd) hev) hnear)
    (j := 2) (by norm_num)
  have hsmall : dist (a * 100000) 0 < ε := by
    have ht : BirthModel.axisPoint 3 128 ∈ ψ.target :=
      hb.closedBall_subset (by simp [BirthModel.axisPoint])
    have hy := ψ.map_target ht
    have hW : |f (ψ.symm (BirthModel.axisPoint 3 128)) - f x| < ε := (hsub hy).2
    rw [hb.eq_flat _ hy, ψ.right_inv ht, add_sub_cancel_right] at hW
    simp [BirthModel.flat, BirthModel.transForm, abs_mul, abs_of_pos hb.scale_pos] at hW
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hb.scale_pos]
    norm_num at hW ⊢
    nlinarith [hb.scale_pos]
  obtain ⟨hh₂, hz₂, hbe, hab⟩ := hεk hsmall
  have hN₂ := hN₁.recut hf hX hh₂ hz₂
  have hflat : ∀ y ∈ ψ.source,
      N₁.cut y + a * 100000 = a * (BirthModel.flat (morseSign 2) (ψ y) + 100000) := fun y hy => by
    rw [show N₁.cut y = f y - f x from (hsub hy).1.2, hb.eq_flat y hy]
    ring
  obtain ⟨Y, φ', N', hY, -, -, hN', -, A, B, hA, hA', hB, hbirth, hiso⟩ :=
    (hgd.recut hN₁.isFlow (h := fun y => N₁.cut y + a * 100000) hbe hab).exists_move_twoThree
      hN₂ hX hb hf.1 hG'.1 (fun y hy => (hsub hy).1.1) hflat
        fun _ hY _ => exists_isFlowOf hY
  have hD₂' := hD₁.of_isAmbient hN₁.isRegular hN₂.isRegular
    (Node.isAmbient_recut hX hf hN₁ hh₂ hz₂)
  obtain ⟨N'', D₁', D₂, hN'', htub, hD₂, hDD, hadd⟩ :=
    exists_isReading_of_isBirthTwoThree hB.1 hB.2.1 hbirth
      (hD₂'.of_isTubeIsotopy hA.1 hA.2.1 hA')
  exact ⟨G', N', D₁', D₂, hG', ⟨Y, φ', hY, hN'⟩, hDD, hadd,
    (IsReading.of_eqvGen_isTubeIsotopy hiso).1
      (hD₂.of_isTubeIsotopy hN'' hB.2.1 htub.symm)⟩

end HandleCalculus

end
