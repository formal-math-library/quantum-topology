/-
Moves carry the classes of one contact diagram to those of every other one.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Assembly.Proofs.ContactElement
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.ThreadedClasses
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.ThreadedDual
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.Proofs.ContactStrips

/-!
# Contact diagrams of one contact structure

Two contact diagrams of one contact structure have open books that support it.  Loops dual to the
strips of the second book are threaded through the first one, away from strips near its arcs, and so
moves carry the classes on the distinguished generator of the first diagram to those of the second.

## Main result

* `FurtherProofs.ContactClass.hasCarriedDiagrams`: the classes are carried.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **Moves carry the classes of contact diagrams** of one contact structure to each other. -/
theorem hasCarriedDiagrams (o : Manifold.Orientation (𝓡 3) M) (w : M)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) : HasCarriedDiagrams o w α := by
  intro s v v' x x' hx hx'
  obtain ⟨n, L, π, T, A, hsup, hL0, hA, hAP, hAL, hconn, hwA, hw, hU⟩ := exists_isStripBook hx
  obtain ⟨n', L', π', T', A', hsup', -, -, -, -, -, -, hw', hU'⟩ := exists_isStripBook hx'
  obtain ⟨d', δ', F', hB', -, hwF', ⟨η', hη', hcl'⟩, -⟩ := hU' univ isOpen_univ (subset_univ _)
  have hv' := hB'.ae_exists_turn_vertex hw' hwF'
  rcases Nat.eq_zero_or_pos d' with rfl | hd'
  · -- the second page is a disc, and its diagrams have one generator
    obtain ⟨c, hc, h1⟩ := exists_abs_lt_of_ae hv' (lt_min hη' (by norm_num : (0 : ℝ) < 1 / 4))
    obtain ⟨hc₁, hc₂⟩ := lt_min_iff.1 hc
    obtain ⟨v₂, H', x₂, hH', hx₂⟩ := h1 hc₂ s
    have hg : v₂.diagram.genus = 0 := by
      obtain ⟨e, -⟩ := hx₂
      have := Fintype.card_congr e
      simp only [Fintype.card_fin] at this
      omega
    exact (carriesClasses_of_forall_eq fun y _ => eq_of_genus_eq_zero hg y x₂).trans
      (hcl' c hc₁ v₂ H' x₂ hH' hx₂).2
  obtain ⟨ψ, g, V, N, a, b, θ, S, e, τ, hψ, hψw, hg, hV, hthr, hfor, hfN, hdisj⟩ :=
    exists_isThreadedLoops_of_isSupportingOpenBook hsup hA.isClosed hAP hAL ⟨hw, hwA⟩ hconn hsup'
      hd' hB' hw' hwF'
  have hB₁ := hB'.mapDiffeo (ψ 1) (o.preserves_of_diffeomorph_family ψ hψ.1 hψ.2.1 1)
  have hg₁ := hg.mapDiffeo (ψ 1)
  rw [hψw 1] at hg₁
  -- strips near the arcs of the first diagram miss the threaded loops
  obtain ⟨d, δ, F, hB, hFU, hwF, ⟨η, hη, hcl⟩, -⟩ := hU (⋃ i, ψ 1 ∘ g i '' Icc 0 1)ᶜ
    (isCompact_iUnion fun i =>
      isCompact_Icc.image (hg₁.contMDiff i).continuous).isClosed.isOpen_compl
    (subset_compl_comm.1 (iUnion_subset fun i => (hdisj i).subset_compl_right))
  obtain ⟨η₁, hη₁, h⟩ := hB.ae_carriesClasses_of_isThreadedLoops hd' hL0 hw hB₁ hg₁
    (fun i k => disjoint_left.2 fun y hy hyk => hFU k hyk (mem_iUnion.2 ⟨i, hy⟩)) hV hthr hfor hfN
    (s := s)
  obtain ⟨c, hc, ⟨h1, h2⟩, h3⟩ := exists_abs_lt_of_ae
    ((h.and (hB.ae_exists_turn_vertex hw hwF)).and hv')
    (lt_min (lt_min hη hη') (lt_min hη₁ (by norm_num : (0 : ℝ) < 1 / 4)))
  simp only [lt_min_iff] at hc
  obtain ⟨⟨hc₁, hc₂⟩, hc₃, hc₄⟩ := hc
  obtain ⟨v₁, H, x₁, hH, hx₁⟩ := h2 hc₄ s
  obtain ⟨v₂, H', x₂, hH', hx₂⟩ := h3 hc₄ s
  obtain ⟨v₃, x₃, H₃, hH₃, hx₃, -, h₃⟩ := exists_carriesClasses_mapDiffeo hψ hψw v₂ hH' hx₂
  exact (hcl c hc₁ v₁ H x₁ hH hx₁).1.trans ((h1 hc₃ hH hH₃ hx₁ hx₃).trans
    (h₃.trans (hcl' c hc₂ v₂ H' x₂ hH' hx₂).2))

end FurtherProofs.ContactClass
