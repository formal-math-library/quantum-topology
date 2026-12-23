/-
A second open book whose loops are threaded through a first one.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.LoopEnd
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.HalfTwistStep
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Proofs.LoopChain

/-!
# Dual loops threaded through an open book

If the dual loops of a second open book are threaded through a first one, and a field along them
moves them forward and turns the pages of the second book, then the class of the first book goes
over to that of the second one: half twists lead from the first book to one that has the loops in a
page, each across one strip.

## Main result

* `FurtherProofs.ContactClass.IsStripBook.ae_carriesClasses_of_isThreadedLoops`.
-/

open Set Topology ContactClass FloerAnalysis HeegaardFloer
open FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (IsPageTurn)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {n n' d d' : ℕ} {L : Knot.Link (𝓡 3) M n}
  {L' : Knot.Link (𝓡 3) M n'} {T : Knot.Tube L} {T' : Knot.Tube L'} {ρ ρ' : M → ℂ} {δ δ' : ℝ}
  {F : Fin d → ℝ × ℝ → M} {F' : Fin d' → ℝ × ℝ → M} {w : M}

/-- **The classes of a first book go over to a second one** whose dual loops are threaded through
the first. -/
theorem IsStripBook.ae_carriesClasses_of_isThreadedLoops (hd' : 0 < d') (hB : IsStripBook o T ρ δ F)
    (hρ0 : ∀ x ∈ L.carrier, ρ x = 0) (hw : w ∈ openPage L ρ) (hB' : IsStripBook o T' ρ' δ' F')
    {K : Fin d' → ℝ → M} (hg : IsDualLoops ρ' L' F' w K)
    (hKF : ∀ i k, Disjoint (K i '' Icc 0 1) (F k '' (Icc 0 1 ×ˢ Icc (-1) 1)))
    {v : (x : M) → TangentSpace (𝓡 3) x} (hv : IsTurningField L.carrier ρ v) {a b : Fin d' → ℝ}
    {φ : M → ℝ} {ι : Type*} {S : Finset ι} {c : ι → ℝ → M} {τ : ι → ℝ}
    (hK : IsThreadedLoops L.carrier ρ v w K a b φ S c τ) {N : (x : M) → TangentSpace (𝓡 3) x}
    (hN : IsForward o L.carrier ρ (⋃ i, K i '' Icc 0 1) φ N)
    (hNρ' : ∀ x ∈ ⋃ i, K i '' Icc 0 1, 0 < rate (fun y => -(ρ' y).im) x (N x))
    {s : Manifold.VectorFieldClass (𝓡 3) M} :
    ∃ η > 0, ∀ᵐ c : ℝ, |c| < η → ∀ {v v' : FloerVertex (reversedBased o w) Flavour.hat s}
      {H H' : ℝ → M ≃ₜ M} {x : v.diagram.Generator} {x' : v'.diagram.Generator},
      IsPageTurn L ρ H → IsPageTurn L' ρ' H' → IsBookGenerator T ρ δ F H c v.diagram x →
        IsBookGenerator T' ρ' δ' F' H' c v'.diagram x' → CarriesClasses v {x} v' {x'} := by
  have : Nonempty (Fin d') := Fin.pos_iff_nonempty.1 hd'
  have hoff : ∀ᶠ x in 𝓝ˢ (⋃ i, K i '' Icc 0 1), x ∉ ⋃ i, range (L' i) :=
    L'.isClosed_carrier.isOpen_compl.mem_nhdsSet.2 fun x hx => by
      obtain ⟨i, u, -, rfl⟩ := mem_iUnion.1 hx
      exact (hg.mem_page i u).2
  obtain ⟨ψ, n₁, d₁, L₁, T₁, ρ₁, δ₁, F₁, j, hψ, hψw, hB₁, hw₁, hwF₁, htwists, hj, -, hpage, hKF₁,
    hcross, hdir⟩ := (hK.isLoopBook hB hρ0 hw (fun k => disjoint_left.1 (hKF ⟨0, hd'⟩ k)
      ⟨0, by simp, hK.apply_zero _⟩) hKF hv).hasLoopBook hN (f := fun y => -(ρ' y).im)
      (hoff.mono fun x hx => (Complex.imCLM.contDiff.neg.contMDiff (n := ∞)).contMDiffAt.comp x
        (hB'.isOpenBook.1 x hx).1) (fun x hx => by
        obtain ⟨i, u, -, rfl⟩ := mem_iUnion.1 hx
        simp [(hg.mem_page i u).1]) hNρ'
  -- the second book is moved along
  have hB₂ := hB'.mapDiffeo (ψ 1) (o.preserves_of_diffeomorph_family ψ hψ.1 hψ.2.1 1)
  have hg₂ := hg.mapDiffeo (ψ 1)
  rw [hψw 1] at hg₂
  obtain ⟨η, hη, h⟩ := hB₁.exists_carriesClasses_of_loops hd' hB₂ hg₂ hpage hj hKF₁ hcross
    fun x hx => by
      obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨y, h1, h2⟩ := hdir i u hu
      obtain ⟨h3, h4⟩ := hg₂.mem_page i u
      exact ⟨y, h2, h1.trans_eq (rate_neg_im (hB₂.isOpenBook.1 _ h4).1 h3 _)⟩
  refine ⟨min η (1 / 4), by positivity, ?_⟩
  filter_upwards [htwists.shareClasses hB hw, hB₁.ae_exists_turn_vertex hw₁ hwF₁] with c hc hc₁ hcη
    v v' H H' x x' hH hH' hx hx'
  obtain ⟨hcη, hc4⟩ := lt_min_iff.1 hcη
  obtain ⟨v₁, H₁, x₁, hH₁, hx₁⟩ := hc₁ hc4 s
  obtain ⟨v₂, x₂, H₂, hH₂, hx₂, -, h₂⟩ := exists_carriesClasses_mapDiffeo hψ hψw v' hH' hx'
  exact (hc hc4 hH hH₁ hx hx₁).1.trans ((h c hcη hH₁ hH₂ hx₁ hx₂).trans h₂)

end FurtherProofs.ContactClass
