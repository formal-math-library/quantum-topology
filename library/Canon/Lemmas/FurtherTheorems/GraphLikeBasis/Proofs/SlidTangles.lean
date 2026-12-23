/-
Flat tangles with a diagram which slides along the edges of a fork.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatCurves
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.CollaredFork
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.CollaredStates
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DrawnDiagram
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.FlatMaps
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.PlanarDiagrams
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.RawMoved
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.SlidPairs
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.TwoCables
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.VerticalFramings

/-!
# A diagram slides along the edges of a fork

In a planar handlebody a diagram on the first edge of a fork, next to the banded point, slides to
the third edge.

## Main results

* `FurtherTheorems.GraphLikeBasis.isMoved_of_slide`: flat tangles over the two states are isotopic.
* `FurtherTheorems.GraphLikeBasis.exists_equiv_slide`: the map of a diagram at the banded point gives a
  flat tangle with a diagram on the third edge.
-/

open scoped Manifold ContDiff
open BordismB WRT Set Function TemperleyLiebB Skein Skein.StripGraph FurtherTheory.ColouredRelUnique
open Canon.TL (diagram)
open FurtherNotions.PointAction

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- Diagrams moved between two edges, in one order of the strands or the other, and turned. -/
theorem exists_equiv_diagram_slide {k : Type} [CommRing k] {δ : k} {m n : ℕ} (hn : n = m)
    (hm : ∀ r : ℕ, r < m → IsUnit ((Polynomial.Chebyshev.S k r).eval δ)) (r r' : Bool)
    {τ : Fin m → Fin m} (hτ : τ = id ∨ τ = Fin.rev) {τ' : Fin n → Fin n}
    (hτ' : τ' = id ∨ τ' = Fin.rev) :
    ∃ Φ : Diagram m m ≃ Diagram n n,
      (∀ M, (TL.basis k δ n).repr (jonesWenzl k δ n) (Φ M) =
        (TL.basis k δ m).repr (jonesWenzl k δ m) M) ∧
      ∀ M, ∃ E : Diagram m m,
        (∀ x, E.1 ((bif r then Sum.swap else id) (Sum.map τ τ x)) =
          (bif r then Sum.swap else id) (Sum.map τ τ (M.flip.1 x))) ∧
        ∀ c, E.1 ((bif r' then Sum.swap else id)
          (Sum.map (fun i => (τ' i).cast hn) (fun i => (τ' i).cast hn) c)) =
            (bif r' then Sum.swap else id)
              (Sum.map (fun i => (τ' i).cast hn) (fun i => (τ' i).cast hn) ((Φ M).1 c)) := by
  subst hn
  obtain ⟨Ψ, hΨ, hc⟩ := exists_equiv_diagram_reparam hm r hτ
  obtain ⟨Ψ', hΨ', hc'⟩ := exists_equiv_diagram_reparam hm r' hτ'
  refine ⟨(Equiv.mk Diagram.flip Diagram.flip Diagram.flip_flip Diagram.flip_flip).trans
    (Ψ.trans Ψ'.symm), fun M => ?_, fun M => ⟨Ψ M.flip, hΨ _, fun c => ?_⟩⟩
  · rw [← hc', ← jonesWenzl_repr_flip hm M, ← hc M.flip]
    exact congrArg _ (Ψ'.apply_symm_apply _)
  · have h := hΨ' (Ψ'.symm (Ψ M.flip)) c
    rwa [Ψ'.apply_symm_apply] at h

section Circles

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  {nV nE nV' nE' g : ℕ} {G : StripGraph F nV nE} {loop : Fin g → Fin nE} {h₁ h₂ h₃ : Fin nE × Bool}
  {G' : StripGraph F nV' nE'} {loop' : Fin g → Fin nE'} {f : Fin nV' ↪ Fin nV}
  {k : Fin nE' ↪ Fin nE}

omit [T2Space F] in
/-- The edges of a fork are no loops. -/
theorem IsFork.ne_of_ends_eq (hf : IsFork G h₁ h₂ h₃) {e : Fin nE}
    (he : G.ends e false = G.ends e true) : h₁.1 ≠ e ∧ h₂.1 ≠ e ∧ h₃.1 ≠ e := by
  have key : ∀ h : Fin nE × Bool, G.ends h.1 h.2 ≠ G.ends h.1 !h.2 → h.1 ≠ e := by
    rintro ⟨e', b⟩ h rfl
    cases b
    exacts [h he, h he.symm]
  exact ⟨key _ hf.fst_ne.2.2, key _ hf.symm.fst_ne.2.2, key _ hf.ends_ne_ends⟩

/-- Circles round loops remain such if a fork is contracted. -/
theorem IsContraction.exists_isTangleState_circle (hc : IsContraction G loop h₁ h₂ h₃ G' loop' f k)
    (hf : IsFork G h₁ h₂ h₃) (hw : (G.halfEdges (G.ends h₃.1 !h₃.2)).card ≠ 1) {e : Fin nE'}
    (he : G.ends (k e) false = G.ends (k e) true)
    {D : ∀ e', Diagram ((Pi.single (k e) 1 : Fin nE → ℕ) e') ((Pi.single (k e) 1 : Fin nE → ℕ) e')}
    {Z : Set F} (hZ : G.IsTangleState (Pi.single (k e) 1) D Z) :
    ∃ D', G'.IsTangleState (Pi.single e 1) D' Z := by
  obtain ⟨n1, n2, n3⟩ := hf.ne_of_ends_eq he
  have hcol : (Pi.single (k e) 1 : Fin nE → ℕ) ∘ k = Pi.single e 1 := by
    funext e'
    simp [Pi.single_apply, k.injective.eq_iff]
  have h0 : ∀ i, i ≠ k e → (Pi.single (k e) 1 : Fin nE → ℕ) i = 0 := fun i hi =>
    Pi.single_eq_of_ne hi 1
  exact hcol ▸ ⟨_, hc.isTangleState hf hw hZ (h0 _ n2) ((h0 _ n1).trans (h0 _ n3).symm)
    (eq_id_of_eq_zero (h0 _ n1) _) (eq_id_of_eq_zero (h0 _ n3) _)⟩

end Circles

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE : ℕ} {S E : ExtendedSurface} {P : BandedPoints S}
  {H : ExtendedBordismB E S} {G : StripGraph F nV nE} {h₁ h₂ h₃ : Fin nE × Bool}
  {κ : H.toBordismB.carrier → F × ℝ} {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ}

/-- The third edge of a fork does not reach the rim. -/
theorem IsFork.shadow_notMem (hf : IsFork G h₁ h₂ h₃)
    (hw : (G.halfEdges (G.ends h₃.1 !h₃.2)).card ≠ 1) (hκ : IsFlatPresentation G o point P H κ)
    {y : S.surface.carrier} (hy : y ∈ levelZero H κ) :
    shadow H κ 0 y ∉ G.disc (G.ends h₃.1 !h₃.2) ∪ edgeStrip G h₃.1 := fun h => by
  obtain ⟨i, t, ht, rfl⟩ := hκ.exists_mem_interval hy
    (h.imp (fun h => mem_iUnion₂.2 ⟨_, hw, h⟩) fun h => mem_iUnion.2 ⟨_, h⟩)
  obtain ⟨l, hl, -, ε, hε, hi⟩ := hκ.ends i
  have hl1 := (Finset.mem_filter.1 hl).2
  have hs : shadow H κ 0 (P.interval i t) ∈ stripEnd G l :=
    ⟨ε * t, sign_mul_mem hε ht, by rw [shadow, hi t ht]⟩
  have key : ∀ b, G.ends l.1 l.2 ≠ G.ends h₃.1 b := fun b h => by
    rw [h] at hl1
    rcases Bool.eq_or_eq_not b h₃.2 with rfl | rfl
    exacts [by rw [hf.card] at hl1; norm_num at hl1, hw hl1]
  rcases h with h | ⟨q, hq, h⟩
  · exact disjoint_left.1 (G.disjoint_disc _ _ (key _)) (stripEnd_subset_disc G l hs) h
  · obtain ⟨t', ht', h'⟩ := hs
    exact key l.2 (by rw [(G.strip_injective _ _ _ (end_mem l.2 ht') _ hq (h'.trans h.symm)).1])

variable [T2Space F] [IsEmpty E.surface.carrier] {ρ : F → ℝ} {c : ℝ → F} {B : Set F}
  {i₁ i₂ : Fin P.count} {σ : Fin nE → ℕ}

/-- **A diagram slides along the strands of a fork.**  Two flat tangles over states of the graph
with the same diagram, on the third edge of the fork or on the first one, are isotopic. -/
theorem isMoved_of_slide (hκ : IsFlatPresentation G o point P H κ)
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) {d : ℝ} (hd : 0 < d)
    (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, Manifold.halfLineCoord q.1 < d →
      ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ))
    (hi₁ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₁ 0)) =
      (G.strip h₁.1 (if !h₁.2 then 1 else 0, 0), 0))
    (hi₂ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₂ 0)) =
      (G.strip h₂.1 (if !h₂.2 then 1 else 0, 0), 0))
    (hB : IsForkDisc G h₁ h₂ h₃ ρ c B) (hf : IsFork G h₁ h₂ h₃)
    (hw : (G.halfEdges (G.ends h₃.1 !h₃.2)).card ≠ 1) {U : Set ℂ} (ψ : F ≃ₜ U) {n : ℕ}
    {e : Fin n ↪ Fin P.count} {j : Fin n} (hj : e j = i₁) (he : ∀ i, i ∈ range e ↔ i ≠ i₂)
    (hσ₂ : σ h₂.1 = 0) (hσ₃ : σ h₁.1 = σ h₃.1)
    (hσ : ∀ h ∈ G.pointEnds, h.1 ≠ h₁.1 → h.1 ≠ h₂.1 → σ h.1 = point (G.ends h.1 h.2))
    {ι : Type*} {s : Finset ι} {f : ι → Fin nE}
    (hloop : ∀ q ∈ s, G.ends (f q) false = G.ends (f q) true)
    {D₁ D₂ : ∀ e, Diagram (σ e) (σ e)} {T₁ T₂ : Set H.toBordismB.carrier}
    (hT₁ : (fusedPoints P e j (σ h₁.1)).IsTangle H.toBordismB.outCollar T₁)
    (hT₂ : (fusedPoints P e j (σ h₁.1)).IsTangle H.toBordismB.outCollar T₂)
    (hS₁ : IsCollaredState G (fusedPoints P e j (σ h₁.1)) H κ f s σ D₁ T₁)
    (hS₂ : IsCollaredState G (fusedPoints P e j (σ h₁.1)) H κ f s σ D₂ T₂)
    (hD₁ : D₁ h₁.1 = Diagram.id _) (hD₂ : D₂ h₃.1 = Diagram.id _)
    (hD : ∀ e, e ≠ h₁.1 → e ≠ h₃.1 → D₁ e = D₂ e) {θ : Fin (σ h₃.1) → Fin (σ h₁.1)}
    (hθ : Bijective θ) (hθC : ∀ (D : ∀ e, Diagram (σ e) (σ e)) (C : Set F), G.IsTangleState σ D C →
      IsCompact C → ∀ k, connectedComponentIn (C ∩ G.disc (G.ends h₃.1 h₃.2))
        (G.endPoint σ h₃.1 h₃.2 k) ∩ G.vertexPoints σ (G.ends h₃.1 h₃.2) =
          {G.endPoint σ h₃.1 h₃.2 k, G.endPoint σ h₁.1 h₁.2 (θ k)})
    (hslide : ∀ c, (D₂ h₁.1).1 (slide h₁ h₃ θ c) = slide h₁ h₃ θ ((D₁ h₃.1).1 c)) :
    IsMoved H.toBordismB.orientation {x | (𝓡∂ (2 + 1)).IsInteriorPoint x} T₁ T₂ := by
  classical
  obtain ⟨C₁, Z₁, l₁, K₁, hC₁, hZ₁, hl₁, hF₁⟩ := hS₁
  obtain ⟨C₂, Z₂, l₂, K₂, hC₂, hZ₂, hl₂, hF₂⟩ := hS₂
  have hκc := hκ.contMDiff.continuous
  obtain ⟨hc₁, hZc₁⟩ := hF₁.isCompact hκc (fun q hq => (hZ₁ q hq).1) hl₁
  obtain ⟨hc₂, hZc₂⟩ := hF₂.isCompact hκc (fun q hq => (hZ₂ q hq).1) hl₂
  obtain ⟨ε₁, hε₁, hv₁, -⟩ := hF₁.exists_isVertical hκ.injective hd hlev fun q hq => (hZ₁ q hq).1
  obtain ⟨ε₂, hε₂, hv₂, -⟩ := hF₂.exists_isVertical hκ.injective hd hlev fun q hq => (hZ₂ q hq).1
  -- what happens near the rim
  set W := G.disc (G.ends h₃.1 !h₃.2) ∪ edgeStrip G h₃.1 with hWdef
  have hWc : IsCompact W := (isCompact_disc G _).union (isCompact_strip G _)
  obtain ⟨ε₃, hε₃, hW⟩ := exists_shadow_notMem hκc hWc hWc.isClosed
    fun y hy h => absurd h (hf.shadow_notMem hw hκ hy)
  obtain ⟨ε₄, hε₄, hnot⟩ := hB.exists_shadow_notMem hf hκ hρ hr h0
  obtain ⟨ε₅, hε₅, hst⟩ := exists_isTangleState_collared hκ hρ hr h0 hi₁ hi₂ hB hf hC₁ hD₁
    (eq_id_of_eq_zero hσ₂ _) hε₁ hv₁
  obtain ⟨ε₆, hε₆, hci₁⟩ := exists_isTangleState_circles hκ hρ hr h0 hi₁ hi₂ hB hf hloop hZc₁
    fun q hq => (hZ₁ q hq).2
  obtain ⟨ε₇, hε₇, hci₂⟩ := exists_isTangleState_circles hκ hρ hr h0 hi₁ hi₂ hB hf hloop hZc₂
    fun q hq => (hZ₂ q hq).2
  obtain ⟨ε, δ, β, q, G', hε, hp, hG, hκ'⟩ := hB.exists_isCollaredGraph hf hκ hρ hr h0 hd hlev hi₁
    hi₂ (lt_min (lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)) (lt_min hε₅ (lt_min hε₆ hε₇)))
  simp only [lt_min_iff] at hε
  obtain ⟨⟨⟨hε₁', hε₂'⟩, hε₃', hε₄'⟩, hε₅', hε₆', hε₇'⟩ := hε
  have hlt : ∀ {ε' r : ℝ}, ε < ε' → r ∈ Ico 0 ε → r ∈ Ico 0 ε' := fun h hr => ⟨hr.1, hr.2.trans h⟩
  replace hv₁ : IsVertical H κ ε C₁ := fun y hy r hr => hv₁ y hy r (hlt hε₁' hr)
  replace hv₂ : IsVertical H κ ε C₂ := fun y hy r hr => hv₂ y hy r (hlt hε₂' hr)
  replace hnot : ∀ y ∈ levelZero H κ, ∀ r ∈ Ico 0 ε, ∀ r' ∈ Ico 0 ε, shadow H κ r y ∈ B →
      shadow H κ r' y ∉ offFork G h₁ h₂ h₃ := fun y hy r hr r' hr' =>
    hnot y hy r (hlt hε₄' hr) r' (hlt hε₄' hr')
  have hC₁' := hst ε δ β q G' hε₅' hp hG
  have hz := hp.pos.trans hp.depth_lt
  -- the contraction of the new graph
  have hf' := hf.congr hG.ends
  have hhe := halfEdges_congr hG.ends
  have hw' : (G'.halfEdges (G'.ends h₃.1 !h₃.2)).card ≠ 1 := by rwa [hhe, hG.ends]
  obtain ⟨nV', nE', Γ, loop', v, k, hc⟩ :=
    hf'.exists_isContraction (loop := (Fin.elim0 : Fin 0 → Fin nE)) fun i => i.elim0
  obtain ⟨e₃, he₃⟩ := hc.exists_edge hf'
  have hx : v (Γ.ends e₃ h₃.2) = G'.ends h₃.1 h₃.2 := by rw [hc.ends, he₃]
  have hi : ∀ {h : Fin nE × Bool} {i : Fin P.count},
      G'.strip h.1 = collarStrip H κ P δ i ∘ turnStrip (!h.2) →
      κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i 0)) =
        (G.strip h.1 (if !h.2 then 1 else 0, 0), 0) →
      κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i 0)) =
        (G'.strip h.1 (if !h.2 then 1 else 0, 0), 0) := fun hs hi => by
    rw [hs, comp_apply, turnStrip_end, Bool.xor_self, if_neg Bool.false_ne_true, collarStrip_zero,
      hi]
  have hκΓ := hc.isFlatPresentation hf' hw' hκ' (hi hG.left hi₁) (hi hG.right hi₂) (j := e)
    (Set.ext fun i => (he i).trans mem_compl_singleton_iff.symm) hx (c := σ h₁.1)
    (colour := update (fun l => P.colour (e l)) j (σ h₁.1)) fun l => by
      by_cases hl : l = j
      · rw [hl, update_self, if_pos hj]
      · rw [update_of_ne hl, if_neg fun h => hl (e.injective (h.trans hj.symm))]
  have hpoint : ∀ h ∈ Γ.pointEnds, (σ ∘ k) h.1 =
      update (point ∘ v) (Γ.ends e₃ h₃.2) (σ h₁.1) (Γ.ends h.1 h.2) := fun h hh => by
    by_cases hx' : Γ.ends h.1 h.2 = Γ.ends e₃ h₃.2
    · obtain rfl : h = (e₃, h₃.2) := Finset.mem_singleton.1 (hc.halfEdges_eq hf' hx he₃ ▸
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hx'⟩)
      rw [update_self, comp_apply, he₃, hσ₃]
    · have h1 := (Finset.mem_filter.1 hh).2
      rw [hc.card_halfEdges hf' fun h' => hx' (v.injective (h'.trans hx.symm)), hc.ends, hhe,
        hG.ends] at h1
      rw [update_of_ne hx', comp_apply, comp_apply, hc.ends, hG.ends]
      exact hσ (k h.1, h.2) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩) (hc.apply_ne _).1
        (hc.apply_ne _).2
  -- the curves lie in it
  have hstrip : ∀ {C : Set F} {D : ∀ e, Diagram (σ e) (σ e)} (_ : G.IsTangleState σ D C)
      (_ : IsVertical H κ ε C), C ∩ edgeStrip G' h₁.1 =
        G'.strip h₁.1 '' (Icc 0 1 ×ˢ range (cableCentre (σ h₁.1))) := fun hC hv =>
    hκ.inter_edgeStrip_eq hv hp.pos hp.depth_lt (hC.2.1 h₁.1 !h₁.2) hG.left hf.left hi₁
  have hsub : ∀ {C : Set F} {D : ∀ e, Diagram (σ e) (σ e)} (_ : G.IsTangleState σ D C)
      (_ : IsVertical H κ ε C), C ⊆ Γ.pointSurface := fun {C D} hC hv y hy => by
    refine (hc.pointSurface_subset_union hf' hw' (subset_pointSurface_of_isVertical hκ hi₁ hi₂ hB hf
      hp hG hv hnot (hC.1.trans subset_union_left)
      (fun y hy h => hκ.exists_mem_interval hy (hC.1 h)) hy)).resolve_right fun h => ?_
    obtain ⟨z, ⟨-, k, -⟩, -⟩ := (hκ.inter_edgeStrip_eq hv hp.pos hp.depth_lt (hC.2.1 h₂.1 !h₂.2)
      hG.right hf.right hi₂).subset ⟨hy, h⟩
    exact (hσ₂ ▸ k).elim0
  -- the circles
  have hex : ∀ q ∈ s, ∃ e', k e' = f q := fun q hq => by
    obtain ⟨n1, n2, -⟩ := hf.ne_of_ends_eq (hloop q hq)
    exact hc.exists_apply_eq n1.symm n2.symm
  have : Nonempty (Fin nE') := ⟨e₃⟩
  choose! f' hf'' using hex
  have hcirc : ∀ {Z : ι → Set F}, (∀ q ∈ s, ∃ D', G'.IsTangleState (Pi.single (f q) 1) D' (Z q)) →
      ∀ q ∈ s, ∃ D', Γ.IsTangleState (Pi.single (f' q) 1) D' (Z q) := fun {Z} h q hq => by
    have h1 := h q hq
    have h2 := hloop q hq
    rw [← hf'' q hq] at h1 h2
    obtain ⟨D', hD'⟩ := h1
    exact hc.exists_isTangleState_circle hf' hw' (by rwa [hG.ends]) hD'
  have hP : IsPaired Γ (σ ∘ k) C₁ C₂ := by
    refine isPaired_of_slide hG hc hf hw hp hB hσ₃ hσ₂ (fun y hy => ?_)
      (hp.image_range_endPoint hκ hG.left hf.left hi₁) hC₁ hC₂ hc₁ hc₂ hv₁ hv₂ hC₁'
      ((hstrip hC₁ hv₁).trans (hstrip hC₂ hv₂).symm) hD₁ hD₂ hD hθ (hθC _ _ hC₁ hc₁)
      (hθC _ _ hC₂ hc₂) hslide
    obtain ⟨z, hz, -⟩ := hκ.inside y
      (hy.imp (fun h => mem_iUnion₂.2 ⟨_, hw, h⟩) fun h => mem_iUnion.2 ⟨_, h⟩)
    have hρy : 0 ≤ ρ y := by simpa [hz] using hr.subset (mem_range_self z)
    refine ⟨hρy, hp.apply_eq_self y hρy fun y' hy' r hr h => ?_⟩
    rw [← h] at hy
    exact hW y' hy' r (hlt hε₃' hr) r (hlt hε₃' hr) hy hy
  refine hκΓ.isMoved_of_isPaired ψ hpoint (f := f') (s := s) (fun q hq => ?_) hT₁ hT₂ (hsub hC₁ hv₁)
    (hsub hC₂ hv₂) hP
    ⟨Z₁, l₁, K₁, fun q hq => ⟨(hZ₁ q hq).1, hcirc (hci₁ ε δ β _ G' hε₆' hp hG) q hq⟩, hl₁,
      hF₁.framing.isRelFramingOf, hF₁.curves, hF₁.levels⟩
    ⟨Z₂, l₂, K₂, fun q hq => ⟨(hZ₂ q hq).1, hcirc (hci₂ ε δ β _ G' hε₇' hp hG) q hq⟩, hl₂,
      hF₂.framing.isRelFramingOf, hF₂.curves, hF₂.levels⟩
  exact v.injective (by rw [hc.ends, hc.ends, hf'' q hq, hG.ends, hloop q hq])

variable {n : ℕ} {e : Fin n ↪ Fin P.count} {j : Fin n} {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p)
  (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {δ : ℂ} (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)
  (hδ0 : δ ≠ 0)

include hδ hδ0

/-- **A diagram put at a banded point slides to the third edge of the fork.** -/
theorem exists_equiv_slide (hκ : IsFlatPresentation G o point P H κ)
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) {d : ℝ} (hd : 0 < d)
    (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, Manifold.halfLineCoord q.1 < d →
      ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ))
    (hB : IsForkDisc G h₁ h₂ h₃ ρ c B)
    (hi₁ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₁ 0)) =
      (G.strip h₁.1 (if !h₁.2 then 1 else 0, 0), 0))
    (hi₂ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₂ 0)) =
      (G.strip h₂.1 (if !h₂.2 then 1 else 0, 0), 0)) (hf : IsFork G h₁ h₂ h₃)
    (hw : (G.halfEdges (G.ends h₃.1 !h₃.2)).card ≠ 1) {U : Set ℂ} (ψ : F ≃ₜ U) (hj : e j = i₁)
    (he : ∀ i, i ∈ range e ↔ i ≠ i₂) {m : ℕ}
    (hm : ∀ r : ℕ, r < m → IsUnit ((Polynomial.Chebyshev.S ℂ r).eval δ)) (hσ₁ : σ h₁.1 = m)
    (hσ₂ : σ h₂.1 = 0) (hσ₃ : σ h₃.1 = m)
    (hσ : ∀ h ∈ G.pointEnds, h.1 ≠ h₁.1 → h.1 ≠ h₂.1 → σ h.1 = point (G.ends h.1 h.2))
    {D : ∀ e, Diagram (σ e) (σ e)} (h₁D : D h₁.1 = Diagram.id _) (h₃D : D h₃.1 = Diagram.id _)
    {ι : Type*} {s : Finset ι} {f : ι → Fin nE}
    (hloop : ∀ q ∈ s, G.ends (f q) false = G.ends (f q) true) {T : Set H.toBordismB.carrier}
    (hT : (fusedPoints P e j m).IsTangle H.toBordismB.outCollar T)
    (h : IsCollaredState G (fusedPoints P e j m) H κ f s σ D T) :
    ∃ Φ : Diagram m m ≃ Diagram (σ h₃.1) (σ h₃.1),
      (∀ M, (TL.basis ℂ δ _).repr (jonesWenzl ℂ δ _) (Φ M) =
        (TL.basis ℂ δ m).repr (jonesWenzl ℂ δ m) M) ∧
      ∀ (M : Diagram m m) (T' : Set H.toBordismB.carrier)
        (hT' : (fusedPoints P e j m).IsTangle H.toBordismB.outCollar T'),
        IsCollaredState G (fusedPoints P e j m) H κ f s σ (update D h₃.1 (Φ M)) T' →
          fusedMap P e j hp hA m m (diagram δ (Diagram.toMatching M))
              (rawMk p A (P := fusedPoints P e j m) ⟨⟨E, inferInstance⟩, H, T, hT⟩) =
            rawMk p A (P := fusedPoints P e j m) ⟨⟨E, inferInstance⟩, H, T', hT'⟩ := by
  subst hσ₁
  obtain ⟨C, Z, l, K, hC, hZ, hl, hF⟩ := h
  have hl0 := fun q hq => (hZ q hq).1
  obtain ⟨ε₁, hε₁, hv, -⟩ := hF.exists_isVertical hκ.injective hd hlev hl0
  -- the diagrams are drawn over the middle part of the point
  choose η hη hM using fun M : Diagram (σ h₁.1) (σ h₁.1) =>
    hF.exists_fusedMap hp hA hδ hδ0 hκ.injective hκ.interval_mem_levelZero hd hlev hl0
      (Diagram.toMatching M) hT
  have : Nonempty (Diagram (σ h₁.1) (σ h₁.1)) := ⟨Diagram.id _⟩
  obtain ⟨M₀, hM₀⟩ := Finite.exists_max η
  have hv3 : (G.halfEdges (G.ends h₃.1 h₃.2)).card ≠ 1 := by rw [hf.card]; norm_num
  obtain ⟨τ, hτ, ε₀, hε₀, hdr⟩ := hκ.exists_isTangleState_of_isDrawnOver hd hlev
    (h := (h₁.1, !h₁.2)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf.left⟩)
    (fun h => hv3 (by simpa [hf.ends_left] using (Finset.mem_filter.1 h).2)) hi₁ hC
    (hF.isCompact hκ.contMDiff.continuous hl0 hl).1 h₁D hε₁ hv (hη M₀)
  obtain ⟨τ', hτ', hθ⟩ := exists_component_eq_of_two (colour := σ) hv3 (h := h₃) (h' := h₁)
    (by simp [hf.eq]) (by simp [hf.eq]) (fun h => hf.fst_ne.2.1 (congrArg Prod.fst h).symm)
    (fun l hl h3 h1 => by
      rw [hf.eq] at hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl
      exacts [(h1 rfl).elim, hσ₂, (h3 rfl).elim]) hσ₃
  obtain ⟨Φ, hΦ, hE⟩ := exists_equiv_diagram_slide hσ₃ hm (!h₁.2) (h₁.2 == h₃.2) hτ hτ'
  refine ⟨Φ, hΦ, fun M T' hT' h' => ?_⟩
  obtain ⟨E', hE₁, hE₂⟩ := hE M
  obtain ⟨d', Y, C', T'', K'', hT'', hd', hd'ε, hY, hYM, hdraw, hF'', hmap⟩ := hM M ε₀ hε₀
  rw [hmap]
  rw [← toMatching_flip] at hYM
  have hC' := hdr _ d' Y C' E' hd' hd'ε (fun z hz => (hY z hz).trans (hM₀ M)) hYM
    (hj ▸ hdraw) hE₁
  refine (rawMk_eq_of_isMoved hp hA hT' hT'' (isMoved_of_slide hκ hρ hr h0 hd hlev hi₁ hi₂ hB hf hw
    ψ hj he hσ₂ hσ₃.symm hσ hloop hT' hT'' h' ⟨C', Z, l, K'', hC', hZ, hl, hF''⟩ ?_ ?_ ?_
    (θ := fun i => (τ' i).cast hσ₃) ?_ hθ ?_)).symm
  · rw [update_of_ne hf.fst_ne.2.1, h₁D]
  · rw [update_of_ne hf.fst_ne.2.1.symm, h₃D]
  · intro i h1 h3
    rw [update_of_ne h3, update_of_ne h1]
  · have : Bijective τ' := by
      rcases hτ' with rfl | rfl
      exacts [bijective_id, Fin.rev_bijective]
    exact (finCongr hσ₃).bijective.comp this
  · intro i
    rw [update_self, update_self]
    exact hE₂ i

end FurtherTheorems.GraphLikeBasis
