/-
The vertex of a fork on flat vectors.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ContractionStates
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DrawnFork
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkFlat
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkMaps
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.FusedStates
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.SlidTangles

/-!
# The vertex of a fork on flat vectors

The map of a vertex at the two points of a fork carries the flat vectors of the graph with the fork
contracted to those of the graph, with the Jones–Wenzl idempotent on the third edge.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsWideEquiv.exists_isFlatVector`.
-/

open scoped Manifold ContDiff
open BordismB WRT Set Function Skein Skein.StripGraph TemperleyLiebB FurtherNotions.PointAction
open Canon (PlanarMatching)
open Canon.TL (diagram)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- Families of diagrams can be changed on two edges to straight strands of other colours. -/
theorem exists_diagrams {ι : Type*} {σ τ : ι → ℕ} {a b : ι}
    (h : ∀ e, e ≠ a → e ≠ b → τ e = σ e) (D : ∀ e, Diagram (σ e) (σ e)) :
    ∃ D' : ∀ e, Diagram (τ e) (τ e), D' a = Diagram.id _ ∧ D' b = Diagram.id _ ∧
      ∀ e, e ≠ a → e ≠ b → HEq (D' e) (D e) := by
  classical
  have key : ∀ e, ∃ E : Diagram (τ e) (τ e), (e = a ∨ e = b → E = Diagram.id _) ∧
      (e ≠ a → e ≠ b → HEq E (D e)) := fun e => by
    by_cases he : e = a ∨ e = b
    · exact ⟨_, fun _ => rfl, fun h1 h2 => (he.elim h1 h2).elim⟩
    · rw [not_or] at he
      rw [h e he.1 he.2]
      exact ⟨D e, fun h1 => (h1.elim he.1 he.2).elim, fun _ _ => HEq.rfl⟩
  choose D' h1 h2 using key
  exact ⟨D', h1 a (Or.inl rfl), h1 b (Or.inr rfl), h2⟩

/-- The colours of a fork with all strands on the first edge are admissible. -/
theorem IsFork.admissible_update {nV nE : ℕ} {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {G : StripGraph F nV nE} {h₁ h₂ h₃ : Fin nE × Bool}
    (hf : IsFork G h₁ h₂ h₃) {σ τ : Fin nE → ℕ} (h : ∀ e, e ≠ h₁.1 → e ≠ h₂.1 → τ e = σ e)
    (hτ₁ : τ h₁.1 = σ h₃.1) (hτ₂ : τ h₂.1 = 0) {v : Fin nV} (hv : (G.halfEdges v).card ≠ 1)
    (hσ : Even (∑ h ∈ G.halfEdges v, σ h.1) ∧ ∀ h ∈ G.halfEdges v,
      2 * σ h.1 ≤ ∑ h' ∈ G.halfEdges v, σ h'.1) :
    Even (∑ h ∈ G.halfEdges v, τ h.1) ∧ ∀ h ∈ G.halfEdges v,
      2 * τ h.1 ≤ ∑ h' ∈ G.halfEdges v, τ h'.1 := by
  by_cases hv' : v = G.ends h₃.1 h₃.2
  · obtain ⟨h12, h13, h23⟩ := hf.ne
    have h3 := h h₃.1 hf.fst_ne.2.1.symm hf.symm.fst_ne.2.1.symm
    rw [hv', hf.eq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, hτ₁, hτ₂, h3]
    refine ⟨⟨σ h₃.1, by ring⟩, fun l hl => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> omega
  · have key : ∀ l ∈ G.halfEdges v, τ l.1 = σ l.1 := fun l hl =>
      h _ (hf.fst_ne_of_mem hv hv' hl).1 (hf.fst_ne_of_mem hv hv' hl).2
    rw [Finset.sum_congr rfl key]
    exact ⟨hσ.1, fun l hl => (key l hl).symm ▸ hσ.2 l hl⟩

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE nV' nE' g : ℕ} {G : StripGraph F nV nE} {loop : Fin g → Fin nE}
  {h₁ h₂ h₃ : Fin nE × Bool} {G' : StripGraph F nV' nE'} {loop' : Fin g → Fin nE'}
  {f : Fin nV' ↪ Fin nV} {k : Fin nE' ↪ Fin nE} {m : ℕ} {point : Fin nV → ℕ} {σ : Fin nE → ℕ}

/-- The colours at the ends of a tree without a fork. -/
theorem IsForkCut.comp_eq_update (hc : IsForkCut G loop h₁ h₂ G' loop' f k)
    (hf : IsFork G h₁ h₂ h₃) {x : Fin nV'} (hx : f x = G.ends h₃.1 h₃.2) (hσ₃ : σ h₃.1 = m)
    (hσ : ∀ h ∈ G.pointEnds, h.1 ≠ h₁.1 → h.1 ≠ h₂.1 → σ h.1 = point (G.ends h.1 h.2)) :
    ∀ h ∈ G'.pointEnds, (σ ∘ k) h.1 = update (point ∘ f) x m (G'.ends h.1 h.2) := fun h hh => by
  obtain ⟨e₃, he₃⟩ := hc.exists_edge hf
  by_cases hx' : G'.ends h.1 h.2 = x
  · obtain rfl : h = (e₃, h₃.2) := Finset.mem_singleton.1 (hc.halfEdges_eq hf hx he₃ ▸
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hx'⟩)
    rw [hx', update_self, comp_apply, he₃, hσ₃]
  · have h1 := (Finset.mem_filter.1 hh).2
    rw [hc.card_halfEdges hf fun h' => hx' (f.injective (h'.trans hx.symm)), hc.ends] at h1
    rw [update_of_ne hx', comp_apply, comp_apply, hc.ends]
    exact hσ (k h.1, h.2) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩) (hc.apply_ne _).1
      (hc.apply_ne _).2

/-- Flat vectors for equal colours and diagrams. -/
theorem isFlatVector_congr {S E : ExtendedSurface} [IsEmpty E.surface.carrier] {P : BandedPoints S}
    {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ} {p : ℕ} {A : ℂˣ}
    {τ : Fin nE → ℕ} (h : τ = σ) {D : ∀ e, Diagram (σ e) (σ e)} {D' : ∀ e, Diagram (τ e) (τ e)}
    (hD : ∀ e, HEq (D' e) (D e)) {N : Fin g → ℕ} {s : Finset (Σ i, Fin (N i))}
    {w : PointStateSpace p A P} (hw : IsFlatVector G loop H κ τ D' s w) :
    IsFlatVector G loop H κ σ D s w := by
  subst h
  obtain rfl : D' = D := funext fun e => eq_of_heq (hD e)
  exact hw

variable [IsManifold (𝓡 2) ∞ F] [T2Space F] {S E : ExtendedSurface} [IsEmpty E.surface.carrier]
  {P : BandedPoints S} {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ}
  {o : Manifold.Orientation (𝓡 2) F} {ρ : F → ℝ} {c : ℝ → F} {B : Set F} {i₁ i₂ : Fin P.count}
  {n : ℕ} {e : Fin n ↪ Fin P.count} {j : Fin n} {p : ℕ} {A : ℂˣ} {δ : ℂ}

omit [T2Space F] [IsEmpty E.surface.carrier] in
/-- **The handlebody of a contracted fork**, with the colour `m` at the new point. -/
theorem IsContraction.isPlanarHandlebody_fusedPoints
    (hc : IsContraction G loop h₁ h₂ h₃ G' loop' f k) (hf : IsFork G h₁ h₂ h₃)
    (hw : (G.halfEdges (G.ends h₃.1 !h₃.2)).card ≠ 1) (hκ : IsFlatPresentation G o point P H κ)
    (hi₁ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₁ 0)) =
      (G.strip h₁.1 (if !h₁.2 then 1 else 0, 0), 0))
    (hi₂ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₂ 0)) =
      (G.strip h₂.1 (if !h₂.2 then 1 else 0, 0), 0)) (hj : e j = i₁)
    (he : ∀ i, i ∈ range e ↔ i ≠ i₂) {x : Fin nV'} (hx : f x = G.ends h₃.1 h₃.2) (m : ℕ) :
    IsFlatPresentation G' o (update (point ∘ f) x m) (fusedPoints P e j m) H κ :=
  hc.isFlatPresentation hf hw hκ hi₁ hi₂
    (Set.ext fun i => (he i).trans mem_compl_singleton_iff.symm) hx fun l => by
      by_cases hl : l = j
      · rw [hl, update_self, if_pos hj]
      · rw [update_of_ne hl, if_neg fun h => hl (e.injective (h.trans hj.symm))]

/-- **The map of a vertex on flat vectors.**  The map carries a flat vector of the graph with a
contracted fork, with straight strands on the third edge, to the sum of the flat vectors of the
graph with the idempotent on this edge. -/
theorem IsWideEquiv.exists_isFlatVector (hκ : IsFlatPresentation G o point P H κ)
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) {d : ℝ} (hd : 0 < d)
    (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, Manifold.halfLineCoord q.1 < d →
      ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ))
    (hi₁ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₁ 0)) =
      (G.strip h₁.1 (if !h₁.2 then 1 else 0, 0), 0))
    (hi₂ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₂ 0)) =
      (G.strip h₂.1 (if !h₂.2 then 1 else 0, 0), 0))
    (hB : IsForkDisc G h₁ h₂ h₃ ρ c B) (hf : IsFork G h₁ h₂ h₃)
    (hw : (G.halfEdges (G.ends h₃.1 !h₃.2)).card ≠ 1) {U : Set ℂ} (ψ : F ≃ₜ U)
    (hc : IsContraction G loop h₁ h₂ h₃ G' loop' f k) (hj : e j = i₁)
    (he : ∀ i, i ∈ range e ↔ i ≠ i₂) {γ : ℝ → S.surface.carrier} {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hβ' : ∀ t, 0 < deriv β t) (hβ₁ : β (-(3 / 4)) = -1) (hβ₂ : β (3 / 4) = 1)
    (hγ : IsWideInterval P i₁ i₂ γ)
    (hγc : ∀ t, κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, γ t)) = (c (β t), 0))
    {φ : ℝ → ℝ} (hφ : IsCableSlide (P.colour i₁) (P.colour i₂) φ)
    {χ : RawSpace p A (fusedPoints P e j (P.colour i₁ + P.colour i₂)) ≃ₗ[ℂ] RawSpace p A P}
    (hχ : IsWideEquiv i₁ i₂ γ φ χ) {V : PlanarMatching m (P.colour i₁ + P.colour i₂)}
    (hV : ∀ i i', V.partner (.inl i) ≠ .inl i')
    (hV' : ∀ t t', V.partner (.inr t) = .inr t' →
      ¬((t : ℕ) < P.colour i₁ ↔ (t' : ℕ) < P.colour i₁))
    (hpp : p.Prime) (hodd : Odd p) (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (hm : m + 2 ≤ p) (hσ₁ : σ h₁.1 = P.colour i₁)
    (hσ₂ : σ h₂.1 = P.colour i₂) (hσ₃ : σ h₃.1 = m)
    (hloop : ∀ i, G.ends (loop i) false = G.ends (loop i) true)
    (hpoint : ∀ h ∈ G.pointEnds, σ h.1 = point (G.ends h.1 h.2))
    (hadm : ∀ v, (G.halfEdges v).card ≠ 1 → Even (∑ h ∈ G.halfEdges v, σ h.1) ∧
      ∀ h ∈ G.halfEdges v, 2 * σ h.1 ≤ ∑ h' ∈ G.halfEdges v, σ h'.1)
    {D : ∀ e, Diagram (σ e) (σ e)} (hD₁ : D h₁.1 = Diagram.id _) (hD₂ : D h₂.1 = Diagram.id _)
    (hD₃ : D h₃.1 = Diagram.id _) {N : Fin g → ℕ} {s : Finset (Σ i, Fin (N i))}
    {w : PointStateSpace p A (fusedPoints P e j m)}
    (hw' : IsFlatVector G' loop' H κ (σ ∘ k) (fun e => D (k e)) s w)
    {t : PointStateSpace p A (fusedPoints P e j m) →ₗ[ℂ] PointStateSpace p A P}
    (ht : ∀ x, t (toState p A _ x) = toState p A P (χ (fusedMap P e j hp hA m _ (diagram δ V)
      (fusedMap P e j hp hA m m (Canon.TL.jonesWenzl δ m).asHom x)))) :
    ∃ x : Diagram (σ h₃.1) (σ h₃.1) → PointStateSpace p A P,
      (∀ E, IsFlatVector G loop H κ σ (update D h₃.1 E) s (x E)) ∧
      t w = ∑ E, (TL.basis ℂ δ _).repr (jonesWenzl ℂ δ _) E • x E := by
  classical
  have hu := hasUniqueValues hp hA
  have hδ0 : δ ≠ 0 := by
    simpa using (isUnit_chebyshevS hpp hodd hA hδ (j := 1) (by omega)).ne_zero
  have hm' : ∀ r : ℕ, r < m → IsUnit ((Polynomial.Chebyshev.S ℂ r).eval δ) := fun r hr =>
    isUnit_chebyshevS hpp hodd hA hδ (by omega)
  -- all strands on the first edge
  set τ := update (update σ h₁.1 m) h₂.1 0 with hτ
  have hne := hf.fst_ne
  have hne' := hf.symm.fst_ne
  have hτ₁ : τ h₁.1 = m := by simp [hτ, hne.1]
  have hτ₂ : τ h₂.1 = 0 := by simp [hτ]
  have hτe : ∀ e, e ≠ h₁.1 → e ≠ h₂.1 → τ e = σ e := fun e h1 h2 => by simp [hτ, h1, h2]
  have hτ₃' : τ h₃.1 = σ h₃.1 := hτe _ hne.2.1.symm hne'.2.1.symm
  have hτ₃ : τ h₃.1 = m := hτ₃'.trans hσ₃
  obtain ⟨D', hD'₁, hD'₂, hD'⟩ := exists_diagrams hτe D
  have hadm' := fun v hv => hf.admissible_update hτe (hτ₁.trans hσ₃.symm) hτ₂ hv (hadm v hv)
  have hpoint' : ∀ h ∈ G.pointEnds, h.1 ≠ h₁.1 → h.1 ≠ h₂.1 → τ h.1 = point (G.ends h.1 h.2) :=
    fun h hh h1 h2 => (hτe _ h1 h2).trans (hpoint h hh)
  have hex := fun D'' => exists_isCollaredState hκ hf hi₁ hi₂ hj he hτ₁ hτ₂ hpoint'
    (fun v hv => (hadm' v hv).1) (fun v hv => (hadm' v hv).2) hloop D'' s
  obtain ⟨T₀, hT₀, hS₀⟩ := hex D'
  have hD'₃ : D' h₃.1 = Diagram.id _ := by
    have h1 := hD' h₃.1 hne.2.1.symm hne'.2.1.symm
    rw [hD₃] at h1
    exact eq_of_heq (h1.trans (by rw [hτ₃']))
  -- the vector of the contracted graph
  have hw₀ : w = PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T₀, hT₀⟩ := by
    obtain ⟨x, hx⟩ := hc.exists_vertex hf
    have hκ' := hc.isPlanarHandlebody_fusedPoints hf hw hκ hi₁ hi₂ hj he hx m
    have hloop' : ∀ i, G'.ends (loop' i) false = G'.ends (loop' i) true := fun i =>
      f.injective (by rw [hc.ends, hc.ends, hc.loops, hloop])
    obtain ⟨C, Z, l, K, hC, hZ, hl, hF⟩ := hS₀
    refine hw'.unique hu hκ' ψ hloop' (hc.comp_eq_update hf hx hσ₃ fun h hh _ _ => hpoint h hh)
      (isFlatVector_congr (funext fun e => hτe _ (hc.apply_ne e).1 (hc.apply_ne e).2)
        (fun e => hD' _ (hc.apply_ne e).1 (hc.apply_ne e).2) (IsCollaredState.isFlatVector
          ⟨C, Z, l, K, hc.isTangleState hf hw hC hτ₂ (hτ₁.trans hτ₃.symm) hD'₁ hD'₃,
            fun q hq => ⟨(hZ q hq).1, ?_⟩, hl, hF⟩ hT₀))
    have hq' : ∃ D', G.IsTangleState (Pi.single (loop q.1) 1) D' (Z q) := (hZ q hq).2
    rw [← hc.loops] at hq'
    obtain ⟨D₁, hD₁⟩ := hq'
    exact hc.exists_isTangleState_circle hf hw (by rw [hc.loops, hloop]) hD₁
  -- diagrams at the point slide to the third edge
  obtain ⟨Φ, hΦ, hslide⟩ := exists_equiv_slide hp hA hδ hδ0 hκ hρ hr h0 hd hlev hB hi₁ hi₂ hf hw ψ
    hj he hm' hτ₁ hτ₂ hτ₃ hpoint' hD'₁ hD'₃ (fun q _ => hloop q.1) hT₀ hS₀
  choose T hT hS using fun M => hex (update D' h₃.1 (Φ M))
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Diagram m m ≃ Diagram (σ h₃.1) (σ h₃.1), ∀ M, HEq (Ψ M) (Φ M) :=
    ⟨Φ.trans (Equiv.cast (by rw [hτ₃'])), fun M => cast_heq _ _⟩
  have hΨc : ∀ M, (TL.basis ℂ δ _).repr (jonesWenzl ℂ δ _) (Ψ M) =
      (TL.basis ℂ δ m).repr (jonesWenzl ℂ δ m) M := fun M => by
    rw [← hΦ M]
    have key : ∀ {a b : ℕ} (_ : a = b) {x : Diagram a a} {y : Diagram b b} (_ : HEq x y),
        (TL.basis ℂ δ a).repr (jonesWenzl ℂ δ a) x = (TL.basis ℂ δ b).repr (jonesWenzl ℂ δ b) y :=
      fun h x y hxy => by
        subst h
        rw [eq_of_heq hxy]
    exact key hτ₃'.symm (hΨ M)
  let y : Diagram m m → PointStateSpace p A P := fun M => toState p A P (χ
    (fusedMap P e j hp hA m _ (diagram δ V)
      (rawMk p A (P := fusedPoints P e j m) ⟨⟨E, inferInstance⟩, H, T M, hT M⟩)))
  refine ⟨y ∘ Ψ.symm, fun E' => ?_, ?_⟩
  · obtain ⟨M, rfl⟩ := Ψ.surjective E'
    rw [comp_apply, Equiv.symm_apply_apply]
    obtain ⟨C, Z, l, K, hC, hZ, hl, hF⟩ := hS M
    have hl0 := fun q hq => (hZ q hq).1
    have hγ0 : ∀ t ∈ Icc (-1 : ℝ) 1, γ t ∈ levelZero H κ := fun t _ => congrArg Prod.snd (hγc t)
    obtain ⟨η, hη, hdraw⟩ := hχ.exists_isFlatFraming hp hA hδ hδ0 hκ.injective
      hκ.interval_mem_levelZero hd hlev hl0 hγ hγ0 hj he hφ V (hT M) hF
    obtain ⟨ε₁, hε₁, hv, -⟩ := hF.exists_isVertical hκ.injective hd hlev hl0
    have hD₁' : update D' h₃.1 (Φ M) h₁.1 = Diagram.id _ := by rw [update_of_ne hne.2.1, hD'₁]
    have hD₂' : update D' h₃.1 (Φ M) h₂.1 = Diagram.id _ := by rw [update_of_ne hne'.2.1, hD'₂]
    have hΨD : ∀ e, e ≠ h₁.1 → e ≠ h₂.1 →
        τ e = σ e ∧ HEq (update D' h₃.1 (Φ M) e) (update D h₃.1 (Ψ M) e) := fun e h1 h2 => by
      refine ⟨hτe e h1 h2, ?_⟩
      by_cases h3 : e = h₃.1
      · subst h3
        rw [update_self, update_self]
        exact (hΨ M).symm
      · rw [update_of_ne h3, update_of_ne h3]
        exact hD' e h1 h2
    obtain ⟨ε₀, hε₀, hst⟩ := IsForkState.isForkState_of_isDrawnOver hκ hρ hr h0 hd hlev hi₁ hi₂ hB
      hf hβ hβ' hβ₁ hβ₂ hγ hγc hV hV' hΨD hτ₁ hτ₂ hσ₁ hσ₂
      (isForkState_of_isTangleState hB hf hC hD₁' hD₂') hε₁ hv hη
    obtain ⟨d', Y, C', T', K', hT', hd', hd'ε, hY, hYV, hdr, hF', hmk⟩ := hdraw ε₀ hε₀
    show IsFlatVector G loop H κ σ _ s (toState p A P _)
    rw [hmk]
    exact (hst d' Y C' hd' hd'ε hY hYV hdr).isFlatVector hu hκ hρ hr h0 hd hlev hi₁ hi₂ hB hf ψ
      hloop hpoint (fun v hv => (hadm v hv).1) (fun v hv => (hadm v hv).2)
      (by rw [update_of_ne hne.2.1, hD₁]) (by rw [update_of_ne hne'.2.1, hD₂]) hZ hl hF' hT'
  · rw [hw₀]
    refine (ht (rawMk p A _)).trans ?_
    rw [← sum_repr_jonesWenzl hm']
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    refine Fintype.sum_equiv Ψ _ _ fun M => ?_
    rw [comp_apply, Equiv.symm_apply_apply, hΨc]
    exact congrArg _ (congrArg (fun x => toState p A P (χ (fusedMap P e j hp hA m _ (diagram δ V)
      x))) (hslide M (T M) (hT M) (hS M)))

end FurtherTheorems.GraphLikeBasis
