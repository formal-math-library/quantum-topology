/-
Flat and graph-like vectors at a fork of a lollipop tree.
-/
import Canon.Bridge.Proofs.WRT.PointVectors
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatUnique
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DrawnFork
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkVectors
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.FusedStates
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.SlidTangles
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.Turnback
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.VectorsExist

/-!
# The maps of a fork on flat and graph-like vectors

A fork of a lollipop tree ends in two banded points of a planar handlebody.  The contracted fork
ends in one banded point instead.  The maps of the fork put the vertex of the three colours over
this point, next to the boundary.  So they add the two edges of the fork to the flat tangles of the
contraction.

## Main results

* `FurtherTheorems.GraphLikeBasis.isFlatVector_vertex`: a flat tangle with a vertex put over the point.
* `FurtherTheorems.GraphLikeBasis.exists_isFlatVector_fork`: the map of a fork on flat vectors.
* `FurtherTheorems.GraphLikeBasis.isGraphLikeVector_fork`: the map of a fork carries graph-like vectors
  to graph-like vectors.
-/

open scoped Manifold ContDiff
open BordismB WRT Set Function TemperleyLiebB Skein Skein.StripGraph FurtherNotions.PointAction
open Canon (PlanarMatching)
open Canon.TL (diagram)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- Colours and diagrams on the edges of a graph can be changed on two edges: `m` strands run
straight through the first one, and none are on the second one. -/
theorem exists_fusedColours {nE m : ℕ} (σ : Fin nE → ℕ) (D : ∀ e, Diagram (σ e) (σ e))
    {e₁ e₂ : Fin nE} (he : e₁ ≠ e₂) : ∃ (σ' : Fin nE → ℕ) (D' : ∀ e, Diagram (σ' e) (σ' e)),
      σ' e₁ = m ∧ σ' e₂ = 0 ∧ D' e₁ = Diagram.id _ ∧
        ∀ e, e ≠ e₁ → e ≠ e₂ → σ' e = σ e ∧ HEq (D' e) (D e) := by
  set X : Fin nE → Σ n, Diagram n n := update (update (fun e => ⟨σ e, D e⟩) e₁ ⟨m, Diagram.id m⟩) e₂
    ⟨0, Diagram.id 0⟩ with hX
  have h₁ : X e₁ = ⟨m, Diagram.id m⟩ := by rw [hX, update_of_ne he, update_self]
  have key : ∀ y : Σ n, Diagram n n, y = ⟨m, Diagram.id m⟩ → y.2 = Diagram.id y.1 := by
    rintro _ rfl
    rfl
  refine ⟨fun e => (X e).1, fun e => (X e).2, congrArg Sigma.fst h₁, ?_, key _ h₁,
    fun e h h' => Sigma.ext_iff.1 (?_ : X e = ⟨σ e, D e⟩)⟩
  · simp [hX]
  · rw [hX, update_of_ne h', update_of_ne h]

/-- States for equal colours and diagrams. -/
theorem isTangleState_congr {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {nV nE : ℕ} {G : StripGraph F nV nE} {C : Set F}
    {σ σ' : Fin nE → ℕ} {D : ∀ e, Diagram (σ e) (σ e)} {D' : ∀ e, Diagram (σ' e) (σ' e)}
    (h : ∀ e, σ' e = σ e ∧ HEq (D' e) (D e)) (hC : G.IsTangleState σ' D' C) :
    G.IsTangleState σ D C := by
  obtain rfl : σ' = σ := funext fun e => (h e).1
  obtain rfl : D' = D := funext fun e => eq_of_heq (h e).2
  exact hC

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE g : ℕ} {S E : ExtendedSurface} {P : BandedPoints S}
  [IsEmpty E.surface.carrier] {H : ExtendedBordismB E S} {G : StripGraph F nV nE}
  {loop : Fin g → Fin nE} {h₁ h₂ h₃ : Fin nE × Bool} {κ : H.toBordismB.carrier → F × ℝ}
  {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ} {ρ : F → ℝ} {c : ℝ → F} {B : Set F}
  {i₁ i₂ : Fin P.count} {γ : ℝ → S.surface.carrier} {φ ψ : ℝ → ℝ} {n : ℕ}
  {e : Fin n ↪ Fin P.count} {j : Fin n} {p : ℕ} {A : ℂˣ} {δ : ℂ}
  {χ : RawSpace p A (fusedPoints P e j (P.colour i₁ + P.colour i₂)) ≃ₗ[ℂ] RawSpace p A P}

variable (hκ : IsFlatPresentation G o point P H κ) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
  (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1}) (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0)
  {d : ℝ} (hd : 0 < d)
  (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, Manifold.halfLineCoord q.1 < d →
    ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ))
  (hB : IsForkDisc G h₁ h₂ h₃ ρ c B) (hf : IsFork G h₁ h₂ h₃)
  (hi₁ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₁ 0)) =
    (G.strip h₁.1 (if !h₁.2 then 1 else 0, 0), 0))
  (hi₂ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₂ 0)) =
    (G.strip h₂.1 (if !h₂.2 then 1 else 0, 0), 0))
  (hφ : ContDiff ℝ ∞ φ) (hφ' : ∀ t, 0 < deriv φ t) (hφ₁ : φ (-(3 / 4)) = -1)
  (hφ₂ : φ (3 / 4) = 1) (hγ : IsWideInterval P i₁ i₂ γ)
  (hγc : ∀ t, κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, γ t)) = (c (φ t), 0))
  (hψ : IsCableSlide (P.colour i₁) (P.colour i₂) ψ) (hχ : IsWideEquiv i₁ i₂ γ ψ χ)
  (hj : e j = i₁) (he : ∀ i, i ∈ range e ↔ i ≠ i₂) (hp : 3 ≤ p)
  (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)
  (hδ0 : δ ≠ 0)

include hκ hρ hr h0 hd hlev hB hf hi₁ hi₂ hφ hφ' hφ₁ hφ₂ hγ hγc hψ hχ hj he hδ hδ0

section Flat

variable {U : Set ℂ} (u : F ≃ₜ U) (hloop : ∀ i, G.ends (loop i) false = G.ends (loop i) true)

include u hloop

/-- **The vertex of a fork on flat tangles.**  Let flat bands at the one point be a state of the
graph with all strands on the first edge of the fork.  If a planar matching without turnbacks at its
three bundles is put over the point and read at the two points, the vector is flat for the graph
with the colours of these bundles on the fork. -/
theorem isFlatVector_vertex {m : ℕ} {V : PlanarMatching m (P.colour i₁ + P.colour i₂)}
    (hV : ∀ i i', V.partner (.inl i) ≠ .inl i')
    (hV' : ∀ t t', V.partner (.inr t) = .inr t' →
      ¬((t : ℕ) < P.colour i₁ ↔ (t' : ℕ) < P.colour i₁))
    {σ σ' : Fin nE → ℕ} {D : ∀ e, Diagram (σ e) (σ e)} {D' : ∀ e, Diagram (σ' e) (σ' e)}
    (hσ : ∀ e, e ≠ h₁.1 → e ≠ h₂.1 → σ' e = σ e ∧ HEq (D' e) (D e)) (hσ₁ : σ' h₁.1 = m)
    (hσ₂ : σ' h₂.1 = 0) (hD' : D' h₁.1 = Diagram.id _) (hD₁ : D h₁.1 = Diagram.id _)
    (hD₂ : D h₂.1 = Diagram.id _) (ha : σ h₁.1 = P.colour i₁) (hb : σ h₂.1 = P.colour i₂)
    (hpoint : ∀ h ∈ G.pointEnds, σ h.1 = point (G.ends h.1 h.2))
    (heven : ∀ v, (G.halfEdges v).card ≠ 1 → Even (∑ h ∈ G.halfEdges v, σ h.1))
    (hadm : ∀ v, (G.halfEdges v).card ≠ 1 → ∀ h ∈ G.halfEdges v,
      2 * σ h.1 ≤ ∑ h' ∈ G.halfEdges v, σ h'.1) {n' : Fin g → ℕ} {s : Finset (Σ i, Fin (n' i))}
    {T : Set H.toBordismB.carrier}
    (hT : (fusedPoints P e j m).IsTangle H.toBordismB.outCollar T)
    (h : IsCollaredState G (fusedPoints P e j m) H κ (fun q => loop q.1) s σ' D' T) :
    IsFlatVector G loop H κ σ D s (toState p A P (χ (fusedMap P e j hp hA m _ (diagram δ V)
      (rawMk p A (P := fusedPoints P e j m) ⟨⟨E, inferInstance⟩, H, T, hT⟩)))) := by
  obtain ⟨C, Z, l, K, hC, hZ, hl, hF⟩ := h
  have hl0 := fun q hq => (hZ q hq).1
  obtain ⟨ε₁, hε₁, hv, -⟩ := hF.exists_isVertical hκ.injective hd hlev hl0
  have hγ0 : ∀ t ∈ Icc (-1 : ℝ) 1, γ t ∈ levelZero H κ := fun t _ => by
    rw [levelZero, mem_ofPred_eq, hγc]
  obtain ⟨η, hη, hdraw⟩ := hχ.exists_isFlatFraming hp hA hδ hδ0 hκ.injective
    hκ.interval_mem_levelZero hd hlev hl0 hγ hγ0 hj he hψ V hT hF
  obtain ⟨ε₀, hε₀, hS⟩ := (isForkState_of_isTangleState hB hf hC hD'
    (eq_id_of_eq_zero hσ₂ _)).isForkState_of_isDrawnOver hκ hρ hr h0 hd hlev hi₁ hi₂ hB hf hφ hφ'
    hφ₁ hφ₂ hγ hγc hV hV' hσ hσ₁ hσ₂ ha hb hε₁ hv hη
  obtain ⟨d', Y, C', T', K', hT', hd', hdε, hY, hYV, hdr, hF', hmap⟩ := hdraw ε₀ hε₀
  rw [hmap]
  -- the drawn curves are a state of the graph with the fork along the collar
  obtain ⟨ε₂, hε₂, hv', hrim⟩ := hF'.exists_isVertical hκ.injective hd hlev hl0
  obtain ⟨ε₃, hε₃, hst⟩ := (hS d' Y C' hd' hdε hY hYV hdr).exists_isTangleState hκ hρ hr h0 hi₁ hi₂
    hB hf hD₁ hD₂ hε₂ hv' hrim
  obtain ⟨ε₄, hε₄, hci⟩ := exists_isTangleState_circles hκ hρ hr h0 hi₁ hi₂ hB hf
    (f := fun q => loop q.1) (fun q _ => hloop q.1)
    (hF'.isCompact hκ.contMDiff.continuous hl0 hl).2 fun q hq => (hZ q hq).2
  -- so are those of a flat tangle of the graph
  obtain ⟨C₂, Z₂, l₂, T₂, K₂, hfr, hC₂, hZ₂, hl₂, hcur, hlevels⟩ :=
    hκ.exists_collaredTangle hloop hpoint heven hadm D s
  have hl0₂ := fun q hq => (hZ₂ q hq).1
  have hF₂ : IsFlatFraming P H κ s Z₂ l₂ C₂ T₂ K₂ := ⟨hfr, hcur, hlevels⟩
  obtain ⟨ε₅, hε₅, hv₂, -⟩ := hF₂.exists_isVertical hκ.injective hd hlev hl0₂
  obtain ⟨ε₆, hε₆, hst₂⟩ := exists_isTangleState_collared hκ hρ hr h0 hi₁ hi₂ hB hf hC₂ hD₁ hD₂
    hε₅ hv₂
  obtain ⟨ε₇, hε₇, hci₂⟩ := exists_isTangleState_circles hκ hρ hr h0 hi₁ hi₂ hB hf
    (f := fun q => loop q.1) (fun q _ => hloop q.1)
    (hF₂.isCompact hκ.contMDiff.continuous hl0₂ hl₂).2 fun q hq => (hZ₂ q hq).2
  obtain ⟨ε, δ', β, f, G', hε, hpush, hG', hκ'⟩ := hB.exists_isCollaredGraph hf hκ hρ hr h0 hd hlev
    hi₁ hi₂ (lt_min (lt_min hε₃ hε₄) (lt_min hε₆ hε₇))
  simp only [lt_min_iff] at hε
  have hends := hG'.ends
  have hhe := halfEdges_congr hends
  have hw : IsFlatVector G loop H κ σ D s (PointStateSpace.mk p A (P := P)
      ⟨⟨E, inferInstance⟩, H, T₂, hfr.isTangle⟩) :=
    ⟨C₂, Z₂, l₂, T₂, K₂, _, hC₂, hZ₂, hl₂, hfr.isTangle.isRelFramingOf hfr.isRelFramingOf, hcur,
      hlevels, rfl⟩
  convert hw using 1
  refine IsFlatVector.unique (loop := loop) (colour := σ) (D := D) (s := s) (hasUniqueValues hp hA)
    hκ' u (fun i => by rw [hends, hloop]) (fun h hh => ?_)
    ⟨C', Z, l, T', K', hT', hst ε δ' β f G' hε.1.1 hpush hG',
      fun q hq => ⟨hl0 q hq, hci ε δ' β f G' hε.1.2 hpush hG' q hq⟩, hl,
      hT'.isRelFramingOf hF'.framing.isRelFramingOf, hF'.curves, hF'.levels, rfl⟩
    ⟨C₂, Z₂, l₂, T₂, K₂, _, hst₂ ε δ' β f G' hε.2.1 hpush hG',
      fun q hq => ⟨hl0₂ q hq, hci₂ ε δ' β f G' hε.2.2 hpush hG' q hq⟩, hl₂,
      hfr.isTangle.isRelFramingOf hfr.isRelFramingOf, hcur, hlevels, rfl⟩
  rw [hends]
  exact hpoint h (Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    simpa only [hhe, hends] using (Finset.mem_filter.1 hh).2⟩)

/-- **The map of a fork on flat vectors.**  It carries a flat vector of the contracted fork to the
sum of the flat vectors of the graph with the idempotent on the third edge of the fork. -/
theorem exists_isFlatVector_fork {nV' nE' : ℕ} {G' : StripGraph F nV' nE'}
    {loop' : Fin g → Fin nE'} {f : Fin nV' ↪ Fin nV} {k : Fin nE' ↪ Fin nE}
    (hc : IsContraction G loop h₁ h₂ h₃ G' loop' f k)
    (hw : (G.halfEdges (G.ends h₃.1 !h₃.2)).card ≠ 1) {m : ℕ}
    (hm : ∀ r : ℕ, r < m → IsUnit ((Polynomial.Chebyshev.S ℂ r).eval δ))
    {V : PlanarMatching m (P.colour i₁ + P.colour i₂)} (hV : ∀ i i', V.partner (.inl i) ≠ .inl i')
    (hV' : ∀ t t', V.partner (.inr t) = .inr t' →
      ¬((t : ℕ) < P.colour i₁ ↔ (t' : ℕ) < P.colour i₁))
    {σ : Fin nE → ℕ} (hσ₃ : σ h₃.1 = m) (ha : σ h₁.1 = P.colour i₁) (hb : σ h₂.1 = P.colour i₂)
    (hpoint : ∀ h ∈ G.pointEnds, σ h.1 = point (G.ends h.1 h.2))
    (heven : ∀ v, (G.halfEdges v).card ≠ 1 → Even (∑ h ∈ G.halfEdges v, σ h.1))
    (hadm : ∀ v, (G.halfEdges v).card ≠ 1 → ∀ h ∈ G.halfEdges v,
      2 * σ h.1 ≤ ∑ h' ∈ G.halfEdges v, σ h'.1) {point' : Fin nV' → ℕ}
    (hκ' : IsFlatPresentation G' o point' (fusedPoints P e j m) H κ)
    (hpoint' : ∀ h ∈ G'.pointEnds, σ (k h.1) = point' (G'.ends h.1 h.2))
    {D : ∀ e, Diagram (σ e) (σ e)} (hD₁ : D h₁.1 = Diagram.id _) (hD₂ : D h₂.1 = Diagram.id _)
    (hD₃ : D h₃.1 = Diagram.id _) {n' : Fin g → ℕ} {s : Finset (Σ i, Fin (n' i))}
    {t : PointStateSpace p A (fusedPoints P e j m) →ₗ[ℂ] PointStateSpace p A P}
    (ht : ∀ x, t (toState p A _ x) = toState p A P (χ (fusedMap P e j hp hA m _ (diagram δ V)
      (fusedMap P e j hp hA m m (Canon.TL.jonesWenzl δ m).asHom x))))
    {w : PointStateSpace p A (fusedPoints P e j m)}
    (hwf : IsFlatVector G' loop' H κ (σ ∘ k) (fun e => D (k e)) s w) :
    ∃ x : Diagram (σ h₃.1) (σ h₃.1) → PointStateSpace p A P,
      (∀ E, IsFlatVector G loop H κ σ (update D h₃.1 E) s (x E)) ∧
      t w = ∑ E, (TL.basis ℂ δ _).repr (jonesWenzl ℂ δ _) E • x E := by
  classical
  obtain ⟨σ', D', hσ'₁, hσ'₂, hD'₁, hσ'⟩ := exists_fusedColours σ D hf.fst_ne.1 (m := m)
  have hn₃ := And.intro hf.fst_ne.2.1.symm hf.symm.fst_ne.2.1.symm
  have hσ'₃ : σ' h₃.1 = m := (hσ' h₃.1 hn₃.1 hn₃.2).1.trans hσ₃
  have hv₃ : (G.halfEdges (G.ends h₃.1 h₃.2)).card ≠ 1 := by rw [hf.card]; norm_num
  -- away from the fork the colours are the same
  have hoff : ∀ v, (G.halfEdges v).card ≠ 1 → v ≠ G.ends h₃.1 h₃.2 → ∀ h ∈ G.halfEdges v,
      σ' h.1 = σ h.1 := fun v hv hv' h hh => by
    have key : ∀ h' : Fin nE × Bool, G.ends h'.1 h'.2 = G.ends h₃.1 h₃.2 →
        (G.halfEdges (G.ends h'.1 !h'.2)).card = 1 → h.1 ≠ h'.1 := fun h' h3 h1 he => by
      obtain rfl := (Finset.mem_filter.1 hh).2
      rw [he] at hv hv'
      rcases Bool.eq_or_eq_not h.2 h'.2 with hb | hb <;> rw [hb] at hv hv'
      exacts [hv' h3, hv h1]
    exact (hσ' h.1 (key h₁ hf.ends_left hf.left) (key h₂ hf.ends_right hf.right)).1
  have hex : ∀ D'' : ∀ e, Diagram (σ' e) (σ' e), ∃ T,
      (fusedPoints P e j m).IsTangle H.toBordismB.outCollar T ∧
        IsCollaredState G (fusedPoints P e j m) H κ (fun q => loop q.1) s σ' D'' T := fun D'' => by
    refine exists_isCollaredState hκ hf hi₁ hi₂ hj he hσ'₁ hσ'₂
      (fun h hh h1 h2 => (hσ' h.1 h1 h2).1.trans (hpoint h hh)) (fun v hv => ?_) (fun v hv => ?_)
      hloop D'' s
    · by_cases hv' : v = G.ends h₃.1 h₃.2
      · rw [hv', hf.eq]
        simp [hf.ne, hσ'₁, hσ'₂, hσ'₃]
      · rw [Finset.sum_congr rfl (hoff v hv hv')]
        exact heven v hv
    · by_cases hv' : v = G.ends h₃.1 h₃.2
      · rw [hv', hf.eq]
        simp [hf.ne, hσ'₁, hσ'₂, hσ'₃, two_mul]
      · rw [Finset.sum_congr rfl (hoff v hv hv')]
        exact fun h hh => (congrArg _ (hoff v hv hv' h hh)).trans_le (hadm v hv h hh)
  have hD'₃ : D' h₃.1 = Diagram.id _ := by
    have key : ∀ {a b : ℕ} {x : Diagram a a} {y : Diagram b b}, a = b ∧ HEq x y →
        y = Diagram.id b → x = Diagram.id a := by
      rintro a _ x _ ⟨rfl, h⟩ rfl
      exact eq_of_heq h
    exact key (hσ' h₃.1 hn₃.1 hn₃.2) hD₃
  obtain ⟨T, hT, hS⟩ := hex D'
  have hwT : w = toState p A _ (rawMk p A (P := fusedPoints P e j m)
      ⟨⟨E, inferInstance⟩, H, T, hT⟩) := by
    obtain ⟨C, Z, l, K, hC, hZ, hl, hF⟩ := hS
    have hC' := isTangleState_congr (σ := σ ∘ k) (D := fun e => D (k e))
      (fun e => hσ' (k e) (hc.apply_ne e).1 (hc.apply_ne e).2)
      (hc.isTangleState hf hw hC hσ'₂ (hσ'₁.trans hσ'₃.symm) hD'₁ hD'₃)
    refine IsFlatVector.unique (hasUniqueValues hp hA) hκ' u (fun i => f.injective ?_) hpoint' hwf
      ⟨C, Z, l, T, K, hT, hC', fun q hq => ⟨(hZ q hq).1, ?_⟩, hl,
        hT.isRelFramingOf hF.framing.isRelFramingOf, hF.curves, hF.levels, rfl⟩
    · rw [hc.ends, hc.ends, hc.loops, hloop]
    · have key : ∀ i, loop q.1 = i → G.ends i false = G.ends i true ∧
          ∃ D₁, G.IsTangleState (Pi.single i 1) D₁ (Z q) := by
        rintro _ rfl
        exact ⟨hloop q.1, (hZ q hq).2⟩
      obtain ⟨h1, D₁, hD₁⟩ := key _ (hc.loops q.1).symm
      exact hc.exists_isTangleState_circle hf hw h1 hD₁
  obtain ⟨Φ, hΦ, hmap⟩ := exists_equiv_slide hp hA hδ hδ0 hκ hρ hr h0 hd hlev hB hi₁ hi₂ hf hw u hj
    he hm hσ'₁ hσ'₂ hσ'₃ (fun h hh h1 h2 => (hσ' h.1 h1 h2).1.trans (hpoint h hh)) hD'₁ hD'₃
    (fun q _ => hloop q.1) hT hS
  choose T' hT' hS' using fun M => hex (update D' h₃.1 (Φ M))
  set Ψ : Diagram m m ≃ Diagram (σ h₃.1) (σ h₃.1) :=
    Φ.trans (Equiv.cast (congrArg (fun a => Diagram a a) (hσ' h₃.1 hn₃.1 hn₃.2).1)) with hΨ
  have hΨΦ : ∀ M, HEq (Φ M) (Ψ M) := fun M => (cast_heq _ _).symm
  refine ⟨fun E' => toState p A P (χ (fusedMap P e j hp hA m _ (diagram δ V)
    (rawMk p A (P := fusedPoints P e j m)
      ⟨⟨E, inferInstance⟩, H, T' (Ψ.symm E'), hT' (Ψ.symm E')⟩))), fun E' => ?_, ?_⟩
  · refine isFlatVector_vertex hκ hρ hr h0 hd hlev hB hf hi₁ hi₂ hφ hφ' hφ₁ hφ₂ hγ hγc hψ hχ hj he
      hp hA hδ hδ0 u hloop hV hV' (fun i h1 h2 => ⟨(hσ' i h1 h2).1, ?_⟩) hσ'₁ hσ'₂ ?_ ?_ ?_ ha hb
      hpoint heven hadm (hT' _) (hS' (Ψ.symm E'))
    · rcases eq_or_ne i h₃.1 with rfl | h3
      · rw [update_self, update_self]
        exact (hΨΦ _).trans (heq_of_eq (Ψ.apply_symm_apply E'))
      · rw [update_of_ne h3, update_of_ne h3]
        exact (hσ' i h1 h2).2
    · rw [update_of_ne hf.fst_ne.2.1, hD'₁]
    · rw [update_of_ne hf.fst_ne.2.1, hD₁]
    · rw [update_of_ne hf.symm.fst_ne.2.1, hD₂]
  · rw [hwT, ht, ← sum_repr_jonesWenzl hm]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Fintype.sum_equiv Ψ _ _ fun M => ?_
    have key : ∀ {a b : ℕ} {x : Diagram a a} {y : Diagram b b}, a = b ∧ HEq x y →
        (TL.basis ℂ δ a).repr (jonesWenzl ℂ δ a) x =
          (TL.basis ℂ δ b).repr (jonesWenzl ℂ δ b) y := by
      rintro a _ x _ ⟨rfl, h⟩
      rw [eq_of_heq h]
    rw [hmap M (T' M) (hT' M) (hS' M), ← hΦ M, key ⟨(hσ' h₃.1 hn₃.1 hn₃.2).1, hΨΦ M⟩,
      Ψ.symm_apply_apply]

end Flat

/-- **The map of a fork carries graph-like vectors to graph-like vectors.** -/
theorem isGraphLikeVector_fork (hG : IsGraphLikeTree G loop) {nV' nE' : ℕ}
    {G' : StripGraph F nV' nE'} {loop' : Fin g → Fin nE'} {f : Fin nV' ↪ Fin nV}
    {k : Fin nE' ↪ Fin nE} (hc : IsContraction G loop h₁ h₂ h₃ G' loop' f k)
    (hw : (G.halfEdges (G.ends h₃.1 !h₃.2)).card ≠ 1) {x : Fin nV'} (hx : f x = G.ends h₃.1 h₃.2)
    (hc₁ : point (G.ends h₁.1 !h₁.2) = P.colour i₁) (hc₂ : point (G.ends h₂.1 !h₂.2) = P.colour i₂)
    {m : ℕ} (hm : ∀ r : ℕ, r < m → IsUnit ((Polynomial.Chebyshev.S ℂ r).eval δ))
    {V : PlanarMatching m (P.colour i₁ + P.colour i₂)} (hV : ∀ i i', V.partner (.inl i) ≠ .inl i')
    (hV' : ∀ t t', V.partner (.inr t) = .inr t' →
      ¬((t : ℕ) < P.colour i₁ ↔ (t' : ℕ) < P.colour i₁))
    (hκ' : IsFlatPresentation G' o (update (point ∘ f) x m) (fusedPoints P e j m) H κ)
    {t : PointStateSpace p A (fusedPoints P e j m) →ₗ[ℂ] PointStateSpace p A P}
    (ht : ∀ x, t (toState p A _ x) = toState p A P (χ (fusedMap P e j hp hA m _ (diagram δ V)
      (fusedMap P e j hp hA m m (Canon.TL.jonesWenzl δ m).asHom x))))
    {σ : Fin nE → ℕ} (hσ : σ ∈ lollipopColourings G loop p point) (hσ₃ : σ h₃.1 = m)
    {v : PointStateSpace p A (fusedPoints P e j m)}
    (hv : IsFlatGraphVector G' loop' H κ (σ ∘ k) v) : IsFlatGraphVector G loop H κ σ (t v) := by
  have hl := hG.ends_loop
  obtain ⟨u⟩ : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)) := by
    rcases hG with h | ⟨rfl, h, -⟩
    exacts [h.1, h]
  have hG' := hc.isGraphLikeTree hf hG
  obtain ⟨e₃, he₃⟩ := hc.exists_edge hf
  have hσ' := ((hc.mem_lollipopColourings hf hl σ hx).1 hσ).2.2
  rw [hσ₃] at hσ'
  have hcomp := hc.halfStickColouring_comp hf hl σ
  have hτ₃ : halfStickColouring G loop σ h₃.1 = m :=
    (halfStickColouring_of_ne fun i h => (hf.ne_of_ends_eq (hl i)).2.2 h.symm).trans hσ₃
  have hp₁ : (h₁.1, !h₁.2) ∈ G.pointEnds := Finset.mem_filter.2 ⟨Finset.mem_univ _, hf.left⟩
  have hp₂ : (h₂.1, !h₂.2) ∈ G.pointEnds := Finset.mem_filter.2 ⟨Finset.mem_univ _, hf.right⟩
  have hp₃ : (e₃, h₃.2) ∈ G'.pointEnds := Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    rw [hc.halfEdges_eq hf (by rw [hc.ends, he₃]) he₃, Finset.card_singleton]⟩
  have hpoint' : ∀ h ∈ G'.pointEnds, (halfStickColouring G loop σ ∘ k) h.1 =
      update (point ∘ f) x m (G'.ends h.1 h.2) := fun h hh =>
    hcomp ▸ halfStickColouring_eq_point hG' hσ' hh
  subst hδ
  first
    | refine hc.isFlatGraphVector hf hl t σ e₃ (fun D s w h1 h2 h3 hwf => ?_) (fun D s h => ?_)
        (fun D s w h hwf => ?_) hv
    | refine hc.isGraphLikeVector hf hl t σ e₃ (fun D s w h1 h2 h3 hwf => ?_) (fun D s h => ?_)
        (fun D s w h hwf => ?_) hv
  · rw [he₃] at h3 ⊢
    exact exists_isFlatVector_fork hκ hρ hr h0 hd hlev hB hf hi₁ hi₂ hφ hφ' hφ₁ hφ₂ hγ hγc hψ hχ hj
      he hp hA rfl hδ0 u hl hc hw hm hV hV' hτ₃ ((halfStickColouring_eq_point hG hσ hp₁).trans hc₁)
      ((halfStickColouring_eq_point hG hσ hp₂).trans hc₂)
      (fun h hh => halfStickColouring_eq_point hG hσ hh)
      (fun v hv => (halfStickColouring_admissible hG hσ hv).1)
      (fun v hv => (halfStickColouring_admissible hG hσ hv).2) hκ' hpoint' h1 h2 h3 ht hwf
  · obtain ⟨w, hwf⟩ := exists_isFlatVector_halfStickColouring hG hκ hσ A D s
    rcases h with h | h
    exacts [hκ.isFlatVector_zero hp₁ (halfStickColouring_eq_point hG hσ hp₁) h hwf,
      hκ.isFlatVector_zero hp₂ (halfStickColouring_eq_point hG hσ hp₂) h hwf]
  · rw [IsFlatVector.unique (hasUniqueValues hp hA) hκ' u hG'.ends_loop hpoint' hwf
      (hκ'.isFlatVector_zero hp₃ (hpoint' _ hp₃) h hwf), map_zero]

end FurtherTheorems.GraphLikeBasis
