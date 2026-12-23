import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.BandLoop
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.DiscTurns
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Match.SquashHomotopy

/-!
# Squashed loops

Let the bad points of the discs lie within `ρ` of points `x`, joined to the centres by paths in
the discs.  A loop homotopic off the centres to a line away from these paths and balls is,
squashed, homotopic to the line among the good points.  So its value is minus the turns on a disc
of the line in `M`, and, for a loop whose line bounds in `N` and along which the field turns alike
against both ends of the homotopy, its number on the band less the turns there.  Moving the
centres along paths that avoid a loop does not change its value.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_homotopic_squash`: the homotopy.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.loopValue_squash_move`: moving the centres.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.loopValue_squash_band`:
  the band. -/

open Set Function Metric AlgebraicTopology FloerAnalysis FloerAnalysis.SpinClass EulerVect
  PoleDegree SingularSimplex

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [T2Space S] {κ : Type} [Finite κ]
  {e : κ → OpenPartialHomeomorph S ℂ} (he : ∀ k, closedBall (0 : ℂ) 1 ⊆ (e k).target)
  (hd : Pairwise fun j k => Disjoint (closedDisc e j) (closedDisc e k))
  {Zs : Set S} (hZd : ∀ p ∈ Zs, ∀ k, p ∉ closedDisc e k) {B : Set S}
  (hB : ∀ p ∈ B, (∀ k, p ∉ openDisc e k) → p ∈ Zs)

include he hd hZd hB

omit [T2Space S] [Finite κ] in
/-- The circles of the discs are good. -/
theorem notMem_of_norm_eq_one (k : κ) {u : ℂ} (hu : ‖u‖ = 1) : (e k).symm u ∉ B := fun hBu => by
  have hu1 : u ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hu.le
  refine hZd _ (hB _ hBu fun j hj => ?_) k ⟨u, hu1, rfl⟩
  obtain ⟨v, hv, hvu⟩ := hj
  obtain rfl : j = k := by
    by_contra hne
    exact disjoint_left.1 (hd hne) ⟨v, ball_subset_closedBall hv, hvu⟩ ⟨u, hu1, rfl⟩
  rw [(e j).symm.injOn (he j (ball_subset_closedBall hv)) (he j hu1) hvu,
    mem_ball_zero_iff, hu] at hv
  exact lt_irrefl _ hv

/-- **The squashed loop and its line.** -/
theorem exists_homotopic_squash {q x : κ → ℂ} (c : C(unitInterval, κ → ℂ))
    (hc : ∀ τ k, ‖c τ k‖ < 1) (hc0 : c 0 = x) (hc1 : c 1 = q) {ρ : κ → ℝ}
    (hxρ : ∀ k, ‖x k‖ + ρ k ≤ 1) (hBx : ∀ k u, ‖u‖ ≤ 1 → (e k).symm u ∈ B → ‖u - x k‖ < ρ k)
    {γ ℓ : C(Circle, S)} (H : ContinuousMap.Homotopy γ ℓ)
    (hHZ : ∀ p, H p ∉ Zs) (hHq : ∀ p k, H p ≠ (e k).symm (q k))
    (hℓc : ∀ z τ k, ℓ z ≠ (e k).symm (c τ k))
    (hℓx : ∀ z k u, ‖u - x k‖ < ρ k → ‖u‖ ≤ 1 → ℓ z ≠ (e k).symm u)
    (g : C(Circle, ↥Bᶜ)) (hg : ∀ z, (g z : S) = squash e q (γ z)) :
    ∃ ℓ₀ : C(Circle, ↥Bᶜ), (∀ z, (ℓ₀ z : S) = ℓ z) ∧ g.Homotopic ℓ₀ := by
  set E : Set S := Zs ∪ range fun k => (e k).symm (q k) with hE
  have hq : ∀ k, ‖q k‖ < 1 := hc1 ▸ hc 1
  obtain ⟨sq, hsq⟩ := exists_squashMap he hd hq (E := E) (fun k => Or.inr ⟨k, rfl⟩)
    (fun p hp h => Or.inl (hB p hp h)) fun k u hu => notMem_of_norm_eq_one he hd hZd hB k hu
  have hHE : ∀ p, H p ∈ Eᶜ := fun p h =>
    h.elim (hHZ p) fun ⟨k, hk⟩ => hHq p k hk.symm
  let G : C(unitInterval × Circle, ↥Eᶜ) := ⟨fun p => ⟨H p, hHE p⟩, H.continuous.subtype_mk _⟩
  let f : C(Circle, ↥Eᶜ) := G.comp (SpinC.annulusRim 0)
  let f₁ : C(Circle, ↥Eᶜ) := G.comp (SpinC.annulusRim 1)
  have hf₁ : ∀ z, (f₁ z : S) = ℓ z := fun z => H.apply_one z
  have hℓB : ∀ z, ℓ z ∈ Bᶜ := fun z h => by
    by_cases hin : ∃ k, ℓ z ∈ openDisc e k
    · obtain ⟨k, u, hu, hue⟩ := hin
      have hu1 := (mem_ball_zero_iff.1 hu).le
      exact hℓx z k u (hBx k u hu1 (hue ▸ h)) hu1 hue.symm
    · exact hHE ((1 : unitInterval), z) (Or.inl (by
        rw [H.apply_one]; exact hB _ h fun k hk => hin ⟨k, hk⟩))
  refine ⟨⟨fun z => ⟨ℓ z, hℓB z⟩, ℓ.continuous.subtype_mk _⟩, fun _ => rfl, ?_⟩
  have hgf : g = sq.comp f := ContinuousMap.ext fun z => Subtype.ext (by
    rw [hg, ContinuousMap.comp_apply, hsq]
    exact congrArg (squash e q) (H.apply_zero z).symm)
  rw [hgf]
  exact homotopic_squashMap he hd hsq c hc hc0 hc1 hxρ hBx
    (f := f) (ℓ := f₁) ⟨{ toContinuousMap := G
                          map_zero_left := fun z => rfl
                          map_one_left := fun z => rfl }⟩
    (fun z => (hf₁ z).symm) (fun z τ k => by rw [hf₁]; exact hℓc z τ k)
    fun z k u hu heq => not_lt.1 fun hlt => hℓx z k u hlt hu (by rw [← hf₁]; exact heq)

/-- **Moving the centres off a loop** does not change the value. -/
theorem loopValue_squash_move {φ : singularCochain ↥Bᶜ ℚ 1}
    (hφ : singularCoboundary ℚ ↥Bᶜ ℚ 1 φ = 0) (c : C(unitInterval, κ → ℂ))
    (hc : ∀ τ k, ‖c τ k‖ < 1) {γ : C(Circle, S)} (hγZ : ∀ z, γ z ∉ Zs)
    (hγc : ∀ z τ k, γ z ≠ (e k).symm (c τ k)) {g₀ g₁ : C(Circle, ↥Bᶜ)}
    (hg₀ : ∀ z, (g₀ z : S) = squash e (c 0) (γ z))
    (hg₁ : ∀ z, (g₁ z : S) = squash e (c 1) (γ z)) : loopValue φ g₀ = loopValue φ g₁ := by
  have hgood : ∀ p : unitInterval × Circle, squash e (c p.1) (γ p.2) ∈ Bᶜ := fun ⟨τ, z⟩ h => by
    by_cases hin : ∃ k, γ z ∈ closedDisc e k
    · obtain ⟨k, hk⟩ := hin
      rw [squash_of_mem hd hk] at h
      obtain ⟨u, hu, hue⟩ := hk
      refine notMem_of_norm_eq_one he hd hZd hB k (norm_rayExit (hc τ k) fun e' => ?_) h
      refine hγc z τ k ?_
      rw [← e', (e k).left_inv (hue ▸ (e k).map_target (he k hu))]
    · rw [squash, discMap_of_forall_notMem fun k hk => hin ⟨k, hk⟩] at h
      exact hγZ z (hB _ h fun k hk => hin ⟨k, image_mono ball_subset_closedBall hk⟩)
  refine loopValue_eq_of_homotopic hφ ⟨{
    toContinuousMap := ⟨fun p => ⟨_, hgood p⟩, Continuous.subtype_mk
      ((continuousOn_squash he hd c.continuous hc).comp_continuous
        (f := fun p : unitInterval × Circle => (p.1, γ p.2)) (by fun_prop)
        fun p k => hγc p.2 p.1 k) _⟩
    map_zero_left := fun z => Subtype.ext (hg₀ z).symm
    map_one_left := fun z => Subtype.ext (hg₁ z).symm }⟩

namespace SpinC.TraceModel

open _root_.FloerTheory.NegativeDefinite.SpinC

omit he hd hZd hB

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  {D : TraceModel X M N} {P : Set (ℝ × M)} {F : D.JoinData P} {ψ : singularCochain X ℚ 2}
  {jM : C(M, X)} {jN : C(N, X)} {ζM : singularCochain M ℚ 1} {ξ : singularCochain N ℚ 1}
  {C : singularChain (unitInterval × Circle) 2} {ιM : C(S, M)} {ιN : S → N}
  {y yN : S → ℝ × ℂ} {φ : singularCochain ↥Bᶜ ℚ 1}

include he hd hZd in
/-- **A squashed loop with a line that bounds in `N`.** -/
theorem loopValue_squash_band
    (hfM : ∀ p, jM p ∈ D.lower.domain ∧ D.lower.base (jM p) = p ∧ D.lower.time (jM p) = 0)
    (hfN : ∀ p, jN p ∈ D.upper.domain ∧ D.upper.base (jN p) = p ∧ D.upper.time (jN p) = 0)
    (hψ : singularCoboundary ℚ X ℚ 2 ψ = 0)
    (hζM : singularCoboundary ℚ M ℚ 1 ζM = singularCochainMap ℚ ℚ 2 jM ψ)
    (hξ : singularCoboundary ℚ N ℚ 1 ξ = singularCochainMap ℚ ℚ 2 jN ψ)
    (hC : singularChainBoundary _ 2 C = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
      Finsupp.single (ofPath (loopPath (annulusRim 0))) 1)
    (hoff : ∀ p, ιM p ∉ D.core)
    (hband : ∀ (f : C(Circle, ↥Bᶜ)) (l : C(Circle, M)) (hl : ∀ z, l z ∉ D.core),
      (∀ z, l z = ιM (f z)) → ∀ Sb : C(unitInterval × Circle, ℂ × ℂ),
      (∀ p, IsSpinor (F.joining (D.phase (D.band l hl p)) (l p.2)) (Sb p) ∧ Sb p ≠ 0) →
      ∀ k : ℤ, Winds (fun θ => normal (Sb (0, Circle.exp θ)) (y (f (Circle.exp θ)))) k →
      Winds (fun θ => normal (Sb (1, Circle.exp θ)) (y (f (Circle.exp θ)))) k →
      ∀ d : C(closedBall (0 : ℂ) 1, N), (∀ z, d (discRim z) = D.across (l z)) →
      ∀ s : closedBall (0 : ℂ) 1 → ℂ × ℂ, Continuous s →
      (∀ a, IsSpinor (F.upperMap (d a)) (s a) ∧ s a ≠ 0) → ∀ m : ℤ,
      Winds (fun θ => normal (s (discRim (Circle.exp θ)))
        (D.transfer (l (Circle.exp θ)) (y (f (Circle.exp θ))))) m →
      loopValue φ f = D.bandNumber ψ ζM ξ C l hl - (m : ℚ))
    {B' : Set S} (hB' : ∀ p ∈ B', (∀ k, p ∉ openDisc e k) → p ∈ Zs)
    (hlift : ∀ f : C(Circle, S), (∀ z, (∀ k, f z ∉ openDisc e k) ∧ f z ∉ Zs) →
      ∃ (Sb : C(unitInterval × Circle, ℂ × ℂ)) (k : ℤ),
        (∀ p, IsSpinor (F.joining (D.phase (D.band (ιM.comp f) (fun _ => hoff _) p)) (ιM (f p.2)))
          (Sb p) ∧ Sb p ≠ 0) ∧
        Winds (fun θ => normal (Sb (0, Circle.exp θ)) (y (f (Circle.exp θ)))) k ∧
        Winds (fun θ => normal (Sb (1, Circle.exp θ)) (y (f (Circle.exp θ)))) k)
    (hyN : ContinuousOn yN B'ᶜ) (hιN : Continuous ιN)
    (hacross : ∀ p, D.across (ιM p) = ιN p)
    (htr : ∀ p, D.transfer (ιM p) (y p) = yN p) (hn : Continuous F.upperMap)
    (hnyN : ∀ p ∉ B', ∀ r : ℝ, yN p ≠ r • F.upperMap (ιN p))
    {q x : κ → ℂ} (c : C(unitInterval, κ → ℂ)) (hc : ∀ τ k, ‖c τ k‖ < 1) (hc0 : c 0 = x)
    (hc1 : c 1 = q) {ρ : κ → ℝ} (hxρ : ∀ k, ‖x k‖ + ρ k ≤ 1)
    (hBx : ∀ k u, ‖u‖ ≤ 1 → (e k).symm u ∈ B' → ‖u - x k‖ < ρ k)
    {γ ℓ : C(Circle, S)} (H : ContinuousMap.Homotopy γ ℓ) (hHZ : ∀ p, H p ∉ Zs)
    (hHq : ∀ p k, H p ≠ (e k).symm (q k)) (hℓc : ∀ z τ k, ℓ z ≠ (e k).symm (c τ k))
    (hℓx : ∀ z k u, ‖u - x k‖ < ρ k → ‖u‖ ≤ 1 → ℓ z ≠ (e k).symm u)
    {d : C(closedBall (0 : ℂ) 1, N)} (hdr : ∀ z, d (discRim z) = ιN (ℓ z))
    {s : closedBall (0 : ℂ) 1 → ℂ × ℂ} (hs : Continuous s)
    (hsn : ∀ a, IsSpinor (F.upperMap (d a)) (s a) ∧ s a ≠ 0) {m : ℤ}
    (hm : Winds (fun θ => normal (s (discRim (Circle.exp θ))) (yN (ℓ (Circle.exp θ)))) m)
    (g : C(Circle, ↥Bᶜ)) (hg : ∀ z, (g z : S) = squash e q (γ z)) :
    loopValue φ g = D.bandNumber ψ ζM ξ C (ιM.comp γ) (fun _ => hoff _) - (m : ℚ) := by
  have hq : ∀ k, ‖q k‖ < 1 := hc1 ▸ hc 1
  have hγE : ∀ z, γ z ∉ Zs ∧ ∀ k, γ z ≠ (e k).symm (q k) := fun z =>
    ⟨H.apply_zero z ▸ hHZ (0, z), fun k => H.apply_zero z ▸ hHq (0, z) k⟩
  let f : C(Circle, S) := ⟨fun z => (g z : S), continuous_subtype_val.comp g.continuous⟩
  have hfgood : ∀ z, (∀ k, f z ∉ openDisc e k) ∧ f z ∉ Zs := fun z => by
    refine ⟨fun k => by show (g z : S) ∉ _; rw [hg]
                        exact squash_notMem_openDisc he hd hq (hγE z).2 k, ?_⟩
    show (g z : S) ∉ Zs
    rw [hg]
    by_cases hin : ∃ k, γ z ∈ closedDisc e k
    · obtain ⟨k, hk⟩ := hin
      refine fun h => hZd _ h k ?_
      rw [squash_of_mem hd hk]
      obtain ⟨u, hu, hue⟩ := hk
      refine ⟨_, mem_closedBall_zero_iff.2 (norm_rayExit (hq k) fun e' => (hγE z).2 k ?_).le, rfl⟩
      rw [← e', (e k).left_inv (hue ▸ (e k).map_target (he k hu))]
    · rw [squash, discMap_of_forall_notMem fun k hk => hin ⟨k, hk⟩]
      exact (hγE z).1
  have hfB' : ∀ z, f z ∈ B'ᶜ := fun z h => (hfgood z).2 (hB' _ h (hfgood z).1)
  let g' : C(Circle, ↥B'ᶜ) := ⟨fun z => ⟨f z, hfB' z⟩, f.continuous.subtype_mk _⟩
  obtain ⟨ℓ₀, hℓ₀, hhom⟩ := exists_homotopic_squash he hd hZd hB' c hc hc0 hc1 hxρ hBx H hHZ hHq
    hℓc hℓx g' hg
  obtain ⟨d', s', hd', hs', hsn', hm'⟩ := exists_disc_winds_of_homotopic
    (Z := ↥B'ᶜ) (p := fun p => ιN p) (hιN.comp continuous_subtype_val)
    (v := fun p : ↥B'ᶜ => yN p) (hyN.comp_continuous continuous_subtype_val fun p => p.2) hn
    F.upperMap_ne_zero (fun p r => hnyN p p.2 r) hhom (d := d)
    (fun z => by rw [hdr, ← hℓ₀]) hs hsn (m := m) (by simpa [hℓ₀] using hm)
  obtain ⟨Sb, k, hSb, hk₀, hk₁⟩ := hlift f hfgood
  rw [hband g (ιM.comp f) (fun _ => hoff _) (fun _ => rfl) Sb hSb k hk₀ hk₁ d'
    (fun z => (hd' z).trans (hacross (f z)).symm) s' hs' hsn' m
    (by simpa [htr, f, g'] using hm')]
  congr 1
  refine bandNumber_eq_of_homotopic hfM hfN hζM hξ hC hψ hoff ⟨ContinuousMap.Homotopy.symm {
    toContinuousMap := ⟨fun p => slide e q p.1 (γ p.2),
      (continuousOn_slide he hd hq).comp_continuous
        (f := fun p : unitInterval × Circle => (p.1, γ p.2)) (by fun_prop)
        fun p k => (hγE p.2).2 k⟩
    map_zero_left := fun z => slide_zero e he q (γ z)
    map_one_left := fun z => by
      show slide e q ((1 : unitInterval) : ℝ) (γ z) = (g z : S)
      rw [Icc.coe_one, slide_one, hg] }⟩

end SpinC.TraceModel

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
