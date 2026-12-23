/-
Matched flat links have one class.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.ArcFamily
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Flat
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.LoopFamily
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.ShadowIsotopy
import Canon.Lemmas.Skein.Relative.IsoJunctionCollared

/-!
# Classes of matched flat links

Two flat relative framed links whose components follow, one by one, the same walks through the
cells are joined by a family of shadows, so they have one class in the relative skein module.

## Main results

* `FurtherTheory.ColouredRelUnique.exists_shadowFamily_of_matched`: the family of shadows.
* `FurtherTheory.ColouredRelUnique.mk_eq_of_matched`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein Skein.KRel

noncomputable section

namespace FurtherTheory.ColouredRelUnique

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : StripGraph F nV nE} {colour : Fin nE → ℕ}
  {k n m : ℕ} {ξ : Fin k → ℝ → F × ℝ}

/-- The closed bands of a link turned over in width, and other maps equal to its rectangles,
parametrise it again. -/
theorem isRelLinkParam_flip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] {N : Set W} {ξ : Fin k → ℝ → W}
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W} (h : IsRelLinkParam I N ξ b a)
    {σ : Fin n → ℝ} (hσ : ∀ i, σ i = 1 ∨ σ i = -1) {α : Fin m → ℝ × ℝ → W}
    (hα : ∀ j, ∀ p ∈ bandRect, α j p = a j p) :
    IsRelLinkParam I N ξ (fun i q => b i (q.1, σ i * q.2)) α ∧
      bandSet (fun i q => b i (q.1, σ i * q.2)) ∪ arcSet α = bandSet b ∪ arcSet a := by
  have hσt : ∀ i t, |σ i * t| = |t| := fun i t => by
    rcases hσ i with e | e <;> simp [e]
  have hσσ : ∀ i t, σ i * (σ i * t) = t := fun i t => by
    rcases hσ i with e | e <;> simp [e]
  let L : Fin n → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun i =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (σ i • ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine ⟨h.of_rectMaps (Equiv.refl (Fin m)) (σ := id) Function.injective_id
    (fun i => (h.1.1 i).comp (L i).contMDiff) (fun i => ⟨fun s t => h.1.2.1 i s _, fun s t ht => ?_,
      fun s t s' t' ht ht' he => ?_, fun s t ht =>
        ⟨(s, σ i * t), ⟨mem_univ _, abs_le.1 ((hσt i t).trans_le ht)⟩, rfl⟩⟩)
    (ρ := fun _ => id) (fun _ => contDiff_id) (fun _ _ hp => hp) (fun _ => injOn_id _)
    (fun _ p _ => by
      rw [show fderiv ℝ (id : ℝ × ℝ → ℝ × ℝ) p = ContinuousLinearMap.id ℝ (ℝ × ℝ) from fderiv_id]
      exact Function.injective_id)
    (fun _ _ _ _ => rfl) hα, ?_⟩
  · have hc := mfderiv_comp ((s, t) : ℝ × ℝ)
      ((h.1.1 i).mdifferentiableAt (by simp) :
        MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b i) (L i (s, t)))
      (L i).hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    change Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i ∘ L i) (s, t))
    rw [hc,
      (L i).hasFDerivAt.hasMFDerivAt.mfderiv]
    refine (h.1.2.2.1 i s _ ((hσt i t).trans_le ht)).comp fun v w hvw => ?_
    have h1 := congrArg Prod.fst hvw
    have h2 := congrArg Prod.snd hvw
    simp [L] at h1 h2
    exact Prod.ext h1 (mul_left_cancel₀ (by rcases hσ i with e | e <;> simp [e]) h2)
  · obtain ⟨-, h2, h3⟩ := h.1.2.2.2.1 i i s _ s' _ ((hσt i t).trans_le ht)
      ((hσt i t').trans_le ht') he
    exact ⟨by rw [← hσσ i t, h2, hσσ], h3⟩
  · refine congr_arg₂ (· ∪ ·) ?_ ?_ <;> ext x
    · refine exists_congr fun i => exists_congr fun s => ⟨?_, ?_⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨_, (hσt i t).trans_le ht, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨σ i * t, (hσt i t).trans_le ht, by simp only [hσσ]⟩
    · refine exists_congr fun j => exists_congr fun s => exists_congr fun t => and_congr_right
        fun hs => and_congr_right fun hs' => and_congr_right fun ht => ?_
      rw [hα j (s, t) ⟨⟨hs, hs'⟩, abs_le.1 ht⟩]

variable [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- **Matched flat links are joined by a family of shadows**, up to the side of their closed
bands. -/
theorem exists_shadowFamily_of_matched (o : Manifold.Orientation (𝓡 2) F)
    (hξ : G.IsPointCable colour ξ)
    {b₀ b₁ : Fin n → ℝ × ℝ → F} {a₀ a₁ : Fin m → ℝ × ℝ → F}
    (h₀ : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ
      (fun i q => (b₀ i q, 0)) (fun j q => (a₀ j q, 0)))
    (h₁ : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ
      (fun i q => (b₁ i q, 0)) (fun j q => (a₁ j q, 0)))
    (harc : ∀ j, (∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → a₁ j p = a₀ j p) ∧
      ∃ (N : ℕ) (t : Fin (N + 1) → ℝ) (cell : Fin N → Fin nV ⊕ Fin nE),
        IsGateWalk G colour t cell (fun s => a₀ j (s, 0)) ∧
        IsGateWalk G colour t cell (fun s => a₁ j (s, 0)) ∧
        (∀ i, a₀ j (t i, 0) = a₁ j (t i, 0)) ∧
        ∀ i v, cell i = .inl v → (G.halfEdges v).card ≠ 1)
    (hloop : ∀ l, ∃ (N : ℕ) (t : Fin (N + 1) → ℝ) (cell : Fin N → Fin nV ⊕ Fin nE),
      IsGateWalk G colour t cell (fun s => b₀ l (s, 0)) ∧
      IsGateWalk G colour t cell (fun s => b₁ l (s, 0)) ∧
      (∀ i, b₀ l (t i, 0) = b₁ l (t i, 0)) ∧
      (∀ i v, cell i = .inl v → (G.halfEdges v).card ≠ 1) ∧
      ∀ i i' : Fin N, (i : ℕ) + 1 = N → (i' : ℕ) = 0 →
        Turns G colour (cell i) (cell i') (b₀ l (0, 0))) :
    ∃ (σ : Fin n → ℝ) (β : ℝ → Fin n → ℝ × ℝ → F) (α : ℝ → Fin m → ℝ × ℝ → F),
      (∀ l, σ l = 1 ∨ σ l = -1) ∧ IsShadowFamily G.pointSurface β α ∧ (∀ l, β 0 l = b₀ l) ∧
      (∀ l, β 1 l = fun q => b₁ l (q.1, σ l * q.2)) ∧ (∀ j, ∀ q ∈ bandRect, α 0 j q = a₀ j q) ∧
      ∀ j, ∀ q ∈ bandRect, α 1 j q = a₁ j q := by
  -- the rectangles
  have hα : ∀ j, ∃ (α : ℝ → ℝ × ℝ → F) (η : ℝ), 0 < η ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (fun x : ℝ × ℝ × ℝ => α x.1 x.2) (univ ×ˢ bandRect) ∧
      (∀ q ∈ bandRect, α 0 q = a₀ j q) ∧ (∀ q ∈ bandRect, α 1 q = a₁ j q) ∧
      ∀ u, IsShadowMember G.pointSurface η (a₀ j) (α u) := by
    intro j
    obtain ⟨hends, N, t, cell, hw₀, hw₁, hsame, hcell⟩ := harc j
    let a : ℝ → ℝ × ℝ → F := fun r => if r = 0 then a₀ j else a₁ j
    have ha0 : a 0 = a₀ j := if_pos rfl
    have ha1 : a 1 = a₁ j := if_neg one_ne_zero
    obtain ⟨s₀, i₀, c₀, m₀⟩ := flat_arc_facts h₀ j
    obtain ⟨s₁, i₁, c₁, m₁⟩ := flat_arc_facts h₁ j
    have hr : ∀ {Q : (ℝ × ℝ → F) → Prop}, Q (a₀ j) → Q (a₁ j) →
        ∀ r ∈ ({0, 1} : Set ℝ), Q (a r) := by
      rintro Q h h' r (rfl | rfl)
      exacts [ha0.symm ▸ h, ha1.symm ▸ h']
    have hpair : IsArcPair G colour t cell a := by
      refine ⟨hr (Q := fun f => ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f bandRect) s₀ s₁,
        hr (Q := fun f => ∀ q ∈ bandRect,
          Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f bandRect q)) i₀ i₁,
          hr (Q := fun f => InjOn (fun s => f (s, 0)) (Icc 0 1)) c₀ c₁,
        hr (Q := fun f => ∀ s ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Icc (-1 : ℝ) 1,
          f (s, r) ∈ interior G.pointSurface) (fun s hs r hr => mem_interior_of_prod (m₀ s hs r hr))
          fun s hs r hr => mem_interior_of_prod (m₁ s hs r hr),
        hr (Q := fun f => IsGateWalk G colour t cell fun s => f (s, 0)) hw₀ hw₁,
        fun i => by simpa [a] using hsame i, hcell, ?_⟩
      intro i hi
      obtain ⟨e, c, y, hc, hy, he⟩ := flat_arc_ends h₀ hξ j i (by simpa using hi)
      refine ⟨e, c, y, hc, hy, ?_⟩
      have hcoord : endCoord c 0 = if c then (1 : ℝ) else 0 := by cases c <;> simp [endCoord]
      have hiI : i ∈ Icc (0 : ℝ) 1 := by
        rcases (show i = 0 ∨ i = 1 by simpa using hi) with rfl | rfl <;> simp
      rintro r (rfl | rfl) s hs <;> simp only [ha0, ha1, hcoord]
      · exact he s hs
      · rw [hends (i, s) ⟨hiI, hs⟩ (by simpa using hi)]
        exact he s hs
    obtain ⟨α, η, h⟩ := hpair.exists_family o
    exact ⟨α, η, by simpa [a] using h⟩
  choose α η hη hαs hα0 hα1 hαm using hα
  -- the closed bands
  have hβ : ∀ l, ∃ (σ : ℝ) (β : ℝ → ℝ × ℝ → F), (σ = 1 ∨ σ = -1) ∧
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ∞ (fun x : ℝ × ℝ × ℝ => β x.1 x.2) ∧
      β 0 = b₀ l ∧ β 1 = (fun q => b₁ l (q.1, σ * q.2)) ∧
      ∀ u, IsLoopMember G.pointSurface (β u) := by
    intro l
    obtain ⟨N, t, cell, hw₀, hw₁, hsame, hcell, hturn⟩ := hloop l
    obtain ⟨s₀, p₀, i₀, c₀, m₀⟩ := flat_loop_facts h₀ l
    obtain ⟨s₁, p₁, i₁, c₁, m₁⟩ := flat_loop_facts h₁ l
    let b : ℝ → ℝ × ℝ → F := fun r => if r = 0 then b₀ l else b₁ l
    have hb0 : b 0 = b₀ l := if_pos rfl
    have hb1 : b 1 = b₁ l := if_neg one_ne_zero
    have hr : ∀ {Q : (ℝ × ℝ → F) → Prop}, Q (b₀ l) → Q (b₁ l) →
        ∀ r ∈ ({0, 1} : Set ℝ), Q (b r) := by
      rintro Q h h' r (rfl | rfl)
      exacts [hb0.symm ▸ h, hb1.symm ▸ h']
    have hpair : IsLoopPair G colour t cell b :=
      ⟨hr (Q := fun f => ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ f) s₀ s₁,
        hr (Q := fun f => ∀ s r, f (s + 1, r) = f (s, r)) p₀ p₁,
        hr (Q := fun f => ∀ s : ℝ, Function.Injective
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) f ((s, 0) : ℝ × ℝ))) i₀ i₁,
        hr (Q := fun f => ∀ s s', f (s, 0) = f (s', 0) → ∃ z : ℤ, s' = s + z) c₀ c₁,
        hr (Q := fun f => ∀ s, f (s, 0) ∈ interior G.pointSurface)
          (fun s => mem_interior_of_prod (m₀ s)) fun s => mem_interior_of_prod (m₁ s),
        hr (Q := fun f => IsGateWalk G colour t cell fun s => f (s, 0)) hw₀ hw₁,
        fun i => by simpa [b] using hsame i, hcell,
        fun i i' hi hi' => by simpa [b] using hturn i i' hi hi'⟩
    obtain ⟨σ, hσ, hpair', hsign⟩ := hpair.exists_flip
    obtain ⟨β, hβ, hβ0, hβ1, hβm⟩ := hpair'.exists_family o (by simpa using hsign)
    exact ⟨σ, β, hσ, hβ, by simpa [b] using hβ0, by simpa [b] using hβ1, hβm⟩
  choose σ β hσ hβs hβ0 hβ1 hβm using hβ
  obtain ⟨η', hη', hη'le⟩ : ∃ η' > 0, ∀ j, η' ≤ η j := by
    rcases isEmpty_or_nonempty (Fin m) with h | h
    · exact ⟨1, one_pos, fun j => isEmptyElim j⟩
    · obtain ⟨j, hj⟩ := Finite.exists_min η
      exact ⟨η j, hη j, hj⟩
  have hS : IsShadowFamily G.pointSurface (fun u i => β i u) (fun u j => α j u) :=
    ⟨hβs, hαs, fun u i => (hβm i u).periodic, fun u _ i => (hβm i u).mem,
      fun u _ i => (hβm i u).base, fun u _ i => (hβm i u).immersed, fun u _ i => (hβm i u).field,
      fun u _ j => (hαm j u).mem,
      ⟨η', hη', fun u _ j p hp hn => (hαm j u).near p hp (hn.imp
        (fun h => ⟨h.1, h.2.trans_le (hη'le j)⟩) fun h => ⟨by linarith [h.1, hη'le j], h.2⟩)⟩,
      fun u _ j p hp he => ((hαm j u).still p hp he).trans ((hαm j 0).still p hp he).symm,
      fun u _ j => (hαm j u).immersed, fun u _ j => (hαm j u).field⟩
  exact ⟨σ, fun u i => β i u, fun u j => α j u, hσ, hS, hβ0, hβ1, hα0, hα1⟩

/-- **Matched flat links have one class.** -/
theorem mk_eq_of_matched (o : Manifold.Orientation (𝓡 2) F)
    (o' : Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)) (R : Type*) [CommRing R] (A : Rˣ)
    (hξ : G.IsPointCable colour ξ)
    {b₀ b₁ : Fin n → ℝ × ℝ → F} {a₀ a₁ : Fin m → ℝ × ℝ → F}
    (h₀ : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ
      (fun i q => (b₀ i q, 0)) (fun j q => (a₀ j q, 0)))
    (h₁ : IsRelLinkParam ((𝓡 2).prod 𝓘(ℝ, ℝ)) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ
      (fun i q => (b₁ i q, 0)) (fun j q => (a₁ j q, 0)))
    (harc : ∀ j, (∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → a₁ j p = a₀ j p) ∧
      ∃ (N : ℕ) (t : Fin (N + 1) → ℝ) (cell : Fin N → Fin nV ⊕ Fin nE),
        IsGateWalk G colour t cell (fun s => a₀ j (s, 0)) ∧
        IsGateWalk G colour t cell (fun s => a₁ j (s, 0)) ∧
        (∀ i, a₀ j (t i, 0) = a₁ j (t i, 0)) ∧
        ∀ i v, cell i = .inl v → (G.halfEdges v).card ≠ 1)
    (hloop : ∀ l, ∃ (N : ℕ) (t : Fin (N + 1) → ℝ) (cell : Fin N → Fin nV ⊕ Fin nE),
      IsGateWalk G colour t cell (fun s => b₀ l (s, 0)) ∧
      IsGateWalk G colour t cell (fun s => b₁ l (s, 0)) ∧
      (∀ i, b₀ l (t i, 0) = b₁ l (t i, 0)) ∧
      (∀ i v, cell i = .inl v → (G.halfEdges v).card ≠ 1) ∧
      ∀ i i' : Fin N, (i : ℕ) + 1 = N → (i' : ℕ) = 0 →
        Turns G colour (cell i) (cell i') (b₀ l (0, 0))) :
    Directed.RelSkeinModule.mk o' (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ R A
        (bandSet (fun i q => (b₀ i q, (0 : ℝ))) ∪ arcSet fun j q => (a₀ j q, (0 : ℝ))) =
      Directed.RelSkeinModule.mk o' (G.pointSurface ×ˢ Icc (-1 : ℝ) 1) ξ R A
        (bandSet (fun i q => (b₁ i q, (0 : ℝ))) ∪ arcSet fun j q => (a₁ j q, (0 : ℝ))) := by
  obtain ⟨σ, β, α, hσ, hS, hβ0, hβ1, hα0, hα1⟩ :=
    exists_shadowFamily_of_matched o hξ h₀ h₁ harc hloop
  obtain ⟨g₀, e₀⟩ := isRelLinkParam_flip h₀ (σ := fun _ => 1) (fun _ => .inl rfl)
    (α := fun j q => (α 0 j q, (0 : ℝ))) fun j p hp => by simp only [hα0 j p hp]
  obtain ⟨g₁, e₁⟩ := isRelLinkParam_flip h₁ hσ (α := fun j q => (α 1 j q, (0 : ℝ)))
    fun j p hp => by simp only [hα1 j p hp]
  simp only [one_mul, Prod.mk.eta] at g₀ e₀
  have h := mk_eq_of_shadowFamily o' R A hS (by simpa only [hβ0] using g₀)
    (by simpa only [hβ1] using g₁)
  simp only [hβ0, hβ1] at h
  rw [e₀, e₁] at h
  exact h

end FurtherTheory.ColouredRelUnique
