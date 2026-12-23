/-
States of banded graphs whose edges run along the collar.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkStates

/-!
# States of graphs with edges along the collar

If two edges of a fork are put along thin strips of the collar of a planar handlebody, states remain
states.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_isTangleState_collared`: for states which follow the collar
  near the rim, with strands that run straight through the two edges.
* `FurtherTheorems.GraphLikeBasis.exists_isTangleState_circles`: for circles round loops.
-/

open scoped Manifold ContDiff
open BordismB WRT Set Function Skein Skein.StripGraph
open TemperleyLiebB (Diagram)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- Without strands there is one diagram only. -/
theorem eq_id_of_eq_zero {n : ℕ} (hn : n = 0) (E : Diagram n n) : E = Diagram.id n := by
  subst hn
  exact Subtype.ext (funext fun a => isEmptyElim a)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE : ℕ} {G : StripGraph F nV nE} {S E : ExtendedSurface}
  {P : BandedPoints S} {H : ExtendedBordismB E S} {κ : H.toBordismB.carrier → F × ℝ}
  {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ} {σ : Fin nE → ℕ}
  {D : ∀ e, Diagram (σ e) (σ e)} {C : Set F}

/-- The graph meets the rim in the banded points only. -/
theorem IsFlatPresentation.exists_mem_interval (hκ : IsFlatPresentation G o point P H κ)
    {y : S.surface.carrier} (hy : y ∈ levelZero H κ) (h : shadow H κ 0 y ∈ G.pointSurface) :
    ∃ i, y ∈ P.interval i '' Icc (-1) 1 := by
  obtain ⟨z, hz, hz'⟩ := hκ.inside _ h
  obtain rfl : z = H.toBordismB.outCollar (Manifold.halfLineMk 0, y) :=
    hκ.injective (hz.trans (Prod.ext rfl hy.symm))
  obtain ⟨i, t, ht, he⟩ := hz' ((H.toBordismB.isCollarMap_outCollar.mem_boundary_iff _).2
    (Manifold.halfLineCoord_mk_of_nonneg le_rfl))
  exact ⟨i, t, ht, congrArg Prod.snd (H.toBordismB.injective_outCollar he)⟩

/-- A circle round a loop does not meet the rim. -/
theorem IsFlatPresentation.shadow_notMem (hκ : IsFlatPresentation G o point P H κ) {e : Fin nE}
    (he : G.ends e false = G.ends e true)
    {D : ∀ e', Diagram ((Pi.single e 1 : Fin nE → ℕ) e') ((Pi.single e 1 : Fin nE → ℕ) e')}
    (hC : G.IsTangleState (Pi.single e 1) D C) {y : S.surface.carrier} (hy : y ∈ levelZero H κ) :
    shadow H κ 0 y ∉ C := fun h => by
  obtain ⟨i, t, ht, rfl⟩ := hκ.exists_mem_interval hy (hC.1 h)
  obtain ⟨l, hl, -, ε, hε, hi⟩ := hκ.ends i
  obtain ⟨k, -⟩ := (hC.2.1 l.1 l.2).subset ⟨h, ε * t, sign_mul_mem hε ht, by rw [shadow, hi t ht]⟩
  have h1 : l.1 = e := by
    by_contra h1
    rw [Pi.single_eq_of_ne h1] at k
    exact k.elim0
  have h2 := eq_of_card_eq_one (h' := (l.1, !l.2)) (Finset.mem_filter.1 hl).2
    (by subst h1; cases l.2 <;> simp [he])
  exact Bool.not_ne_self _ (congrArg Prod.snd h2)


variable [T2Space F] {h₁ h₂ h₃ : Fin nE × Bool} {ρ : F → ℝ} {c : ℝ → F} {B : Set F}
  {i₁ i₂ : Fin P.count}

section

variable (hκ : IsFlatPresentation G o point P H κ) (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
  (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1}) (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0)
  (hi₁ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₁ 0)) =
    (G.strip h₁.1 (if !h₁.2 then 1 else 0, 0), 0))
  (hi₂ : κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, P.interval i₂ 0)) =
    (G.strip h₂.1 (if !h₂.2 then 1 else 0, 0), 0))
  (hB : IsForkDisc G h₁ h₂ h₃ ρ c B) (hf : IsFork G h₁ h₂ h₃)

include hκ hρ hr h0 hi₁ hi₂ hB hf

/-- **A state which follows the collar near the rim** is one of the graph with two edges of a fork
along the collar, if its strands run straight through them. -/
theorem exists_isTangleState_collared (hC : G.IsTangleState σ D C) (hD₁ : D h₁.1 = Diagram.id _)
    (hD₂ : D h₂.1 = Diagram.id _) {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hv : IsVertical H κ ε₁ C) :
    ∃ ε₀ > 0, ∀ ε δ β f G', ε < ε₀ → IsRimPush H κ ρ ε δ β f →
      IsCollaredGraph G h₁ h₂ h₃ H κ P δ i₁ i₂ (f '' B) G' → G'.IsTangleState σ D C :=
  IsForkState.exists_isTangleState hκ hρ hr h0 hi₁ hi₂ hB hf
    (isForkState_of_isTangleState hB hf hC hD₁ hD₂) hD₁ hD₂ hε₁ hv
    fun _ hy h => hκ.exists_mem_interval hy (hC.1 h)

/-- Circles round loops remain such if two edges of a fork are put along the collar. -/
theorem exists_isTangleState_circle {e : Fin nE} (he : G.ends e false = G.ends e true)
    {D : ∀ e', Diagram ((Pi.single e 1 : Fin nE → ℕ) e') ((Pi.single e 1 : Fin nE → ℕ) e')}
    (hC : G.IsTangleState (Pi.single e 1) D C) (hCc : IsCompact C) :
    ∃ ε₀ > 0, ∀ ε δ β f G', ε < ε₀ → IsRimPush H κ ρ ε δ β f →
      IsCollaredGraph G h₁ h₂ h₃ H κ P δ i₁ i₂ (f '' B) G' →
        G'.IsTangleState (Pi.single e 1) D C := by
  have hn := fun y hy => hκ.shadow_notMem he hC (y := y) hy
  obtain ⟨ε₁, hε₁, h1⟩ := exists_shadow_notMem hκ.contMDiff.continuous hCc hCc.isClosed
    fun y hy h => absurd h (hn y hy)
  have hD : ∀ h : Fin nE × Bool, (G.halfEdges (G.ends h.1 !h.2)).card = 1 →
      D h.1 = Diagram.id _ := fun h hh => eq_id_of_eq_zero (Pi.single_eq_of_ne (fun h1 => ?_) _) _
  · exact exists_isTangleState_collared hκ hρ hr h0 hi₁ hi₂ hB hf hC (hD h₁ hf.left)
      (hD h₂ hf.right) hε₁ fun y hy r hr => iff_of_false
        (fun h => h1 y hy r hr r hr h h) (hn y hy)
  · have h2 := eq_of_card_eq_one (h := (h.1, !h.2)) (h' := h) hh
      (by subst h1; cases h.2 <;> simp [he])
    exact Bool.not_ne_self _ (congrArg Prod.snd h2).symm

/-- Finitely many circles round loops remain such together. -/
theorem exists_isTangleState_circles {ι : Type*} {s : Finset ι} {f : ι → Fin nE} {Z : ι → Set F}
    (hloop : ∀ i ∈ s, G.ends (f i) false = G.ends (f i) true) (hZc : ∀ i ∈ s, IsCompact (Z i))
    (hZ : ∀ i ∈ s, ∃ D', G.IsTangleState (Pi.single (f i) 1) D' (Z i)) :
    ∃ ε₀ > 0, ∀ ε δ β q G', ε < ε₀ → IsRimPush H κ ρ ε δ β q →
      IsCollaredGraph G h₁ h₂ h₃ H κ P δ i₁ i₂ (q '' B) G' →
        ∀ i ∈ s, ∃ D', G'.IsTangleState (Pi.single (f i) 1) D' (Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s _ ih =>
    rw [Finset.forall_mem_insert] at hloop hZc hZ
    obtain ⟨ε₀, hε₀, h⟩ := ih hloop.2 hZc.2 hZ.2
    obtain ⟨D', hD'⟩ := hZ.1
    obtain ⟨ε₁, hε₁, h'⟩ := exists_isTangleState_circle hκ hρ hr h0 hi₁ hi₂ hB hf hloop.1 hD' hZc.1
    exact ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun ε δ β q G' hε hp hG => Finset.forall_mem_insert _ _ _ |>.2
      ⟨⟨_, h' ε δ β q G' (hε.trans_le (min_le_right _ _)) hp hG⟩,
        h ε δ β q G' (hε.trans_le (min_le_left _ _)) hp hG⟩⟩

end

end FurtherTheorems.GraphLikeBasis
