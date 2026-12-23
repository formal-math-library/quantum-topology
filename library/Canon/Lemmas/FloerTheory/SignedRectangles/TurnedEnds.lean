/-
Signed ends in other neighbourhoods, other coordinates and the turned rectangle.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Ends
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexTurned

/-!
# Signed ends under turns

A signed end is one in cofinal neighbourhoods, and a homeomorphism that carries one orienting
family to another up to the sign `ε` multiplies its sign by `ε`.  So an end at an infinite end of a
frame gives the end at that vertex, and an end at a vertex of the turned rectangle gives one at the
next vertex, with the sign by which the turn carries the coordinates (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, §8.4.3, with signs).

## Main definitions

* `FloerTheory.SignedRectangles.CarriesCoordinates`: a map carries coordinates up to a sign.

## Main results

* `FloerTheory.SignedRectangles.IsSignedEnd.of_cofinal`,
  `FloerTheory.SignedRectangles.IsSignedEnd.comp_homeomorph`: changes of the neighbourhoods, the
  coordinates and the space.
* `FloerTheory.SignedRectangles.isSignedEnd_vertexEndSet_zero_of_frame`: from the frame.
* `FloerTheory.SignedRectangles.isSignedEnd_vertexEndSet_of_turned`: one turn.
-/

open Complex Set Metric Filter Topology HeegaardFloer FloerAnalysis
open scoped Real Manifold ContDiff

noncomputable section

namespace FloerTheory.SignedRectangles

section

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {C : Set (Set A × (A → ℝ))}
  {C' : Set (Set B × (B → ℝ))}

/-- The map `f` carries the coordinates `C` to `C'` up to the sign `ε`: near each point some
coordinate of `C`, times `ε`, grows where a coordinate of `C'` grows at the image. -/
def CarriesCoordinates (f : A → B) (C : Set (Set A × (A → ℝ))) (C' : Set (Set B × (B → ℝ)))
    (ε : ℤ) : Prop :=
  ∀ u, ∀ c' ∈ C', f u ∈ c'.1 → ∃ c ∈ C, u ∈ c.1 ∧ ∃ V ∈ 𝓝 u, ∀ a ∈ V, ∀ b ∈ V,
    c'.2 (f a) < c'.2 (f b) → (ε : ℝ) * c.2 a < ε * c.2 b

/-- A family of open sets cofinal with the neighbourhoods of a signed end gives the signed end. -/
theorem IsSignedEnd.of_cofinal {N N' : ℝ → Set A} {σ : ℤ} (h : IsSignedEnd C N' σ)
    (hopen : ∀ ε, IsOpen (N ε)) (hmono : ∀ {ε ε'}, 0 < ε → ε ≤ ε' → N ε ⊆ N ε')
    (h₁ : ∀ ε > 0, ∃ ε' > 0, N' ε' ⊆ N ε) (h₂ : ∀ ε > 0, ∃ ε' > 0, N ε' ⊆ N' ε) :
    IsSignedEnd C N σ := by
  obtain ⟨L, ε₀, hε₀, hcont, hlarge, hex, ⟨ε₁, hε₁, hinj⟩, ε₂, hε₂, hdir⟩ := h.exists_length
  obtain ⟨e₀, he₀, hsub₀⟩ := h₂ ε₀ hε₀
  obtain ⟨e₁, he₁, hsub₁⟩ := h₂ ε₁ hε₁
  obtain ⟨e₂, he₂, hsub₂⟩ := h₂ ε₂ hε₂
  refine ⟨hopen, hmono, (h.isGluedEnd.of_cofinal hopen hmono h₁ h₂).no_limit, h.sign, L, e₀, he₀,
    hcont.mono hsub₀, fun T => ?_, fun ε hε => ?_, ⟨e₁, he₁, hinj.mono hsub₁⟩, e₂, he₂,
    fun u hu => hdir u (hsub₂ hu)⟩
  · obtain ⟨ε, hε, hT⟩ := hlarge T
    obtain ⟨e, he, hsub⟩ := h₂ ε hε
    exact ⟨e, he, fun u hu => hT u (hsub hu)⟩
  · obtain ⟨e, he, hsub⟩ := h₁ ε hε
    obtain ⟨T, hT⟩ := hex e he
    exact ⟨T, fun g hg => (hT g hg).imp fun u hu => ⟨hsub hu.1, hu.2⟩⟩

/-- **A signed end passes to a homeomorphic space**, its sign multiplied by that of the change of
coordinates. -/
theorem IsSignedEnd.comp_homeomorph {N : ℝ → Set B} {σ ε : ℤ} (h : IsSignedEnd C' N σ)
    (f : A ≃ₜ B) (hf : CarriesCoordinates f C C' ε) (hε : ε = 1 ∨ ε = -1) :
    IsSignedEnd C (fun r => f ⁻¹' N r) (ε * σ) := by
  obtain ⟨L, ε₀, hε₀, hcont, hlarge, hex, ⟨ε₁, hε₁, hinj⟩, ε₂, hε₂, hdir⟩ := h.exists_length
  have hG := h.isGluedEnd.comp_homeomorph f
  refine ⟨hG.isOpen, hG.mono, hG.no_limit, ?_, L ∘ f, ε₀, hε₀,
    hcont.comp f.continuous.continuousOn (mapsTo_preimage _ _),
    fun T => (hlarge T).imp fun r hr => ⟨hr.1, fun u hu => hr.2 _ hu⟩, fun r hr => ?_,
    ⟨ε₁, hε₁, hinj.comp f.injective.injOn (mapsTo_preimage _ _)⟩, ε₂, hε₂, fun u hu => ?_⟩
  · rcases hε with rfl | rfl <;> rcases h.sign with e | e <;> simp [e]
  · obtain ⟨T, hT⟩ := hex r hr
    refine ⟨T, fun g hg => ?_⟩
    obtain ⟨b, hb, hL⟩ := hT g hg
    obtain ⟨a, rfl⟩ := f.surjective b
    exact ⟨a, hb, hL⟩
  · obtain ⟨c', hc', hu', V, hV, hlt⟩ := hdir _ hu
    obtain ⟨c, hc, huc, U, hU, hcarry⟩ := hf u c' hc' hu'
    refine ⟨c, hc, huc, f ⁻¹' V ∩ U, inter_mem (f.continuous.continuousAt.preimage_mem_nhds hV) hU,
      fun a ha b hb hab => ?_⟩
    have h₁ := hlt _ ha.1 _ hb.1 hab
    rcases h.sign with rfl | rfl
    · have h₂ := hcarry a ha.2 b hb.2 (by simpa using h₁)
      simpa using h₂
    · have h₂ := hcarry b hb.2 a ha.2 (by simpa using h₁)
      push_cast
      linarith

end

open GLUB (stripPointIn)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [MetricSpace X]
  [ChartedSpace E X] {J : ℝ × ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {Ta Tb Tc Td : Set X} {x y z v : X} {k : RectangleClass Ta Tb Tc Td x y z v}
  {q : ℝ × C(closedBall (0 : ℂ) 1, X)} {D : C(closedBall (0 : ℂ) 1, X)}
  {C : Set (Set ↥(rectangleModuli J k) × (↥(rectangleModuli J k) → ℝ))}

/-- **A signed end at `-i` in the frame is one at the first vertex.** -/
theorem isSignedEnd_vertexEndSet_zero_of_frame {σ : ℤ} (hq : 0 < q.1)
    (hnode : D (vertexPoint 0) = q.2 (rectangleVertex q.1 0))
    (h : IsSignedEnd C (frameEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1)
      true q.1 q.2 D) σ) :
    IsSignedEnd C (vertexEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) 0
      q.1 q.2 (Duality.halfTurn D)) σ := by
  have hn : Duality.halfTurn D (vertexPoint 2) = q.2 (rectangleVertex q.1 0) := by
    refine (congrArg D (Subtype.ext ?_)).trans hnode
    simp [vertexPoint, Duality.negDisk]
  exact h.of_cofinal (isOpen_vertexEndSet _ _ _)
    (fun hε hle => vertexEndSet_subset_vertexEndSet 0 hε hle)
    (fun ε hε => exists_frameEndSet_subset_vertexEndSet hq hn hε)
    fun ε hε => exists_vertexEndSet_subset_frameEndSet hq hn hε

/-- **A signed end at a vertex of the turned rectangle is one at the next vertex**, with the sign
by which the turn carries the coordinates. -/
theorem isSignedEnd_vertexEndSet_of_turned (m : Fin 4) (hq : 0 < q.1)
    {C' : Set (Set ↥(rectangleModuli (turnedFamily J) (turnClass k)) ×
      (↥(rectangleModuli (turnedFamily J) (turnClass k)) → ℝ))} {σ ε : ℤ}
    (hC : CarriesCoordinates (turnHomeomorph k) C C' ε) (hε : ε = 1 ∨ ε = -1)
    (h : IsSignedEnd C' (vertexEndSet
      (fun b : ↥(rectangleModuli (turnedFamily J) (turnClass k)) => b.1.2) (fun b => b.1.1) m
      (turnPair q).1 (turnPair q).2 D) σ) :
    IsSignedEnd C (vertexEndSet (fun a : ↥(rectangleModuli J k) => a.1.2) (fun a => a.1.1) (m + 1)
      q.1 q.2 D) (ε * σ) := by
  have hread : ∀ (p : ℝ × C(closedBall (0 : ℂ) 1, X)), 0 < p.1 → ∀ s t,
      (turnPair p).2 (rectangleReading m (turnPair p).1 s t) =
        p.2 (rectangleReading (m + 1) p.1 s t) := fun p hp s t => by
    rw [rectangleReading, rectangleReading, ← turnMap_comp_vertexTurn m hp]
    rfl
  refine (h.comp_homeomorph (turnHomeomorph k) hC hε).of_cofinal (isOpen_vertexEndSet _ _ _)
    (fun hr hle => vertexEndSet_subset_vertexEndSet (m + 1) hr hle) (fun r hr => ?_) fun r hr => ?_
  · obtain ⟨r', hr', hle, hd⟩ := exists_forall_abs_dualHeight_sub_lt (dualHeight_pos hq) hr
    refine ⟨r', hr', fun a ha => ⟨?_, ?_⟩⟩
    · have h1 : |dualHeight (dualHeight a.1.1) - dualHeight (dualHeight q.1)| < r := hd _ ha.1
      rwa [dualHeight_dualHeight (height_pos_of_mem a), dualHeight_dualHeight hq] at h1
    · have h2 := ha.2.mono hr' hle
      simp only [coe_turnHomeomorph, hread _ (height_pos_of_mem a), hread _ hq] at h2
      exact h2
  · obtain ⟨r', hr', hle, hd⟩ := exists_forall_abs_dualHeight_sub_lt hq hr
    refine ⟨r', hr', fun a ha => ⟨hd _ ha.1, ?_⟩⟩
    simp only [coe_turnHomeomorph, hread _ (height_pos_of_mem a), hread _ hq]
    exact ha.2.mono hr' hle

end FloerTheory.SignedRectangles

end
