/-
Charts of leaves and nodes near a surface.
-/
import Canon.Lemmas.FurtherTheory.ClasperFusion.JoinedArcs
import Canon.Lemmas.FurtherTheory.HomologyCylinders.NodeSplit.StarAtlas

/-!
# Charts near a surface

The star charts of a graph clasper are defined on thick domains.  A surface made of annuli, discs
and bands is easier to describe by maps that are only controlled near the pieces, at height `0`.

## Main definitions and results

* `FurtherTheory.ClasperFusion.IsSurfaceAtlas`: maps of annuli and discs with their bands fit
  together along the bands.
* `FurtherTheory.ClasperFusion.IsSurfaceAtlas.of_pieces`: the test on the single pieces.
-/

open Set Filter Topology Clasper FurtherTheory.HomologyCylinders
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.ClasperFusion

/-- The box around the band is open. -/
theorem isOpen_stdOverlap : IsOpen stdOverlap := by
  have h1 : Continuous fun p : ℝ × ℂ => |p.1| := continuous_fst.abs
  have h2 : Continuous fun p : ℝ × ℂ => p.2.re := Complex.continuous_re.comp continuous_snd
  have h3 : Continuous fun p : ℝ × ℂ => |p.2.im| :=
    (Complex.continuous_im.comp continuous_snd).abs
  exact (isOpen_lt h1 continuous_const).and ((isOpen_lt continuous_const h2).and
    ((isOpen_lt h2 continuous_const).and (isOpen_lt h3 continuous_const)))

theorem slotRot_mem_nodeDomain {q : ℝ × ℂ} (hq : q ∈ stdOverlap) (k : Fin 3) :
    slotRot k q ∈ nodeDomain :=
  Or.inr (mem_iUnion.2 ⟨k, mem_image_of_mem _ ⟨hq.1, by linarith [hq.2.1], hq.2.2⟩⟩)

variable {L N F : Type*}

/-- The standard annulus of a leaf, the standard disc of a node. -/
def starPiece : L ⊕ N → Set (ℝ × ℂ) := Sum.elim (fun _ => stdAnnulus) fun _ => stdDisc

/-- The piece of a leaf or node with the bands at its slots. -/
def closedStar (c : L ⊕ N) : Set (ℝ × ℂ) :=
  starPiece c ∪ ⋃ x ∈ {x : L ⊕ N × Fin 3 | placeStar x = c}, slotRot (placeSlot x) '' stdBand

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The maps `ψ` of annuli and discs with bands fit together along edges: they are positive near the
pieces and bands, agree near the band of an edge, and are injective up to that. -/
structure IsSurfaceAtlas (o : Manifold.Orientation (𝓡 3) M) (ends : L ⊕ N × Fin 3 ≃ F × Bool)
    (ψ : L ⊕ N → ℝ × ℂ → M) : Prop where
  /-- The maps are smooth and preserve the orientation near the pieces and bands. -/
  smooth : ∀ c, ∀ p ∈ closedStar c, ∀ᶠ q in 𝓝 p, PosAt o (ψ c) q
  /-- The maps at the two ends of an edge agree near its band. -/
  band_eq : ∀ x y, x ≠ y → (ends x).1 = (ends y).1 → ∀ q ∈ stdBand, ∀ᶠ p in 𝓝 q,
    ψ (placeStar x) (slotRot (placeSlot x) p) =
      ψ (placeStar y) (slotRot (placeSlot y) (stdFlip false p))
  /-- Points of pieces and bands have the same image only when they correspond. -/
  eq_cases : ∀ c c' p p', p ∈ closedStar c → p' ∈ closedStar c' → ψ c p = ψ c' p' →
    (c = c' ∧ p = p') ∨ ∃ x y, x ≠ y ∧ (ends x).1 = (ends y).1 ∧ placeStar x = c ∧
      placeStar y = c' ∧ ∃ q ∈ stdBand, p = slotRot (placeSlot x) q ∧
        p' = slotRot (placeSlot y) (stdFlip false q)

variable {o : Manifold.Orientation (𝓡 3) M} {ends : L ⊕ N × Fin 3 ≃ F × Bool}
  {ψ : L ⊕ N → ℝ × ℂ → M}

/-- **The test on single pieces.** -/
theorem IsSurfaceAtlas.of_pieces
    (smooth : ∀ c, ∀ p ∈ closedStar c, ∀ᶠ q in 𝓝 p, PosAt o (ψ c) q)
    (band_eq : ∀ x y, x ≠ y → (ends x).1 = (ends y).1 → ∀ q ∈ stdBand, ∀ᶠ p in 𝓝 q,
      ψ (placeStar x) (slotRot (placeSlot x) p) =
        ψ (placeStar y) (slotRot (placeSlot y) (stdFlip false p)))
    (piece : ∀ c c' p p', p ∈ starPiece c → p' ∈ starPiece c' → ψ c p = ψ c' p' → c = c' ∧ p = p')
    (band : ∀ x, InjOn (fun q => ψ (placeStar x) (slotRot (placeSlot x) q)) stdBand)
    (bands : ∀ x y, ∀ p ∈ stdBand, ∀ q ∈ stdBand, ψ (placeStar x) (slotRot (placeSlot x) p) =
      ψ (placeStar y) (slotRot (placeSlot y) q) → (ends x).1 = (ends y).1)
    (chord : ∀ c x, ∀ p ∈ starPiece c, ∀ q ∈ stdBand,
      ψ c p = ψ (placeStar x) (slotRot (placeSlot x) q) →
      ∃ y, (ends y).1 = (ends x).1 ∧ placeStar y = c ∧ ∃ r ∈ stdBand, p = slotRot (placeSlot y) r) :
    IsSurfaceAtlas o ends ψ := by
  refine ⟨smooth, band_eq, fun c c' p p' hp hp' h => ?_⟩
  have key : ∀ x y, placeStar x = c → placeStar y = c' → ∀ q ∈ stdBand, ∀ q' ∈ stdBand,
      p = slotRot (placeSlot x) q → p' = slotRot (placeSlot y) q' →
      (c = c' ∧ p = p') ∨ ∃ x y, x ≠ y ∧ (ends x).1 = (ends y).1 ∧ placeStar x = c ∧
        placeStar y = c' ∧ ∃ q ∈ stdBand, p = slotRot (placeSlot x) q ∧
          p' = slotRot (placeSlot y) (stdFlip false q) := by
    rintro x y rfl rfl q hq q' hq' rfl rfl
    have he := bands x y q hq q' hq' h
    rcases eq_or_ne x y with rfl | hxy
    · exact .inl ⟨rfl, congrArg _ (band x hq hq' h)⟩
    · have h1 := (band_eq x y hxy he q hq).self_of_nhds
      have h2 := band y hq' (stdFlip_mem_stdBand false hq) (h.symm.trans h1)
      exact .inr ⟨x, y, hxy, he, rfl, rfl, q, hq, rfl, by rw [h2]⟩
  rcases hp with hp | hp
  · rcases hp' with hp' | hp'
    · exact .inl (piece c c' p p' hp hp' h)
    · obtain ⟨y, rfl, q', hq', rfl⟩ := mem_iUnion₂.1 hp'
      obtain ⟨x, -, hx, q, hq, e⟩ := chord c y p hp q' hq' h
      exact key x y hx rfl q hq q' hq' e rfl
  · obtain ⟨x, rfl, q, hq, rfl⟩ := mem_iUnion₂.1 hp
    rcases hp' with hp' | hp'
    · obtain ⟨y, -, hy, q', hq', e⟩ := chord c' x p' hp' q hq h.symm
      exact key x y rfl hy q hq q' hq' rfl e
    · obtain ⟨y, rfl, q', hq', rfl⟩ := mem_iUnion₂.1 hp'
      exact key x y rfl rfl q hq q' hq' rfl rfl

end FurtherTheory.ClasperFusion

end
