/-
The least generator of the cores from plain circles on the surface of a surgery on a binding.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.CoreClass
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.DiscDiagram
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FrameReflection
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.LevelTriple
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.LevelWinding
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.UpperFrame

/-!
# The least generator from plain circles

Let plain circles on the surface of a surgery on a binding bound discs inside, and let the class on
the middles of some strips be non-zero at all vertices whose upper circles are the plain ones, moved
off a closed set.  If every circle but that of the meridian has a middle in this set, in the lower
half of the circle, then the least generator of the cores has the structure of the class and is a
cycle that is no boundary.

## Main definitions

* `FurtherProofs.ContactClass.BookFrame.HasLeastClass F c n s`: the least generator has the
  structure `s`, and its class is not zero.

## Main results

* `FurtherProofs.ContactClass.BookFrame.IsFrame.hasLeastClass_of_plain`.
-/

open Set Function HeegaardFloer Manifold3 Manifold3.TunnelFilling FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
open FurtherProofs.FloerNaturality
open scoped Manifold ContDiff Real ENNReal Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}

/-- The least generator `c` of the cores has the structure `s`, and for generic complex structures
it is a cycle that is no boundary. -/
def BookFrame.HasLeastClass (F : WindingFrame B.Surface (B.number + 1))
    (c : Fin (B.number + 1) → Circle) (n : ℕ) (s : X.SpinClass) : Prop :=
  IsGeneratorSpinClass (tunnelExterior (backTube B.tube) B.tunnel)
      (tunnelBody (backTube B.tube) B.tunnel) (fun i => B.inclusion ∘ F.lower i)
      (fun i => B.inclusion ∘ F.core i) (B.inclusion (F.bumpPoint n 1))
      (fun j => B.inclusion (F.core j (c j))) s ∧
    ∃ Z : Set B.Surface, Z.Finite ∧
      ∀ (T : Type) [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T]
        (φ : B.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
        (hφ : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x : ℂ →L[ℝ] ℂ).det),
        IsGenericAt (B.number + 1) φ Z → HasCoreClass (F.transport φ hφ) c n

/-- **The least generator from plain circles**: the circles `V` bound discs inside and are wound off
the closed set `Z`, in which the end of the arc can be reached from its other points. -/
theorem BookFrame.IsFrame.hasLeastClass_of_plain [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ) (hF : B.IsFrame F) {N : ℕ}
    (htip : HasTipsBeside F (Fin.last B.number) N) (hN : 0 < N) {A : C(B.Surface, Circle)}
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p)))
    (hA : IsFrameAngle F (Fin.last B.number) A) {c : Fin (B.number + 1) → Circle}
    (hc : IsLeastTuple F A c) {n : ℕ} (hn : 2 ≤ n) {Z : Set B.Surface} {k : ℝ → ℝ} {s₁ : ℝ}
    {V : Fin (B.number + 1) → Circle → B.Surface}
    (hV : IsPlainFamily F (returnHeight n (1 + 1 / 2)) s₁ Z k V) (hs₁ : F.s₀ - π < s₁)
    (hdisc : ∀ i, Bridge.BoundsSingularDisc (tunnelBody (backTube B.tube) B.tunnel)
      (B.inclusion '' range (V i)))
    (hJ : ∀ q ∈ Z ∩ heightArc F (returnHeight n (1 + 1 / 2)) s₁,
      ∃ C ⊆ Z \ (circleSet F.lower ∪ circleSet V), IsPreconnected C ∧ q ∈ C ∧
        F.band F.μ (s₁, returnHeight n (1 + 1 / 2)) ∈ C)
    {s : X.SpinClass} {κ : Type*} {G : κ → ℂ → X.carrier}
    (hG : ∀ j ≠ F.μ, ∃ i, ∃ q ∈ Z ∩ range (V j), B.inclusion q = G i (1 / 2) ∧ (A q : ℂ).im < 0)
    (hC : ∀ φ : B.Surface ≃ₜ B.Surface, (∀ x ∈ Z, φ x = x) →
      ∀ v : FloerVertex (reversedBased X.orientation
        (B.inclusion (F.band F.μ (s₁, returnHeight n (1 + 1 / 2))))) Flavour.hat s,
      v.diagram.lowerBody = tunnelExterior (backTube B.tube) B.tunnel →
      v.diagram.upperBody = tunnelBody (backTube B.tube) B.tunnel →
      (range fun i => range (v.diagram.inclusion ∘ v.diagram.lower i)) =
        (range fun i => range (B.inclusion ∘ F.lower i)) →
      (range fun i => range (v.diagram.inclusion ∘ v.diagram.upper i)) =
        (range fun i => range (B.inclusion ∘ φ ∘ V i)) →
      ∃ e, IsVertexClassOn v (middles v.diagram G) e ∧ e ≠ 0) :
    BookFrame.HasLeastClass F c n s := by
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have : ConnectedSpace B.Surface := B.isOfType.connectedSpace
  have hπ := Real.pi_pos
  obtain ⟨⟨hb1, hb2⟩, hbv⟩ := bumpPoint_height (n := n) (j := 1) hn
  rw [Nat.cast_one] at hb1 hb2 hbv
  obtain ⟨D, h3, ht, hlev, s', hs', hq, hcomp⟩ := hV.exists_isotopy hn hA
  have hw : F.bumpPoint n 1 = F.band F.μ (F.s₀, returnHeight n (1 + 1 / 2)) := by
    rw [WindingFrame.bumpPoint, Nat.cast_one]
  set t := returnHeight n (1 + 1 / 2)
  have ht1 : |t| < 1 := hV.abs_height_lt
  -- the circles are not moved in the closed set
  have hfix : ∀ x ∈ Z, D.map 1 x = x := fun x hx => D.map_eq_self 1 x (Or.inl hx)
  have hmem : ∀ i, ∀ x ∈ Z, x ∈ range (D.map 1 ∘ V i) ↔ x ∈ range (V i) := fun i x hx => by
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, (D.map 1).injective (hu.trans (hfix x hx).symm)⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, hfix _ hx⟩
  -- the basepoint of the vertices
  have hp : F.band F.μ (s₁, t) ∈ connectedComponentIn
      (circleSet F.lower ∪ circleSet fun i => D.map 1 ∘ V i)ᶜ (F.bumpPoint n 1) := by
    obtain ⟨C, hCZ, hCc, hqC, hpC⟩ := hJ _ ⟨hq, s', ⟨hs'.1.le, hs'.2⟩, rfl⟩
    have hC' : C ⊆ (circleSet F.lower ∪ circleSet fun i => D.map 1 ∘ V i)ᶜ := fun x hx h => by
      refine (hCZ hx).2 (h.imp_right fun h => ?_)
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i, (hmem i x (hCZ hx).1).1 hi⟩
    rw [connectedComponentIn_eq hcomp]
    exact hCc.subset_connectedComponentIn hqC hC' hpC
  have hpc : F.band F.μ (s₁, t) ∉ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core := by
    rintro (h | h)
    · obtain ⟨m, hm⟩ := (F.band_mem_wound_iff (isShift_bumpShift n) ht1).1 h
      simp only [bumpShift, hbv] at hm
      have h1 : (1 : ℝ) < m := by nlinarith
      have h2 : (m : ℝ) < 2 := by nlinarith [hV.angle_mem.2, hA.s₀_mem.1]
      have h1' : (1 : ℤ) < m := by exact_mod_cast h1
      have h2' : m < 2 := by exact_mod_cast h2
      omega
    · exact F.band_notMem_core ht1 (by simp only; linarith) h
  obtain ⟨σ, hσ⟩ := hF.exists_isBandAngle hρ hAρ
  have hs₀ : F.s₀ < π := by
    rw [hF.s₀_eq]
    exact B.isUpperBands.angle_mem.2
  refine hF.exists_hasCoreClass hc hn h3 (h3.isAdmissible ht (hw ▸ htip.isAdmissibleDiagram hN
    hA.range_inter_range ⟨by linarith, by linarith⟩)) hp hpc
    (hF.isComplexHeegaardDiagram_of_discs h3.isSmoothEmbedding h3.disjoint h3.isPreconnected
      (fun i => boundsSingularDisc_isotopy (isSmoothEmbedding_level_comp
        B.isCollar.isLocalDiffeomorph B.isCollar.injective B.toLevel).isEmbedding
        (fun x => (B.isCollar.mem_body_iff _ _).2 le_rfl) D (hV.isSmoothEmbedding i).isEmbedding
        (hdisc i)) h3.crosses_lower fun h => connectedComponentIn_subset _ _ hp h)
    (hC (D.map 1).toHomeomorph hfix) ?_
  rw [hw]
  intro x y v ψ hx
  refine hA.leadsOnlyTo hs₀ (fun p => (hσ.eq_long_iff p).1) hc hlev hV.height_ne (t := t)
    (by linarith [hV.height_lt F.s₀]) (by linarith) x y v ψ fun j hj => ?_
  obtain ⟨i, q, ⟨hqZ, hqV⟩, hqG, hqA⟩ := hG j hj
  obtain ⟨p, hpx, hpG⟩ := hx i
  obtain rfl := B.injective_inclusion (hpG.trans hqG.symm)
  exact ⟨p, hpx, (hmem j p hqZ).2 hqV, hqA⟩

end FurtherProofs.ContactClass

end
