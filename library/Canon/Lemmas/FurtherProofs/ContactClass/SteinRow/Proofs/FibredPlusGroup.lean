/-
The plus group of the fibred manifold of a surgery on a binding.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.Proofs.PositiveFrame
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.Proofs.LineTurns
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.Proofs.PositiveClass
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.FibreCoefficient
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.PlacedFrame
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.CyclicPlusGroup
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FibreDegree
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FramePlusGroup
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.NegativePairings
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.Parts
import Canon.MonopoleFloer.SuturedHomology

/-!
# The plus group of the fibred manifold

The surface of a surgery on a binding has frames with arbitrarily many fingers.  For many fingers
the canonical structure of the fibred manifold is negative on the periodic domains of the wound
diagram without negative multiplicities, because it is so on the fibre, whose genus is at least two.
So the plus group of this structure is infinite cyclic, if the generator over the least one has it
as its class.

## Main results

* `FurtherProofs.ContactClass.exists_smooth_normal`: the canonical class has smooth fields.
* `FurtherProofs.ContactClass.hasChernValue_canonicalClass`: its value on the fibre.
* `FurtherProofs.ContactClass.BookFrame.exists_forall_hasNegativePairings_of_hasChernValue`: the
  pairings of classes with negative values on the diagram with one finger.
* `FurtherProofs.ContactClass.BookFrame.hasCyclicPlusGroup`: the plus group of the surgery.
-/

open scoped Manifold ContDiff Real ComplexConjugate
open Set Function Manifold3 HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy FloerAnalysis.SpinAdmissible

noncomputable section

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}

/-- The canonical class of the fibred manifold is that of a smooth field across the fibres. -/
theorem exists_smooth_normal (S : BindingSurgery X K ρ) :
    ∃ (u : ∀ x : S.result.carrier, TangentSpace (𝓡 3) x)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) S.result.carrier)) ∧
      BindingSurgery.IsPositive (𝓡 3) S.fibration u ∧
      S.canonicalClass = Manifold.VectorFieldClass.mk u hu := by
  let L : Knot.Link (𝓡 3) S.result.carrier 0 :=
    { toFun := fun i => i.elim0
      contMDiff' := fun i => i.elim0
      periodic' := fun i => i.elim0
      mfderiv_ne_zero' := fun i => i.elim0
      injective' := fun i => i.elim0 }
  let T : Knot.Tube L :=
    { toFun := fun i => i.elim0
      contMDiff' := fun i => i.elim0
      periodic' := fun i => i.elim0
      mfderiv_injective' := fun i => i.elim0
      injective' := fun i => i.elim0
      core' := fun i => i.elim0 }
  have hL : ∀ q : S.result.carrier, q ∉ ⋃ i, range (L i) := fun q h => by
    obtain ⟨i, -⟩ := mem_iUnion.1 h
    exact i.elim0
  obtain ⟨u, hu, hb⟩ := exists_isBookField (T := T) (θ := S.fibration)
    (fun x _ => ⟨S.isExtended.1 x, S.isExtended.2.1 x⟩) fun i => i.elim0
  have hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u :=
    hb.isRelativeVectorField hu.continuous
  exact ⟨u, hu', hu, fun x => hb.pos x (hL x), IsBookField.mk_eq_mk (L := L) S.normal.2.1 hu'
    ⟨fun x _ => S.normal.2.2 x, fun i => i.elim0⟩ hb⟩

/-- **The first Chern class of the canonical structure** is the Euler characteristic of the fibre on
the fibre. -/
theorem hasChernValue_canonicalClass (S : BindingSurgery X K ρ) {g : ℕ}
    (hg : _root_.Surface.IsOfType ↥{y | S.fibration y = 1} g 0 0) :
    MonopoleFloer.HasChernValue (-S.result.orientation) S.canonicalClass S.fibration
      (2 - 2 * g) := by
  obtain ⟨u, hu, hus, hupos, hcan⟩ := exists_smooth_normal S
  obtain ⟨e, he, ho⟩ := SpinPairing.exists_positive_frame (-S.result.orientation)
  refine ⟨e, he, u, hu, ho, hcan.symm, hus, S.isExtended.1, fun x => (S.isExtended.2.1 x).1, ?_⟩
  push_cast
  exact (two_mul_degree_fibration he ho S.isExtended.1 S.isExtended.2.1 hus hupos hg).symm

/-- The tip of the wound longitude is off the lower circles and the wound family. -/
theorem IsFrameAngle.tip_notMem {E : Type*} [TopologicalSpace E] [ChartedSpace ℂ E]
    [RiemannSurface E] {d : ℕ} {F : WindingFrame E d} {i₀ : Fin d} {A : C(E, Circle)}
    (h : IsFrameAngle F i₀ A) {x : ℝ} (hx : x ∈ Ioo (F.s₀ - 2 * π) 0) :
    F.band F.μ (x, 1 / 2) ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift 1)) := by
  rintro (h' | h')
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    exact h.notMem_level i x hx (((F.isRadial F.μ).mem_iff i (x, 1 / 2) (by
      norm_num [abs_lt])).1 hi)
  · obtain ⟨k, hk⟩ := (F.band_mem_wound_iff (isShift_bumpShift 1) (p := (x, 1 / 2)) (by
      norm_num [abs_lt])).1 h'
    have hhalf : bumpShift 1 (1 / 2) = -(2 * π) := by
      rw [bumpShift, bumpTurns_half]
      simp
    simp only [hhalf] at hk
    have hπ := Real.two_pi_pos
    have h1 : (0 : ℝ) < k := by nlinarith [hx.1]
    have h2 : (k : ℝ) < 1 := by nlinarith [hx.2, h.s₀_mem.1]
    have h3 : 0 < k := by exact_mod_cast h1
    have h4 : k < 1 := by exact_mod_cast h2
    omega

/-- The band of the meridian of a frame has the core of the last band. -/
theorem BookFrame.IsFrame.band_meridian {S : BindingSurgery X K ρ} {B : BookFrame S}
    {F : WindingFrame B.Surface (B.number + 1)} (hF : B.IsFrame F) (r : ℝ) :
    F.band F.μ (r, 0) = B.band (Fin.last _) (r, 0) := by
  obtain ⟨δ, σ, hT⟩ := hF.exists_isTubeFrame
  rw [hT.index_eq]
  exact hF.band_zero _ r

/-- The fibration turns once backwards along the core of the meridian. -/
theorem BookFrame.fibration_core {S : BindingSurgery X K ρ} (B : BookFrame S)
    {F : WindingFrame B.Surface (B.number + 1)} {A : C(B.Surface, Circle)}
    (hA : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) {i₀ : Fin (B.number + 1)}
    (hF : IsFrameAngle F i₀ A) (r : ℝ) :
    S.fibration (B.placed (F.band F.μ (r, 0))) = Circle.exp (π - r) := by
  have h1 := hF.core_self (Circle.exp r)
  rw [F.core_exp] at h1
  have h2 := hA (F.band F.μ (r, 0))
  rw [h1] at h2
  rw [B.fibration_placed, ← Complex.conj_conj (ρ _), ← neg_eq_iff_eq_neg.2 h2, sub_eq_add_neg,
    Circle.exp_add, Circle.coe_mul, Circle.exp_neg, Circle.coe_inv_eq_conj, map_neg]
  simp

/-- **Negative pairings.**  Let the first Chern class of a structure be negative on the fibre.  In
the frames with tips of many-fold fingers, with the basepoint in the tip of the longitude wound
once, the structure is negative on periodic domains without negative multiplicities. -/
theorem BookFrame.exists_forall_hasNegativePairings_of_hasChernValue {S : BindingSurgery X K ρ}
    (B : BookFrame S) (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ)
    {s : Manifold.VectorFieldClass (𝓡 3) S.result.carrier} {k : ℤ}
    (hs : MonopoleFloer.HasChernValue (-S.result.orientation) s S.fibration k) (hk : k < 0) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ F, B.IsFrame F → HasTipsBeside F (Fin.last B.number) N →
      ∀ x ∈ Ioo (F.s₀ - 2 * π) 0, HasNegativePairings (-S.result.orientation) B.lowerBody
        B.upperBody (fun i => B.placed ∘ F.lower i) (fun i => B.placed ∘ F.wound (bumpShift 1) i)
        (B.placed (F.band F.μ (x, 1 / 2))) s := by
  obtain ⟨A, c, hAρ, hAc⟩ := B.exists_angle hρ
  have hπ := Real.pi_pos
  have hR := B.isUpperBands.isRadialBands
  have : CompactSpace B.Surface := B.isOfType.compactSpace
  have : ConnectedSpace B.Surface := B.isOfType.connectedSpace
  -- one frame
  obtain ⟨F₁, hF₁, -⟩ := B.exists_isFrame hρ one_pos
  have hA₁ := (hAc F₁ hF₁).1
  have hs₀ := hA₁.s₀_mem
  have hC := (hF₁.isComplexHeegaardDiagram (n := 1) (hA₁.tip_notMem (x := (F₁.s₀ - 2 * π) / 2)
    ⟨by linarith [hs₀.2], by linarith [hs₀.2]⟩)).complexStructure
  -- the pairing of the structure
  obtain ⟨F₀, hF₀⟩ := exists_cutFamily_of_circles (c := B.lower)
    (fun k => (hR.isRadial (Fin.last _)).isSmoothEmbedding (some k)) hR.lower_disjoint
  obtain ⟨e, he, u, hu, ho, rfl, hus, hθ, hθ1, hdeg⟩ := hs
  obtain ⟨h, hh, hval⟩ := exists_isPairingFunction hC.isEmbedding.continuous
    (liftsFromSurface_of_isHeegaardSplitting hC.isHeegaardSplitting hC.isEmbedding hC.range_eq) F₀
    he ho hu hus hθ hθ1 hdeg
  obtain ⟨κ, hκ⟩ := exists_hasCoefficient_single (F := F₀) (i₀ := Fin.last _)
    hC.isEmbedding.continuous hθ.continuous hθ1 fun p => by
      rw [B.fibration_placed, hF₀]
      exact (B.isUpperBands.mem_last_iff p).symm
  -- the angle turns once backwards along the meridian
  obtain ⟨N₀, hN₀⟩ := exists_forall_hasNegativePairings hC.isEmbedding hC.range_eq.symm (hh _ _) hκ
    (hval _ hκ) hk (μ := fun r => B.band (Fin.last _) (r, 0)) (H := fun r => π - r)
    ((hR.isBand _).contMDiff.continuous.comp (by fun_prop))
    (fun r => (hR.isBand (Fin.last _)).periodic r 0) (by fun_prop)
    (fun r => by rw [← hF₁.band_meridian, B.fibration_core hAρ hA₁]) fun r => by ring
  refine ⟨N₀, fun N hN F hF htips x hx => ?_⟩
  have hA := (hAc F hF).1
  obtain ⟨D, hD, -⟩ := hF.exists_isotopy
  have hs := hA.s₀_mem
  have hlev : (0 : ℝ) ∈ F.level F.μ (Fin.last _) := by
    refine ((F.isRadial F.μ).mem_iff _ (0, 0) (by simp)).1 ((hA.eq_one_iff _).1 ?_)
    rw [← F.core_exp, hA.core_self, Circle.exp_zero]
  have hneg := hN₀ N hN F (D.restrict (empty_subset _))
    (fun i => by
      rw [hF₀, hD, range_comp]
      rfl) hF.band_meridian htips (2 * π)
    (by simpa using (F.level_add_mul 1).2 hlev) (lt_add_of_pos_left _ hs.1) (fun i r hr hl => by
      rcases hr.1.eq_or_lt with rfl | h1
      · exact F.radius_notMem i 0 (by simpa using hl)
      · refine hA.notMem_level i (r + (-1 : ℤ) * (2 * π)) ⟨?_, ?_⟩ ((F.level_add_mul (-1)).2 hl) <;>
          push_cast <;> linarith [hr.2]) (x + 2 * π) ⟨sub_lt_iff_lt_add.1 hx.1, sub_neg.1
              (sub_lt_iff_lt_add.2 (add_lt_add_of_lt_of_le hx.2 le_rfl))⟩
  rw [← (F.isBand F.μ).periodic x (1 / 2)]
  exact hneg

/-- **Negative pairings of the canonical class** if the fibre has genus at least two. -/
theorem BookFrame.exists_forall_hasNegativePairings_canonicalClass {S : BindingSurgery X K ρ}
    (B : BookFrame S) (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ)
    (hg : IsCobordismClass.HasHighGenus ↥{q | S.fibration q = 1}) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ F, B.IsFrame F → HasTipsBeside F (Fin.last B.number) N →
      ∀ x ∈ Ioo (F.s₀ - 2 * π) 0, HasNegativePairings (-S.result.orientation) B.lowerBody
        B.upperBody (fun i => B.placed ∘ F.lower i) (fun i => B.placed ∘ F.wound (bumpShift 1) i)
        (B.placed (F.band F.μ (x, 1 / 2))) S.canonicalClass := by
  obtain ⟨g, hg2, hgS⟩ := hg
  exact B.exists_forall_hasNegativePairings_of_hasChernValue hρ
    (hasChernValue_canonicalClass S hgS) (by omega)

/-- **The plus group of the fibred manifold** of a surgery on a binding is infinite cyclic in the
canonical structure, if the first wound generator over the least one has this class in frames with
tips. -/
theorem BookFrame.hasCyclicPlusGroup {S : BindingSurgery X K ρ} (B : BookFrame S)
    (hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ)
    (hg : IsCobordismClass.HasHighGenus ↥{q | S.fibration q = 1})
    (hcl : ∀ F, B.IsFrame F → ∀ N > 0, HasTipsBeside F (Fin.last B.number) N →
      ∀ A : C(B.Surface, Circle), (∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p))) →
      ∀ c, IsFrameAngle F (Fin.last B.number) A → IsLeastTuple F A c →
      ∀ x ∈ Ioo (F.s₀ - 2 * π) 0, IsGeneratorSpinClass B.lowerBody B.upperBody
        (fun i => B.placed ∘ F.lower i) (fun i => B.placed ∘ F.wound (bumpShift 1) i)
        (B.placed (F.band F.μ (x, 1 / 2)))
        (fun j => B.placed (F.wound (bumpShift 1) j (F.fallTuple 1 c 0 j))) S.canonicalClass) :
    HasCyclicPlusGroup S := by
  obtain ⟨A, c, hAρ, hAc⟩ := B.exists_angle hρ
  obtain ⟨N₀, hN₀⟩ := B.exists_forall_hasNegativePairings_canonicalClass hρ hg
  obtain ⟨F, hF, htips⟩ := B.exists_isFrame hρ (N := max N₀ 1) (by omega)
  obtain ⟨hA, hc⟩ := hAc F hF
  have hs := hA.s₀_mem
  set x := (F.s₀ - 2 * π) / 2 with hxd
  have hx : x ∈ Ioo (F.s₀ - 2 * π) 0 := ⟨by linarith [hs.2], by linarith [hs.2]⟩
  obtain ⟨D₁, hD₁, hadm, hZ⟩ := exists_diagram_plusGroup_equiv (g := B.number + 1) (ι := B.placed)
    (F := F) hA hx (hF.isComplexHeegaardDiagram (hA.tip_notMem hx)) hc (s := S.canonicalClass)
    (hN₀ _ (le_max_left _ _) F hF htips x hx) (Or.inl rfl)
    (hcl F hF _ (by omega) htips A hAρ c hA hc x hx)
  exact fun D₀ hD₀ => holdsForGenericPath_plusGroup_equiv S.normal.2.1 hD₁ hadm hZ D₀ hD₀

end FurtherProofs.ContactClass

end
