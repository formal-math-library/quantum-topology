/-
The states of the crossings of a framed link, one crossing after the other.
-/
import Canon.Bridge.Proofs.Skein.Triple
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.BandReduction.CrossingSum
import Canon.Published2.FramedCrossing.State

/-!
# The states of a framed link

A link of framed curves holds the model crossing in each of a family of disjoint boxes.
`Canon.Skein.Encircling.stateSet` replaces the crossings of some of the boxes by the two model
smoothings. `Published2.FramedCrossing.stateSmoothing` replaces the crossings of a framed link of
annuli in coordinate balls by the `0`-smoothing and the `∞`-smoothing.

The links of the first kind form, up to isotopy, a cube of resolutions for the second notion: the
class of the links in a state is that of annuli with one more crossing, and the two states that
resolve it as well are the classes of the two smoothings of these annuli, in the same order. So the
states of any number of crossings are reached from the given link by smoothing one crossing after
the other.

## Main results

* `Published2.Links.FramedCrossing.exists_stateClass`: the cube of resolutions.
-/

open Function Set Skein Skein.OtherBridge
open Canon.Skein (IsPositiveEmbedding modelBox crossingModel vertical)
open Canon.Skein.Encircling
open Canon.Skein.LineKink (Space)
open Published2.FramedCrossing (IsCrossing stateSmoothing)
open scoped Manifold ContDiff

namespace Published2.Links.FramedCrossing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {φ : Space → M} {C : Set (TangentBundle I M)} {L LA LB : Canon.FramedLink I M}

/-- What a link holds in place of the framed points over a smaller box, it holds in that box. -/
theorem holdsInBox_comp_of_union {ψ : Space → Space} {S Q' : Set (Space × Space)}
    (hφ : ContMDiff (𝓡 3) I ∞ φ) (hinj : Injective φ) (hψ : ContDiff ℝ ∞ ψ)
    (hsub : ψ '' modelBox ⊆ modelBox)
    (h : HoldsInBox φ C ({q ∈ S | q.1 ∉ ψ '' modelBox} ∪ chartPush ψ Q') L) :
    HoldsInBox (φ ∘ ψ) (boxRest I φ ψ C S) Q' L := by
  have hrest : boxRest I φ ψ C ({q ∈ S | q.1 ∉ ψ '' modelBox} ∪ chartPush ψ Q') =
      boxRest I φ ψ C S := by
    unfold boxRest
    congr 2
    ext q
    constructor
    · rintro ⟨⟨hq | hq, hb⟩, hn⟩
      · exact ⟨⟨hq.1, hb⟩, hn⟩
      · exact absurd (fst_mem_of_mem_chartPush hq) hn
    · exact fun ⟨⟨hq, hb⟩, hn⟩ => ⟨⟨.inl ⟨hq, hn⟩, hb⟩, hn⟩
  rw [← hrest]
  refine h.pullback hφ hinj hψ hsub (ext fun q => ⟨fun hq => ⟨.inr hq,
    fst_mem_of_mem_chartPush hq⟩, ?_⟩)
  rintro ⟨hq | hq, hU⟩
  · exact absurd hU hq.2
  · exact hq

/-- In a skein triple the first link has a crossing, and the others are its smoothings. -/
theorem exists_isCrossing_of_isSkeinTriple {o : Manifold.Orientation I M}
    {P P₀ P₁ : FramedLink I M} (h : IsSkeinTriple o P P₀ P₁) :
    ∃ (n : ℕ) (b : Fin n → ℝ × ℝ → M) (χ : EuclideanSpace ℝ (Fin 3) → M) (i i' : Fin n),
      (P : Set M) = bandSet b ∧ IsCrossing o b χ i i' ∧
      (P₀ : Set M) = stateSmoothing (fun _ : Unit => χ) (fun _ => false) P ∧
      (P₁ : Set M) = stateSmoothing (fun _ : Unit => χ) (fun _ => true) P := by
  obtain ⟨χ, hχ, ⟨n, b, hb, hP, ⟨i, hi⟩, ⟨i', hi'⟩⟩, h, h0, h1, e0, e1⟩ := h
  refine ⟨n, b, χ, i, i', hP, ⟨hb, hχ, hP ▸ h, ⟨0, hi⟩, ⟨0, hi'⟩⟩, ?_, ?_⟩
  · simp only [stateSmoothing, iUnion_const, Bool.false_eq_true, ↓reduceIte, ← h0, e0,
      Set.sdiff_union_inter]
  · simp only [stateSmoothing, iUnion_const, ↓reduceIte, ← h1, e1, Set.sdiff_union_inter]

variable [FiniteDimensional ℝ E] {o : Manifold.Orientation I M} {Q : Set (Space × Space)}

/-- Exchanging what a link holds in a box leaves it in the interior. -/
theorem isInterior_of_holdsInBox {L' : Canon.FramedLink I M} {Q' : Set (Space × Space)}
    (hφ : IsPositiveEmbedding o.toOther φ) (hL : IsInterior L) (h : HoldsInBox φ C Q L)
    (h' : HoldsInBox φ C Q' L') : IsInterior L' := by
  intro x hx
  obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hx
  have hb : L'.band i t ∈ L'.support := mem_iUnion.2 ⟨i, t, rfl⟩
  rw [h'.2] at hb
  rcases hb with hC | ⟨q, -, hq⟩
  · have hz : L'.band i t ∈ L.support := h.2 ▸ Or.inl hC
    obtain ⟨j, u, hju⟩ := mem_iUnion.1 hz
    exact hL _ (Canon.FramedLink.mem_image.2 ⟨j, u, congrArg Bundle.TotalSpace.proj hju⟩)
  · rw [← show φ q.1 = (L'.band i t).proj from congrArg Bundle.TotalSpace.proj hq]
    exact (hφ.2.1.mdifferentiable (by simp) q.1).isInteriorPoint_of_surjective_mfderiv
      (hφ.bijective_mfderiv q.1).2 BoundarylessManifold.isInteriorPoint

variable [T2Space M] [SecondCountableTopology M] {ι : Type*} [DecidableEq ι]
  {ψ : ι → Space → Space}

/-- A link in a state is the first of a skein triple with the links in the two states that resolve
one more crossing. -/
theorem exists_isSkeinTriple_of_stateSet (hφ : IsPositiveEmbedding o.toOther φ)
    (hψ : ∀ j, IsPositiveEmbedding (Canon.standardOrientation 3) (ψ j))
    (hsub : ∀ j, ψ j '' modelBox ⊆ modelBox)
    (hd : Pairwise fun i j => Disjoint (ψ i '' modelBox) (ψ j '' modelBox))
    (hQ : ∀ j, chartPush (ψ j) (verticalSet crossingModel) = {q ∈ Q | q.1 ∈ ψ j '' modelBox})
    {s t : Finset ι} (ht : t ⊆ s) {j : ι} (hj : j ∉ s) (hL : IsInterior L) (hA : IsInterior LA)
    (hB : IsInterior LB) (h : HoldsInBox φ C (stateSet ψ Q s t) L)
    (h0 : HoldsInBox φ C (stateSet ψ Q (insert j s) (insert j t)) LA)
    (h1 : HoldsInBox φ C (stateSet ψ Q (insert j s) t) LB) :
    ∃ P P₀ P₁ : FramedLink I M, linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) P ∧
      linkClass LA = Quotient.mk (FramedLink.isotopySetoid I M) P₀ ∧
      linkClass LB = Quotient.mk (FramedLink.isotopySetoid I M) P₁ ∧ IsSkeinTriple o P P₀ P₁ := by
  have hψs : ContDiff ℝ ∞ (ψ j) := contMDiff_iff_contDiff.1 (hψ j).2.1
  refine exists_isSkeinTriple_of_isKauffmanTriple o hL hA hB ⟨φ ∘ ψ j, boxRest I φ (ψ j) C
    (stateSet ψ Q s t), (hψ j).comp hφ.2.1 hφ.1.injective hφ.isOrientationPreserving,
    agreesWith_iff_holdsInBox.2 ?_, agreesWith_iff_holdsInBox.2 ?_, agreesWith_iff_holdsInBox.2 ?_⟩
  · exact h.pullback hφ.2.1 hφ.1.injective hψs (hsub j) (by
      rw [stateSet_inter hd hj t, ← hQ j]; rfl)
  · rw [stateSet_insert hd hj (t := t) fun i hi => by
      simp [show i ≠ j from fun h => hj (h ▸ hi)]] at h0
    have := holdsInBox_comp_of_union hφ.2.1 hφ.1.injective hψs (hsub j) h0
    simpa [stateModel, verticalSet] using this
  · rw [stateSet_insert hd hj (t := t) fun i _ => Iff.rfl] at h1
    have := holdsInBox_comp_of_union hφ.2.1 hφ.1.injective hψs (hsub j) h1
    simpa [stateModel, verticalSet, show j ∉ t from fun h => hj (ht h)] using this

/-- **The cube of resolutions.** A link holds the model crossing in each of a family of disjoint
boxes. For every state of some of them, in which those of `t` are smoothed by the first model and
the other ones of `s` by the second, there is a link in this state, and all of these have one class
`c s t`. It is the class of a framed link with a crossing whose smoothings, the `0`-smoothing and
the `∞`-smoothing, have the classes of the two states that resolve a given further crossing. -/
theorem exists_stateClass (hφ : IsPositiveEmbedding o.toOther φ)
    (hψ : ∀ j, IsPositiveEmbedding (Canon.standardOrientation 3) (ψ j))
    (hsub : ∀ j, ψ j '' modelBox ⊆ modelBox)
    (hd : Pairwise fun i j => Disjoint (ψ i '' modelBox) (ψ j '' modelBox))
    (hQ : ∀ j, chartPush (ψ j) (verticalSet crossingModel) = {q ∈ Q | q.1 ∈ ψ j '' modelBox})
    (hL : IsInterior L) (h : HoldsInBox φ C Q L) :
    ∃ c : Finset ι → Finset ι → LinkClass I M, c ∅ ∅ = linkClass L ∧
      (∀ s, ∀ t ⊆ s, (∃ L', HoldsInBox φ C (stateSet ψ Q s t) L') ∧
        ∀ L', HoldsInBox φ C (stateSet ψ Q s t) L' → linkClass L' = c s t) ∧
      ∀ s, ∀ t ⊆ s, ∀ j ∉ s, ∃ (P : FramedLink I M) (n : ℕ) (b : Fin n → ℝ × ℝ → M)
        (χ : EuclideanSpace ℝ (Fin 3) → M) (i i' : Fin n),
        c s t = Quotient.mk (FramedLink.isotopySetoid I M) P ∧ (P : Set M) = bandSet b ∧
        IsCrossing o b χ i i' ∧ ∀ r : Bool, ∃ P' : FramedLink I M,
          c (insert j s) (if r then t else insert j t) =
            Quotient.mk (FramedLink.isotopySetoid I M) P' ∧
          (P' : Set M) = stateSmoothing (fun _ : Unit => χ) (fun _ => r) P := by
  have hex : ∀ s, ∀ t ⊆ s, ∃ L', HoldsInBox φ C (stateSet ψ Q s t) L' := fun s t ht =>
    let ⟨L', hL', _⟩ := exists_crossingSum (R := ℤ) hφ 1 hψ hsub hd hQ h s
    ⟨L' t, hL' t ht⟩
  have : Nonempty (Canon.FramedLink I M) := ⟨L⟩
  choose! f hf using hex
  have hi : ∀ s t, t ⊆ s → IsInterior (f s t) := fun s t ht =>
    isInterior_of_holdsInBox hφ hL h (hf s t ht)
  have hc : ∀ s, ∀ t ⊆ s, ∀ L', HoldsInBox φ C (stateSet ψ Q s t) L' →
      linkClass L' = linkClass (f s t) := fun s t ht L' hL' =>
    linkClass_eq_of_support_eq (hi s t ht) (hL'.2.trans (hf s t ht).2.symm)
  refine ⟨fun s t => linkClass (f s t), (hc ∅ ∅ subset_rfl L (h.congr (by simp [stateSet]))).symm,
    fun s t ht => ⟨⟨_, hf s t ht⟩, hc s t ht⟩, fun s t ht j hj => ?_⟩
  have h0 := Finset.insert_subset_insert j ht
  have h1 := ht.trans (Finset.subset_insert j s)
  obtain ⟨P, P₀, P₁, hP, hP₀, hP₁, hT⟩ := exists_isSkeinTriple_of_stateSet hφ hψ hsub hd hQ ht hj
    (hi s t ht) (hi _ _ h0) (hi _ _ h1) (hf s t ht) (hf _ _ h0) (hf _ _ h1)
  obtain ⟨n, b, χ, i, i', hb, hx, e0, e1⟩ := exists_isCrossing_of_isSkeinTriple hT
  exact ⟨P, n, b, χ, i, i', hP, hb, hx, Bool.forall_bool.2 ⟨⟨P₀, hP₀, e0⟩, P₁, hP₁, e1⟩⟩

end Published2.Links.FramedCrossing
