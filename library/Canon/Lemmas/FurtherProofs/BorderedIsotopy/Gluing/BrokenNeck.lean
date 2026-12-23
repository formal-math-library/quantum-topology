/-
The single points of late twisted curves over a long neck.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenNeck
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Ramification.Basic
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Sequence

/-!
# Over the neck

Where a twisted curve has over a point of the strip a value near each of the crossings of a
generator it has exactly one near each and no other point.

## Main results

* `BorderedFloer.Isotopy.IsSimpleCurve.existsUnique_over_crossing`: one point near each crossing.
* `BorderedFloer.Isotopy.exists_nhds_existsUnique_at_end`: single points near the ends.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer Metric DiscBranchedCover StripCover

noncomputable section

namespace BorderedFloer.Isotopy

open BorderedFloer.Strips

section Curve

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y z : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- **One point near each crossing.**  A curve with values over a point of the strip in disjoint
sets about the crossings of a generator, one in each at least, has exactly one in each. -/
theorem IsSimpleCurve.existsUnique_over_crossing (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    {O : H.Surface → Set H.Surface} (hO : z.1.PairwiseDisjoint O) {c : ℂ}
    (hc : c.re ∈ Icc (0 : ℝ) 1) (hex : ∀ a ∈ z.1, ∃ q, q ∉ Pm ∪ Pp ∧ v q = c ∧ u q ∈ O a) :
    ∀ a ∈ z.1, ∃! q, completion v Pm Pp q = toDisc c ∧ u q ∈ O a := by
  have := h.source.1
  have := h.source.2
  obtain ⟨hle, -, -⟩ := h.fibre_bounds
  have hfib : ∀ q, completion v Pm Pp q = toDisc c ↔ q ∉ Pm ∪ Pp ∧ v q = c := fun q =>
    Set.ext_iff.1 (h.isStripMap.completion_fibre hc) q
  rcases isEmpty_or_nonempty X with hX | hX
  · exact fun a ha => isEmptyElim (hex a ha).choose
  choose! f hfP hfv hfO using hex
  have hinj : InjOn f z.1 := fun a ha a' ha' he => by
    by_contra hne
    exact disjoint_left.1 (hO ha ha' hne) (hfO a ha) (he ▸ hfO a' ha')
  have heq : f '' z.1 = {q | q ∉ Pm ∪ Pp ∧ v q = c} := by
    refine eq_of_subset_of_ncard_le (image_subset_iff.2 fun a ha => ⟨hfP a ha, hfv a ha⟩) ?_
      (hle c hc).1
    rw [hinj.ncard_image, CurveProjection.ncard_generator]
    exact (hle c hc).2
  refine fun a ha => ⟨f a, ⟨(hfib _).2 ⟨hfP a ha, hfv a ha⟩, hfO a ha⟩, fun q hq => ?_⟩
  obtain ⟨a', ha', rfl⟩ := heq.ge ((hfib q).1 hq.1)
  by_contra hne
  exact disjoint_left.1 (hO ha' ha fun e => hne (e ▸ rfl)) (hfO a' ha') hq.2

end Curve

variable {k : ℕ} {Z : PointedMatchedCircle k} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 2) X] {Pm Pp : Set X} {v : X → ℂ} {ι κ : Type*} [Fintype κ]
  (D : DeformationData v ι κ)

/-- **Single points near an end.**  If near an end puncture on the parts `A n` the deformed
projection lands, for each bound, in the windows `Q` in which the late curves have values near
every crossing of a generator, they have single points near the crossing of the puncture. -/
theorem exists_nhds_existsUnique_at_end {H : TwistedSequence Z} {z : H.Generator}
    {u : X → H.Surface}
    {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
    [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Jn : ℕ → H.StructureFamily}
    {x' y' : H.Generator} {ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
    (hc : ∀ n, IsSimpleCurve (H.late n) (Jn n) x' y' ρs' (Pmn n) (Ppn n) (En n) (un n) (vn n))
    {b : ℕ → D.Parameter} {Q : ℝ → ℕ → ℂ → Prop}
    (hneck : ∀ O : H.Surface → Set H.Surface, (∀ a ∈ z.1, O a ∈ 𝓝 a) →
      ∃ R, ∀ᶠ n in atTop, ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → Q R n c →
        ∀ a ∈ z.1, ∃ q, q ∉ Pmn n ∪ Ppn n ∧ vn n q = c ∧ un n q ∈ O a)
    {A : ℕ → Set X} {r₀ : X} (hr₀ : u r₀ ∈ z.1)
    (hin : ∀ R, ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 r₀, a.2 ∈ A a.1 → a.2 ∉ Pm ∪ Pp ∧
      (D.deform (b a.1) a.2).re ∈ Icc (0 : ℝ) 1 ∧ Q R a.1 (D.deform (b a.1) a.2))
    {N : Set H.Surface} (hN : N ∈ 𝓝 (u r₀)) :
    ∃ N' ⊆ N, IsOpen N' ∧ u r₀ ∈ N' ∧ ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 r₀, a.2 ∈ A a.1 → ∃! q,
      completion (vn a.1) (Pmn a.1) (Ppn a.1) q = completion (D.deform (b a.1)) Pm Pp a.2 ∧
        un a.1 q ∈ N' := by
  classical
  have hfin : z.1.Finite := CurvePunctures.finite_generator z
  obtain ⟨U, hU, hUd⟩ := hfin.t2_separation
  set O : H.Surface → Set H.Surface := fun a => if a = u r₀ then U a ∩ interior N else U a
  have hOsub : ∀ a, O a ⊆ U a := fun a => by
    simp only [O]
    split_ifs
    · exact inter_subset_left
    · exact subset_rfl
  have hOnhds : ∀ a ∈ z.1, O a ∈ 𝓝 a := fun a _ => by
    simp only [O]
    split_ifs with h
    · subst h
      exact inter_mem ((hU _).2.mem_nhds (hU _).1) (interior_mem_nhds.2 hN)
    · exact (hU _).2.mem_nhds (hU _).1
  obtain ⟨R, hR⟩ := hneck O hOnhds
  have hOr : O (u r₀) = U (u r₀) ∩ interior N := if_pos rfl
  refine ⟨O (u r₀), hOr.trans_subset (inter_subset_right.trans interior_subset),
    hOr ▸ (hU _).2.inter isOpen_interior, mem_of_mem_nhds (hOnhds _ hr₀), ?_⟩
  filter_upwards [hin R, tendsto_fst.eventually hR] with a ha hex haA
  obtain ⟨hP, hre, hQ⟩ := ha haA
  rw [IsStripMap.completion_of_notMem hP]
  exact (hc a.1).existsUnique_over_crossing
    (fun a ha b hb h => (hUd ha hb h).mono (hOsub a) (hOsub b)) hre (hex _ hre hQ) _ hr₀

end BorderedFloer.Isotopy
