/-
The maps of one level of a broken limit to the sources of late twisted curves.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.BrokenNeck
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.Universality

/-!
# The maps of a level

Where the tuples of late twisted curves converge on the disc but at its ends, and single points are
also decided near the punctures at the remaining ends, the lifts at the branch discs and at the
punctures at east infinity extend to closed parts of the source of the limit, and the images of
these cover the points of the late curves over the heights they contain.

## Main results

* `BorderedFloer.Isotopy.IsEmbeddedApproximationOn.exists_levelMap`: the maps.
* `BorderedFloer.Isotopy.subset_image_of_lift`: what they cover.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric StripCover DiscBranchedCover EuclideanHalfSpace

noncomputable section

namespace BorderedFloer.Isotopy

open BorderedFloer.Strips

/-- **What a lift covers.**  An injective lift of a deformed map on a closed part containing all
points over an open set of heights takes onto the points of the curve over these heights. -/
theorem subset_image_of_lift {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
    {X : Type} [TopologicalSpace X] {Pm Pp : Set X} {x' y' : H.Generator}
    {ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {J' : H.StructureFamily} {Y : Type}
    [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] {P' Q' E' : Set Y} {u' : Y → H.Surface} {v' : Y → ℂ}
    (h' : IsSimpleCurve H J' x' y' ρs' P' Q' E' u' v') [CompactSpace X] {g : X → ℂ} {B : Set ℂ}
    (hB : B.Finite) (hBd : ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → c ∉ B →
      {r | r ∉ Pm ∪ Pp ∧ g r = c}.ncard = H.genus)
    {A : Set X} (hA : IsClosed A) {Φ : X → Y} (hΦc : ContinuousOn Φ A) (hΦi : InjOn Φ A)
    (hΦ : ∀ r ∈ A, r ∉ Pm ∪ Pp → Φ r ∉ P' ∪ Q' ∧ v' (Φ r) = g r)
    {I : Set ℝ} (hI : IsOpen I) (hIA : ∀ r, r ∉ Pm ∪ Pp → (g r).im ∈ I → r ∈ A) :
    {q | q ∉ P' ∪ Q' ∧ (v' q).im ∈ I} ⊆ Φ '' A := by
  have := h'.source.1
  have := h'.source.2
  have hv' := h'.isStripMap
  obtain ⟨hle, -, hbad⟩ := h'.fibre_bounds
  set W := {q | q ∉ P' ∪ Q' ∧ (v' q).im ∈ I} \ Φ '' A
  set G := {c : ℂ | c.re ∈ Icc (0 : ℝ) 1 ∧ {q | q ∉ P' ∪ Q' ∧ v' q = c}.ncard ≠ H.genus}
  have hWo : IsOpen W := by
    refine IsOpen.sdiff ?_ (hA.isCompact.image_of_continuousOn hΦc).isClosed
    exact (h'.continuous.2).isOpen_inter_preimage hv'.finite.isClosed.isOpen_compl
      (hI.preimage Complex.continuous_im)
  have hWfin : W.Finite := by
    refine ((((hB.union hbad).inter_of_left {c | c.re ∈ Icc (0 : ℝ) 1}).biUnion
      fun c hc => (hle c hc.2).1)).subset fun q hq => ?_
    refine mem_biUnion (x := v' q) ⟨?_, hv'.strip q hq.1.1⟩ ⟨hq.1.1, rfl⟩
    by_contra hgood
    simp only [mem_union, not_or] at hgood
    have hre := hv'.strip q hq.1.1
    have hcount : {p | p ∉ P' ∪ Q' ∧ v' p = v' q}.ncard = H.genus :=
      not_not.1 fun h => hgood.2 ⟨hre, h⟩
    have hsub : {r | r ∉ Pm ∪ Pp ∧ g r = v' q} ⊆ A := fun r hr =>
      hIA r hr.1 (hr.2 ▸ hq.1.2)
    have himg : Φ '' {r | r ∉ Pm ∪ Pp ∧ g r = v' q} = {p | p ∉ P' ∪ Q' ∧ v' p = v' q} := by
      refine eq_of_subset_of_ncard_le ?_ (le_of_eq ?_) (hle _ hre).1
      · rintro _ ⟨r, hr, rfl⟩
        exact ⟨(hΦ r (hsub hr) hr.1).1, (hΦ r (hsub hr) hr.1).2.trans hr.2⟩
      · rw [(hΦi.mono hsub).ncard_image, hBd _ hre hgood.1, hcount]
    obtain ⟨r, hr, hrq⟩ := himg.ge (show q ∈ {p | p ∉ P' ∪ Q' ∧ v' p = v' q} from ⟨hq.1.1, rfl⟩)
    exact hq.2 ⟨r, hsub hr, hrq⟩
  intro q hq
  by_contra hqA
  have h1 : ∀ᶠ p in 𝓝[≠] q, p ∈ W :=
    eventually_nhdsWithin_of_eventually_nhds (hWo.mem_nhds ⟨hq, hqA⟩)
  have h2 : ∀ᶠ p in 𝓝[≠] q, p ∉ W := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      ((hWfin.sdiff (t := {q})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl),
      self_mem_nhdsWithin] with p hp hne h
    exact hp ⟨h, hne⟩
  have := IsStripMap.neBot_punctured q
  obtain ⟨p, hp1, hp2⟩ := (h1.and h2).exists
  exact hp2 hp1

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedSequence Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator} {O : Set ℂ}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι : Type*} [Fintype ι] {D : DeformationData v ι (Fin ρs.length)}

/-- **The maps of a level.** -/
theorem IsEmbeddedApproximationOn.exists_levelMap
    (hA : IsEmbeddedApproximationOn H O J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn)
    {t : Fin ρs.length → ℝ} (hcentre : ∀ l, D.centre l = 1 + t l * Complex.I)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (D.centre l) (D.bump l).rOut)
      (closedBall (D.centre l') (D.bump l').rOut))
    {R : ℝ} (hR : 0 < R) (hRbump : ∀ l, R ≤ (D.bump l).rIn)
    {S : Fin ρs.length → Fin H.genus → ℂ → X} (hS : ∀ l i, East.IsSheet Pm Pp v (t l) R (S l i))
    (hSi : ∀ l, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => S l i ζ)
    (hEsheet : ∀ q ∈ E, ∃ l i, S l i 0 = q)
    {Sn : ∀ n, Fin ρs.length → Fin H.genus → ℂ → Xn n}
    (hSn : ∀ᶠ n in atTop, ∀ l, (∀ i, East.IsSheet (Pmn n) (Ppn n) (vn n) (t l) R (Sn n l i)) ∧
      ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, Function.Injective fun i => Sn n l i ζ)
    (hlimS : ∀ l i, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
      Tendsto (fun a : ℕ × ℂ => un a.1 (Sn a.1 l i a.2))
        (atTop ×ˢ 𝓝[ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}] ζ) (𝓝 (u (S l i ζ))))
    {r : ι → ℝ} (hr : ∀ i, 0 < r i ∧ r i < (D.cut i).rIn)
    {bb : ℕ → ∀ i, Fin (D.order i - 1) → ℂ} (hbb : Tendsto bb atTop (𝓝 0))
    {δ : ℕ → Fin ρs.length → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {Ψb : ∀ (_ : ι) (n : ℕ), ℂ → Xn n}
    (hΨb : ∀ i, ∀ᶠ n in atTop, ContinuousOn (Ψb i n) (closedBall 0 (r i)) ∧
      InjOn (Ψb i n) (closedBall 0 (r i)) ∧ ∀ z ∈ closedBall (0 : ℂ) (r i),
        Ψb i n z ∉ Pmn n ∪ Ppn n ∧
          vn n (Ψb i n z) = D.value i + (z ^ D.order i + ∑ j, bb n i j * z ^ (j : ℕ)))
    (hlimb : ∀ i, ∀ z ∈ closedBall (0 : ℂ) (r i),
      Tendsto (fun a : ℕ × ℂ => un a.1 (Ψb i a.1 a.2)) (atTop ×ˢ 𝓝[closedBall 0 (r i)] z)
        (𝓝 (u ((D.disc i).symm z))))
    {A : ℕ → Set X} (hAc : ∀ᶠ n in atTop, IsClosed (A n))
    (hend : ∀ r₀, completion v Pm Pp r₀ ∉ O → ∀ N ∈ 𝓝 (u r₀), ∃ N' ⊆ N, IsOpen N' ∧ u r₀ ∈ N' ∧
      ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 r₀, a.2 ∈ A a.1 → ∃! q,
        completion (vn a.1) (Pmn a.1) (Ppn a.1) q =
            completion (D.deform ((bb a.1, δ a.1) : D.Parameter)) Pm Pp a.2 ∧
          un a.1 q ∈ N') :
    ∃ Φ : ∀ n, X → Xn n,
      (∀ᶠ n in atTop, ContinuousOn (Φ n) (A n) ∧ InjOn (Φ n) (A n) ∧
        (∀ p ∈ A n, (Φ n p ∈ Pmn n ↔ p ∈ Pm) ∧ (Φ n p ∈ Ppn n ↔ p ∈ Pp) ∧
          (p ∉ Pm ∪ Pp → Φ n p ∉ Pmn n ∪ Ppn n ∧
            vn n (Φ n p) = D.deform ((bb n, δ n) : D.Parameter) p) ∧
          (Φ n p ∈ (𝓡∂ 2).boundary (Xn n) ↔ p ∈ (𝓡∂ 2).boundary X)) ∧
        ∀ l i, S l i 0 ∈ E → Φ n (S l i 0) = Sn n l i (δ n l)) ∧
      ∀ p, Tendsto (fun a : ℕ × X => un a.1 (Φ a.1 a.2))
        (atTop ×ˢ 𝓝 p ⊓ 𝓟 {a : ℕ × X | a.2 ∈ A a.1}) (𝓝 (u p)) := by
  classical
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  have := fun n => (hA.curves n).source.1
  have := fun n => (hA.curves n).source.2
  obtain ⟨K', Ψ', hK'c, hK'E, hK', hΨ', hval⟩ := hA.exists_pieces_of_sheets hcentre hsep hR
    (lt_add_one R) hRbump hS hSi hEsheet hSn hlimS hδ hbb
  obtain ⟨K, Ψ, hK, hK'K, hKc, hΨ, heq⟩ :=
    hA.exists_lifts_of_pieces hr hbb hδ hΨb hlimb hK'c (fun p hp => (hK' p hp).2.1) hΨ'
  set S' : Set X := E ∪ range fun i => (D.disc i).symm 0
  have hb : Tendsto (fun n => ((bb n, δ n) : D.Parameter)) atTop (𝓝 0) := hbb.prodMk_nhds hδ
  obtain ⟨Φ, hΦ, hlim⟩ := hA.exists_transfer_on hb hK (S := S') (fun q hq => .inl <|
    hq.elim (fun h => mem_of_superset (hK'E q h) hK'K) fun ⟨i, hi⟩ => hi ▸ hKc i)
    (fun q hq => hA.curve.isSimplePoint_of_ne_centres D fun i h => hq (.inr ⟨i, h.symm⟩))
    (fun q hq p hf hu => (eq_of_completion_eq hA.embedded hu.symm hf.symm
      fun h => hq (.inl h)).symm)
    (fun i q hq h0 => .inr ⟨i, by
      show (D.disc i).symm 0 = q
      rw [← h0, (D.disc i).left_inv hq]⟩)
    hΨ.lifts hΨ.tendsto hAc hend
  refine ⟨Φ, ?_, hlim⟩
  filter_upwards [hΦ, hb.eventually (D.eventually_over hA.isStripMap)]
    with n ⟨hc, hi, hΦΨ, hcomm⟩ hover
  refine ⟨hc, hi, fun p hp =>
    hover (Xn n) _ _ _ (hA.curves n).isStripMap _ p (hcomm p hp), fun l i hli => ?_⟩
  have hmem := mem_of_mem_nhds (hK'E _ hli)
  rw [hΦΨ (hK'K hmem), heq n hmem, hval]

end BorderedFloer.Isotopy
