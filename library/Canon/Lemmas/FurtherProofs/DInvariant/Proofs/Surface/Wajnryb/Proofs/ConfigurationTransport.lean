import Canon.Bridge.Proofs.Surface.CurveSmoothingDisjoint
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Presentation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Relations.Model
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Transport
import Canon.Surface.HyperellipticHomeomorph

/-!
# The named curves of the presentation along a homeomorphism

For genus three and more Wajnryb's presentation speaks of further curves: the other circle `d` of
the neighbourhood, three curves of a lantern with `c 1`, `c 3`, `c 5` and `c 0`, the last curve of
the chain and a hyperelliptic involution.  If they exist with their names for one configuration
they do for every configuration of every closed oriented surface of that genus.  A homeomorphism
carries the chain exactly and `c 0` up to isotopy only; an isotopy of the four disjoint curves
`c 1`, `c 3`, `c 5`, `c 0` onto their positions puts the lantern in place.

## Main definitions

* `FurtherProofs.DInvariant.Surface.Wajnryb.IsRealised`: the named curves and the involution
  exist.

## Main results

* `FurtherProofs.DInvariant.Surface.exists_homeomorph_image_eq_of_curveClass`: disjoint
  nonseparating curves of different classes are carried together onto isotopic disjoint curves by a
  homeomorphism moving every set by an isotopy.
* `FurtherProofs.DInvariant.Surface.Wajnryb.IsRealised.transport`: the named curves exist for
  every configuration. -/

open Set Function Topology

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

section Image

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homeomorphism carries the points of a subset with a planar neighbourhood in it to those of
the image. -/
theorem image_isPlanarAt_image (P : Set X) (h : X ≃ₜ Y) (q : Prop → Prop) :
    Subtype.val '' {y : ↥(h '' P) | q (IsPlanarAt y)} =
      h '' (Subtype.val '' {x : P | q (IsPlanarAt x)}) := by
  have key : ∀ x : P, IsPlanarAt (h.image P x) = IsPlanarAt x := fun x =>
    propext (isPlanarAt_homeomorph_iff (h.image P))
  ext y
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, rfl⟩ := (h.image P).surjective y
    refine ⟨x, ⟨x, ?_, rfl⟩, rfl⟩
    show q (IsPlanarAt x)
    rw [← key x]
    exact hy
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨h.image P x, ?_, rfl⟩
    show q (IsPlanarAt (h.image P x))
    rw [key x]
    exact hx

/-- A homeomorphism carries a sphere with four holes to one. -/
theorem IsLanternPiece.image {P : Set X} {b : Fin 4 → Set X} (hP : IsLanternPiece P b)
    (h : X ≃ₜ Y) : IsLanternPiece (h '' P) fun k => h '' b k := by
  obtain ⟨hc, ht, hs, hd, hf⟩ := hP
  exact ⟨hc.image h.continuous, ht.of_homeomorph (h.image P),
    fun k => (hs k).image h.isEmbedding, fun i j hij => (disjoint_image_iff h.injective).2 (hd hij),
    by rw [image_isPlanarAt_image P h Not, hf, image_iUnion]⟩

/-- A homeomorphism carries a cut into two pairs of pants to one. -/
theorem IsPantsCut.image {P c : Set X} (hP : IsPantsCut P c) (h : X ≃ₜ Y) :
    IsPantsCut (h '' P) (h '' c) := by
  obtain ⟨hc, hi, A, B, hA, hB, hu, hn, hAt, hBt⟩ := hP
  exact ⟨hc.image h.isEmbedding,
    (image_mono hi).trans (image_isPlanarAt_image P h id).symm.subset, h '' A, h '' B,
    h.isClosed_image.2 hA, h.isClosed_image.2 hB, by rw [← image_union, hu],
    by rw [← image_inter h.injective, hn], hAt.of_homeomorph (h.image A),
    hBt.of_homeomorph (h.image B)⟩

/-- A homeomorphism carries a chain to a chain. -/
theorem IsCurveChain.image {n : ℕ} {c : Fin n → Set X} (hc : IsCurveChain c) (h : X ≃ₜ Y) :
    IsCurveChain fun i => h '' c i where
  isSimpleClosedCurve i := (hc.isSimpleClosedCurve i).image h.isEmbedding
  crossOnce i j hij := (crossOnce_image_homeomorph h).2 (hc.crossOnce i j hij)
  disjoint i j hij := (disjoint_image_iff h.injective).2 (hc.disjoint i j hij)

end Image

section Carried

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S']
  [IsManifold (𝓡 2) ∞ S'] {o : Manifold.Orientation (𝓡 2) S} {o' : Manifold.Orientation (𝓡 2) S'}
  {h : S ≃ₜ S'} {g : ℕ}

/-- A conjugate carries the image of a set to the image of its image. -/
theorem homeoGroupEquiv_image (hh : o.HomeomorphPreserves o' h) (f : homeoGroup o (∅ : Set S))
    (K : Set S) : (homeoGroupEquiv hh f : S' ≃ₜ S') '' (h '' K) = h '' ((f : S ≃ₜ S) '' K) := by
  rw [image_image, image_image]
  exact image_congr fun z _ => by rw [homeoGroupEquiv_apply, h.symm_apply_apply]

/-- Named conjugates are carried, also to curves that are isotopic to the images. -/
theorem IsNamedConjugate.transport (hh : o.HomeomorphPreserves o' h) {ι : Type*} {c : ι → Set S}
    {c' : ι → Set S'} (hc : ∀ i, IsotopicWithCompactSupport (h '' c i) (c' i))
    {φ : FreeGroup ι →* HomeoMod o (∅ : Set S)} {a : Set S} {a' : Set S'}
    (ha : IsotopicWithCompactSupport (h '' a) a') {u : FreeGroup ι}
    (hu : IsNamedConjugate o c φ a u) :
    IsNamedConjugate o' c' ((homeoModEquiv hh).toMonoidHom.comp φ) a' u := by
  obtain ⟨w, i, f, rfl, hw, hiso⟩ := hu
  refine ⟨w, i, homeoGroupEquiv hh f, rfl, ?_, ?_⟩
  · rw [MonoidHom.comp_apply, hw]
    exact homeoModEquiv_mk hh f
  · have h1 := (hc i).symm.image (homeoGroupEquiv hh f : S' ≃ₜ S')
    rw [homeoGroupEquiv_image] at h1
    exact (h1.trans (hiso.image h)).trans ha

/-- A class that fixes a curve is carried to one fixing the image. -/
theorem HomeoMod.FixesCurve.transport (hh : o.HomeomorphPreserves o' h)
    {φ : HomeoMod o (∅ : Set S)} {a : Set S} (hf : HomeoMod.FixesCurve (o := o) φ a) :
    HomeoMod.FixesCurve (o := o') (homeoModEquiv hh φ) (h '' a) := by
  obtain ⟨f, rfl, hiso⟩ := hf
  exact ⟨homeoGroupEquiv hh f, (homeoModEquiv_mk hh f).symm,
    by rw [homeoGroupEquiv_image]; exact hiso.image h⟩

/-- The conjugate of a hyperelliptic involution is one. -/
theorem IsHyperellipticHomeomorph.transport (hh : o.HomeomorphPreserves o' h)
    {τ : homeoGroup o (∅ : Set S)} (hτ : IsHyperellipticHomeomorph o g τ) :
    IsHyperellipticHomeomorph o' g (homeoGroupEquiv hh τ) := by
  refine ⟨fun x => by simp [homeoGroupEquiv_apply, hτ.1], ?_, hτ.2.2.of_homeomorph h⟩
  rw [← hτ.2.1, ← ncard_image_of_injective _ h.injective]
  congr 1
  ext x
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, mem_image, homeoGroupEquiv_apply]
  constructor
  · intro hx
    exact ⟨h.symm x, by simpa using congrArg h.symm hx, h.apply_symm_apply x⟩
  · rintro ⟨z, hz, rfl⟩
    rw [h.symm_apply_apply, hz]

end Carried

section Position

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M] [CompactSpace M]

/-- Disjoint nonseparating curves of different classes are carried, each onto its partner, to
disjoint curves isotopic to them, by one homeomorphism that moves every set by an isotopy. -/
theorem exists_homeomorph_image_eq_of_curveClass (o : Manifold.Orientation (𝓡 2) M) {n : ℕ}
    {a b : Fin n → Set M} (ha : ∀ i, IsSimpleClosedCurve (a i))
    (hb : ∀ i, IsSimpleClosedCurve (b i)) (had : Pairwise (Disjoint on a))
    (hbd : Pairwise (Disjoint on b)) (hne : ∀ i, IsPreconnected (a i)ᶜ)
    (hiso : ∀ i, IsotopicWithCompactSupport (a i) (b i))
    (hinj : Injective fun i => CurveClass.mk (a i) (ha i)) :
    ∃ k : M ≃ₜ M, (∀ K, IsotopicWithCompactSupport K (k '' K)) ∧ ∀ i, k '' a i = b i := by
  obtain ⟨F, x, hF, hx⟩ := exists_homeomorph_forall_image_eq_range ha had
  obtain ⟨G, y, hG, hy⟩ := exists_homeomorph_forall_image_eq_range hb hbd
  have hax : ∀ i, IsotopicWithCompactSupport (a i) (x i).range := fun i => hx i ▸ hF _
  have hby : ∀ i, IsotopicWithCompactSupport (b i) (y i).range := fun i => hy i ▸ hG _
  obtain ⟨f, hf, hfim⟩ := Canon.exists_isCompactlyIsotopicToId_forall_image_eq o.toOther
    (x := x) (y := y)
    (fun i j hij => by
      show Disjoint (x i).range (x j).range
      rw [← hx i, ← hx j]
      exact (disjoint_image_iff F.injective).2 (had hij))
    (fun i => by
      rw [← hx i, ← F.image_compl]
      exact (hne i).image _ F.continuous.continuousOn)
    (fun i j hij => by
      show Disjoint (y i).range (y j).range
      rw [← hy i, ← hy j]
      exact (disjoint_image_iff G.injective).2 (hbd hij))
    (fun i j hij => hinj (CurveClass.mk_eq_mk_iff.2
      ((((hiso i).trans (hby i)).trans (CurveClass.mk_eq_mk_iff.1 hij)).trans
        ((hiso j).trans (hby j)).symm)))
    (fun i => CurveClass.mk_eq_mk_iff.2 (((hax i).symm.trans (hiso i)).trans (hby i)))
  obtain ⟨Φ, hΦ, -, h0, rfl, Q, hQ, hfix⟩ := hf
  have hmove : ∀ K, IsotopicWithCompactSupport K ((Φ 1).toHomeomorph '' K) := fun K =>
    IsotopicWithCompactSupport.of_family (fun t : unitInterval => (Φ t).toHomeomorph)
      (hΦ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      (Homeomorph.ext h0) hQ (fun t => hfix t) K
  have hback : ∀ K, IsotopicWithCompactSupport K (G.symm '' K) := fun K => by
    have h := hG (G.symm '' K)
    rw [G.image_symm, G.image_preimage] at h
    rw [G.image_symm]
    exact h.symm
  set k := (F.trans (Φ 1).toHomeomorph).trans G.symm
  have hk : ⇑k = ⇑G.symm ∘ ⇑(Φ 1).toHomeomorph ∘ ⇑F := rfl
  refine ⟨k, fun K => ?_, fun i => ?_⟩
  · rw [hk, image_comp, image_comp]
    exact ((hF K).trans (hmove _)).trans (hback _)
  · rw [hk, image_comp, image_comp, hx i,
      show (Φ 1).toHomeomorph '' (x i).range = (y i).range from hfim i, ← hy i, ← image_comp,
      Homeomorph.symm_comp_self, image_id]

omit [CompactSpace M] in
/-- A curve crossing a third curve once is not in the class of one disjoint from it. -/
theorem curveClass_ne_of_crossOnce {g : ℕ} (Sm : ClosedOriented M g) {a b w : Set M}
    (ha : IsSimpleClosedCurve a) (hb : IsSimpleClosedCurve b) (hw : IsSimpleClosedCurve w)
    (h : CrossOnce a w) (h' : Disjoint b w) : CurveClass.mk a ha ≠ CurveClass.mk b hb :=
  fun he => by
  have h1 := intersection_mk_eq_one_of_crossOnce Sm ha hw h
  rw [he, intersection_mk_eq_zero_of_disjoint hb hw h'] at h1
  exact zero_ne_one h1

/-- In genus three and more a homeomorphism that moves every set by an isotopy keeps `c 1`, `c 3`,
`c 5` and carries `c 0` onto a given isotopic curve that misses these three. -/
theorem ClosedOriented.exists_homeomorph_image_zero_eq {g : ℕ} (Sm : ClosedOriented M g)
    (hg : 3 ≤ g) {c : ℕ → Set M} {C : Set M}
    (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1)) (h0 : IsSimpleClosedCurve (c 0))
    (hd0 : ∀ i, i ≠ 0 → i ≠ 4 → i ≤ 2 * g → Disjoint (c 0) (c i)) (h04 : CrossOnce (c 0) (c 4))
    (hC : IsSimpleClosedCurve C) (hiso : IsotopicWithCompactSupport (c 0) C)
    (h1 : Disjoint C (c 1)) (h3 : Disjoint C (c 3)) (h5 : Disjoint C (c 5)) :
    ∃ k : M ≃ₜ M, (∀ K, IsotopicWithCompactSupport K (k '' K)) ∧ k '' c 0 = C ∧
      k '' c 1 = c 1 ∧ k '' c 3 = c 3 ∧ k '' c 5 = c 5 := by
  have := Sm.isOfType.connectedSpace
  have hs := fun (i : ℕ) (h : 1 ≤ i) (h' : i ≤ 2 * g) =>
    Wajnryb.isSimpleClosedCurve_chain hc h h'
  have hx := fun (i : ℕ) (h : 1 ≤ i) (h' : i + 1 ≤ 2 * g) => Wajnryb.crossOnce_chain hc h h'
  have hd := fun (i k : ℕ) (h : 1 ≤ i) (h' : i + 1 < k) (h'' : k ≤ 2 * g) =>
    Wajnryb.disjoint_chain hc h (by omega) (by omega) h'' (.inl h')
  have hS : ∀ x : M, ∃ e : OpenPartialHomeomorph M ℂ, x ∈ e.source := fun x =>
    let ⟨Φ, hx⟩ := Canon.exists_complexChart x; ⟨Φ.toOpenPartialHomeomorph, hx⟩
  have n13 := (curveClass_ne_of_crossOnce Sm (hs 3 (by omega) (by omega)) (hs 1 le_rfl (by omega))
    (hs 4 (by omega) (by omega)) (hx 3 (by omega) (by omega))
    (hd 1 4 le_rfl (by omega) (by omega))).symm
  have n15 := curveClass_ne_of_crossOnce Sm (hs 1 le_rfl (by omega)) (hs 5 (by omega) (by omega))
    (hs 2 (by omega) (by omega)) (hx 1 le_rfl (by omega))
    (hd 2 5 (by omega) (by omega) (by omega)).symm
  have n10 := curveClass_ne_of_crossOnce Sm (hs 1 le_rfl (by omega)) h0
    (hs 2 (by omega) (by omega)) (hx 1 le_rfl (by omega))
    (hd0 2 (by omega) (by omega) (by omega))
  have n35 := curveClass_ne_of_crossOnce Sm (hs 3 (by omega) (by omega))
    (hs 5 (by omega) (by omega)) (hs 2 (by omega) (by omega))
    (hx 2 (by omega) (by omega)).symm (hd 2 5 (by omega) (by omega) (by omega)).symm
  have n30 := curveClass_ne_of_crossOnce Sm (hs 3 (by omega) (by omega)) h0
    (hs 2 (by omega) (by omega)) (hx 2 (by omega) (by omega)).symm
    (hd0 2 (by omega) (by omega) (by omega))
  have n50 := curveClass_ne_of_crossOnce Sm (hs 5 (by omega) (by omega)) h0
    (hs 6 (by omega) (by omega)) (hx 5 (by omega) (by omega))
    (hd0 6 (by omega) (by omega) (by omega))
  have d13 := hd 1 3 le_rfl (by omega) (by omega)
  have d15 := hd 1 5 le_rfl (by omega) (by omega)
  have d35 := hd 3 5 (by omega) (by omega) (by omega)
  have d01 := hd0 1 one_ne_zero (by omega) (by omega)
  have d03 := hd0 3 (by omega) (by omega) (by omega)
  have d05 := hd0 5 (by omega) (by omega) (by omega)
  obtain ⟨k, hk, hki⟩ := exists_homeomorph_image_eq_of_curveClass Sm.orientation
    (a := ![c 1, c 3, c 5, c 0]) (b := ![c 1, c 3, c 5, C])
    (fun i => by
      fin_cases i
      exacts [hs 1 le_rfl (by omega), hs 3 (by omega) (by omega), hs 5 (by omega) (by omega), h0])
    (fun i => by
      fin_cases i
      exacts [hs 1 le_rfl (by omega), hs 3 (by omega) (by omega), hs 5 (by omega) (by omega), hC])
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | exact d13 | exact d13.symm | exact d15 | exact d15.symm | exact d35 | exact d35.symm
        | exact d01 | exact d01.symm | exact d03 | exact d03.symm | exact d05 | exact d05.symm)
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | exact d13 | exact d13.symm | exact d15 | exact d15.symm | exact d35 | exact d35.symm
        | exact h1 | exact h1.symm | exact h3 | exact h3.symm | exact h5 | exact h5.symm)
    (fun i => by
      fin_cases i
      exacts [isPreconnected_compl_of_crossOnce hS (hs 1 le_rfl (by omega))
          (hs 2 (by omega) (by omega)) (hx 1 le_rfl (by omega)),
        isPreconnected_compl_of_crossOnce hS (hs 3 (by omega) (by omega))
          (hs 4 (by omega) (by omega)) (hx 3 (by omega) (by omega)),
        isPreconnected_compl_of_crossOnce hS (hs 5 (by omega) (by omega))
          (hs 6 (by omega) (by omega)) (hx 5 (by omega) (by omega)),
        isPreconnected_compl_of_crossOnce hS h0 (hs 4 (by omega) (by omega)) h04])
    (fun i => by
      fin_cases i
      exacts [.refl _, .refl _, .refl _, hiso])
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;>
        first
        | rfl
        | exact absurd hij n13 | exact absurd hij.symm n13
        | exact absurd hij n15 | exact absurd hij.symm n15
        | exact absurd hij n10 | exact absurd hij.symm n10
        | exact absurd hij n35 | exact absurd hij.symm n35
        | exact absurd hij n30 | exact absurd hij.symm n30
        | exact absurd hij n50 | exact absurd hij.symm n50)
  exact ⟨k, hk, hki 3, hki 0, hki 1, hki 2⟩

end Position

namespace Wajnryb

open _root_.Surface.Wajnryb

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S]

/-- The curves that the presentation names exist, with the names given by the witness words: the
other circle, the lantern, the last curve of the chain; and the word of the hyperelliptic
involution is the class of one. -/
structure IsRealised (o : Manifold.Orientation (𝓡 2) S) (g : ℕ) (c : ℕ → Set S) (d : Set S)
    (φ : FreeGroup (Fin (2 * g + 1)) →* HomeoMod o (∅ : Set S)) : Prop where
  /-- The other circle is named. -/
  other : IsNamedConjugate o (fun i : Fin (2 * g + 1) => c i) φ d (otherWord (generator g))
  /-- The lantern. -/
  lantern : ∃ (e : Fin 3 → Set S) (P : Set S) (Te : Fin 3 → HomeoMod o (∅ : Set S)),
    (∀ k, IsSimpleClosedCurve (e k) ∧ IsLeftDehnTwist o (e k) (Te k) ∧
      IsNamedConjugate o (fun i : Fin (2 * g + 1) => c i) φ (e k)
        (lanternWord (generator g) k)) ∧
    IsLanternPiece P ![c 1, c 3, c 5, e 2] ∧
    (IsPantsCut P (c 0) ∧ IsPantsCut P (e 0) ∧ IsPantsCut P (e 1)) ∧
    φ (generator g 0) * Te 1 * Te 0 =
      φ (generator g 1) * φ (generator g 3) * φ (generator g 5) * Te 2
  /-- The last curve is named and fixed by the word of the involution. -/
  last : ∃ a : Set S, IsCurveChain (Fin.snoc (fun i : Fin (2 * g) => c (i + 1)) a) ∧
    IsNamedConjugate o (fun i : Fin (2 * g + 1) => c i) φ a (holesWord (generator g) g) ∧
    HomeoMod.FixesCurve (o := o) (φ (hyperWord g (generator g))) a
  /-- The word of the involution is the class of one. -/
  involution : ∃ τ : homeoGroup o (∅ : Set S), IsHyperellipticHomeomorph o g τ ∧
    (QuotientGroup.mk τ : HomeoMod o (∅ : Set S)) = φ (hyperWord g (generator g))

/-- **Transport.** If the named curves exist for one configuration of a closed oriented surface
of genus at least three they exist for every configuration on every such surface.  For the first
configuration it is enough that curves isotopic to `c 0` and `d` bound a chain neighbourhood. -/
theorem IsRealised.transport {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] [IsManifold (𝓡 2) ∞ M] [T2Space M] {g : ℕ}
    {Sm : ClosedOriented M g} {c : ℕ → Set M} {d C D N : Set M}
    {φ : FreeGroup (Fin (2 * g + 1)) →* HomeoMod Sm.orientation (∅ : Set M)}
    (hr : IsRealised Sm.orientation g c d φ) (hg : 3 ≤ g)
    (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1)) (h0 : IsSimpleClosedCurve (c 0))
    (hd0 : ∀ i, i ≠ 0 → i ≠ 4 → i ≤ 2 * g → Disjoint (c 0) (c i)) (h04 : CrossOnce (c 0) (c 4))
    (hN : IsWajnrybNeighbourhood g (Function.update c 0 C) D N)
    (hC : IsotopicWithCompactSupport C (c 0)) (hD : IsotopicWithCompactSupport D d)
    (hφ : ∀ i : Fin (2 * g + 1), IsLeftDehnTwist Sm.orientation (c i) (φ (FreeGroup.of i)))
    {Sg : ClosedOriented S g} {c' : ℕ → Set S} {d' N' : Set S}
    {φ' : FreeGroup (Fin (2 * g + 1)) →* HomeoMod Sg.orientation (∅ : Set S)}
    (hc' : IsCurveChain fun i : Fin (2 * g) => c' (i + 1)) (hN' : IsWajnrybNeighbourhood g c' d' N')
    (hφ' : ∀ i : Fin (2 * g + 1), IsLeftDehnTwist Sg.orientation (c' i) (φ' (FreeGroup.of i))) :
    IsRealised Sg.orientation g c' d' φ' := by
  have := Sg.isOfType.compactSpace
  have := Sm.isOfType.compactSpace
  have hcu : IsCurveChain fun i : Fin (2 * g) => Function.update c 0 C (i + 1) := by
    simpa using hc
  obtain ⟨h, hh, himu, hu0, hud⟩ :=
    Sm.exists_homeomorph_configuration Sg (by omega) hcu hN hc' hN'
  have him : ∀ i, 1 ≤ i → i ≤ 2 * g → h '' c i = c' i := fun i h1 hi => by
    rw [← himu i h1 hi, Function.update_of_ne (by omega)]
  rw [Function.update_self] at hu0
  have hh0 : IsotopicWithCompactSupport (h '' c 0) (c' 0) := (hC.symm.image h).trans hu0
  have hd : IsotopicWithCompactSupport (h '' d) d' := (hD.symm.image h).trans hud
  have hiso : ∀ i : Fin (2 * g + 1), IsotopicWithCompactSupport (h '' c i) (c' i) := fun i => by
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi | hi
    · rw [hi]
      exact hh0
    · rw [him _ hi (by omega)]
      exact .refl _
  obtain rfl : φ' = (homeoModEquiv hh).toMonoidHom.comp φ :=
    FreeGroup.ext_hom _ _ fun i =>
      (((hφ i).transport hh).eq_of_isotopic (hφ' i) (hiso i)).symm
  -- put the lantern in place
  have hdis : ∀ i, i ≠ 0 → i ≠ 4 → i ≤ 2 * g → Disjoint (h.symm '' c' 0) (c i) := by
    intro i hi h4 hi'
    refine (disjoint_image_iff h.injective).1 ?_
    rw [him i (by omega) hi', ← image_comp, Homeomorph.self_comp_symm, image_id]
    exact hN'.disjoint_zero hi h4 hi'
  obtain ⟨k, hk, hk0, hk1, hk3, hk5⟩ := Sm.exists_homeomorph_image_zero_eq hg hc h0 hd0 h04
    (C := h.symm '' c' 0) (hN'.isSimpleClosedCurve_fst.image h.symm.isEmbedding)
    (by simpa [image_image] using hh0.image h.symm)
    (hdis 1 one_ne_zero (by omega) (by omega)) (hdis 3 (by omega) (by omega) (by omega))
    (hdis 5 (by omega) (by omega) (by omega))
  set H : M ≃ₜ S := k.trans h with hH
  have hH' : ∀ K, H '' K = h '' (k '' K) := fun K => by rw [← image_comp]; rfl
  have hmove : ∀ K, IsotopicWithCompactSupport (h '' K) (H '' K) := fun K =>
    hH' K ▸ (hk K).image h
  refine ⟨hr.other.transport hh hiso hd, ?_, ?_, ?_⟩
  · obtain ⟨e, P, Te, he, hP, ⟨hP0, hPe0, hPe1⟩, heq⟩ := hr.lantern
    refine ⟨fun j => H '' e j, H '' P, fun j => homeoModEquiv hh (Te j), fun j => ?_, ?_,
      ⟨?_, hPe0.image H, hPe1.image H⟩, ?_⟩
    · obtain ⟨hs, ht, hn⟩ := he j
      exact ⟨hs.image H.isEmbedding, (ht.transport hh).of_isotopic (hmove _),
        hn.transport hh hiso (hmove _)⟩
    · convert hP.image H using 1
      funext j
      fin_cases j <;> simp [hH', hk1, hk3, hk5, him 1 le_rfl (by omega),
        him 3 (by omega) (by omega), him 5 (by omega) (by omega)]
    · convert hP0.image H using 1
      rw [hH', hk0, ← image_comp, Homeomorph.self_comp_symm, image_id]
    · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← map_mul, heq]
  · obtain ⟨a, ha, hn, hf⟩ := hr.last
    refine ⟨h '' a, ?_, hn.transport hh hiso (.refl _), HomeoMod.FixesCurve.transport hh hf⟩
    convert ha.image h using 1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [him (j + 1) (by omega) (by omega)]
  · obtain ⟨τ, hτ, hτe⟩ := hr.involution
    refine ⟨homeoGroupEquiv hh τ, hτ.transport hh, ?_⟩
    rw [MonoidHom.comp_apply, ← hτe]
    exact (homeoModEquiv_mk hh τ).symm

end Wajnryb

end FurtherProofs.DInvariant.Surface
