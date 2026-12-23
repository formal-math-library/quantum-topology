/-
The bracket of a link in an interval bundle and the official state sum.
-/
import Canon.Lemmas.Export.Skein.BracketMap
import Canon.Lemmas.Export.Skein.BracketWitness.Values
import Canon.Lemmas.Links2.Proofs.FramedLink.Basic
import Canon.Lemmas.Links2.Proofs.IntervalBundle.WindowResolution
import Canon.Lemmas.Skein.Functoriality
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.BracketInvariance

/-!
# Two notions of the Kauffman bracket of a link over a surface

Let `p : M → F` be an oriented interval bundle over a surface.  The bracket of the proofs,
`Canon.FramedLink.bracket`, extends a function `β` of the links without crossings to all links with
regular shadow: it resolves the crossings one after the other.  The official bracket,
`Export.IsKauffmanBracket`, is a sum over all states of a link diagram, with values in the free
module on the isotopy classes of multicurves.

## Main results

* `Published2.Links.IntervalBundle.bracket_eq_apply_mk`: if `β` is a linear map of the official
  skein module on the links without crossings, then so is its bracket on all links.
* `Published2.Links.IntervalBundle.bracket_eq_of_isKauffmanBracket`: if `β` is the official bracket
  on the links without crossings, then its bracket is the official one on all links.
-/

noncomputable section

open Set Function Module
open Canon Canon.Skein
open scoped Manifold ContDiff

namespace Published2.Links.IntervalBundle

open FramedLink (Thickens exists_thickens)

section Functional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  [T2Space M] [SecondCountableTopology M] [BoundarylessManifold J M]
  {o : Manifold.Orientation J M} {p : M → F} {s : F → M}
  {R : Type*} [CommRing R] {A : Rˣ} {G : Type*} [AddCommGroup G] [Module R G]

/-- **The bracket of a linear map of the skein module.**  If the values of `β` at the links without
crossings are those of a linear map `Φ` of the official skein module, then so are the values of its
bracket at all links with regular shadow. -/
theorem bracket_eq_apply_mk (hE : finrank ℝ E = 2) (hps : IsIntervalBundleWithZeroSection I J p s)
    (w : TurnForms o.toOther) (Φ : _root_.Skein.SkeinModule o R A →ₗ[R] G)
    {β : Canon.FramedLink J M → G}
    (hβ : ∀ L, L.IsRegularShadow I p → L.shadowCrossings p = ∅ →
      ∃ K, Thickens K L ∧ β L = Φ (_root_.Skein.SkeinModule.mk o R A K))
    {L : Canon.FramedLink J M} (hL : L.IsRegularShadow I p) {K : _root_.Skein.FramedLink J M}
    (hK : Thickens K L) :
    Canon.FramedLink.bracket I A w p β L = Φ (_root_.Skein.SkeinModule.mk o R A K) := by
  have hp : ContMDiff J I ∞ p := hps.1
  rw [Canon.FramedLink.bracket, Canon.FramedLink.bracketOn]
  generalize hn : (L.shadowCrossings p).ncard = n
  induction n generalizing L K with
  | zero =>
    obtain ⟨K', hK', h⟩ := hβ L hL
      ((ncard_eq_zero (Canon.FramedLink.finite_shadowCrossings hp hE hL)).1 hn)
    rw [Canon.FramedLink.bracketStep, h, _root_.Skein.SkeinModule.mk_eq_of_isotopic o R A
      (Quotient.exact (hK'.linkClass_eq.symm.trans hK.linkClass_eq))]
  | succ n ih =>
    obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero (hn.trans_ne n.succ_ne_zero)
    obtain ⟨W, LA, LB, -, -, hW⟩ :=
      FibreWindow.exists_isResolution hE hps w hL hx Filter.univ_mem
    have hex : ∃ (W : FibreWindow I o.toOther p) (LA LB : Canon.FramedLink J M),
        range W.base ⊆ univ ∧ W.IsResolution w L LA LB := ⟨W, LA, LB, subset_univ _, hW⟩
    have hspec := hex.choose_spec.choose_spec.choose_spec.2
    obtain ⟨⟨rA, cA⟩, rB, cB⟩ := hspec.isRegularShadow hp hL
    obtain ⟨KA, hKA⟩ := exists_thickens hex.choose_spec.choose
    obtain ⟨KB, hKB⟩ := exists_thickens hex.choose_spec.choose_spec.choose
    have hcard : ∀ {S : Set F}, S = L.shadowCrossings p \ {hex.choose.base 0} → S.ncard = n :=
      fun {S} e => by
        rw [e, ncard_sdiff_singleton_of_mem hspec.centre_mem, hn, Nat.add_sub_cancel]
    rw [Canon.FramedLink.bracketStep, dif_pos hex, ih rA hKA (hcard cA), ih rB hKB (hcard cB),
      skeinModule_mk_of_isResolution hps.isLineFibred hspec hL R A hK.linkClass_eq hKA.linkClass_eq
        hKB.linkClass_eq, map_add, map_smul, map_smul]

end Functional

section Official

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : Manifold.Orientation I M} {p : M → F} {s : F → M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  {o' : Manifold.Orientation I' N} {q : N → F} {z : F → N}
  {R : Type*} [CommRing R] {A : Rˣ} {G : Type*} [AddCommGroup G] [Module R G]
  {j : M → N}

omit [T2Space F] [FiniteDimensional ℝ E] [T2Space M] in
/-- A link with regular shadow in the sense of the proofs has a regular projection in the official
sense, also after an embedding over the surface. -/
theorem exists_isRegularProjection (hE' : finrank ℝ E' = 3)
    (hq : Manifold.IsIBundleWithZeroSection I' (𝓡∂ 2) q z) (hp : ContMDiff I (𝓡∂ 2) ∞ p)
    (hj : ContMDiff I I' ∞ j) (hinj : Injective j) (ho : o.Preserves o' j)
    (hjp : ∀ x, q (j x) = p x) {L : Canon.FramedLink I M} (hL : L.IsRegularShadow (𝓡∂ 2) p)
    {K : _root_.Skein.FramedLink I M} (hK : Thickens K L) :
    ∃ b : Fin L.numComponents → ℝ × ℝ → N, Export.IsRegularProjection o' q (K.map j) b := by
  obtain ⟨b, hb, hKb, hbL⟩ := hK
  have hfib : _root_.Skein.Fibred.IsSmoothlyFibred o' q :=
    _root_.Skein.Fibred.isSmoothlyFibred_of_isIBundleWithZeroSection hE' hq o'
  have hc : ∀ i t, q (j (b i (t, 0))) = p (L.curve i t) := fun i t =>
    (hjp _).trans (congrArg (fun v : TangentBundle I M => p v.proj) (hbL i t))
  have hv : Export.IsVerticallyFibred o' q := by
    simpa only [Export.IsVerticallyFibred, _root_.Skein.Fibred.IsSmoothlyFibred,
      _root_.Skein.Fibred.IsFibred, Export.BracketWitness.verticalChart_iff_fibreChart] using hfib
  -- the velocity of the shadow in a chart of the surface
  have hder : ∀ {e ψ}, Export.IsVerticalChart o' q e ψ → ∀ i t, p (L.curve i t) ∈ e.source →
      deriv (fun t => e (p (L.curve i t))) t =
        mfderiv (𝓡∂ 2) (𝓡 2) e (p (L.curve i t))
          (L.shadowVelocity (𝓡∂ 2) p i t : EuclideanSpace ℝ (Fin 2)) := by
    intro e ψ he i t ht
    have h1 : MDifferentiableAt (𝓡∂ 2) (𝓡 2) e (p (L.curve i t)) :=
      ((hv.2 e ψ he).1.contMDiffAt (e.open_source.mem_nhds ht)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (fun t => p (L.curve i t)) t :=
      ((hp.comp (L.contMDiff_curve i)) t).mdifferentiableAt (by simp)
    exact (curveVelocity_eq_deriv (fun t => e (p (L.curve i t))) t).symm.trans
      (DFunLike.congr_fun (mfderiv_comp t h1 h2) (1 : ℝ))
  have hinj' : ∀ {e ψ}, Export.IsVerticalChart o' q e ψ → ∀ {y}, y ∈ e.source →
      Injective (mfderiv (𝓡∂ 2) (𝓡 2) e y) := fun {e ψ} he {y} hy =>
    OpenPartialHomeomorph.MDifferentiable.mfderiv_injective
      ⟨(hv.2 e ψ he).1.mdifferentiableOn (by simp), (hv.2 e ψ he).2.mdifferentiableOn (by simp)⟩ hy
  have hsame : ∀ {i j s t}, L.curve i s = L.curve j t → i = j ∧ ∃ k : ℤ, t = s + k :=
    fun {i j s t} h => L.isFramedLinkBand.injective i j s t h
  refine ⟨fun i x => j (b i x), hv, hb.comp_of_preserves hj hinj ho, ?_, fun e ψ he i s hs => ?_,
    fun e ψ he i k s t hs hst hne => ?_, fun i k l s t u hst htu => ?_⟩
  · refine (_root_.Skein.FramedLink.coe_ofSet_image hj hinj ho K).trans ?_
    rw [hKb, ← _root_.Skein.bandSet_comp]
  · simp only [hc] at hs ⊢
    rw [hder he i s hs]
    exact fun h0 => hL.immersed i s (hinj' he hs (h0.trans (map_zero _).symm))
  · simp only [hc] at hs hst ⊢
    have ht : p (L.curve k t) ∈ e.source := hst ▸ hs
    rw [hder he i s hs, hder he k t ht, ← hst]
    refine LinearIndependent.pair_iff.2 fun a b hab => LinearIndependent.pair_iff.1
      (hL.transverse i k s t hst fun h => hne (hsame h)) a b (hinj' he hs ?_)
    exact (((mfderiv (𝓡∂ 2) (𝓡 2) e (p (L.curve i s))).map_add _ _).trans (congrArg₂ (· + ·)
      (map_smul _ _ _) (map_smul _ _ _))).trans (hab.trans (map_zero _).symm)
  · simp only [hc] at hst htu
    rcases hL.noTriple _ (Canon.FramedLink.mem_image_iff.2 ⟨i, s, rfl⟩) _
      (Canon.FramedLink.mem_image_iff.2 ⟨k, t, rfl⟩) _
      (Canon.FramedLink.mem_image_iff.2 ⟨l, u, rfl⟩) hst (hst.trans htu) with h | h | h
    exacts [.inl (hsame h), .inr (.inr (hsame h)), .inr (.inl (hsame h))]

/-- **The two brackets agree.**  Let `j` embed the interval bundle `p : M → F` of the proofs over
`F` in an official bundle `q : N → F` of closed intervals, for instance as its inner part.  If the
values of `β` at the links without crossings are the images of their official brackets under a
linear map `φ`, then the values of its bracket at all links with regular shadow are the images of
their official brackets under `φ`. -/
theorem bracket_eq_of_isKauffmanBracket [SecondCountableTopology M] [BoundarylessManifold I M]
    (hE' : finrank ℝ E' = 3) (hps : IsIntervalBundleWithZeroSection (𝓡∂ 2) I p s)
    (hq : Manifold.IsIBundleWithZeroSection I' (𝓡∂ 2) q z) (hj : ContMDiff I I' ∞ j)
    (hinj : Injective j) (ho : o.Preserves o' j) (hjp : ∀ x, q (j x) = p x)
    (w : TurnForms o.toOther) (φ : (Surface.SmoothMulticurveClass F →₀ R) →ₗ[R] G)
    {β : Canon.FramedLink I M → G}
    (hβ : ∀ L K n (b : Fin n → ℝ × ℝ → N) g, L.shadowCrossings p = ∅ → Thickens K L →
      Export.IsKauffmanBracket o' q R A (K.map j) b g → β L = φ g)
    {L : Canon.FramedLink I M} (hL : L.IsRegularShadow (𝓡∂ 2) p) {K : _root_.Skein.FramedLink I M}
    (hK : Thickens K L) {n : ℕ} {b : Fin n → ℝ × ℝ → N} {g : Surface.SmoothMulticurveClass F →₀ R}
    (hg : Export.IsKauffmanBracket o' q R A (K.map j) b g) :
    Canon.FramedLink.bracket (𝓡∂ 2) A w p β L = φ g := by
  obtain ⟨f, hf⟩ := Export.exists_linearMap_isKauffmanBracket hE' o' q z hq R A
  have hmap : ∀ K : _root_.Skein.FramedLink I M,
      (φ ∘ₗ f ∘ₗ _root_.Skein.SkeinModule.map o o' R A j) (_root_.Skein.SkeinModule.mk o R A K) =
        φ (f (_root_.Skein.SkeinModule.mk o' R A (K.map j))) := fun K =>
    congrArg (fun x => φ (f x)) (_root_.Skein.SkeinModule.map_mk hj hinj ho K)
  rw [bracket_eq_apply_mk (by simp) hps w _ (fun L hL h0 => ?_) hL hK, hmap,
    (hf _ n b hg.1).2 g hg]
  obtain ⟨K, hK⟩ := exists_thickens L
  obtain ⟨b, hb⟩ := exists_isRegularProjection hE' hq hps.1 hj hinj ho hjp hL hK
  obtain ⟨⟨g, hg⟩, h⟩ := hf _ _ b hb
  exact ⟨K, hK, by rw [hmap, h g hg, hβ L K _ b g h0 hK hg]⟩

end Official

end Published2.Links.IntervalBundle
