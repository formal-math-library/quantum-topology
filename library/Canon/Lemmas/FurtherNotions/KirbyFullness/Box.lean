/-
Boxes in a 3-manifold: isotopies of framed links, and coordinates of bands.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.FurtherNotions.KirbyFullness.PageGerm
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.Fragmentation
import Canon.Lemmas.Skein.BandFamilyMap

/-!
# Boxes in a 3-manifold

A box is an open set of a 3-manifold that is parametrised by the product of an open set `J` of the
line and an open connected set `U` of the plane.  Its pages are the images of `{r} × U`.

## Main definitions

* `FurtherNotions.KirbyFullness.IsBox I J U χ`: the map `χ` parametrises a box by `J × U`.

## Main results

* `FurtherNotions.KirbyFullness.IsBox.exists_isIsotopyEnd`: a family of diffeomorphisms supported in
  `J × U` is read in the box as an isotopy of the manifold.
* `FurtherNotions.KirbyFullness.exists_isotopicB_of_isIsotopyEnd`: isotopies of the manifold move framed
  links by isotopies.
-/

open Set Function Filter Topology Skein FurtherNotions.KirbyIsotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbyFullness

open Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The map `χ` parametrises a **box** of the manifold `M` by the product of `J` and `U`. -/
structure IsBox (J : Set ℝ) (U : Set E2) (χ : ℝ × E2 → M) : Prop where
  isOpen_fst : IsOpen J
  isOpen_snd : IsOpen U
  isPreconnected : IsPreconnected U
  isLocalDiffeomorphAt : ∀ z ∈ J ×ˢ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × E2) I ∞ χ z
  injOn : InjOn χ (J ×ˢ U)

variable {I} {J : Set ℝ} {U : Set E2} {χ : ℝ × E2 → M}

namespace IsBox

/-- The product that parametrises a box is open. -/
theorem isOpen_prod (h : IsBox I J U χ) : IsOpen (J ×ˢ U) :=
  h.isOpen_fst.prod h.isOpen_snd

/-- A smaller interval of pages gives a smaller box. -/
theorem mono (h : IsBox I J U χ) {J' : Set ℝ} (hJ' : IsOpen J') (hJ : J' ⊆ J) : IsBox I J' U χ where
  isOpen_fst := hJ'
  isOpen_snd := h.isOpen_snd
  isPreconnected := h.isPreconnected
  isLocalDiffeomorphAt z hz := h.isLocalDiffeomorphAt z ⟨hJ hz.1, hz.2⟩
  injOn := h.injOn.mono (prod_mono hJ subset_rfl)

/-- The coordinates in a box of a smooth map of the plane are smooth. -/
theorem eventually_contDiffAt_coord (h : IsBox I J U χ) {f : ℝ × ℝ → M}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) {q : ℝ × ℝ} (hq : f q ∈ χ '' (J ×ˢ U)) :
    ∀ᶠ p in 𝓝 q, f p ∈ χ '' (J ×ˢ U) ∧
      ContDiffAt ℝ ∞ (fun p => invFunOn χ (J ×ˢ U) (f p)) p := by
  filter_upwards [hf.continuous.continuousAt.eventually ((isOpen_image_of_isLocalDiffeomorphAt
    h.isOpen_prod h.isLocalDiffeomorphAt).mem_nhds hq)] with p hp
  refine ⟨hp, ContMDiffAt.contDiffAt ?_⟩
  obtain ⟨z, hz, e⟩ := hp
  refine ContMDiffAt.comp p (I' := I) (g := invFunOn χ (J ×ˢ U)) ?_ (hf p)
  rw [← e]
  exact (isLocalDiffeomorphAt_invFunOn h.isOpen_prod h.injOn hz
    (h.isLocalDiffeomorphAt z hz)).contMDiffAt

/-- The coordinates in a box of an immersion of the plane are an immersion. -/
theorem injective_fderiv_coord (h : IsBox I J U χ) {f : ℝ × ℝ → M}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) {q : ℝ × ℝ} (hq : f q ∈ χ '' (J ×ˢ U))
    (hd : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f q)) :
    Injective (fderiv ℝ (fun p => invFunOn χ (J ×ˢ U) (f p)) q) := by
  have hev := h.eventually_contDiffAt_coord hf hq
  have he : f =ᶠ[𝓝 q] χ ∘ fun p => invFunOn χ (J ×ˢ U) (f p) := by
    filter_upwards [hev] with p hp
    exact (invFunOn_eq hp.1).symm
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × E2) (fun p => invFunOn χ (J ×ˢ U) (f p)) q :=
    (hev.self_of_nhds.2.differentiableAt (by simp)).mdifferentiableAt
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × E2) I χ (invFunOn χ (J ×ˢ U) (f q)) :=
    (h.isLocalDiffeomorphAt _ (invFunOn_mem hq)).contMDiffAt.mdifferentiableAt (by simp)
  rw [he.mfderiv_eq, mfderiv_comp q h2 h1, mfderiv_eq_fderiv] at hd
  exact Injective.of_comp (f := mfderiv 𝓘(ℝ, ℝ × E2) I χ (invFunOn χ (J ×ˢ U) (f q))) hd

variable [T2Space M]

/-- **Isotopies in a box.**  A family of diffeomorphisms supported in `J × U` is read in the box as
an isotopy of the manifold. -/
theorem exists_isIsotopyEnd (h : IsBox I J U χ) {Θ : ℝ → ℝ × E2 → ℝ × E2}
    (hΘ : IsSupportedFamily (J ×ˢ U) Θ) :
    ∃ F : M → M, IsIsotopyEnd I (χ '' (J ×ˢ U)) F ∧ (∀ z ∈ J ×ˢ U, F (χ z) = χ (Θ 1 z)) ∧
      ∃ C, IsCompact C ∧ C ⊆ J ×ˢ U ∧ ∀ y ∉ χ '' C, F y = y := by
  obtain ⟨-, -, -, C, hC, hCU, hid⟩ := id hΘ
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨-, -, -, C', hC', hC'U, hid'⟩ := id hΘ'
  have hs := contMDiff_implantOn (V := ℝ) h.isOpen_prod h.isLocalDiffeomorphAt h.injOn hC hCU hΘ.1
    hid fun t z hz => hΘ.mapsTo t hz
  have hs' := contMDiff_implantOn (V := ℝ) h.isOpen_prod h.isLocalDiffeomorphAt h.injOn hC' hC'U
    hΘ'.1 hid' fun t z hz => hΘ'.mapsTo t hz
  have hinv' : ∀ {A B : ℝ → ℝ × E2 → ℝ × E2} (t : ℝ), IsSupportedFamily (J ×ˢ U) B →
      (∀ z, A t (B t z) = z) →
        ∀ y, implantOn χ (J ×ˢ U) (A t) (implantOn χ (J ×ˢ U) (B t) y) = y := by
    intro A B t hB hAB y
    by_cases hy : y ∈ χ '' (J ×ˢ U)
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [implantOn_apply h.injOn _ hz, implantOn_apply h.injOn _ (hB.mapsTo t hz), hAB]
    · rw [implantOn_of_notMem _ hy, implantOn_of_notMem _ hy]
  have hoff : ∀ t, ∀ y ∉ χ '' C, implantOn χ (J ×ˢ U) (Θ t) y = y := fun t y hy =>
    implantOn_of_notMem_image h.injOn (hid t) hy
  let Φ : (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M) :=
    { toFun p := (p.1, implantOn χ (J ×ˢ U) (Θ p.1) p.2)
      invFun p := (p.1, implantOn χ (J ×ˢ U) (Θ' p.1) p.2)
      left_inv p := Prod.ext rfl (hinv' p.1 hΘ (fun z => (hinv p.1 z).1) p.2)
      right_inv p := Prod.ext rfl (hinv' p.1 hΘ' (fun z => (hinv p.1 z).2) p.2)
      contMDiff_toFun := contMDiff_fst.prodMk hs
      contMDiff_invFun := contMDiff_fst.prodMk hs' }
  refine ⟨implantOn χ (J ×ˢ U) (Θ 1), ⟨Φ, fun _ => rfl, fun x => Prod.ext rfl ?_, ⟨χ '' C,
    image_mono hCU, ?_, fun t x hx => Prod.ext rfl (hoff t x hx)⟩, fun _ => rfl⟩,
    fun z hz => implantOn_apply h.injOn _ hz, C, hC, hCU, hoff 1⟩
  · exact implantOn_of_notMem_image (C := ∅) h.injOn (fun z _ => hΘ.2.1 z) (by simp)
  · exact hC.image_of_continuousOn fun z hz =>
      (h.isLocalDiffeomorphAt z (hCU hz)).contMDiffAt.continuousAt.continuousWithinAt

end IsBox

/-- The end of an isotopy of the manifold moves framed links by an isotopy. -/
theorem exists_isotopicB_of_isIsotopyEnd [IsManifold I ∞ M] [T2Space M] {U : Set M} {F : M → M}
    (hF : IsIsotopyEnd I U F) {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {L : FramedLink I M} (hL : (L : Set M) = bandSet b) :
    IsBandFamily I (fun i q => F (b i q)) ∧
      ∃ L' : FramedLink I M, (L' : Set M) = bandSet (fun i q => F (b i q)) ∧ L.IsotopicB L' := by
  obtain ⟨Φ, h1, h0, -, hΦ⟩ := hF
  have h1' : ∀ p, (Φ.symm p).1 = p.1 := fun p => by
    have := h1 (Φ.symm p)
    rw [Φ.apply_symm_apply] at this
    exact this.symm
  let f : ℝ → M → M := fun u x => (Φ (u, x)).2
  let g : ℝ → M → M := fun u x => (Φ.symm (u, x)).2
  have hgf : ∀ u x, g u (f u x) = x := fun u x => by
    show (Φ.symm (u, (Φ (u, x)).2)).2 = x
    rw [show (u, (Φ (u, x)).2) = Φ (u, x) from Prod.ext (h1 (u, x)).symm rfl, Φ.symm_apply_apply]
  have hfg : ∀ u x, f u (g u x) = x := fun u x => by
    show (Φ (u, (Φ.symm (u, x)).2)).2 = x
    rw [show (u, (Φ.symm (u, x)).2) = Φ.symm (u, x) from Prod.ext (h1' (u, x)).symm rfl,
      Φ.apply_symm_apply]
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × M => f p.1 p.2 := Φ.contMDiff.snd
  have hf : ∀ u, ContMDiff I I ∞ (f u) := fun u =>
    Φ.contMDiff.snd.comp (contMDiff_const.prodMk contMDiff_id)
  have hg : ∀ u, ContMDiff I I ∞ (g u) := fun u =>
    Φ.symm.contMDiff.snd.comp (contMDiff_const.prodMk contMDiff_id)
  have hfd := fun u => (hf u).mdifferentiable (by simp)
  have hgd := fun u => (hg u).mdifferentiable (by simp)
  have e1 : f 1 = F := funext fun x => congrArg Prod.snd (hΦ x)
  have e0 : f 0 = id := funext fun x => congrArg Prod.snd (h0 x)
  have hb' : IsBandFamily I fun i q => F (b i q) := by
    rw [← e1]
    exact hb.comp_of_injOn (hf 1) (LeftInverse.injective (hgf 1)).injOn
      (fun x _ => injective_mfderiv_of_leftInverse (hfd 1 x) (hgd 1 _) (hgf 1))
      fun x hx => isInteriorPoint_of_rightInverse (hfd 1) (hgd 1) (hgf 1) (hfg 1) (by
        obtain ⟨i, s, t, ht, rfl⟩ := hx
        exact hb.2.2.2.2 i s t ht)
  refine ⟨hb', ⟨_, n, _, hb', rfl⟩, rfl, (FramedLink.bandIsotopic_of_inverse_families (L := L) f g
    hs (fun u _ => hg u) (fun u _ => hgf u) (fun u _ => hfg u) ?_ ?_).isotopic⟩
  · rw [e0, image_id]
  · rw [hL, e1]
    exact bandSet_comp F b

end FurtherNotions.KirbyFullness

end
