/-
A gauge quotient determines and is determined by the space it is a quotient of.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.GaugeForm
import Canon.Lemmas.Geometry.Manifold.Slice.GaugeFibreProduct
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Round trips between gauge spaces and their quotients

Let `q : N → M` present a finite-dimensional manifold as the orbit space of the gauge group `Ω` of
`N` by a submersion, with moment maps `Ψ` and `Φ`. Then `z ↦ (q z, Ψ z)` identifies `N` with the
fibre product of `Φ` and `hol`, and a map into `N` is smooth when its composites with `q` and `Ψ`
are. Hence equivariant diffeomorphisms over the moment maps of two such spaces `N`, `N'` and
diffeomorphisms over the induced maps of their quotients determine each other.

## Main results

* `Manifold.IsGaugeQuotient.injective_prodMap`, `Manifold.IsGaugeQuotient.range_prodMap`,
  `Manifold.IsGaugeQuotient.contMDiffAt_of_comp`,
  `Manifold.IsGaugeQuotient.injective_mfderiv_prodMap`,
  `Manifold.IsGaugeQuotient.range_mfderiv_prodMap`: the identification with the fibre product.
* `Manifold.IsGaugeQuotient.exists_descendedMap`,
  `Manifold.IsGaugeQuotient.exists_descendedDiffeomorph`: from the spaces to the quotients.
* `Manifold.IsGaugeQuotient.exists_liftedMap`,
  `Manifold.IsGaugeQuotient.exists_liftedDiffeomorph`: from the quotients to the spaces.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {EL : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] {HL : Type*} [TopologicalSpace HL]
  {IL : ModelWithCorners ℝ EL HL}
  {L : Type*} [TopologicalSpace L] [ChartedSpace HL L] [Group L] [LieGroup IL ∞ L]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MulAction L V]
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] {HG : Type*} [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  {ι : Type*} {Ω : Subgroup L} {hol : V → G} {U : ι → Set G} {σ : ι → G → V} {g : ι → V → L}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MulAction L N]
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M]
  {Ψ : N → V} {q : N → M} {Φ : M → G}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold I' ∞ N'] [MulAction L N']
  {EM' : Type*} [NormedAddCommGroup EM'] [NormedSpace ℝ EM'] [FiniteDimensional ℝ EM']
  {HM' : Type*} [TopologicalSpace HM'] {J' : ModelWithCorners ℝ EM' HM'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace HM' M'] [IsManifold J' ∞ M']
  {Ψ' : N' → V} {q' : N' → M'} {Φ' : M' → G}

omit [LieGroup IL ∞ L] [TopologicalSpace G] in
/-- A surjective submersion onto a finite-dimensional manifold whose fibres are the orbits of `Ω`
presents a gauge quotient. -/
theorem isGaugeQuotient_of_submersion
    (hN : ContMDiff (IL.prod I) I ∞ fun x : L × N => x.1 • x.2)
    (hΨ : ContMDiff I 𝓘(ℝ, V) ∞ Ψ) (hproper : IsProperMap Ψ)
    (heq : ∀ u ∈ Ω, ∀ z : N, Ψ (u • z) = u • Ψ z) (hq : ContMDiff I J ∞ q)
    (hsurj : Surjective q) (hd : ∀ z, Surjective (mfderiv I J q z))
    (hfib : ∀ z z', q z = q z' ↔ ∃ u ∈ Ω, u • z = z') (hΦ : ∀ z, Φ (q z) = hol (Ψ z)) :
    IsGaugeQuotient IL I Ω hol Ψ q Φ where
  contMDiff_smul := hN
  contMDiff := hΨ
  isProperMap := hproper
  map_smul := heq
  isOpenQuotientMap := by
    refine ⟨hsurj, hq.continuous, IsOpenMap.of_sections fun z => ?_⟩
    obtain ⟨s, hs, hsm, hsr⟩ := exists_contMDiffAt_section_of_finiteDimensional hq (hd z)
    classical
    refine ⟨fun y => if q (s y) = y then s y else surjInv hsurj y, ?_, ?_, fun y => ?_⟩
    · refine hsm.self_of_nhds.continuousAt.congr ?_
      filter_upwards [hsr] with y hy
      exact (if_pos hy).symm
    · simp only [hs, if_true]
    · by_cases hy : q (s y) = y
      · simpa only [if_pos hy] using hy
      · simpa only [if_neg hy] using surjInv_eq hsurj y
  apply_eq_iff := hfib
  map_apply := hΦ

namespace IsGaugeQuotient

variable (hQ : IsGaugeQuotient IL I Ω hol Ψ q Φ) (h : IsGaugeCover IL IG Ω hol U σ g)
include hQ h

omit [LieGroup IL ∞ L] [I.Boundaryless] [IsManifold I ∞ N] [FiniteDimensional ℝ EM]
  [ChartedSpace HM M] [IsManifold J ∞ M] in
/-- A point of `N` is determined by its images in `M` and in `V`. -/
theorem injective_prodMap : Injective fun z : N => (q z, Ψ z) := by
  intro z z' he
  obtain ⟨u, hu, rfl⟩ := (hQ.apply_eq_iff z z').1 (congrArg Prod.fst he)
  have h1 : u • Ψ z = Ψ z := (hQ.map_smul u hu z).symm.trans (congrArg Prod.snd he).symm
  rw [h.eq_one_of_smul u hu _ h1, one_smul]

omit [LieGroup IL ∞ L] [I.Boundaryless] [IsManifold I ∞ N] [FiniteDimensional ℝ EM]
  [ChartedSpace HM M] [IsManifold J ∞ M] in
/-- The images are the pairs in the fibre product. -/
theorem range_prodMap : range (fun z : N => (q z, Ψ z)) = fibreProduct Φ hol := by
  refine Subset.antisymm (range_subset_iff.2 fun z => hQ.map_apply z) ?_
  rintro ⟨m, a⟩ hma
  obtain ⟨z, rfl⟩ := hQ.isOpenQuotientMap.surjective m
  obtain ⟨u, hu, hua⟩ := h.exists_smul_eq ((hQ.map_apply z).symm.trans hma)
  exact ⟨u • z, Prod.ext (hQ.apply_smul hu z) ((hQ.map_smul u hu z).trans hua)⟩

variable (hq : ContMDiff I J ∞ q) (hd : ∀ z, Surjective (mfderiv I J q z))
include hq hd

/-- **Maps into `N`.** A map into `N` is smooth where its composites with `q` and `Ψ` are. -/
theorem contMDiffAt_of_comp {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] {φ : P → N} {y : P}
    (h1 : ContMDiffAt IP J ∞ (fun x => q (φ x)) y)
    (h2 : ContMDiffAt IP 𝓘(ℝ, V) ∞ (fun x => Ψ (φ x)) y) : ContMDiffAt IP I ∞ φ y := by
  obtain ⟨i, hi⟩ := h.exists_mem (hol (Ψ (φ y)))
  obtain ⟨s, hs, hsq⟩ := hQ.exists_section h hq hd i
  have hc := hQ.isRetractionCover h
  have hyU : q (φ y) ∈ Φ ⁻¹' U i := by rwa [mem_preimage, hQ.map_apply]
  have hga : hol ⁻¹' U i ∈ 𝓝 (Ψ (φ y)) :=
    ((h.isOpen i).preimage h.contMDiff_hol.continuous).mem_nhds hi
  have hg : ContMDiffAt IP IL ∞ (fun x => g i (Ψ (φ x))) y :=
    ((h.contMDiffOn_gauge i).contMDiffAt hga).comp y h2
  have hsφ : ContMDiffAt IP I ∞ (fun x => s (q (φ x))) y :=
    ((hs.contMDiffAt ((hc.isOpen i).mem_nhds hyU))).comp y (f := fun x => q (φ x)) h1
  refine (hQ.contMDiff_smul.contMDiffAt.comp y (hg.prodMk hsφ)).congr_of_eventuallyEq ?_
  filter_upwards [h2.continuousAt.preimage_mem_nhds hga] with x hx
  show φ x = g i (Ψ (φ x)) • s (q (φ x))
  rw [hsq (φ x) (by rw [mem_preimage, hQ.map_apply]; exact hx), smul_inv_smul]

/-- The differential of `z ↦ (q z, Ψ z)` is injective. -/
theorem injective_mfderiv_prodMap (z : N) :
    Injective (mfderiv I (J.prod 𝓘(ℝ, V)) (fun w : N => (q w, Ψ w)) z) := by
  obtain ⟨i, hi⟩ := h.exists_mem (hol (Ψ z))
  obtain ⟨s, hs, hsq⟩ := hQ.exists_section h hq hd i
  have hc := hQ.isRetractionCover h
  have hzU : q z ∈ Φ ⁻¹' U i := by rwa [mem_preimage, hQ.map_apply]
  have hga : hol ⁻¹' U i ∈ 𝓝 (Ψ z) :=
    ((h.isOpen i).preimage h.contMDiff_hol.continuous).mem_nhds hi
  set Θ : M × V → N := fun p => g i p.2 • s p.1
  have hΘ : ContMDiffAt (J.prod 𝓘(ℝ, V)) I ∞ Θ (q z, Ψ z) :=
    hQ.contMDiff_smul.contMDiffAt.comp _
      ((((h.contMDiffOn_gauge i).contMDiffAt hga).comp (q z, Ψ z) contMDiffAt_snd).prodMk
        ((hs.contMDiffAt ((hc.isOpen i).mem_nhds hzU)).comp (q z, Ψ z) contMDiffAt_fst))
  have hev : Θ ∘ (fun w : N => (q w, Ψ w)) =ᶠ[𝓝 z] id := by
    filter_upwards [(hc.isOpen_preimage i).mem_nhds hzU] with w hw
    show g i (Ψ w) • s (q w) = w
    rw [hsq w hw, smul_inv_smul]
  intro v v' hvv
  have hfd : MDifferentiableAt I (J.prod 𝓘(ℝ, V)) (fun w : N => (q w, Ψ w)) z :=
    (((hq.prodMk hQ.contMDiff)).mdifferentiable (by simp)) z
  have hΘd : MDifferentiableAt (J.prod 𝓘(ℝ, V)) I Θ (q z, Ψ z) := hΘ.mdifferentiableAt (by simp)
  have h1 := mfderiv_comp_apply z (g := Θ) hΘd hfd v
  have h2 := mfderiv_comp_apply z (g := Θ) hΘd hfd v'
  rw [hev.mfderiv_eq, mfderiv_id] at h1 h2
  exact h1.trans ((congrArg (mfderiv (J.prod 𝓘(ℝ, V)) I Θ (q z, Ψ z)) hvv).trans h2.symm)

/-- The range of the differential of `z ↦ (q z, Ψ z)` is the kernel of the constraint. -/
theorem range_mfderiv_prodMap
    (hV : ContMDiff (IL.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ fun x : L × V => x.1 • x.2) (z : N) :
    LinearMap.range (mfderiv I (J.prod 𝓘(ℝ, V)) (fun w : N => (q w, Ψ w)) z :
      E →L[ℝ] EM × V).toLinearMap =
        LinearMap.ker (fibreConstraint J IG Φ hol (q z, Ψ z)).toLinearMap := by
  have hΦ := hQ.contMDiff_map h hq hd
  set f : N → M × V := fun w => (q w, Ψ w)
  have hfd : MDifferentiableAt I (J.prod 𝓘(ℝ, V)) f z :=
    ((hq.prodMk hQ.contMDiff).mdifferentiable (by simp)) z
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    have hqd : MDifferentiableAt I J q z := (hq.mdifferentiable (by simp)) z
    have hΨd : MDifferentiableAt I 𝓘(ℝ, V) Ψ z := (hQ.contMDiff.mdifferentiable (by simp)) z
    have h1 := mfderiv_comp_apply z (g := Φ) ((hΦ.mdifferentiable (by simp)) _) hqd v
    have h2 := mfderiv_comp_apply z (g := hol)
      ((h.contMDiff_hol.mdifferentiable (by simp)) _) hΨd v
    rw [show Φ ∘ q = hol ∘ Ψ from funext hQ.map_apply] at h1
    show (fibreConstraint J IG Φ hol (q z, Ψ z)) _ = 0
    let A : EM →L[ℝ] EG := mfderiv J IG Φ (q z)
    let B : V →L[ℝ] EG := mfderiv 𝓘(ℝ, V) IG hol (Ψ z)
    show A _ - B _ = 0
    rw [sub_eq_zero]
    have h3 : mfderiv I (J.prod 𝓘(ℝ, V)) f z v =
        (mfderiv I J q z v, mfderiv I 𝓘(ℝ, V) Ψ z v) := by rw [hqd.mfderiv_prod hΨd]; rfl
    exact (congrArg (fun w : EM × V => A w.1) h3).trans
      ((h1.symm.trans h2).trans (congrArg (fun w : EM × V => B w.2) h3).symm)
  · obtain ⟨i, hi⟩ := h.exists_mem (hol (Ψ z))
    obtain ⟨s, hs, hsq⟩ := hQ.exists_section h hq hd i
    have hc := hQ.isRetractionCover h
    have hzU : q z ∈ Φ ⁻¹' U i := by rwa [mem_preimage, hQ.map_apply]
    have hga : hol ⁻¹' U i ∈ 𝓝 (Ψ z) :=
      ((h.isOpen i).preimage h.contMDiff_hol.continuous).mem_nhds hi
    rw [← h.range_mfderiv_fibreRetraction hV hΦ
      (show (q z, Ψ z) ∈ fibreProduct Φ hol from hQ.map_apply z) hi]
    set Θ : M × V → N := fun p => g i p.2 • s p.1
    have hΘ : ContMDiffAt (J.prod 𝓘(ℝ, V)) I ∞ Θ (q z, Ψ z) :=
      hQ.contMDiff_smul.contMDiffAt.comp _
        ((((h.contMDiffOn_gauge i).contMDiffAt hga).comp (q z, Ψ z) contMDiffAt_snd).prodMk
          ((hs.contMDiffAt ((hc.isOpen i).mem_nhds hzU)).comp (q z, Ψ z) contMDiffAt_fst))
    have hΘz : Θ (q z, Ψ z) = z := by
      show g i (Ψ z) • s (q z) = z
      rw [hsq z hzU, smul_inv_smul]
    have hev : f ∘ Θ =ᶠ[𝓝 (q z, Ψ z)] fun w : M × V => (w.1, g i w.2 • σ i (Φ w.1)) := by
      have hn : (Φ ⁻¹' U i) ×ˢ (hol ⁻¹' U i) ∈ 𝓝 (q z, Ψ z) :=
        prod_mem_nhds ((hc.isOpen i).mem_nhds hzU) hga
      filter_upwards [hn] with w hw
      obtain ⟨z', hz'⟩ := hQ.isOpenQuotientMap.surjective w.1
      have hz'U : q z' ∈ Φ ⁻¹' U i := hz'.symm ▸ hw.1
      have hu := h.gauge_mem i _ hw.2
      have hsw : s w.1 = (g i (Ψ z'))⁻¹ • z' := hz' ▸ hsq z' hz'U
      refine Prod.ext ?_ ?_
      · show q (g i w.2 • s w.1) = w.1
        rw [hQ.apply_smul hu, hsw, hc.apply_retraction i z' hz'U, hz']
      · show Ψ (g i w.2 • s w.1) = g i w.2 • σ i (Φ w.1)
        rw [hQ.map_smul _ hu, hsw, hQ.map_retraction h
          (show hol (Ψ z') ∈ U i from hQ.map_apply z' ▸ hz'U), ← hQ.map_apply, hz']
    rintro _ ⟨w, rfl⟩
    have h1 := mfderiv_comp_apply_of_eq (g := f) (f := Θ) (q z, Ψ z) hfd
      (hΘ.mdifferentiableAt (by simp)) hΘz w
    rw [hev.mfderiv_eq] at h1
    exact ⟨_, h1.symm⟩

/-! ### From the spaces to the quotients -/

variable (hQ' : IsGaugeQuotient IL I' Ω hol Ψ' q' Φ')
include hQ'

omit [I'.Boundaryless] [IsManifold I' ∞ N'] [FiniteDimensional ℝ EM'] [IsManifold J' ∞ M'] in
/-- **The descended map.** A smooth map over the moment maps that commutes with `Ω` induces a
smooth map of the quotients over the induced maps. -/
theorem exists_descendedMap {e : N → N'} (hq' : ContMDiff I' J' ∞ q')
    (he : ContMDiff I I' ∞ e) (heΨ : ∀ z, Ψ' (e z) = Ψ z)
    (hsmul : ∀ u ∈ Ω, ∀ z, e (u • z) = u • e z) :
    ∃ f : M → M', ContMDiff J J' ∞ f ∧ (∀ z, f (q z) = q' (e z)) ∧ ∀ m, Φ' (f m) = Φ m := by
  set p : M → N := surjInv hQ.isOpenQuotientMap.surjective
  have hp : ∀ m, q (p m) = m := surjInv_eq hQ.isOpenQuotientMap.surjective
  have hf : ∀ z, q' (e (p (q z))) = q' (e z) := fun z => by
    obtain ⟨u, hu, hz⟩ := (hQ.apply_eq_iff (p (q z)) z).1 (hp (q z))
    conv_rhs => rw [← hz, hsmul u hu, hQ'.apply_smul hu]
  refine ⟨fun m => q' (e (p m)), fun m => ?_, hf, fun m => ?_⟩
  · obtain ⟨i, hi⟩ := h.exists_mem (Φ m)
    obtain ⟨s, hs, hsq⟩ := hQ.exists_section h hq hd i
    have hc := hQ.isRetractionCover h
    refine (((hq'.comp he) _).comp m
      (hs.contMDiffAt ((hc.isOpen i).mem_nhds hi))).congr_of_eventuallyEq ?_
    filter_upwards [(hc.isOpen i).mem_nhds hi] with y hy
    obtain ⟨z, rfl⟩ := hQ.isOpenQuotientMap.surjective y
    show q' (e (p (q z))) = q' (e (s (q z)))
    rw [hsq z hy, ← hf ((g i (Ψ z))⁻¹ • z), hc.apply_retraction i z hy]
  · rw [hQ'.map_apply, heΨ, ← hQ.map_apply, hp]

variable (hq' : ContMDiff I' J' ∞ q') (hd' : ∀ z, Surjective (mfderiv I' J' q' z))
include hq' hd'

/-- **The descended diffeomorphism.** A diffeomorphism over the moment maps that commutes with
`Ω` induces a diffeomorphism of the quotients over the induced maps. -/
theorem exists_descendedDiffeomorph (e : N ≃ₘ⟮I, I'⟯ N') (heΨ : ∀ z, Ψ' (e z) = Ψ z)
    (hsmul : ∀ u ∈ Ω, ∀ z, e (u • z) = u • e z) :
    ∃ f : M ≃ₘ⟮J, J'⟯ M', (∀ z, f (q z) = q' (e z)) ∧ ∀ m, Φ' (f m) = Φ m := by
  obtain ⟨f, hf, hfq, hfΦ⟩ := hQ.exists_descendedMap h hq hd hQ' hq' e.contMDiff heΨ hsmul
  obtain ⟨f', hf', hf'q, -⟩ := hQ'.exists_descendedMap h hq' hd' hQ hq e.symm.contMDiff
    (fun z => by rw [← heΨ, e.apply_symm_apply]) fun u hu z => e.injective (show
      e (e.symm (u • z)) = e (u • e.symm z) by
      rw [hsmul u hu, e.apply_symm_apply, e.apply_symm_apply])
  refine ⟨⟨⟨f, f', fun m => ?_, fun m => ?_⟩, hf, hf'⟩, hfq, hfΦ⟩
  · obtain ⟨z, rfl⟩ := hQ.isOpenQuotientMap.surjective m
    rw [hfq, hf'q, e.symm_apply_apply]
  · obtain ⟨z, rfl⟩ := hQ'.isOpenQuotientMap.surjective m
    rw [hf'q, hfq, e.apply_symm_apply]

/-! ### From the quotients to the spaces -/

omit [I.Boundaryless] [IsManifold I ∞ N] [FiniteDimensional ℝ EM] [IsManifold J ∞ M] hd in
/-- **The lifted map.** A smooth map of the quotients over the induced maps has exactly one lift
over the moment maps; it is smooth, and commutes with every element of `L` that commutes with the
moment maps and is compatible with the map. -/
theorem exists_liftedMap {f : M → M'} (hf : ContMDiff J J' ∞ f) (hfΦ : ∀ m, Φ' (f m) = Φ m) :
    ∃ e : N → N', ContMDiff I I' ∞ e ∧ (∀ z, q' (e z) = f (q z)) ∧ (∀ z, Ψ' (e z) = Ψ z) ∧
      (∀ e₂ : N → N', (∀ z, q' (e₂ z) = f (q z)) → (∀ z, Ψ' (e₂ z) = Ψ z) → e₂ = e) ∧
      ∀ u : L, (∀ z : N, Ψ (u • z) = u • Ψ z) → (∀ z : N', Ψ' (u • z) = u • Ψ' z) →
        (∀ z z', q' z' = f (q z) → q' (u • z') = f (q (u • z))) →
        ∀ z, e (u • z) = u • e z := by
  have hmem : ∀ z, ∃ z', (q' z', Ψ' z') = (f (q z), Ψ z) := fun z => by
    have h1 : (f (q z), Ψ z) ∈ fibreProduct Φ' hol := (hfΦ (q z)).trans (hQ.map_apply z)
    rw [← hQ'.range_prodMap h] at h1
    exact h1
  choose e he using hmem
  have heq : ∀ z, q' (e z) = f (q z) := fun z => congrArg Prod.fst (he z)
  have heΨ : ∀ z, Ψ' (e z) = Ψ z := fun z => congrArg Prod.snd (he z)
  refine ⟨e, fun z => ?_, heq, heΨ, fun e₂ h₁ h₂ => funext fun z => ?_,
    fun u hu hu' huf z => ?_⟩
  · exact hQ'.contMDiffAt_of_comp h hq' hd' (((hf.comp hq) z).congr_of_eventuallyEq
      (Eventually.of_forall heq)) ((hQ.contMDiff z).congr_of_eventuallyEq
      (Eventually.of_forall heΨ))
  · exact hQ'.injective_prodMap h (Prod.ext ((h₁ z).trans (heq z).symm)
      ((h₂ z).trans (heΨ z).symm))
  · exact hQ'.injective_prodMap h (Prod.ext ((heq _).trans (huf z (e z) (heq z)).symm)
      ((heΨ _).trans ((hu z).trans (((congrArg (u • ·) (heΨ z))).symm.trans (hu' _).symm))))

/-- **The lifted diffeomorphism.** A diffeomorphism of the quotients over the induced maps has
exactly one lift to a diffeomorphism over the moment maps, and it commutes with `L` when the
moment maps do and the diffeomorphism is compatible with the action. -/
theorem exists_liftedDiffeomorph (f : M ≃ₘ⟮J, J'⟯ M') (hfΦ : ∀ m, Φ' (f m) = Φ m)
    (hΨ : ∀ (u : L) (z : N), Ψ (u • z) = u • Ψ z) (hΨ' : ∀ (u : L) (z : N'), Ψ' (u • z) = u • Ψ' z)
    (hfL : ∀ (u : L) z z', q' z' = f (q z) → q' (u • z') = f (q (u • z))) :
    ∃ e : N ≃ₘ⟮I, I'⟯ N', (∀ z, q' (e z) = f (q z)) ∧ (∀ z, Ψ' (e z) = Ψ z) ∧
      (∀ (u : L) z, e (u • z) = u • e z) ∧
      ∀ e₂ : N → N', (∀ z, q' (e₂ z) = f (q z)) → (∀ z, Ψ' (e₂ z) = Ψ z) → e₂ = e := by
  obtain ⟨e, he, heq, heΨ, huniq, hsmul⟩ := hQ.exists_liftedMap h hq hQ' hq' hd' f.contMDiff hfΦ
  have hfΦ' : ∀ m, Φ (f.symm m) = Φ' m := fun m => by rw [← hfΦ, f.apply_symm_apply]
  obtain ⟨e', he', he'q, he'Ψ, -, -⟩ := hQ'.exists_liftedMap h hq' hQ hq hd f.symm.contMDiff hfΦ'
  refine ⟨⟨⟨e, e', fun z => hQ.injective_prodMap h (Prod.ext ?_ ?_),
    fun z => hQ'.injective_prodMap h (Prod.ext ?_ ?_)⟩, he, he'⟩, heq, heΨ,
    fun u z => hsmul u (hΨ u) (hΨ' u) (hfL u) z, huniq⟩
  · show q (e' (e z)) = q z
    rw [he'q, heq, f.symm_apply_apply]
  · show Ψ (e' (e z)) = Ψ z
    rw [he'Ψ, heΨ]
  · show q' (e (e' z)) = q' z
    rw [heq, he'q, f.apply_symm_apply]
  · show Ψ' (e (e' z)) = Ψ' z
    rw [heΨ, he'Ψ]

end IsGaugeQuotient

end Manifold
