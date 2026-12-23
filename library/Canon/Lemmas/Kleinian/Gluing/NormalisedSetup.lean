/-
The setting of the gluing map of orientation-preserving gluing data.
-/
import Canon.Lemmas.Kleinian.Gluing.DiscCharts
import Canon.Lemmas.Kleinian.Gluing.GlueMaps
import Canon.Lemmas.Kleinian.Gluing.ProjectiveGroup
import Canon.Lemmas.Kleinian.Gluing.Normalisation
import Canon.Lemmas.Kleinian.Gluing.SymmetricSolution
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The normalised setting of gluing data

Gluing homeomorphisms of valid atoroidal data whose groups preserve the orientation give a setting
of the gluing map: a matrix `n i` moves three points of the rest of the sphere of a group to `0`,
`1`, `∞` and a matrix `m j` three points of the boundary of a disc, paired discs having points
paired by their homeomorphism, which so becomes a normalised quasiconformal map of the plane.
For data with reversing elements the homeomorphisms come from the original data, so that they keep
their symmetry.

## Main results

* `Kleinian.Gluing.GluingData.IsValid.exists_normalisation`: the setting for given homeomorphisms.
* `Kleinian.Gluing.GluingData.IsValid.exists_orientedSetting`: the setting of any data.
-/

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller
open Kleinian.Uniformisation (upperSphere)
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.Gluing

namespace GluingData

variable {I J : Type*} {𝒢 : GluingData I J}

/-- A disc lies in the union of the translates. -/
theorem mem_domain_of_mem {j : J} {x : OnePoint ℂ} (hx : x ∈ 𝒢.U j) :
    x ∈ 𝒢.domain (𝒢.piece j) := by
  simp only [domain, mem_iUnion]
  exact ⟨j, rfl, 1, one_mem _, x, hx, sphereMap_one x⟩

/-- The rest of the sphere of a group in a normalisation is null. -/
theorem IsValid.null_normalised (hv : 𝒢.IsValid) (i : I) (n : SL(2, ℂ)) :
    volume (((↑) : ℂ → OnePoint ℂ) ⁻¹' (moebiusAtInfinity n⁻¹ ⁻¹' (𝒢.domain i)ᶜ)) = 0 := by
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_comp_moebiusMap n⁻¹ (measure_eq_zero_iff_ae_notMem.1 (hv.null i)),
    ae_denom_ne_zero n⁻¹] with z hz hd hzf
  exact hz (by rwa [mem_preimage, mem_preimage, moebiusAtInfinity_coe_of_ne hd] at hzf)

/-- **The normalised setting.**  Gluing homeomorphisms of valid atoroidal data whose groups
preserve the orientation become, in suitable normalisations, the gluing maps of a valid setting
with discrete groups and quasidiscs. -/
theorem IsValid.exists_normalisation (hv : 𝒢.IsValid) (hat : 𝒢.IsAtoroidal)
    (hop : ∀ i, 𝒢.G i ≤ orientationPreserving) (Φ : J → OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hqc : ∀ j, IsSphereQuasiconformal (Φ j))
    (himg : ∀ j, Φ j '' 𝒢.U j = (closure (𝒢.U (𝒢.τ j)))ᶜ)
    (hsymm : ∀ j, Φ (𝒢.τ j) = (Φ j).symm)
    (hequiv : ∀ j h h', h ∈ 𝒢.stab j → h' ∈ 𝒢.stab (𝒢.τ j) → 𝒢.Carries j h h' →
      ∀ x, Φ j (sphereMap h x) = sphereMap h' (Φ j x)) :
    ∃ (S : Setup I J) (n : I → SL(2, ℂ)), S.IsValid ∧
      (∀ i, DiscreteTopology (S.frame i).group) ∧ (∀ j, Nonempty (QuasidiscChart (S.disc j))) ∧
      S.IsNormalisation 𝒢 n Φ := by
  classical
  have hfrΦ : ∀ j, ∀ x ∈ frontier (𝒢.U j), Φ j x ∈ frontier (𝒢.U (𝒢.τ j)) := fun j x hx => by
    have h := mem_image_of_mem (Φ j) hx
    rw [(Φ j).image_frontier, (himg j), frontier_compl] at h
    exact frontier_closure_subset h
  -- paired triples of boundary points
  choose a b c ha hb hc hab hac hbc using fun j => (hv.isJordanDisc j).exists_three_mem_frontier
  set q : J → (OnePoint ℂ → OnePoint ℂ) × J := fun j =>
    if WellOrderingRel j (𝒢.τ j) then (id, j) else (Φ (𝒢.τ j), 𝒢.τ j)
  have hq : ∀ (p : J → OnePoint ℂ), ∀ j,
      (q (𝒢.τ j)).1 (p (q (𝒢.τ j)).2) = Φ j ((q j).1 (p (q j).2)) := fun p j => by
    rcases trichotomous_of WellOrderingRel j (𝒢.τ j) with h | h | h
    · have h' : ¬WellOrderingRel (𝒢.τ j) j := asymm_of WellOrderingRel h
      simp only [q, hv.τ_τ, if_pos h, if_neg h', id_eq]
    · exact absurd h.symm (hv.τ_ne j)
    · have h' : ¬WellOrderingRel j (𝒢.τ j) := asymm_of WellOrderingRel h
      simp only [q, hv.τ_τ, if_pos h, if_neg h', id_eq]
      rw [(hsymm j), Homeomorph.apply_symm_apply]
  have hqfr : ∀ (p : J → OnePoint ℂ), (∀ j, p j ∈ frontier (𝒢.U j)) → ∀ j,
      (q j).1 (p (q j).2) ∈ frontier (𝒢.U j) := fun p hp j => by
    simp only [q]
    split_ifs
    · exact hp j
    · simpa only [hv.τ_τ] using hfrΦ _ _ (hp (𝒢.τ j))
  have hqi : ∀ j, Injective (q j).1 := fun j => by
    simp only [q]
    split_ifs
    exacts [injective_id, (Φ _).injective]
  choose m hm0 hm1 hmi using fun j => exists_moebiusAtInfinity_three ((hqi j).ne (hab (q j).2))
    ((hqi j).ne (hac (q j).2)) ((hqi j).ne (hbc (q j).2))
  choose a' b' c' ha' hb' hc' hab' hac' hbc' using fun i => hv.exists_three_mem_compl_domain i
  choose n hn0 hn1 hni using fun i => exists_moebiusAtInfinity_three (hab' i) (hac' i) (hbc' i)
  have hinv : ∀ (g : SL(2, ℂ)) {x y}, moebiusAtInfinity g x = y →
      moebiusAtInfinity g⁻¹ y = x := fun g x y h => by rw [← h, moebiusAtInfinity_inv_apply]
  have hcancel : ∀ (g : SL(2, ℂ)) x, moebiusAtInfinity g (moebiusAtInfinity g⁻¹ x) = x :=
    fun g x => by rw [← moebiusAtInfinity_mul, mul_inv_cancel, moebiusAtInfinity_one]
  -- the maps in the normalisations
  have hR : ∀ j, ∃ R : ℂ ≃ₜ ℂ, (∃ d, 0 ≤ d ∧ IsNormalisedQC (Real.tanh d) R) ∧
      ∀ x, R.onePointCongr x =
        moebiusAtInfinity (m (𝒢.τ j)) (Φ j (moebiusAtInfinity (m j)⁻¹ x)) := by
    intro j
    obtain ⟨k, R, h₀, h₁, hk, hR⟩ :=
      (((isSphereQuasiconformal_moebiusHomeomorph (m j)⁻¹).trans (hqc j)).trans
        (isSphereQuasiconformal_moebiusHomeomorph (m (𝒢.τ j)))).exists_isNormalisedQC
        (by simp only [Homeomorph.trans_apply, moebiusHomeomorph_apply, hinv _ (hm0 j), ← hq a j,
          hm0])
        (by simp only [Homeomorph.trans_apply, moebiusHomeomorph_apply, hinv _ (hm1 j), ← hq b j,
          hm1])
        (by simp only [Homeomorph.trans_apply, moebiusHomeomorph_apply, hinv _ (hmi j), ← hq c j,
          hmi])
    exact ⟨R, ⟨Real.artanh k, Real.artanh_nonneg h₀,
      by rwa [Real.tanh_artanh ⟨by linarith, h₁⟩]⟩, fun x => (congrArg (fun e => e x) hR).symm⟩
  choose R hRb hRe using hR
  have hRm : ∀ j x, (R j).onePointCongr (moebiusAtInfinity (m j) x) =
      moebiusAtInfinity (m (𝒢.τ j)) (Φ j x) := fun j x => by
    rw [hRe, moebiusAtInfinity_inv_apply]
  have hconj : ∀ j (A A' : SL(2, ℂ)), moebius A ∈ 𝒢.stab j → moebius A' ∈ 𝒢.stab (𝒢.τ j) →
      𝒢.Carries j (moebius A) (moebius A') →
        Conjugates (R j)
          ((m j * A * (m j)⁻¹ : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
          ((m (𝒢.τ j) * A' * (m (𝒢.τ j))⁻¹ : SL(2, ℂ)) :
            Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := fun j A A' hA hA' hAA' x => by
    have e := hequiv j _ _ hA hA' hAA' (moebiusAtInfinity (m j)⁻¹ x)
    rw [sphereMap_moebius, sphereMap_moebius] at e
    simp only [sphereMoebius_mk, moebiusAtInfinity_mul, hRm, e, hRe, moebiusAtInfinity_inv_apply]
  have hcar : ∀ j (A : SL(2, ℂ)), moebius A ∈ 𝒢.stab j → ∃ A' : SL(2, ℂ),
      moebius A' ∈ 𝒢.stab (𝒢.τ j) ∧ 𝒢.Carries j (moebius A) (moebius A') := fun j A hA => by
    obtain ⟨g, hg, hgc⟩ := hv.exists_carries j _ hA
    obtain ⟨A', rfl⟩ := hop _ hg.1
    exact ⟨A', hg, hgc⟩
  have hB : ∀ i (A : SL(2, ℂ)), moebius A ∈ 𝒢.G i →
      MapsTo (moebiusAtInfinity A) (𝒢.domain i)ᶜ (𝒢.domain i)ᶜ := fun i A hA x hx => by
    simpa only [sphereMap_moebius] using sphereMap_mem_compl_domain hA hx
  -- the setting
  let frame : I → Frame := fun i => frameOf (𝒢.G i) (𝒢.domain i)ᶜ (n i) (hB i)
    (by rw [hinv _ (hn0 i)]; exact ha' i) (by rw [hinv _ (hn1 i)]; exact hb' i)
    (by rw [hinv _ (hni i)]; exact hc' i)
  let side : J → Frame := fun j => frameOf (𝒢.G (𝒢.piece j)) (𝒢.domain (𝒢.piece j))ᶜ (m j)
    (hB _) (by rw [hinv _ (hm0 j)]; exact hv.frontier_subset j (hqfr a ha j))
    (by rw [hinv _ (hm1 j)]; exact hv.frontier_subset j (hqfr b hb j))
    (by rw [hinv _ (hmi j)]; exact hv.frontier_subset j (hqfr c hc j))
  let glued : J → Frame := fun j => frameOf (𝒢.stab j)
    (Φ j ⁻¹' (𝒢.domain (𝒢.piece (𝒢.τ j)))ᶜ) (m j)
    (fun A hA x hx => by
      obtain ⟨A', hA', hAA'⟩ := hcar j A hA
      rw [mem_preimage, ← sphereMap_moebius, hequiv j _ _ hA hA' hAA' x, sphereMap_moebius]
      exact hB _ A' hA'.1 hx)
    (by rw [hinv _ (hm0 j)]; exact hv.frontier_subset _ (hfrΦ j _ (hqfr a ha j)))
    (by rw [hinv _ (hm1 j)]; exact hv.frontier_subset _ (hfrΦ j _ (hqfr b hb j)))
    (by rw [hinv _ (hmi j)]; exact hv.frontier_subset _ (hfrΦ j _ (hqfr c hc j)))
  let S : Setup I J :=
    { frame := frame, piece := 𝒢.piece, τ := 𝒢.τ
      chart := fun j => ((m j * (n (𝒢.piece j))⁻¹ : SL(2, ℂ)) :
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
      side := side, glued := glued
      disc := fun j => ((↑) : ℂ → OnePoint ℂ) ⁻¹' (moebiusAtInfinity (m j) '' 𝒢.U j)
      glue := R }
  -- the discs in the plane
  have hmem : ∀ j (z : ℂ), z ∈ S.disc j ↔
      moebiusAtInfinity (m j)⁻¹ (z : OnePoint ℂ) ∈ 𝒢.U j := fun j z => by
    refine ⟨fun ⟨y, hy, e⟩ => by rwa [← e, moebiusAtInfinity_inv_apply], fun h =>
      ⟨_, h, hcancel _ _⟩⟩
  have hmem' : ∀ j, S.disc j = ((↑) : ℂ → OnePoint ℂ) ⁻¹'
      ((moebiusHomeomorph (m j)⁻¹) ⁻¹' 𝒢.U j) := fun j => ext fun z => hmem j z
  have hemb := OnePoint.isOpenEmbedding_coe (X := ℂ)
  have hclo : ∀ j, closure (S.disc j) = ((↑) : ℂ → OnePoint ℂ) ⁻¹'
      ((moebiusHomeomorph (m j)⁻¹) ⁻¹' closure (𝒢.U j)) := fun j => by
    rw [hmem', ← hemb.isOpenMap.preimage_closure_eq_closure_preimage hemb.continuous,
      (moebiusHomeomorph _).preimage_closure]
  have hfro : ∀ j, ∀ z ∈ frontier (S.disc j),
      moebiusAtInfinity (m j)⁻¹ (z : OnePoint ℂ) ∈ frontier (𝒢.U j) := fun j z hz => by
    rw [hmem', ← hemb.isOpenMap.preimage_frontier_eq_frontier_preimage hemb.continuous,
      ← (moebiusHomeomorph _).preimage_frontier] at hz
    exact hz
  have hinfty : ∀ j, moebiusAtInfinity (m j)⁻¹ ∞ ∈ frontier (𝒢.U j) := fun j => by
    rw [hinv _ (hmi j)]
    exact hqfr c hc j
  have hcoe : ∀ (j : J) (T : Set (OnePoint ℂ)), moebiusAtInfinity (m j)⁻¹ ∞ ∉ T →
      ((↑) '' (((↑) : ℂ → OnePoint ℂ) ⁻¹' ((moebiusHomeomorph (m j)⁻¹) ⁻¹' T))) =
        moebiusAtInfinity (m j) '' T := fun j T hT => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨moebiusAtInfinity (m j)⁻¹ (z : OnePoint ℂ), hz, hcancel _ _⟩
    · rintro _ ⟨y, hy, rfl⟩
      have hne : moebiusAtInfinity (m j) y ≠ ∞ := fun e => hT (by rwa [hinv _ e])
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 hne
      exact ⟨z, show moebiusAtInfinity (m j)⁻¹ (z : OnePoint ℂ) ∈ T by
        rwa [hz, moebiusAtInfinity_inv_apply], hz⟩
  have hdisc : ∀ j, ((↑) '' S.disc j : Set (OnePoint ℂ)) = moebiusAtInfinity (m j) '' 𝒢.U j :=
    fun j => by
      rw [hmem', hcoe]
      have h := hinfty j
      rw [(hv.isJordanDisc j).isOpen.frontier_eq] at h
      exact h.2
  have htr : ∀ {j A u}, u ∈ S.translate j
      ((n (𝒢.piece j) * A * (n (𝒢.piece j))⁻¹ : SL(2, ℂ)) :
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ↔
      moebiusAtInfinity A (moebiusAtInfinity (n (𝒢.piece j))⁻¹ u) ∈ 𝒢.U j := by
    intro j A u
    simp only [Setup.translate, mem_preimage, S]
    change sphereMoebius _ u ∈ ((↑) '' S.disc j : Set (OnePoint ℂ)) ↔ _
    rw [hdisc, ← QuotientGroup.mk_mul, sphereMoebius_mk,
      show m j * (n (𝒢.piece j))⁻¹ * (n (𝒢.piece j) * A * (n (𝒢.piece j))⁻¹) =
        m j * (A * (n (𝒢.piece j))⁻¹) by group, moebiusAtInfinity_mul, moebiusAtInfinity_mul]
    exact (moebiusHomeomorph (m j)).injective.mem_set_image
  have hRimg : ∀ j z, ((R j z : ℂ) : OnePoint ℂ) =
      moebiusAtInfinity (m (𝒢.τ j)) (Φ j (moebiusAtInfinity (m j)⁻¹ (z : OnePoint ℂ))) :=
    fun j z => by rw [← onePointCongr_coe, hRe]
  refine ⟨S, n, ?_, fun i => discreteTopology_projectiveGroup (hv.discrete i), fun j =>
    nonempty_quasidiscChart_of_hasFiniteArea (hv.discrete (𝒢.piece j)) (hv.isJordanDisc j)
      (hv.finiteArea j) (m j) (hdisc j).symm,
    ⟨fun y => rfl, fun y => rfl, fun i g => mk_mem_projectiveGroup, fun i u => ?_, fun y => ?_,
      fun y u => ?_⟩⟩
  rotate_left
  · change moebiusAtInfinity (n i)⁻¹ (moebiusAtInfinity (n i) u) ∈ (𝒢.domain i)ᶜ ↔ _
    rw [moebiusAtInfinity_inv_apply]
  · rw [hdisc]
    exact image_congr fun u _ => by
      rw [sphereMoebius_mk, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply]
  · change (R y).onePointCongr _ = _
    simp only [S, sphereMoebius_mk, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply, hRm]
  exact
    { countable := fun i => countable_projectiveGroup (hv.discrete i)
      null := fun i => hv.null_normalised i (n i)
      carries := fun j =>
        ⟨fun a => conj_mem_projectiveGroup (n (𝒢.piece j)) a, fun u => by
          change moebiusAtInfinity (m j)⁻¹ (sphereMoebius ((m j * (n (𝒢.piece j))⁻¹ : SL(2, ℂ)) :
            Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) u) ∈ (𝒢.domain (𝒢.piece j))ᶜ ↔
              moebiusAtInfinity (n (𝒢.piece j))⁻¹ u ∈ (𝒢.domain (𝒢.piece j))ᶜ
          rw [sphereMoebius_mk, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply]⟩
      pulls := fun j =>
        { exists_bound := hRb j
          exists_conjugates := fun b hb => by
            obtain ⟨A, hA, rfl⟩ := exists_of_mem_projectiveGroup hb
            obtain ⟨A', hA', hAA'⟩ := hcar j A hA
            exact ⟨_, mk_mem_projectiveGroup.2 hA'.1, hconj j A A' hA hA' hAA'⟩
          mapsTo := fun x hx => by
            change moebiusAtInfinity (m (𝒢.τ j))⁻¹ ((R j).onePointCongr x) ∈
              (𝒢.domain (𝒢.piece (𝒢.τ j)))ᶜ
            rw [hRe, moebiusAtInfinity_inv_apply]
            exact hx }
      glued_le := fun j => projectiveGroup_mono inf_le_left
      isOpen := fun j => by
        rw [hmem']
        exact ((hv.isJordanDisc j).isOpen.preimage (moebiusHomeomorph _).continuous).preimage
          hemb.continuous
      isPreconnected := fun j => hemb.isInducing.isPreconnected_image.1 <| by
        rw [hdisc]
        exact (hv.isJordanDisc j).isConnected.isPreconnected.image _
          (moebiusHomeomorph (m j)).continuous.continuousOn
      isPreconnected_exterior := fun j => hemb.isInducing.isPreconnected_image.1 <| by
        rw [hclo, ← preimage_compl, ← preimage_compl,
          hcoe j _ (not_not.2 (frontier_subset_closure (hinfty j)) :
            moebiusAtInfinity (m j)⁻¹ ∞ ∉ (closure (𝒢.U j))ᶜ)]
        exact (hv.isJordanDisc j).isPreconnected_exterior.image _
          (moebiusHomeomorph (m j)).continuous.continuousOn
      interior_closure := fun j => by
        rw [hclo, ← hemb.isOpenMap.preimage_interior_eq_interior_preimage hemb.continuous,
          ← (moebiusHomeomorph _).preimage_interior, (hv.isJordanDisc j).interior_closure.1,
          hmem']
      notMem_boundary := fun j z hz h => h (mem_domain_of_mem ((hmem j z).1 hz))
      frontier_subset_side := fun j z hz => hv.frontier_subset j (hfro j z hz)
      frontier_subset := fun j z hz => hv.frontier_subset _ (hfrΦ j _ (hfro j z hz))
      exists_mem := fun j => by
        obtain ⟨x, hx, hxc⟩ := hv.exists_notMem_closure hat (𝒢.τ j)
        obtain ⟨y, hy, rfl⟩ : x ∈ Φ j '' 𝒢.U j := (himg j).symm ▸ hxc
        obtain ⟨z, hz, hzy⟩ : moebiusAtInfinity (m j) y ∈ ((↑) '' S.disc j : Set (OnePoint ℂ)) :=
          hdisc j ▸ mem_image_of_mem _ hy
        refine ⟨z, hz, ?_⟩
        change Φ j (moebiusAtInfinity (m j)⁻¹ (z : OnePoint ℂ)) ∈
          (𝒢.domain (𝒢.piece (𝒢.τ j)))ᶜ
        rwa [hzy, moebiusAtInfinity_inv_apply]
      mapsTo := fun j a ha x hx => by
        obtain ⟨A, hA, rfl⟩ := exists_of_mem_projectiveGroup ha
        rw [hdisc] at hx ⊢
        obtain ⟨y, hy, rfl⟩ := hx
        beta_reduce
        rw [sphereMoebius_mk, moebiusAtInfinity_mul, moebiusAtInfinity_mul,
          moebiusAtInfinity_inv_apply]
        refine mem_image_of_mem _ (mem_setStabiliser.1 hA.2 ▸ ?_)
        exact ⟨y, hy, sphereMap_moebius A y⟩
      precise := fun j k hjk g hg ⟨u, hu1, hu2⟩ => by
        obtain ⟨A, hA, rfl⟩ := exists_of_mem_projectiveGroup hg
        have hp : 𝒢.piece j = 𝒢.piece k := hjk
        have h1 : moebiusAtInfinity (n (𝒢.piece j))⁻¹ u ∈ 𝒢.U j := by
          have h := (htr (A := 1)).1 (by simpa using hu1)
          rwa [moebiusAtInfinity_one] at h
        have h2 := (htr (j := k) (A := A) (u := u)).1 (by rwa [← hp])
        rw [← hp] at h2
        obtain ⟨rfl, hst⟩ := hv.precise j k hp (moebius A) hA
          ⟨_, ⟨_, h1, rfl⟩, by rwa [sphereMap_moebius]⟩
        refine ⟨rfl, ?_⟩
        show ((m j * (n (𝒢.piece j))⁻¹ : SL(2, ℂ)) :
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) * _ * _ ∈ projectiveGroup (𝒢.stab j) (m j)
        rw [conj_mem_projectiveGroup]
        exact mk_mem_projectiveGroup.2 hst
      cover := fun i u hu => by
        have hy : moebiusAtInfinity (n i)⁻¹ u ∈ 𝒢.domain i := not_not.1 hu
        simp only [domain, mem_iUnion] at hy
        obtain ⟨j, rfl, g, hg, y, hyU, hy⟩ := hy
        obtain ⟨A, rfl⟩ := hop _ hg
        refine ⟨j, rfl, _, (mk_mem_projectiveGroup (A := A⁻¹)).2
          (by rw [map_inv]; exact inv_mem hg),
          htr.2 ?_⟩
        rwa [← hy, sphereMap_moebius, moebiusAtInfinity_inv_apply]
      τ_τ := hv.τ_τ
      image_disc := fun j => by
        show R j '' S.disc j = (closure (S.disc (𝒢.τ j)))ᶜ
        ext w
        rw [hclo, mem_compl_iff, mem_preimage, mem_preimage, moebiusHomeomorph_apply,
          ← mem_compl_iff, ← (himg j)]
        constructor
        · rintro ⟨z, hz, rfl⟩
          rw [hRimg, moebiusAtInfinity_inv_apply]
          exact mem_image_of_mem _ ((hmem j z).1 hz)
        · rintro ⟨y, hy, e⟩
          refine ⟨(R j).symm w, (hmem j _).2 ?_, (R j).apply_symm_apply w⟩
          have h := hRimg j ((R j).symm w)
          rw [(R j).apply_symm_apply] at h
          rw [h, moebiusAtInfinity_inv_apply] at e
          rwa [← (Φ j).injective e]
      glue_glue := fun j z _ => by
        refine OnePoint.coe_injective ?_
        show ((R j (R (𝒢.τ j) z) : ℂ) : OnePoint ℂ) = _
        rw [hRimg, hRimg, hv.τ_τ, moebiusAtInfinity_inv_apply, (hsymm j),
          Homeomorph.apply_symm_apply, hcancel] }

/-- Moving gluing homeomorphisms by isometries of equal parity keeps them quasiconformal. -/
theorem IsValid.isSphereQuasiconformal_orientedGlue (hv : 𝒢.IsValid)
    {Φ : J → OnePoint ℂ ≃ₜ OnePoint ℂ} (hΦ : ∀ j, IsSphereQuasiconformal (Φ j))
    (y : 𝒢.OrientedDiscs) : IsSphereQuasiconformal (𝒢.orientedGlue hv Φ y) := by
  have hpar : 𝒢.discMove ((𝒢.oriented hv).τ y) ∈ orientationPreserving ↔
      (𝒢.discMove y)⁻¹ ∈ orientationPreserving := by
    rw [inv_mem_iff, discMove_mem_iff, discMove_mem_iff, isLeft_τ]
  obtain ⟨A, hA | hA⟩ := exists_moebius_eq_or_eq_mul_reflection (𝒢.discMove y)⁻¹ <;>
    obtain ⟨B, hB | hB⟩ :=
      exists_moebius_eq_or_eq_mul_reflection (𝒢.discMove ((𝒢.oriented hv).τ y)) <;>
    rw [hA, hB] at hpar
  · convert ((isSphereQuasiconformal_moebiusHomeomorph A).trans (hΦ (𝒢.discBase y))).trans
      (isSphereQuasiconformal_moebiusHomeomorph B) using 1
    ext1 u
    simp [orientedGlue_apply, hA, hB, sphereMap_moebius, moebiusHomeomorph_apply]
  · exact absurd (hpar.2 ⟨A, rfl⟩) fun h => reflection_notMem_orientationPreserving
      ((orientationPreserving.mul_mem_cancel_left ⟨B, rfl⟩).1 h)
  · exact absurd (hpar.1 ⟨B, rfl⟩) fun h => reflection_notMem_orientationPreserving
      ((orientationPreserving.mul_mem_cancel_left ⟨A, rfl⟩).1 h)
  · convert ((isSphereQuasiconformal_moebiusHomeomorph A).trans
      (hΦ (𝒢.discBase y))).conj_conj.trans (isSphereQuasiconformal_moebiusHomeomorph B) using 1
    ext1 u
    simp [orientedGlue_apply, hA, hB, sphereMap_mul, sphereMap_moebius, moebiusHomeomorph_apply,
      sphereMap_reflection, conjSphere_eq_map]

/-- **The moved gluing maps intertwine** the stabilisers of the oriented data as the pairing maps
do, if the gluing maps do so for the original data. -/
theorem IsValid.orientedGlue_sphereMap (hv : 𝒢.IsValid) {Φ : J → OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hΦ : ∀ j h h', h ∈ 𝒢.stab j → h' ∈ 𝒢.stab (𝒢.τ j) → 𝒢.Carries j h h' →
      ∀ x, Φ j (sphereMap h x) = sphereMap h' (Φ j x))
    (y : 𝒢.OrientedDiscs) (h h' : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (hh : h ∈ (𝒢.oriented hv).stab y) (hh' : h' ∈ (𝒢.oriented hv).stab ((𝒢.oriented hv).τ y))
    (hc : (𝒢.oriented hv).Carries y h h') (x : OnePoint ℂ) :
    𝒢.orientedGlue hv Φ y (sphereMap h x) = sphereMap h' (𝒢.orientedGlue hv Φ y x) := by
  obtain ⟨hs, -⟩ := (mem_oriented_stab hv).1 hh
  obtain ⟨hs', -⟩ := (mem_oriented_stab hv).1 hh'
  rw [discBase_τ] at hs'
  have key := hΦ _ _ _ hs hs' ((oriented_carries hv).1 hc)
    (sphereMap (𝒢.discMove y)⁻¹ x)
  simp only [orientedGlue_apply, sphereMap_mul, sphereMap_apply_inv] at key ⊢
  rw [key, sphereMap_apply_inv]

/-- **The setting of data with reversing elements.**  Gluing maps of the original data, moved to
the oriented data, become the gluing maps of a valid setting. -/
theorem IsValid.exists_orientedSetting (hv : 𝒢.IsValid) (hat : 𝒢.IsAtoroidal) :
    ∃ Φ Θ : J → OnePoint ℂ ≃ₜ OnePoint ℂ, (∀ j, IsSphereQuasiconformal (Φ j) ∧
      Φ j '' 𝒢.U j = (closure (𝒢.U (𝒢.τ j)))ᶜ ∧ Φ (𝒢.τ j) = (Φ j).symm ∧
      EqOn (Θ j) (𝒢.f j) (𝒢.U j) ∧ EqOn (Φ j) (Θ j) (frontier (𝒢.U j)) ∧
      ∀ h h', h ∈ 𝒢.stab j → h' ∈ 𝒢.stab (𝒢.τ j) → 𝒢.Carries j h h' →
        ∀ x, Φ j (sphereMap h x) = sphereMap h' (Φ j x)) ∧
      ∃ (S : Setup 𝒢.OrientedPieces 𝒢.OrientedDiscs) (n : 𝒢.OrientedPieces → SL(2, ℂ)),
        S.IsValid ∧ (∀ x, DiscreteTopology (S.frame x).group) ∧
        (∀ y, Nonempty (QuasidiscChart (S.disc y))) ∧
        S.IsNormalisation (𝒢.oriented hv) n (𝒢.orientedGlue hv Φ) := by
  obtain ⟨Ψ, hΨ⟩ := hv.exists_discCharts
  obtain ⟨Φ, Θ, hΦ⟩ := hv.exists_glueMaps Ψ (fun j => (hΨ j).1) (fun j => (hΨ j).2.1)
    fun j => (hΨ j).2.2
  refine ⟨Φ, Θ, hΦ, hv.oriented.exists_normalisation (hat.oriented hv)
    (fun x g hg => ((mem_oriented_G hv).1 hg).2) _
    (hv.isSphereQuasiconformal_orientedGlue fun j => (hΦ j).1) (fun y => ?_) (fun y => ?_)
    fun y h h' hh hh' hc x => ?_⟩
  · show _ '' (sphereHomeomorph (𝒢.discMove y) '' 𝒢.U (𝒢.discBase y)) =
      (closure (sphereHomeomorph (𝒢.discMove ((𝒢.oriented hv).τ y)) ''
        𝒢.U (𝒢.discBase ((𝒢.oriented hv).τ y))))ᶜ
    rw [← (sphereHomeomorph _).image_closure, discBase_τ,
      ← image_compl_eq (sphereHomeomorph _).bijective, ← (hΦ _).2.1, image_image, image_image]
    exact image_congr fun u _ => by
      rw [orientedGlue_apply]
      exact congrArg (fun v => sphereMap _ (Φ _ v)) (sphereMap_inv_apply _ u)
  · refine Homeomorph.ext fun u => ((𝒢.orientedGlue hv Φ y)).injective ?_
    rw [Homeomorph.apply_symm_apply, orientedGlue_apply, orientedGlue_apply, hv.oriented.τ_τ,
      sphereMap_inv_apply, discBase_τ, (hΦ _).2.2.1, Homeomorph.apply_symm_apply,
      sphereMap_apply_inv]
  · exact hv.orientedGlue_sphereMap (fun j => (hΦ j).2.2.2.2.2) y h h' hh hh' hc x

end GluingData

end Kleinian.Gluing
