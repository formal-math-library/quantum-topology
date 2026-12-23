/-
A disk that is moved along the strands which pierce it.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.DrawnStack
import Canon.Lemmas.Kirby.EmbeddedTangle.HalfPlanes
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Canon.Lemmas.Tangle.BoardInvariance

/-!
# Shifts along a tube

A tube is a part of space in which, up to a change of coordinates, a tangle consists of parallel
strands.  A disk across the tube is moved along it by an isotopy of the box that carries the tangle
to itself.

## Main definitions and results

* `Kirby.IsTube`: tubes.
* `Kirby.IsTube.exists_shift`: the shift along a tube.
* `Kirby.IsTube.isIsotopic`: Kirby tangles that differ by such a shift of one disk are isotopic.
-/

open Filter Function Metric Set TangleB Manifold
open scoped ContDiff Interval Topology

noncomputable section

namespace Kirby

variable {a c : ℕ} {T : FramedTangleB a c} {H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- In the coordinates `B` on the open set `O`, the set `S` consists of the lines through the finite
set `P` in the first direction, and the last direction is that of the blackboard framing there. -/
structure IsTube (S : Set (ℝ × ℝ × ℝ)) (B : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (O : Set (ℝ × ℝ × ℝ))
    (P : Set (ℝ × ℝ)) : Prop where
  isOpen : IsOpen O
  contDiffOn : ContDiffOn ℝ ∞ B O
  injOn : InjOn B O
  bijective_fderiv : ∀ q ∈ O, Bijective (fderiv ℝ B q)
  finite : P.Finite
  mem_iff : ∀ q ∈ O, B q ∈ S ↔ q.2 ∈ P
  fderiv_apply : ∀ q ∈ O, q.2 ∈ P → fderiv ℝ B q (0, 0, -1) = (0, -1, 0)

namespace IsTube

variable {B : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {O : Set (ℝ × ℝ × ℝ)} {P : Set (ℝ × ℝ)}

/-- A curve in the set runs along the lines of a tube. -/
theorem exists_deriv_eq_smul {S : Set (ℝ × ℝ × ℝ)} (h : IsTube S B O P) {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ γ) {t : ℝ} (hS : ∀ᶠ s in 𝓝 t, γ s ∈ S) {q : ℝ × ℝ × ℝ} (hq : q ∈ O)
    (e : γ t = B q) : ∃ k : ℝ, deriv γ t = k • fderiv ℝ B q (1, 0) := by
  obtain ⟨hopen, hinv⟩ :=
    contDiffOn_invFunOn_of_bijective_fderiv h.isOpen h.contDiffOn h.injOn h.bijective_fderiv
  have hmem : γ t ∈ B '' O := e ▸ mem_image_of_mem B hq
  let δ : ℝ → ℝ × ℝ × ℝ := fun s => invFunOn B O (γ s)
  have hδ : ContDiffAt ℝ ∞ δ t := (hinv.contDiffAt (hopen.mem_nhds hmem)).comp t hγ.contDiffAt
  have hδt : δ t = q := h.injOn (invFunOn_mem hmem) hq ((invFunOn_eq hmem).trans e)
  have hnear : ∀ᶠ s in 𝓝 t, γ s ∈ B '' O :=
    hγ.continuous.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)
  have hB : ∀ᶠ s in 𝓝 t, B (δ s) = γ s := hnear.mono fun s hs => invFunOn_eq hs
  -- the second coordinate is constant
  have hc : ∀ᶠ s in 𝓝 t, (δ s).2 = q.2 := by
    have h1 : ∀ᶠ s in 𝓝 t, (δ s).2 ∈ P := by
      filter_upwards [hnear, hB, hS] with s h1 h2 h3
      exact (h.mem_iff _ (invFunOn_mem h1)).1 (h2.symm ▸ h3)
    have h2 : ∀ᶠ s in 𝓝 t, (δ s).2 ∉ P \ {q.2} :=
      (continuous_snd.continuousAt.comp hδ.continuousAt).preimage_mem_nhds
        ((h.finite.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h3 => h3.2 (by
          simp [hδt]))
    filter_upwards [h1, h2] with s h1 h2
    exact not_not.1 fun h3 => h2 ⟨h1, h3⟩
  have hd : HasDerivAt δ (deriv (fun s => (δ s).1) t, 0) t := by
    have h1 : HasDerivAt δ (deriv δ t) t := (hδ.differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt (fun s => (δ s).2) 0 t :=
      (hasDerivAt_const t q.2).congr_of_eventuallyEq hc
    have h3 : HasDerivAt (fun s => (δ s).1) (deriv (fun s => (δ s).1) t) t :=
      (hδ.fst.differentiableAt (by simp)).hasDerivAt
    exact h3.prodMk h2
  have h4 : HasFDerivAt B (fderiv ℝ B q) (δ t) := by
    rw [hδt]
    exact ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨deriv (fun s => (δ s).1) t, ?_⟩
  rw [← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  exact ((h4.comp_hasDerivAt t hd).congr_of_eventuallyEq (hB.mono fun s hs => hs.symm)).deriv

/-- The velocities of a tangle in a tube. -/
theorem exists_snd_eq_smul (h : IsTube T.carrier B O P) (hO : MapsTo B O (openBox T.width T.height))
    {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) {q : ℝ × ℝ × ℝ} (hq : q ∈ O)
    (e : j.1 = B q) : ∃ k : ℝ, j.2 = k • fderiv ℝ B q (1, 0) := by
  rcases hj with ⟨i, t, ht, rfl⟩ | ⟨i, t, rfl⟩
  · have hne : t ∈ Ioo (0 : ℝ) 1 := by
      have h1 : T.arc i t ∈ openBox T.width T.height := (show T.arc i t = B q from e) ▸ hO hq
      refine ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩
      · rintro rfl
        exact notMem_endLines_of_mem_openBox h1 (T.arc_zero_mem i)
      · rintro rfl
        exact notMem_endLines_of_mem_openBox h1 (T.arc_one_mem i)
    refine h.exists_deriv_eq_smul (T.arc_contDiff i) ?_ hq e
    filter_upwards [isOpen_Ioo.mem_nhds hne] with s hs using
      T.arc_mem_carrier i (Ioo_subset_Icc_self hs)
  · exact h.exists_deriv_eq_smul (T.circle_contDiff i)
      (Eventually.of_forall fun s => T.circle_mem_carrier i s) hq e

/-- **The shift along a tube.**  A disk `B '' ({s} ×ˢ D)` across a tube of a tangle with the
blackboard framing is moved along it to `B '' ({t} ×ˢ D)` by an isotopy of the box which carries the
tangle, with its framing, to itself, and which moves no point of a closed set that the disk does not
meet on its way. -/
theorem exists_shift (hT : T.IsBlackboard) (h : IsTube T.carrier B O P)
    (hO : MapsTo B O (openBox T.width T.height)) {D : Set (ℝ × ℝ)} (hD : IsCompact D) {s t : ℝ}
    (hst : [[s, t]] ×ˢ D ⊆ O) {Z : Set (ℝ × ℝ × ℝ)} (hZ : IsClosed Z)
    (hZD : Disjoint (B '' ([[s, t]] ×ˢ D)) Z) :
    ∃ H, IsSupportedFamily (openBox T.width T.height) H ∧ H 1 '' T.carrier = T.carrier ∧
      (∀ p ∈ T.carrier, (H 1 p, ((0 : ℝ), (-1 : ℝ), (0 : ℝ))) ∈ pushPair (H 1) '' halfPlanes T) ∧
        H 1 '' (B '' ({s} ×ˢ D)) = B '' ({t} ×ˢ D) ∧ ∀ p ∈ Z, H 1 p = p := by
  -- a box in the tube
  obtain ⟨U, V, hU, hV, hsU, hDV, hUV⟩ := generalized_tube_lemma isCompact_uIcc hD
    (h.contDiffOn.continuousOn.isOpen_inter_preimage h.isOpen hZ.isOpen_compl)
    fun q hq => ⟨hst hq, disjoint_left.1 hZD (mem_image_of_mem B hq)⟩
  set J := connectedComponentIn U s
  have hJ : IsOpen J := hU.connectedComponentIn
  have hsJ : s ∈ J := mem_connectedComponentIn (hsU left_mem_uIcc)
  have htJ : t ∈ J := isPreconnected_uIcc.subset_connectedComponentIn left_mem_uIcc hsU
    right_mem_uIcc
  have hJV : J ×ˢ V ⊆ O ∩ B ⁻¹' Zᶜ :=
    (prod_mono_left (connectedComponentIn_subset U s)).trans hUV
  obtain ⟨τ, hτ, hτt⟩ :=
    exists_isSupportedFamily_apply_eq hJ isPreconnected_connectedComponentIn hsJ htJ
  obtain ⟨ρ, hρ, -, hρ1, C, hC, hCV, hρ0⟩ := exists_contDiff_eq_one_near hD hV hDV
  have hS := hτ.fibre_fst hρ hC hCV hρ0
  set S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (τ (1 * ρ p.2) p.1, p.2) with hSdef
  have hG : IsOpen (J ×ˢ V) := hJ.prod hV
  obtain ⟨R, hR, hRB'⟩ := hS.exists_conj hG (h.contDiffOn.mono fun q hq => (hJV hq).1)
    (h.injOn.mono fun q hq => (hJV hq).1) fun q hq => h.bijective_fderiv q (hJV hq).1
  have hRB : ∀ q ∈ J ×ˢ V, R 1 (B q) = B (S q) := hRB' 1
  have hSJ : ∀ q ∈ J ×ˢ V, S q ∈ J ×ˢ V := fun q hq => hS.mapsTo 1 hq
  have hfix : ∀ p ∉ B '' (J ×ˢ V), R 1 p = p := fun p hp => hR.eq_of_notMem 1 hp
  refine ⟨R, hR.mono (image_subset_iff.2 fun q hq => hO (hJV hq).1), ?_, fun p hp => ?_, ?_,
    fun p hp => hfix p ?_⟩
  · refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨p, hp, rfl⟩
      by_cases hpB : p ∈ B '' (J ×ˢ V)
      · obtain ⟨q, hq, rfl⟩ := hpB
        rw [hRB q hq, h.mem_iff _ (hJV (hSJ q hq)).1]
        exact (h.mem_iff q (hJV hq).1).1 hp
      · rwa [hfix p hpB]
    · obtain ⟨p', rfl⟩ := (hR.bijective 1).2 p
      refine mem_image_of_mem _ ?_
      by_cases hpB : p' ∈ B '' (J ×ˢ V)
      · obtain ⟨q, hq, rfl⟩ := hpB
        rw [hRB q hq, h.mem_iff _ (hJV (hSJ q hq)).1] at hp
        exact (h.mem_iff q (hJV hq).1).2 hp
      · rwa [hfix p' hpB] at hp
  · have hν := mem_halfPlanes_of_isBlackboard hT hp
    by_cases hpB : p ∈ B '' (J ×ˢ V)
    · obtain ⟨q, hq, rfl⟩ := hpB
      obtain ⟨⟨p', v⟩, hj, e⟩ : B q ∈ Prod.fst '' T.jets := T.carrier_eq_image_jets ▸ hp
      obtain rfl : p' = B q := e
      obtain ⟨k, hk : v = _⟩ := h.exists_snd_eq_smul hO hj (hJV hq).1 rfl
      have hqP : q.2 ∈ P := (h.mem_iff q (hJV hq).1).1 hp
      have hBd : ∀ q' ∈ J ×ˢ V, HasFDerivAt B (fderiv ℝ B q') q' := fun q' hq' =>
        ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds (hJV hq').1)).differentiableAt
          (by simp)).hasFDerivAt
      have hSd : HasFDerivAt S (fderiv ℝ S q) q :=
        ((hS.contDiff 1).differentiable (by simp) q).hasFDerivAt
      have hRd : ∀ v, fderiv ℝ (R 1) (B q) (fderiv ℝ B q v) =
          fderiv ℝ B (S q) (fderiv ℝ S q v) := fun v => by
        have h1 := ((hR.contDiff 1).differentiable (by simp) (B q)).hasFDerivAt.comp q (hBd q hq)
        have h2 := (hBd (S q) (hSJ q hq)).comp q hSd
        exact congrArg (· v) (h1.unique (h2.congr_of_eventuallyEq
          (eventually_of_mem (hG.mem_nhds hq) hRB)))
      -- the shift changes velocities in the direction of the lines only
      have hS2 : ∀ v, (fderiv ℝ S q v).2 = v.2 := fun v =>
        congrArg (· v) ((hasFDerivAt_snd.comp q hSd).unique hasFDerivAt_snd)
      have hk0 : k ≠ 0 := fun h0 => isProjImmersed_of_isBlackboard hT _ hj (by
        rw [hk, h0, zero_smul]; rfl)
      set k' := (fderiv ℝ S q (1, 0)).1
      have hk' : fderiv ℝ S q (1, 0) = k' • (1, 0) := Prod.ext (by simp [k']) (by simp [hS2])
      have hk'0 : k' ≠ 0 := fun h0 => by
        rw [h0, zero_smul] at hk'
        have h1 := (hS.bijective_fderiv 1 q).1 (hk'.trans (map_zero _).symm)
        exact one_ne_zero (congrArg Prod.fst h1)
      set c := (fderiv ℝ S q (0, 0, -1)).1
      have hc : fderiv ℝ S q (0, 0, -1) = c • (1, 0) + (0, 0, -1) :=
        Prod.ext (by simp [c]) (by simp [hS2])
      have hn := hRd (0, 0, -1)
      rw [h.fderiv_apply q (hJV hq).1 hqP, hc, map_add, map_smul,
        h.fderiv_apply (S q) (hJV (hSJ q hq)).1 hqP] at hn
      have hv := hRd (1, 0)
      rw [hk', map_smul] at hv
      refine ⟨(B q, (0, -1, 0) + (-(c / (k * k'))) • v), (mem_halfPlanes_iff hν
        (T.jets_subset_orientedCarrier hj)).2 ⟨1, _, one_pos, by rw [one_smul]⟩, Prod.ext rfl ?_⟩
      simp only [pushPair]
      rw [map_add, map_smul, hk, map_smul, hv, hn, smul_smul, smul_smul]
      have h1 : -(c / (k * k')) * k * k' = -c := by
        field_simp
      rw [h1]
      module
    · have h1 := hR.eventually_eq 1 hpB
      have h2 : fderiv ℝ (R 1) p = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) :=
        (EventuallyEq.fderiv_eq (f := fun y => y) h1).trans fderiv_fun_id
      exact ⟨_, hν, by rw [pushPair, h2]; rfl⟩
  · rw [image_image]
    have h1 : ∀ w ∈ D, R 1 (B (s, w)) = B (t, w) := fun w hw => by
      rw [hRB (s, w) ⟨hsJ, hDV hw⟩, hSdef]
      simp only [one_mul, hρ1.self_of_nhdsSet w hw, hτt]
    ext p
    constructor
    · rintro ⟨⟨x, w⟩, ⟨rfl, hw⟩, rfl⟩
      exact ⟨(t, w), ⟨rfl, hw⟩, (h1 w hw).symm⟩
    · rintro ⟨⟨x, w⟩, ⟨rfl, hw⟩, rfl⟩
      exact ⟨(s, w), ⟨rfl, hw⟩, h1 w hw⟩
  · rintro ⟨q, hq, rfl⟩
    exact (hJV hq).2 hp

/-- **A disk is moved along a tube** of a Kirby tangle, past no other disk. -/
theorem isIsotopic {X Y : Finset ℝ} {K K' : CubeTangle X Y} (h : IsTube K.undotted B O P)
    (hO : MapsTo B O (openBox 1 1)) {D : Set (ℝ × ℝ)} (hD : IsCompact D) {s t : ℝ}
    (hst : [[s, t]] ×ˢ D ⊆ O) {𝒟 : Set (Set (ℝ × ℝ × ℝ))}
    (h𝒟 : ∀ Δ ∈ 𝒟, Disjoint (B '' ([[s, t]] ×ˢ D)) Δ) (hu : K'.undotted = K.undotted)
    (hK : K.disks = insert (B '' ({s} ×ˢ D)) 𝒟) (hK' : K'.disks = insert (B '' ({t} ×ˢ D)) 𝒟) :
    K.IsIsotopic K' := by
  have hbox : openBox K.toKirbyTangle.width K.toKirbyTangle.height = openBox 1 1 := by
    rw [K.width_eq, K.height_eq]
  have hsub : 𝒟 ⊆ K.disks := hK ▸ subset_insert _ _
  have hZ : IsClosed (⋃₀ 𝒟) := by
    rw [sUnion_eq_biUnion]
    refine Set.Finite.isClosed_biUnion ((finite_range _).subset hsub) fun Δ hΔ => ?_
    obtain ⟨i, rfl⟩ := hsub hΔ
    exact ((isCompact_closedBall 0 1).image
      (K.toKirbyTangle.areSpanningDisks.1 i).continuous).isClosed
  obtain ⟨H, hH, hc, hb, hs, hfix⟩ := h.exists_shift K.toKirbyTangle.isBlackboard
    (hbox ▸ hO) hD hst hZ (disjoint_sUnion_right.2 h𝒟)
  refine CubeTangle.isIsotopic_of_image_eq (hbox ▸ hH) (hu.trans hc.symm) ?_ hb
  rw [hK', hK, image_insert_eq, hs]
  congr 1
  refine (EqOn.image_eq_self fun Δ hΔ => ?_).symm
  exact EqOn.image_eq_self fun p hp => hfix p ⟨Δ, hΔ, hp⟩

end IsTube

end Kirby

end
