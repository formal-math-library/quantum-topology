/-
Reducible and weakly reducible splittings, by bands and by essential discs.
-/
import Canon.Bridge.Proofs.CassonGordon.Discs
import Canon.Lemmas.HeegaardFloer.StandardZero
import Canon.Lemmas.Links2.Proofs.Manifold3.DiscBand

/-!
# Reducible and weakly reducible splittings

A splitting of a closed three-manifold is given by a smooth function `h` with regular zero set: its
surface is `h = 0` and its pieces are `0 ≤ h` and `h ≤ 0`.  The proof of Waldhausen's theorem calls
it reducible when some essential two-sided curve of the surface spans singular discs in both pieces,
and weakly reducible when two disjoint such curves span singular discs in opposite pieces.  By the
loop theorem, and since the boundary circle of a smooth disc is the core of a band, these are the
usual notions, by essential embedded discs of the pieces.

## Main results

* `Published2.Links.Manifold3.isReducible_iff_isReducibleSplitting`
* `Published2.Links.Manifold3.isWeaklyReducible_iff_isWeaklyReducibleSplitting`
-/

open Set Metric Filter Function Topology WaldhausenSphere
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Manifold3

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

/-- A regular zero set is the frontier of the part where the function is nonnegative. -/
theorem frontier_nonneg (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) :
    frontier {x | 0 ≤ h x} = {x | h x = 0} := by
  refine Subset.antisymm (fun x hx => (frontier_le_subset_eq continuous_const
    hh.continuous hx).symm) fun x (hx : h x = 0) => ⟨subset_closure hx.ge, fun hi =>
      hreg x hx (Manifold.mfderiv_eq_zero_of_isLocalMin hh ?_)⟩
  filter_upwards [isOpen_interior.mem_nhds hi] with y hy
  exact hx.trans_le (interior_subset (s := {x | 0 ≤ h x}) hy)

/-- A regular zero set is the frontier of the part where the function is nonpositive. -/
theorem frontier_nonpos (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) :
    frontier {x | h x ≤ 0} = {x | h x = 0} := by
  simpa using frontier_nonneg hh.neg (regular_neg hreg)

/-- A band whose core is the boundary circle of a smooth disc is null in each set containing the
disc. -/
theorem isNullIn_of_isSmoothDisc [T2Space N] {a : Band h} {A D C : Set N}
    (hD : Manifold3.IsSmoothDisc D C) (hDA : D ⊆ A) (ha : a.core ⊆ C) : a.IsNullIn A := by
  obtain ⟨f, ⟨U, -, hU, hf⟩, hi, -, rfl, rfl⟩ := hD
  let L := Complex.orthonormalBasisOneI.repr
  have hL : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, L.symm p ∈ closedBall (0 : ℂ) 1 :=
    fun p => mem_closedBall_zero_iff.2 ((L.symm.norm_map _).le.trans
      (mem_closedBall_zero_iff.1 p.2))
  have hc : Continuous fun p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 => f (L.symm p) :=
    (hf.continuousOn.mono hU).comp_continuous (L.symm.continuous.comp continuous_subtype_val) hL
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hemb := (hc.isClosedEmbedding fun p q hpq =>
    Subtype.ext (L.symm.injective (hi (hL p) (hL q) hpq))).isEmbedding
  obtain ⟨F, hF, hFA, hFa⟩ := exists_disc_of_boundsDiscIn (A := A) (γ := f '' sphere 0 1)
    ⟨_, hemb, range_subset_iff.2 fun p => hDA (mem_image_of_mem f (hL p)), by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨L.symm p, mem_sphere_zero_iff_norm.2 ((L.symm.norm_map _).trans hp), rfl⟩
      · rintro ⟨z, hz, rfl⟩
        have hz1 := mem_sphere_zero_iff_norm.1 hz
        exact ⟨⟨L z, mem_closedBall_zero_iff.2 ((L.norm_map z).trans hz1).le⟩,
          (L.norm_map z).trans hz1, congrArg f (L.symm_apply_apply z)⟩⟩
    (a.contMDiffOn.continuousOn.mono fun z hz => Band.norm_mem (mem_sphere_zero_iff_norm.1 hz))
    fun z hz => ha (mem_image_of_mem _ hz)
  exact ⟨F, hF, hFA, hFa⟩

variable [T2Space N] [IsManifold (𝓡 3) ∞ N]

/-- The boundary circle of an essential disc of a piece is the core of an essential band that is
null in the piece. -/
theorem exists_band_of_isEssentialDiscIn (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) {H D : Set N}
    (hS : frontier H = {x | h x = 0}) (hD : Manifold3.IsEssentialDiscIn H D) :
    ∃ a : Band h, a.IsEssential ∧ a.IsNullIn H ∧ a.core = D ∩ frontier H := by
  obtain ⟨hsm, hDH, hno⟩ := hD
  obtain ⟨f, ⟨U, hUo, hU, hf⟩, hi, hd, himg, hrim⟩ := id hsm
  obtain ⟨a, ha⟩ := exists_band_of_disc hh hreg hUo hU hf hi hd fun z hz =>
    hS.subset (hrim.subset (mem_image_of_mem f hz)).2
  have hcore : a.core = D ∩ frontier H := ha.image_eq.trans hrim
  refine ⟨a, fun hn => hno ?_, isNullIn_of_isSmoothDisc hsm hDH hcore.subset, hcore⟩
  obtain ⟨G, hG, hGS, hGa⟩ := (nullhomotopic_iff_exists_disc (Z := {x | h x = 0}) a.loop).1 hn
  have hGa' : EqOn G a.toFun (sphere 0 1) := fun z hz => hGa ⟨z, hz⟩
  have hb := CassonGordon.boundsDisk_of_disc hh hreg hG hGS fun z hz w hw e => by
    rw [hGa' hz, hGa' hw] at e
    exact a.injOn (Band.norm_mem (mem_sphere_zero_iff_norm.1 hz))
      (Band.norm_mem (mem_sphere_zero_iff_norm.1 hw)) e
  rw [hS] at hcore ⊢
  have he : (Subtype.val ⁻¹' (G '' sphere 0 1) : Set {x // x ∈ {x | h x = 0}}) =
      Subtype.val ⁻¹' D := by
    rw [hGa'.image_eq, show a.toFun '' sphere 0 1 = _ from hcore]
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, x.2⟩⟩
  exact he ▸ hb

variable [CompactSpace N]

/-- An essential band that is null in the piece `h ≤ 0` is the boundary of an essential disc of
it. -/
theorem exists_isEssentialDiscIn_nonpos (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (a : Band h) (ha : a.IsEssential)
    (hn : a.IsNullIn {x | h x ≤ 0}) :
    ∃ D, Manifold3.IsEssentialDiscIn {x | h x ≤ 0} D ∧ D ∩ frontier {x | h x ≤ 0} = a.core := by
  have hzero : {x | -h x = 0} = {x | h x = 0} := by simp
  have hane : a.neg.IsEssential := fun hn => ha (by
    obtain ⟨G, hG, hGS, hGa⟩ :=
      (nullhomotopic_iff_exists_disc (Z := {x | -h x = 0}) a.neg.loop).1 hn
    exact (nullhomotopic_iff_exists_disc (Z := {x | h x = 0}) a.loop).2
      ⟨G, hG, fun z hz => neg_eq_zero.1 (hGS hz), fun u => hGa u⟩)
  exact CassonGordon.exists_isEssentialDiscIn hh.neg (regular_neg hreg) (H := {x | h x ≤ 0})
    (by simp) ((frontier_nonpos hh hreg).trans hzero.symm) a.neg hane hn

/-- **Reducible splittings.**  In a closed three-manifold, a splitting by a function is reducible,
as in the proof of Waldhausen's theorem, exactly when essential discs of its two pieces have one
boundary circle. -/
theorem isReducible_iff_isReducibleSplitting (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) :
    IsReducible h ↔ Manifold3.IsReducibleSplitting {x | 0 ≤ h x} {x | h x ≤ 0} := by
  have h₁ := frontier_nonneg hh hreg
  have h₂ := frontier_nonpos hh hreg
  refine ⟨CassonGordon.isReducibleSplitting_of_isReducible hh hreg h₁ h₂, ?_⟩
  rintro ⟨D, E, hD, hE, hDE⟩
  obtain ⟨a, ha, han, hac⟩ := exists_band_of_isEssentialDiscIn hh hreg h₁ hD
  exact ⟨a, ha, han, isNullIn_of_isSmoothDisc hE.1 hE.2.1 (hac.trans hDE).subset⟩

/-- **Weakly reducible splittings.**  In a closed three-manifold, a splitting by a function is
weakly reducible, as in the proof of Waldhausen's theorem, exactly when essential discs of its two
pieces have disjoint boundary circles. -/
theorem isWeaklyReducible_iff_isWeaklyReducibleSplitting (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) :
    IsWeaklyReducible h ↔
      Manifold3.IsWeaklyReducibleSplitting {x | 0 ≤ h x} {x | h x ≤ 0} := by
  have h₁ := frontier_nonneg hh hreg
  have h₂ := frontier_nonpos hh hreg
  constructor
  · rintro ⟨a, b, ha, hb, han, hbn, hab⟩
    obtain ⟨D, hD, hDa⟩ := CassonGordon.exists_isEssentialDiscIn hh hreg rfl h₁ a ha han
    obtain ⟨E, hE, hEb⟩ := exists_isEssentialDiscIn_nonpos hh hreg b hb hbn
    exact ⟨D, E, hD, hE, by rwa [hDa, hEb]⟩
  · rintro ⟨D, E, hD, hE, hDE⟩
    obtain ⟨a, ha, han, hac⟩ := exists_band_of_isEssentialDiscIn hh hreg h₁ hD
    obtain ⟨b, hb, hbn, hbc⟩ := exists_band_of_isEssentialDiscIn hh hreg h₂ hE
    exact ⟨a, b, ha, hb, han, hbn, by rwa [hac, hbc]⟩

end Published2.Links.Manifold3
