/-
Short elements of a disc below a typical point of the partner side.
-/
import Canon.Lemmas.Kleinian.Gluing.DiscImageChart
import Canon.Lemmas.Kleinian.Gluing.GluedTransfer
import Canon.Lemmas.Kleinian.Gluing.StepShort

/-!
# Short elements below a point

Outside the image of a partner disc a deformed domain is seen in a plane domain `V` through a
Möbius map.  A point there goes down by an element of the deformed group into some disc, whose
translate is a subdomain of `V`: it avoids the partner, its group is precisely that of a normal
torsion-free lift, and it misses part of the stabiliser of the partner.  So where the statement
about short translations holds at the point, the disc below has a short element.

## Main results

* `Kleinian.Gluing.Setup.planeMap_inv_mem`: the translate avoids the partner.
* `Kleinian.Gluing.Setup.exists_short_below`: the short element below.
-/

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open Kleinian.Deformation Kleinian.PoincareSeries Kleinian.Teichmueller Kleinian.Skinning
  Kleinian.SubgroupTranslates
open scoped ENNReal UpperHalfPlane MatrixGroups Pointwise OnePoint

noncomputable section

namespace Kleinian.Gluing.Setup

variable {I J : Type*} {S : Setup I J} {i : I} {j₀ k : J} {x : Deformation (S.frame i)}

/-- The deformed domain is preserved by the inverse of a deformed element, as by the element. -/
theorem planeMap_inv_planeMap (b : x.deformedGroup) {v : ℂ} (hv : v ∈ x.domain) :
    planeMap (↑(b⁻¹) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
      (planeMap (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) v) = v := by
  refine OnePoint.coe_injective ?_
  rw [coe_planeMap_deformedGroup _ (mem_domain_planeMap b hv), coe_planeMap_deformedGroup b hv,
    Subgroup.coe_inv, map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]

/-- **The translate avoids the partner.**  If some point outside the image of the disc `j₀` is
carried by `b` into the image of the disc `k`, the inverse carries all of it there. -/
theorem planeMap_inv_mem (hS : S.IsValid) (hj : S.piece j₀ = i) (hk : S.piece k = i)
    {b : x.deformedGroup} {u : ℂ} (hu : u ∈ x.domain \ S.discImage j₀ x)
    (hbu : planeMap (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) u ∈ S.discImage k x)
    {v : ℂ} (hv : v ∈ S.discImage k x) :
    planeMap (↑(b⁻¹) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) v ∈
      x.domain \ S.discImage j₀ x := by
  refine ⟨mem_domain_planeMap _ (discImage_subset hS hk hv), fun h => hu.2 ?_⟩
  obtain ⟨e, hmem⟩ := (isPartition_discImage hS x).precise ⟨k, hk⟩ ⟨j₀, hj⟩ b⁻¹
    ⟨_, mem_image_of_mem _ hv, h⟩
  obtain rfl : k = j₀ := congrArg Subtype.val e
  exact (mem_discImage_iff hS (by simpa using inv_mem hmem) hu.1).1 hbu

/-- **A short element below.**  Let the conclusion about short translations in `V` hold at `τ`,
for the group `Γ₀` and, in it, for `H`, both moved by `c`.  If an element `b` carries the point
over `τ` to the point `σ` of the disc `k`, not deep in a cusp, and the stabiliser of `j₀` in `Γ₀`
is not all in that of the translate, then an element of the group of the disc of positive
translation length moves a point at bounded distance from `σ` little. -/
theorem exists_short_below (hS : S.IsValid) (hj : S.piece j₀ = i) (hk : S.piece k = i)
    {Γ₀ H : Subgroup SL(2, ℂ)} {V : Set ℂ} {hV : ℂ → ℂ} {τ : ℍ} {A : ℝ≥0∞} {R δ δ₀ : ℝ}
    (c : SL(2, ℂ))
    (hplane : ∀ (G' : Subgroup SL(2, ℂ)) [MulAction G' ℍ] (k : ℂ → ℂ) (σ : ℍ) (F : Set ℍ),
      G' ≤ Γ₀.map (MulAut.conj c).toMonoidHom → DifferentiableOn ℂ k {z : ℂ | 0 < z.im} →
      InjOn k {z : ℂ | 0 < z.im} →
      k '' {z : ℂ | 0 < z.im} ⊆ V → k σ = hV τ →
      (∀ (g : G') (w : ℍ), (g : SL(2, ℂ)) 1 0 * k w + (g : SL(2, ℂ)) 1 1 ≠ 0) →
      (∀ (g : G') (w : ℍ), moebiusMap g (k w) = k ↑(g • w)) →
      (∀ g : G', ∃ M : SL(2, ℝ), ∀ w : ℍ, g • w = M • w) →
      (∀ g ∈ Γ₀.map (MulAut.conj c).toMonoidHom, ∀ w : ℍ, g 1 0 * k w + g 1 1 ≠ 0 →
        moebiusMap g (k w) ∈ k '' {z : ℂ | 0 < z.im} → g ∈ G') →
      (∃ b ∈ H, b ∉ G') → (∃ a b : G', ¬Commute a b) →
      IsFundamentalDomain G' F (volume : Measure ℍ) → volume F ≤ A →
      (∀ g : G', g ≠ 1 → (∀ c > 0, ∃ w : ℍ, dist w (g • w) < c) → δ₀ ≤ dist σ (g • σ)) →
      ∃ g : G', (∃ c > 0, ∀ w : ℍ, c ≤ dist w (g • w)) ∧
        ∃ w : ℍ, dist σ w ≤ R ∧ dist w (g • w) ≤ δ)
    (hnormal : ∀ m : SL(2, ℂ),
      (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ x.deformedGroup →
        ∀ a ∈ Γ₀, m * a * m⁻¹ ∈ Γ₀)
    (hΓ₀ : ∀ a ∈ Γ₀, (a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ x.deformedGroup)
    (hc : ∀ v ∈ x.domain \ S.discImage j₀ x, c 1 0 * v + c 1 1 ≠ 0 ∧ moebiusMap c v ∈ V)
    {b : x.deformedGroup} {u : ℂ} (hu : u ∈ x.domain \ S.discImage j₀ x)
    (hcu : moebiusMap c u = hV τ)
    {G : Type*} [Group G] [MulAction G ℍ] {h : ℂ → ℂ} {σ : ℍ} {F : Set ℍ}
    (hh : DifferentiableOn ℂ h {z : ℂ | 0 < z.im}) (hhi : InjOn h {z : ℂ | 0 < z.im})
    (himage : h '' {z : ℂ | 0 < z.im} = S.discImage k x)
    (hbu : planeMap (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) u = h σ)
    (L : G →* SL(2, ℂ)) (hL : Injective L)
    (hLmem : ∀ a : G, L a ∈ Γ₀)
    (hLrange : ∀ a ∈ Γ₀, (a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈
      (S.discGroup k x).map x.deformedGroup.subtype → a ∈ L.range)
    (hLden : ∀ (a : G) (w : ℍ), L a 1 0 * h w + L a 1 1 ≠ 0)
    (hLh : ∀ (a : G) (w : ℍ), moebiusMap (L a) (h w) = h ↑(a • w))
    (hM : ∀ a : G, ∃ M : SL(2, ℝ), ∀ w : ℍ, a • w = M • w)
    (hH : ∃ a ∈ Γ₀, c * a * c⁻¹ ∈ H ∧
      (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ).out * a *
        (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ).out⁻¹ ∉ L.range)
    (hnc : ∃ a a' : G, ¬Commute a a')
    (hF : IsFundamentalDomain G F (volume : Measure ℍ)) (hFA : volume F ≤ A)
    (hdeep : σ ∉ deepCusps G δ₀) :
    ∃ g : G, (∃ e > 0, ∀ w : ℍ, e ≤ dist w (g • w)) ∧
      ∃ w : ℍ, dist σ w ≤ R ∧ dist w (g • w) ≤ δ := by
  set m : SL(2, ℂ) := (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ).out with hm
  have hmb : (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := QuotientGroup.out_eq' _
  have hhk : ∀ w : ℍ, h w ∈ S.discImage k x := fun w => himage ▸ mem_image_of_mem h w.im_pos
  set v : ℍ → ℂ := fun w =>
    planeMap (↑(b⁻¹) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (h w)
  have hv : ∀ w, v w ∈ x.domain \ S.discImage j₀ x := fun w =>
    planeMap_inv_mem hS hj hk hu (hbu ▸ hhk σ) (hhk w)
  -- the inverse matrix is off its pole on the disc and gives these points
  have hsphere : ∀ w : ℍ, moebiusAtInfinity m⁻¹ (h w : OnePoint ℂ) = (v w : OnePoint ℂ) := by
    intro w
    rw [coe_planeMap_deformedGroup _ (discImage_subset hS hk (hhk w)), ← sphereMoebius_mk,
      Subgroup.coe_inv, ← hmb]
    rfl
  have hmden : ∀ w : ℍ, m⁻¹ 1 0 * h w + m⁻¹ 1 1 ≠ 0 := fun w =>
    denom_ne_zero_of_ne_infty (by rw [hsphere]; exact OnePoint.coe_ne_infty _)
  have hmv : ∀ w : ℍ, moebiusMap m⁻¹ (h w) = v w := fun w =>
    OnePoint.coe_injective (by rw [← moebiusAtInfinity_coe_of_ne (hmden w), hsphere])
  have hden : ∀ w : ℍ, (c * m⁻¹) 1 0 * h w + (c * m⁻¹) 1 1 ≠ 0 := fun w => by
    rw [denom_mul_complex (hmden w), hmv]
    exact mul_ne_zero (hc _ (hv w)).1 (hmden w)
  have hval : ∀ w : ℍ, moebiusMap (c * m⁻¹) (h w) = moebiusMap c (v w) := fun w => by
    rw [moebiusMap_mul c m⁻¹ (hmden w), hmv]
  refine exists_short_of_conjugate hplane L hL (c * m⁻¹) hh hhi hLden hLh hM hden
    (fun w => hval w ▸ (hc _ (hv w)).2) ?_ ?_ ?_ ?_ hnc hF hFA hdeep
  · rw [hval, ← hcu]
    congr 1
    show planeMap _ (h σ) = u
    rw [← hbu, planeMap_inv_planeMap b hu.1]
  · intro a
    refine ⟨m⁻¹ * L a * m⁻¹⁻¹, hnormal m⁻¹ ?_ _ (hLmem a), ?_⟩
    · rw [QuotientGroup.mk_inv]
      exact inv_mem (hmb ▸ b.2)
    · simp [mul_assoc]
  · -- an element of `Γ₀` that carries the translate into itself is in its stabiliser
    rintro _ ⟨a, ha, rfl⟩ w w' hd he
    set a' := m * a * m⁻¹ with ha'
    have ha'Γ : a' ∈ Γ₀ := hnormal m (hmb ▸ b.2) a ha
    have hdom := discImage_subset hS hk (hhk w)
    have hsph : moebiusAtInfinity a' (h w : OnePoint ℂ) = (h w' : OnePoint ℂ) := by
      have h1 := moebiusAtInfinity_coe_of_ne hd
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at h1 he
      rw [he, ← moebiusAtInfinity_coe_of_ne (hden w), ← moebiusAtInfinity_coe_of_ne (hden w')]
        at h1
      simp only [← sphereMoebius_mk, ← Equiv.Perm.mul_apply, ← map_mul, ← QuotientGroup.mk_mul]
        at h1
      rw [← sphereMoebius_mk]
      refine (sphereMoebius ((c * m⁻¹ : SL(2, ℂ)) :
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)).injective ?_
      rw [← Equiv.Perm.mul_apply, ← map_mul, ← QuotientGroup.mk_mul, ← h1]
      congr 3
      simp [ha', mul_assoc]
    obtain ⟨-, hmem⟩ := (isPartition_discImage hS x).precise ⟨k, hk⟩ ⟨k, hk⟩
      ⟨_, hΓ₀ a' ha'Γ⟩ ⟨h w', ⟨h w, hhk w, OnePoint.coe_injective (by
        rw [coe_planeMap_deformedGroup _ hdom, ← hsph, sphereMoebius_mk])⟩, hhk w'⟩
    obtain ⟨d, hd'⟩ := hLrange a' ha'Γ ⟨_, hmem, rfl⟩
    exact ⟨d, by simp [hd', ha', mul_assoc]⟩
  · obtain ⟨a, -, haH, hout⟩ := hH
    refine ⟨_, haH, fun d hd => hout ⟨d, ?_⟩⟩
    have := congrArg (fun e => (m * c⁻¹) * e * (c * m⁻¹)) hd
    simpa [mul_assoc] using this.symm

end Kleinian.Gluing.Setup
