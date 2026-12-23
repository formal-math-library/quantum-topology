/-
Sectors are isometric.
-/
import Canon.Lemmas.HigherFusion.WalkerWang.Boundary.InnerSectors

/-!
# Sectors are isometric

Any two cones lie in a third, and every cone has a disjoint one. So on the algebra of each cone a
sector is implemented by a unitary, and as these algebras are dense in the auxiliary algebra it
preserves norms.

## Main results

* `HigherFusion.WalkerWang.Cone.exists_supset`
* `HigherFusion.WalkerWang.dense_cone`
* `HigherFusion.WalkerWang.IsSector.norm_map`
* `HigherFusion.WalkerWang.IsSector.injective`
-/

open Quantum.Lattice

namespace HigherFusion.WalkerWang

namespace Cone

variable {θ₀ : ℝ}

/-- Away from the forbidden direction the cosine of the angle to it is at most some `c < 1`. -/
theorem exists_cos_le (C : Cone θ₀) :
    ∃ c < (1 : ℝ), 0 ≤ c ∧ ∀ t ∈ Set.Ioo C.start C.finish, Real.cos (t - θ₀) ≤ c := by
  have hlo := C.lt_start
  have hhi := C.finish_lt
  have hlt := C.start_lt_finish
  have hne : ∀ x, 0 < x → x < 2 * Real.pi → Real.cos x < 1 := fun x h₀ h₁ =>
    lt_of_le_of_ne (Real.cos_le_one x) fun h =>
      h₀.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h₁).1 h)
  refine ⟨max (max (Real.cos (C.start - θ₀)) (Real.cos (C.finish - θ₀))) 0,
    max_lt (max_lt (hne _ (by linarith) (by linarith)) (hne _ (by linarith) (by linarith)))
      one_pos, le_max_right _ _, fun t ht => le_max_of_le_left ?_⟩
  obtain ⟨h₁, h₂⟩ := ht
  rcases le_total (t - θ₀) Real.pi with h | h
  · exact le_max_of_le_left
      (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) h (by linarith))
  · refine le_max_of_le_right ?_
    rw [← Real.cos_two_pi_sub (t - θ₀), ← Real.cos_two_pi_sub (C.finish - θ₀)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)

/-- Any two cones lie in a third. -/
theorem exists_supset (C₁ C₂ : Cone θ₀) :
    ∃ C : Cone θ₀, C₁.sites ⊆ C.sites ∧ C₂.sites ⊆ C.sites := by
  obtain ⟨c₁, hc₁, hc₁0, hb₁⟩ := C₁.exists_cos_le
  obtain ⟨c₂, hc₂, -, hb₂⟩ := C₂.exists_cos_le
  set c := max c₁ c₂ with hc
  have hc1 : c < 1 := max_lt hc₁ hc₂
  have hc0 : 0 ≤ c := le_max_of_le_left hc₁0
  obtain ⟨δ, hδ0, hδπ, hδc⟩ : ∃ δ > 0, δ ≤ Real.pi / 2 ∧ Real.cos δ = c := by
    refine ⟨Real.arccos c, Real.arccos_pos.2 hc1, Real.arccos_le_pi_div_two.2 hc0, ?_⟩
    exact Real.cos_arccos (by linarith) hc1.le
  set al : ℝ × ℝ → ℝ := fun p => p.1 * Real.cos θ₀ + p.2 * Real.sin θ₀ with hal
  set be : ℝ × ℝ → ℝ := fun p => p.2 * Real.cos θ₀ - p.1 * Real.sin θ₀ with hbe
  set t := |al C₁.apex| + |al C₂.apex| + (|be C₁.apex| + |be C₂.apex|) / (1 - c) + 1 with ht
  have hpi := Real.pi_pos
  refine ⟨⟨(t * Real.cos θ₀, t * Real.sin θ₀), θ₀ + δ, θ₀ + 2 * Real.pi - δ, by linarith,
    by linarith, by linarith⟩, ?_⟩
  suffices key : ∀ D : Cone θ₀, (∀ x ∈ Set.Ioo D.start D.finish, Real.cos (x - θ₀) ≤ c) →
      al D.apex + |be D.apex| / (1 - c) < t →
      ∀ s ∈ D.sites, ∃ x ∈ Set.Ioo (θ₀ + δ) (θ₀ + 2 * Real.pi - δ), ∃ r : ℝ, 0 < r ∧
        ((basePoint s).1 : ℝ) = t * Real.cos θ₀ + r * Real.cos x ∧
          ((basePoint s).2.1 : ℝ) = t * Real.sin θ₀ + r * Real.sin x by
    have hd : ∀ x : ℝ, 0 ≤ |x| / (1 - c) := fun x => div_nonneg (abs_nonneg _) (by linarith)
    have hsplit : (|be C₁.apex| + |be C₂.apex|) / (1 - c) =
        |be C₁.apex| / (1 - c) + |be C₂.apex| / (1 - c) := add_div _ _ _
    exact ⟨fun s hs => key C₁ (fun x hx => (hb₁ x hx).trans (le_max_left _ _))
        (by linarith [le_abs_self (al C₁.apex), abs_nonneg (al C₂.apex), hd (be C₂.apex)]) s hs,
      fun s hs => key C₂ (fun x hx => (hb₂ x hx).trans (le_max_right _ _))
        (by linarith [le_abs_self (al C₂.apex), abs_nonneg (al C₁.apex), hd (be C₁.apex)]) s hs⟩
  rintro D hD hDt s ⟨x, hx, r, hr, hx1, hx2⟩
  set p : ℝ := ((basePoint s).1 : ℝ)
  set q : ℝ := ((basePoint s).2.1 : ℝ)
  set u : ℝ := al (p, q) - t with hu
  set v : ℝ := be (p, q) with hv
  have hsq := Real.sin_sq_add_cos_sq θ₀
  have hu' : u + (t - al D.apex) = r * Real.cos (x - θ₀) := by
    simp only [hu, hal, Real.cos_sub, hx1, hx2]
    ring
  have hv' : v - be D.apex = r * Real.sin (x - θ₀) := by
    simp only [hv, hbe, Real.sin_sub, hx1, hx2]
    ring
  set z : ℂ := ⟨-u, -v⟩ with hz
  set g := t - al D.apex with hg
  have hg0 : |be D.apex| / (1 - c) < g := by linarith
  have hβ : |be D.apex| < g * (1 - c) := (div_lt_iff₀ (by linarith)).1 hg0
  have hgpos : 0 ≤ g :=
    le_trans (div_nonneg (abs_nonneg _) (by linarith)) hg0.le
  have hr' : r ≤ ‖z‖ + g + |be D.apex| := by
    have h1 : ‖(⟨r * Real.cos (x - θ₀), r * Real.sin (x - θ₀)⟩ : ℂ)‖ = r := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, mul_pow, mul_pow, ← mul_add,
        Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hr.le]
    have h2 : (⟨r * Real.cos (x - θ₀), r * Real.sin (x - θ₀)⟩ : ℂ) =
        -z + (⟨g, -be D.apex⟩ : ℂ) := by
      apply Complex.ext <;> simp [hz] <;> linarith
    have h3 : ‖(⟨g, -be D.apex⟩ : ℂ)‖ ≤ g + |be D.apex| :=
      (Complex.norm_le_abs_re_add_abs_im _).trans_eq (by simp [abs_of_nonneg hgpos])
    calc r = ‖-z + (⟨g, -be D.apex⟩ : ℂ)‖ := by rw [← h2, h1]
      _ ≤ ‖-z‖ + ‖(⟨g, -be D.apex⟩ : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖z‖ + g + |be D.apex| := by rw [norm_neg]; linarith
  have hmain : u < c * ‖z‖ := by
    have h1 := mul_le_mul_of_nonneg_left (hD x hx) hr.le
    have h2 := mul_le_mul_of_nonneg_left hr' hc0
    have h3 : c * |be D.apex| ≤ |be D.apex| := mul_le_of_le_one_left (abs_nonneg _) hc1.le
    linarith
  have hz0 : z ≠ 0 := fun h => by
    have : z.re = 0 := by rw [h]; rfl
    rw [h, norm_zero, mul_zero] at hmain
    simp only [hz] at this
    linarith
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have harg : |z.arg| < Real.pi - δ := by
    by_contra h
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ Real.pi - δ)
      (Complex.abs_arg_le_pi z) (not_lt.1 h)
    rw [Real.cos_abs, Real.cos_pi_sub, hδc, Complex.cos_arg hz0, div_le_iff₀ hn] at this
    have : z.re = -u := rfl
    linarith
  obtain ⟨ha₁, ha₂⟩ := abs_lt.1 harg
  have hcos : ‖z‖ * Real.cos z.arg = -u := by
    rw [Complex.cos_arg hz0, mul_div_cancel₀ _ hn.ne']
  have hsin : ‖z‖ * Real.sin z.arg = -v := by
    rw [Complex.sin_arg, mul_div_cancel₀ _ hn.ne']
  simp only [hu, hv, hal, hbe] at hcos hsin
  refine ⟨θ₀ + Real.pi + z.arg, ⟨by linarith, by linarith⟩, ‖z‖, hn, ?_, ?_⟩
  · rw [add_right_comm, Real.cos_add_pi, Real.cos_add]
    linear_combination Real.cos θ₀ * hcos - Real.sin θ₀ * hsin + (-p) * hsq
  · rw [add_right_comm, Real.sin_add_pi, Real.sin_add]
    linear_combination Real.sin θ₀ * hcos + Real.cos θ₀ * hsin + (-q) * hsq

/-- Every cone has a disjoint one. -/
theorem exists_disjoint (C : Cone θ₀) : ∃ C' : Cone θ₀, Disjoint C.sites C'.sites := by
  have hlo := C.lt_start
  have hhi := C.finish_lt
  have hlt := C.start_lt_finish
  let C' : Cone θ₀ :=
    ⟨C.apex, θ₀ + (C.start - θ₀) / 3, θ₀ + 2 * (C.start - θ₀) / 3, by linarith, by linarith,
      by linarith⟩
  exact ⟨C', disjoint_sites_of_finish_le_start C C' rfl
    (show θ₀ + 2 * (C.start - θ₀) / 3 ≤ C.start by linarith)⟩

end Cone

variable {M : Type} [Fintype M] [DecidableEq M] {T : FusionTheory M} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset Site, VolumeOp (localDim T) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (localDim T) ι}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} {θ₀ : ℝ}
  {ρ : auxiliaryAlgebra hι π θ₀ →⋆ₐ[ℂ] auxiliaryAlgebra hι π θ₀}

variable (hι) in
/-- The algebra of a region grows with it. -/
theorem regionAlgebra_mono {Γ Γ' : Set Site} (h : Γ ⊆ Γ') :
    hι.regionAlgebra Γ ≤ hι.regionAlgebra Γ' :=
  StarSubalgebra.topologicalClosure_mono (StarAlgebra.adjoin_le
    (Set.iUnion₂_subset fun X hX => Set.Subset.trans
      (Set.subset_iUnion₂ (s := fun (Y : Finset Site) (_ : (Y : Set Site) ⊆ Γ') =>
        Set.range (ι Y)) X (hX.trans h))
      (StarAlgebra.subset_adjoin ℂ _)))

/-- The von Neumann algebra of a region grows with it. -/
theorem regionVonNeumann_mono {Γ Γ' : Set Site} (h : Γ ⊆ Γ') {x : H →L[ℂ] H}
    (hx : x ∈ regionVonNeumann hι π Γ) : x ∈ regionVonNeumann hι π Γ' := by
  refine StarSubalgebra.centralizer_le ℂ _ _ (StarSubalgebra.centralizer_le ℂ _ _ ?_) hx
  rintro _ ⟨b, rfl⟩
  exact ⟨⟨b.1, regionAlgebra_mono hι h b.2⟩, rfl⟩

/-- The algebras of the cones are dense in the auxiliary algebra. -/
theorem dense_cone : Dense {y : auxiliaryAlgebra hι π θ₀ | ∃ C : Cone θ₀,
    (y : H →L[ℂ] H) ∈ regionVonNeumann hι π C.sites} := fun x => by
  have hdir : Directed (· ≤ ·) fun C : Cone θ₀ =>
      (regionVonNeumann hι π C.sites).toStarSubalgebra := fun C₁ C₂ => by
    obtain ⟨C, h₁, h₂⟩ := C₁.exists_supset C₂
    exact ⟨C, fun y hy => regionVonNeumann_mono h₁ hy, fun y hy => regionVonNeumann_mono h₂ hy⟩
  have hle : auxiliaryAlgebra hι π θ₀ ≤
      (⨆ C : Cone θ₀, (regionVonNeumann hι π C.sites).toStarSubalgebra).topologicalClosure :=
    StarSubalgebra.topologicalClosure_mono (StarAlgebra.adjoin_le (Set.iUnion_subset fun C y hy =>
      le_iSup (fun C : Cone θ₀ => (regionVonNeumann hι π C.sites).toStarSubalgebra) C hy))
  obtain ⟨C₀, -⟩ := Cone.exists_subset_sites θ₀ (∅ : Finset Site)
  have : Nonempty (Cone θ₀) := ⟨C₀⟩
  have hx := hle x.2
  rw [← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe,
    StarSubalgebra.coe_iSup_of_directed hdir] at hx
  refine closure_subtype.2 (closure_mono ?_ hx)
  intro y hy
  obtain ⟨C, hC⟩ := Set.mem_iUnion.1 hy
  exact ⟨⟨y, mem_auxiliaryAlgebra_of_cone hι π C hC⟩, ⟨C, hC⟩, rfl⟩

/-- A sector preserves norms. -/
theorem IsSector.norm_map (h : IsSector hι π ρ) (x : auxiliaryAlgebra hι π θ₀) : ‖ρ x‖ = ‖x‖ := by
  have hcl : IsClosed (auxiliaryAlgebra hι π θ₀ : Set (H →L[ℂ] H)) :=
    StarSubalgebra.isClosed_topologicalClosure _
  let _ : CStarAlgebra (auxiliaryAlgebra hι π θ₀) :=
    have := hcl
    StarSubalgebra.cstarAlgebra _
  have hρ : Continuous ρ := AddMonoidHomClass.continuous_of_bound ρ 1 fun a => by
    simpa using NonUnitalStarAlgHom.norm_apply_le ρ a
  refine closure_minimal (fun y hy => ?_) (isClosed_eq hρ.norm continuous_norm) (dense_cone x)
  obtain ⟨C, hC⟩ := hy
  obtain ⟨C', hd⟩ := C.exists_disjoint
  obtain ⟨u, hu⟩ := h.transportable C'
  show ‖ρ y‖ = ‖y‖
  rw [← CStarRing.norm_mem_unitary_mul _ hu.1, hu.2.2 C hd y hC,
    CStarRing.norm_mul_mem_unitary _ hu.1]

/-- A sector is injective. -/
theorem IsSector.injective (h : IsSector hι π ρ) : Function.Injective ρ := fun a b hab => by
  rw [← sub_eq_zero, ← norm_eq_zero, ← h.norm_map, map_sub, hab, sub_self, norm_zero]

end HigherFusion.WalkerWang
