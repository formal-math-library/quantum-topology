/-
The region off the strands in the ring as a half of a twisted space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingMirror
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.StrandHomotopy
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.StrandPiece
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TubeHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Descend

/-!
# The half over the region in the ring

## Main results

* `FurtherProofs.PropertyP.IsStrandMap.exists_isUnitHomotopy`: unit functions on the covering of
  the region are homotopic to one.
* `FurtherProofs.PropertyP.IsStrandMap.exists_isRingHalf`: the covering of the region is a half in
  the covering of the ring.
-/

open scoped Manifold ContDiff Topology Quaternion ComplexConjugate
open Set Manifold Function
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The coordinates of the neck fit to the rotation along the ring. -/
structure TwistedHalf.IsRingNeck {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
    {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
    {m : ℕ} (R : TwistedHalf f A c) (τ : R.toPiece → smoothRing.piece m) : Prop where
  exists_rotation (u : Circle) (y : N) : ∃ y', ∀ t, 0 < t → smoothRing.base m (τ (R.neck (t, y'))) =
    (u * (smoothRing.base m (τ (R.neck (t, y)))).1, (smoothRing.base m (τ (R.neck (t, y)))).2)
  exists_angle (y : N) : ∃ v : Circle, ∀ t, 0 < t → (smoothRing.base m (τ (R.neck (t, y)))).1 =
    ‖(smoothRing.base m (τ (R.neck (t, y)))).1‖ * v

namespace IsStrandMap

variable {F G : ℝ × ℂ → ℝ × ℂ} (h : IsStrandMap F G) {c : ℝ} {hc : 0 < c} {hc' : c ≤ 1 / 16} {m : ℕ}

/-- **Unit functions on the covering of the region** are homotopic to one. -/
theorem exists_isUnitHomotopy {R : Piece (Fin 2 → ℤˣ) pairTwist} {ι : R → h.piece hc hc' m}
    (hι : Piece.IsPart ι) (hιs : Surjective ι) {u : R → ℍ[ℝ]}
    (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u) (hu1 : ∀ x, ‖u x‖ = 1)
    (huG : ∀ (g : Fin 2 → ℤˣ) x, u (g • x) = u x) : ∃ H, IsUnitHomotopy H u := by
  let β : R → ℂ × ℂ := fun x => h.base hc hc' m (ι x)
  have hβ : IsLocalDiffeomorph (𝓡 4) 𝓘(ℝ, ℂ × ℂ) ∞ β := fun x =>
    (hι.isLocalDiffeomorph x).comp _ _ (IsLabelling.isLocalDiffeomorph_base (ι x))
  have hβG (g : Fin 2 → ℤˣ) x : β (g • x) = β x := by
    show h.base hc hc' m (ι (g • x)) = _
    rw [hι.map_smul]
    exact IsLabelling.base_smul g (ι x)
  obtain ⟨w, hw, -, hws⟩ := exists_descend isOpen_univ (fun x _ => hβ x) hu.contMDiffOn
    (fun x _ y _ hxy => by
      obtain ⟨g, hg⟩ := IsLabelling.base_eq_iff.1 hxy
      rw [← hι.map_smul] at hg
      rw [← hι.injective hg, huG]) fun _ => 1
  have hr {p : Circle × (ℝ × ℂ)} (hp : 0 < strandHeight c p.2) : ∃ x, β x = strandPoint F p := by
    obtain ⟨y, hy⟩ := h.exists_base_eq_strandPoint (m := m) (hc := hc) (hc' := hc') hp
    obtain ⟨x, rfl⟩ := hιs y
    exact ⟨x, hy⟩
  obtain ⟨z, hz, hz'⟩ := exists_circle_direction (g := fun x => (β x).1)
    (contDiff_fst.comp_contMDiff hβ.contMDiff) fun x => by
      obtain ⟨k, hk⟩ := h.exists_base_eq (ι x)
      exact ne_of_eq_of_ne (congrArg Prod.fst hk) (pointOver_ne_zero _)
  have hp x : strandPoint F (z x, h.place hc hc' m (ι x)) = β x := by
    obtain ⟨k, hk⟩ := h.exists_base_eq (ι x)
    have h1 : (β x).1 = Real.exp (F (h.place hc hc' m (ι x))).1 * k := congrArg Prod.fst hk
    have h2 : z x = k := Circle.ext (by
      rw [hz', h1, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_div_cancel_left₀ _
          (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _))])
    rw [h2]
    exact hk.symm
  have hw1 (p : Circle × (ℝ × ℂ)) (hp0 : 0 < strandHeight c p.2) :
      ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℍ[ℝ]) ∞ (w ∘ strandPoint F) p := by
    obtain ⟨x, hx⟩ := hr hp0
    exact (hx ▸ hws x trivial).comp p (h.isLocalDiffeomorph_strandPoint.contMDiff p)
  have hw2 (p : Circle × (ℝ × ℂ)) (hp0 : 0 < strandHeight c p.2) : ‖(w ∘ strandPoint F) p‖ = 1 := by
    obtain ⟨x, hx⟩ := hr hp0
    rw [comp_apply, ← hx, hw x trivial, hu1]
  have hzG (g : Fin 2 → ℤˣ) x : (z (g • x), h.place hc hc' m (ι (g • x))) =
      (z x, h.place hc hc' m (ι x)) :=
    h.injective_strandPoint (by rw [hp, hp, hβG])
  obtain ⟨H, hH, hH1⟩ := exists_isSliceHomotopy_strand (J := 𝓡 4) (G := Fin 2 → ℤˣ) hc hc' hw1 hw2
    (hz.prodMk (h.contMDiff_place.comp hι.contMDiff)) (fun x => h.height_pos (ι x)) hzG
  exact ⟨H, hH.contMDiff, hH.norm_eq, hH.smul_eq, hH.apply_zero, fun x =>
    (hH1 x).trans ((congrArg w (hp x)).trans (hw x trivial))⟩

/-- The covering of the region is part of the covering of the ring. -/
theorem exists_inclusion : ∃ κ : h.piece hc hc' m → smoothRing.piece m,
    (∀ x, smoothRing.base m (κ x) = h.base hc hc' m x) ∧ Piece.IsPart κ ∧
      Piece.CarriesField κ (fun _ => unitI) fun _ => unitI :=
  IsLabelling.exists_inclusion (smoothRing.isLabelling m)
    (h.isLabelling_region hc hc' isOpen_Ioi Subset.rfl m)
    (h.region_le hc hc' isOpen_Ioi Subset.rfl) RingHole.finrank_ring isLocalFrameOn_ringFrame
    fun _ => unitI

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [ConnectedSpace N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {q : (Fin 2 → ℤˣ) → ℍ[ℝ]}
  {Φ : ℝ × N → h.piece hc hc' m} {r : ℝ}

/-- **The covering of the region is a half** in the covering of the ring, and its time is a function
of the height of the region. -/
theorem exists_isRingHalf (hΦ : IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) univ Φ) (hr : 0 < r)
    (h1 : ∀ p, h.height hc hc' m (Φ p) = strandLevel r p.1)
    (h2 : ∀ x, h.height hc hc' m x < r → x ∈ range Φ)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (ht : IsTwist f q)
    (hpos : ∀ p, 0 < (Matrix.of fun i k => (h.piece hc hc' m).isLocalFrameOn.coeff k (Φ p)
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) Φ p (cylinderFrame f i p))).det) :
    ∃ (A : N → Matrix (Fin 4) (Fin 4) ℝ) (R : TwistedHalf f A fun _ => unitI)
      (τ : R.toPiece → smoothRing.piece m), (R.complexField = fun _ => unitI) ∧
      PreconnectedSpace R.toPiece ∧ R.IsRingHalf (smoothRing.base m) τ ∧ R.IsRingSymmetric τ ∧
      (∀ t y, 0 < t →
        smoothRing.base m (τ (R.neck (t, y))) = h.base hc hc' m (Φ (t + 6, y))) ∧
      range τ = smoothRing.base m ⁻¹' h.region c (isOpen_Ioi (a := (0 : ℝ))) ∧
      ∀ x, r ≤ strandHeight c (G (ballPoint (smoothRing.base m (τ x)))) → R.neckTime x = -1 := by
  obtain ⟨κ, hκ, hκp, hκc⟩ := h.exists_inclusion (hc := hc) (hc' := hc') (m := m)
  obtain ⟨A, R, ι, hcard, hR, hι, hιs, hιc, hιn, hιt⟩ :=
    (h.isProductTube hr h1 h2 hΦ).exists_half (h.isCompact_compl_image hr h1 h2 1) hf ht
      (fun p _ => hpos p) (τ := fun x => strandTime r (h.height hc hc' m x))
      (fun p _ => by rw [h1, strandTime_strandLevel hr]) fun x hx => by
        have h3 : h.height hc hc' m x < r := not_le.1 fun h3 => (strandTime_nonpos hr h3).not_gt hx
        obtain ⟨p, rfl⟩ := h2 x h3
        rw [h1, strandTime_strandLevel hr] at hx
        exact ⟨p, hx, rfl⟩
  have key (y : smoothRing.piece m) (p : Circle × (ℝ × ℂ)) (hp : 0 < strandHeight c p.2)
      (hy : smoothRing.base m y = strandPoint F p) : ∃ z, κ (ι z) = y ∧
        R.neckTime z = lateTime (lateTime (strandTime r (strandHeight c p.2) - 2)) := by
    obtain ⟨x, hx⟩ := h.exists_base_eq_strandPoint (hc := hc) (hc' := hc') (m := m) hp
    obtain ⟨g, hg⟩ := RingHole.base_eq_iff.1 ((hκ x).trans (hx.trans hy.symm))
    obtain ⟨z, hz⟩ := hιs (g • x)
    have h3 : h.base hc hc' m (g • x) = strandPoint F p := (IsLabelling.base_smul g x).trans hx
    refine ⟨z, by rw [hz, hκp.map_smul, hg], ?_⟩
    rw [hιt, hz, height, place, h3, h.symm_ballPoint_strandPoint]
  have := h.preconnectedSpace hr (continuousOn_univ.1 (hΦ.contMDiffOn.continuousOn.mono
    fun _ _ => trivial)) h2
  refine ⟨A, R, κ ∘ ι, hR, ⟨?_⟩, ⟨hcard, hκp.comp hι, ?_, fun x => ?_, ?_,
    fun u hu hu1 huG => h.exists_isUnitHomotopy hι hιs hu hu1 huG⟩, fun x y h3 h4 => ?_,
    fun t y ht => by rw [comp_apply, hκ, hιn t y ht], Subset.antisymm ?_ fun y ⟨p, hp, hp'⟩ => ?_,
    fun x hx => ?_⟩
  · exact isPreconnected_univ.preimage_of_isOpenMap hι.injective hι.isLocalDiffeomorph.isOpenMap
      (by rw [hιs.range_eq])
  · rw [hR]
    exact hκc.comp hιc hκp hι
  · obtain ⟨z, hz⟩ := h.exists_base_eq (ι x)
    rw [comp_apply, hκ, hz]
    exact (h.ringHeight_strandPoint_lt _).le
  · have h3 : IsCompact {p : ℝ × ℂ | 0 ≤ strandHeight c p} :=
      (isCompact_le_strandHeight hc hc').of_isClosed_subset (isClosed_le continuous_const
        (contDiff_strandHeight c).continuous) fun p hp => show -1 ≤ strandHeight c p by
          linarith [show 0 ≤ strandHeight c p from hp]
    refine (IsLabelling.isCompact_preimage_base (hA := smoothRing.isLabelling m)
      (hE := RingHole.finrank_ring) (he := isLocalFrameOn_ringFrame)
        (((isCompact_univ (X := Circle)).prod h3).image
          h.isLocalDiffeomorph_strandPoint.contMDiff.continuous) ?_).closure_of_subset ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact h.strandPoint_mem_part hc hc' hp.2
    · rintro _ ⟨x, rfl⟩
      obtain ⟨z, hz⟩ := h.exists_base_eq (ι x)
      exact ⟨(z, h.place hc hc' m (ι x)), ⟨mem_univ _, (h.height_pos (ι x)).le⟩,
        ((hκ (ι x)).trans hz).symm⟩
  · obtain ⟨k, hk⟩ := h.exists_base_eq (ι x)
    have h5 : smoothRing.base m (κ (ι x)) = strandPoint F (k, h.place hc hc' m (ι x)) :=
      (hκ (ι x)).trans hk
    set v := h.place hc hc' m (ι x)
    have h6 : ballPoint (smoothRing.base m (κ (ι x))) = F v := by
      rw [h5, strandPoint, ballPoint_pointOver]
    obtain ⟨v', hv', hv''⟩ : ∃ v', ballPoint (smoothRing.base m y) = F v' ∧
        strandHeight c v' = strandHeight c v := by
      rcases h4 with h4 | h4
      · exact ⟨v, (Prod.ext (congrArg Real.log h3) h4 : ballPoint (smoothRing.base m y) =
          ballPoint (smoothRing.base m (κ (ι x)))).trans h6, rfl⟩
      · refine ⟨(v.1, -conj v.2), ?_, strandHeight_reflect c v⟩
        rw [h.apply_reflect, ← h6]
        exact Prod.ext (congrArg Real.log h3) h4
    obtain ⟨k', hk'⟩ := exists_pointOver_eq (RingHole.base_mem y).1.1
    obtain ⟨z, hz, hz'⟩ := key y (k', v') (hv''.symm ▸ h.height_pos (ι x)) (by
      rw [strandPoint, ← hv', hk'])
    exact ⟨z, hz, by rw [hz', hιt, hv'']; rfl⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := h.exists_base_eq (ι x)
    exact ⟨(z, h.place hc hc' m (ι x)), h.height_pos (ι x), ((hκ (ι x)).trans hz).symm⟩
  · obtain ⟨z, hz, -⟩ := key y p hp hp'.symm
    exact ⟨z, hz⟩
  · rw [comp_apply, hκ] at hx
    have h3 : strandTime r (h.height hc hc' m (ι x)) ≤ 0 := strandTime_nonpos hr hx
    rw [hιt, lateTime_of_nonpos (t := _ - 2) (by linarith), lateTime_of_nonpos (by norm_num)]

end IsStrandMap

end FurtherProofs.PropertyP
