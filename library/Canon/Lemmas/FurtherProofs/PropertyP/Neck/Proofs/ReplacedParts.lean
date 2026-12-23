/-
Parts are replaced over the neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ReplacedPart
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ConnectedUnion
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Proofs.ReplacedHalves

/-!
# Replaced parts over the neck of genus two

A piece contains a half of genus two, which is replaced by two other halves.  If one of the new
pieces makes all numbers zero, then the old piece can be replaced by the other one.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsRefill.exists_joined`
* `FurtherProofs.PropertyP.Piece.IsRefilled.exists_isExchange`: the twisted space with the new
  piece.
* `FurtherProofs.PropertyP.IsFramedNeck.replaces`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

open InstantonFloer.Closed (OrientedFrame)
open Piece

section Refill

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {P Q W : Piece (Fin 2 → ℤˣ) pairTwist} {B : Type*} {b : P → B} {b' : Q → B}
  {L : TwistedHalf f A c} {X : TwistedSpace} {s : P → ℍ[ℝ]} {s' : Q → ℍ[ℝ]} {K : Set B}
  {j : P → X.toPiece} {l : L.toPiece → X.toPiece}

/-- From everywhere in the new half one gets to a torus end, if it has one. -/
theorem TwistedHalf.IsRefill.exists_joined {R R' : TwistedHalf f A c}
    [PreconnectedSpace R'.toPiece] {w : W → ℍ[ℝ]} {τ : R.toPiece → P} {τ' : R'.toPiece → W}
    {μ : W → P} (h : IsRefill s w τ τ' μ) (hR' : 0 < R'.card) {x : W}
    (hx : x ∈ τ' '' R'.core ∨ μ x ∈ closure (range τ)) :
    ∃ y, 0 < R'.time y ∧ Joined x (τ' y) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) R'.toPiece
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 4)) W
  have h0 : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨y, hy⟩ : ∃ y, 0 < R'.time y :=
    ⟨(R'.ends ⟨0, hR'⟩).toFun (1, 0), by rw [R'.time_toFun _ _ _ one_pos]; exact one_pos⟩
  have : ConnectedSpace R'.toPiece := { toNonempty := ⟨y⟩ }
  have := pathConnectedSpace_iff_connectedSpace.2 ‹ConnectedSpace R'.toPiece›
  have h1 (z : R'.toPiece) : Joined (τ' z) (τ' y) :=
    (PathConnectedSpace.joined z y).map h.isPart_new.contMDiff.continuous
  refine ⟨y, hy, ?_⟩
  by_cases hxc : x ∈ τ' '' R'.core
  · obtain ⟨z, -, rfl⟩ := hxc
    exact h1 z
  have hxc' : x ∈ (τ' '' R'.core)ᶜ := hxc
  have : Nonempty W := ⟨x⟩
  obtain ⟨ν, hν, hνμ⟩ := h.isPartOn.exists_inverse
  have h2 := (hν.contMDiffAt (mem_image_of_mem μ hxc')).continuousAt.preimage_mem_nhds
    ((h.isPartOn.isOpen.pathComponentIn x).mem_nhds (by
      rw [hνμ x hxc']
      exact mem_pathComponentIn_self hxc'))
  obtain ⟨_, ⟨hz, u, hu, huz⟩, z, rfl⟩ := mem_closure_iff_nhds.1 (hx.resolve_left hxc) _
    (Filter.inter_mem h2 (hν.isOpen.mem_nhds (mem_image_of_mem μ hxc')))
  rw [mem_preimage, ← huz, hνμ u hu] at hz
  have h3 : 1 / 4 < R.neckTime z := not_le.1 fun h3 => h.mapsTo hu ⟨z, h3, huz.symm⟩
  obtain ⟨v, hv⟩ := R.isProductEnd.isNeckEnd.exists_eq z (h0.trans h3)
  rw [← hv, ← h.apply_neck _ v h3] at huz
  obtain rfl := h.isPartOn.injOn hu (by
    rintro ⟨z', hz', hzz⟩
    rw [h.isPart_new.injective hzz] at hz'
    exact h3.not_ge ((R'.isProductEnd.height (_, v) (h0.trans h3)).symm.trans_le hz')) huz
  exact hz.joined.trans (h1 _)

/-- **A half of a part is replaced** in a connected twisted space. -/
theorem Piece.IsRefilled.exists_isExchange [ConnectedSpace N]
    {R R' : TwistedHalf (fun i y => -f i y) (fun y => -A y) c} {τ : R.toPiece → P}
    [PreconnectedSpace R'.toPiece] (h : IsRefilled b b' s s' K τ R') (hR : R.card = 0)
    (hR' : 0 < R'.card) (hτK : IsCompact (closure (range τ))) (hK : closure (range τ) ⊆ b ⁻¹' K)
    (hb : ∀ x y, b x = b y → ∃ g : Fin 2 → ℤˣ, g • x = y) (hj : IsPart j)
    (hjs : CarriesField j s X.complexField) (hX : X.IsConnected) (hL : L.IsComplement l (j ∘ τ)) :
    ∃ (Y : TwistedSpace) (j' : Q → Y.toPiece) (ι : X.toPiece → Y.toPiece), IsPart j' ∧
      CarriesField j' s' Y.complexField ∧ Y.IsConnected ∧
      IsExchange b b' K j j' (j '' closure (range τ)) ι ∧
      L.IsReplacement R' l (range (j ∘ τ)) ι ∧
      ∀ x ∉ j '' (b ⁻¹' K), ∀ y, b' y ∈ K → ι x ≠ j' y := by
  obtain ⟨W, w, τ', μ, m, h, hw, hm, hms, hm1, hm2⟩ := h
  obtain ⟨X', i, k, hX'⟩ := L.exists_isUnion R' le_rfl
  obtain ⟨Y, ι, σ, g, hι, hσ, hσw, hισ, hσμ, hg, hgs, hιl, hgK⟩ :=
    h.exists_twistedSpace hw hj hjs hL hX' fun x hx => h.exists_joined hR' hx
  have hXc : X'.IsConnected := by
    refine hL.isConnected hR (hj.comp h.isPart_old) hX' (fun V hV hVg => ?_) (fun S hS hS' => ?_) hX
    · rcases isClopen_iff.1 hV with rfl | rfl
      · exact ⟨∅, isClopen_empty, by simp, by simp⟩
      · exact ⟨univ, isClopen_univ, by simp, by simp⟩
    · refine (isClopen_iff.1 hS).resolve_left fun h1 => ?_
      have h2 := hS' (R'.neck (1, Classical.arbitrary N)) (by
        rw [R'.isProductEnd.height _ one_pos]
        norm_num)
      rw [h1] at h2
      exact h2
  have hC : j '' (τ '' R.core) ⊆ j '' closure (range τ) :=
    image_mono ((image_subset_range _ _).trans subset_closure)
  have key {x : X.toPiece} (hx : x ∉ j '' (τ '' R.core)) {y : Q} (hxy : ι x = σ (m y)) :
      m y ∉ τ' '' R'.core ∧ x = j (μ (m y)) := by
    have h1 : m y ∉ τ' '' R'.core := fun h1 =>
      hισ.subset (mem_image_of_mem ι hx) (hxy ▸ mem_image_of_mem σ h1)
    exact ⟨h1, hι.injOn hx (fun h2 => h.mapsTo h1 (hj.injective.mem_set_image.1 h2))
      (hxy.trans (hσμ _ h1))⟩
  refine ⟨Y, σ ∘ m, ι, hσ.comp hm, hσw.comp hms hσ hm, (hg.isConnected_iff hgs).1 hXc,
    ⟨hτK.image hj.contMDiff.continuous, image_mono hK, hι.mono
      (hτK.image hj.contMDiff.continuous).isClosed.isOpen_compl (fun g x hx => ?_)
      (compl_subset_compl.2 hC), fun {x y} hxy hx => ?_, ?_⟩,
    ⟨X', i, k, 1, g, hX', hg, hgs, hιl, hgK⟩, fun x hx y hy hxy => ?_⟩
  · rintro ⟨z, hz, hzx⟩
    refine hx ⟨g⁻¹ • z, map_mem_closure (P.isTwist.contMDiff_smul g⁻¹).continuous hz ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨g⁻¹ • y, h.isPart_old.map_smul _ _⟩
    · rw [hj.map_smul, hzx, inv_smul_smul]
  · obtain ⟨h1, h2⟩ := hm1 y (hxy ▸ hx)
    obtain ⟨a, rfl⟩ := hb _ _ (h2.trans hxy.symm)
    refine ⟨a, ?_⟩
    rw [hj.map_smul, hι.map_smul a fun h3 => h.mapsTo h1 (hj.injective.mem_set_image.1 h3)]
    exact congrArg (a • ·) (hσμ _ h1).symm
  · rintro x hx ⟨y, hxy⟩
    exact hx ⟨_, (key (fun h1 => hx (image_subset_range _ _ h1)) hxy.symm).2.symm⟩
  · obtain ⟨h1, rfl⟩ := key (fun h1 => hx (image_mono hK (hC h1))) hxy
    exact hx ⟨_, hm2 y hy h1, rfl⟩

end Refill

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  [MulAction (Fin 2 → ℤˣ) N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {P Q Q' : Piece (Fin 2 → ℤˣ) pairTwist} {B : Type*} {b : P → B} {b' : Q → B} {b'' : Q' → B}
  {s : P → ℍ[ℝ]} {s' : Q → ℍ[ℝ]} {s'' : Q' → ℍ[ℝ]} {K : Set B}

/-- **Replaced parts**: a half `R` of genus two in the piece `P` is replaced by the half `R'` or by
the half `R''`.  If the piece with `R''` makes all numbers zero, then `P` can be replaced by the
piece with `R'`. -/
theorem IsFramedNeck.replaces (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low)
    {M M' : TwistedHalf f.toFun A c}
    {R R' R'' : TwistedHalf (fun i y => -f.toFun i y) (fun y => -A y) c} (hM : 0 < M.card)
    (h₁ : ∃ n ≠ 0, M.HasNumber R' n) (h₂ : ∃ n ≠ 0, M.HasNumber R'' n)
    (h₃ : ∃ n ≠ 0, M'.HasNumber R n) (h₄ : ∃ n ≠ 0, M'.HasNumber R' n) (h₅ : M'.HasNumber R'' 0)
    (hR : R.card = 0) (hR' : 0 < R'.card) (hR'' : 0 < R''.card)
    (hu : ∀ u : R.toPiece → ℍ[ℝ], ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u → (∀ x, ‖u x‖ = 1) →
      (∀ (g : Fin 2 → ℤˣ) x, u (g • x) = u x) → ∃ H, IsUnitHomotopy H u)
    {τ : R.toPiece → P} (hτ : CarriesField τ R.complexField s)
    (hτK : IsCompact (closure (range τ))) (hK : closure (range τ) ⊆ b ⁻¹' K)
    (hb : ∀ x y, b x = b y → ∃ g : Fin 2 → ℤˣ, g • x = y)
    (h : IsRefilled b b' s s' K τ R') (h' : IsRefilled b b'' s s'' K τ R'')
    (hh : Hides number b'' s'' K) : Replaces number b b' s s' K := by
  have := hN.preconnectedSpace
  have : ConnectedSpace N := { toNonempty := ⟨up 0⟩ }
  intro X j hj hjs hX
  have hτP : IsPart τ := by
    obtain ⟨W, w, τ', μ, l, h, -⟩ := h
    exact h.isPart_old
  obtain ⟨U, hU, hUs⟩ := hjs.comp hτ hj hτP
  obtain ⟨H, hH⟩ := hu _ U.contMDiff_left U.norm_left U.left_smul
  obtain ⟨H', hH'⟩ := hu _ U.contMDiff_right U.norm_right U.right_smul
  obtain ⟨L, l, hL⟩ := X.exists_isComplement R hR (hj.comp hτP) hU hH hH' hUs
  have h1 {M : TwistedHalf f.toFun A c}
      {R : TwistedHalf (fun i y => -f.toFun i y) (fun y => -A y) c} {n : ℤ} (h : M.HasNumber R n) :
      PreconnectedSpace R.toPiece := by
    obtain ⟨X, i, k, T, h, hX⟩ := h.exists_isUnion
    exact h.symm.preconnectedSpace hX
  have := h1 h₁.choose_spec.2
  have := h1 h₂.choose_spec.2
  obtain ⟨Y, j', ι, hj', hjs', hY, hι, hιL, -⟩ :=
    h.exists_isExchange hR hR' hτK hK hb hj hjs hX hL
  obtain ⟨Y', j'', ι', hj'', hjs'', hY', -, hιL', hι'⟩ :=
    h'.exists_isExchange hR hR'' hτK hK hb hj hjs hX hL
  have hφK : closure (range (j ∘ τ)) ⊆ j '' (b ⁻¹' K) := by
    rw [range_comp]
    exact (closure_minimal (image_mono subset_closure)
      (hτK.image hj.contMDiff.continuous).isClosed).trans (image_mono hK)
  obtain ⟨c, hc, H⟩ := hN.exists_forall_number_eq_mul_of_isReplacement hM h₁ h₂ h₃ h₄ h₅ hX hY hY'
    (hj.comp hτP) hL hιL hιL' hφK fun n hn hnK => hh hj'' hjs'' hY' n hn fun p hp =>
      disjoint_left.2 <| by
        rintro z hz ⟨y, hy, rfl⟩
        obtain ⟨x, hxK, hxy⟩ := hnK p hp hz
        exact hι' x hxK y hy hxy
  exact ⟨Y, j', _, ι, c, hj', hjs', hY, hι, hc, fun n n' hn hnK =>
    H n n' hn fun p hp => (hnK p hp).1⟩

end FurtherProofs.PropertyP
