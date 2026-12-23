/-
Torus ends of twisted spaces are filled.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CutSpace
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.FrameRotation
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CarriedField

/-!
# Filled torus ends

A piece `W` without a compact set is a part of a connected twisted space, and near this set the part
goes out along torus ends.  If the space has other ends, too, then these torus ends are filled by
the piece: the new space contains the old one and the whole of `W`.

## Main results

* `FurtherProofs.PropertyP.TwistedSpace.exists_isFilling`: the other ends.
* `FurtherProofs.PropertyP.TwistedSpace.exists_filledEnds`: the new space.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace} {W : Piece (Fin 2 → ℤˣ) pairTwist} {w : W → ℍ[ℝ]} {U : Opens W}
  {hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U} {σ : W.restrict U hU → X.toPiece}

/-- **The other ends**: the part `σ` goes out along some of the torus ends near the complement of
`U`.  There is a time which is positive on the other ends only. -/
theorem TwistedSpace.exists_isFilling (hUc : IsCompact (U : Set W)ᶜ) (hσ : Piece.IsPart σ)
    (hσ' : ∀ {P : Set X.toPiece}, IsCompact P →
      ∀ᶠ x in 𝓝ˢ (U : Set W)ᶜ, ∀ h : x ∈ U, σ ⟨x, h⟩ ∉ P) :
    ∃ (τ : X.toPiece → ℝ) (n : ℕ) (Φ : Fin n → TorusEnd X.toPiece.frame (Fin 2 → ℤˣ)) (c : ℝ),
      Piece.IsFilling σ τ ∧ IsTorusTime τ Φ ∧ 0 ≤ c ∧
      (∀ x, τ x = -1 ∨ τ x = lateTime (X.time x - c)) ∧
      ∀ O : Set W, IsOpen O → (U : Set W)ᶜ ⊆ O → ∃ r, ∀ x : X.toPiece, r < X.time x →
        (∃ (y : W) (hy : y ∈ U), y ∈ O ∧ σ ⟨y, hy⟩ = x) ∨ τ x = lateTime (X.time x - c) := by
  classical
  let t : X.toPiece → ℝ := X.time
  let Ψ₀ : Fin X.card → TorusEnd X.toPiece.frame (Fin 2 → ℤˣ) := X.ends
  have hX : IsTorusTime t Ψ₀ := X.isEndSystem.toIsTorusTime
  have ht : Continuous t := hX.contMDiff.continuous
  have hσc := hσ.contMDiff.continuous
  -- the images of compact subsets are closed
  have hcl {Q : Set W} (hQ : IsCompact Q) : IsClosed (σ '' {x | x.1 ∈ Q}) := by
    have := Manifold.locallyCompact_of_finiteDimensional (M := X.toPiece) (𝓡 4)
    refine isClosed_of_closure_subset fun y hy => ?_
    obtain ⟨P, hP, hPy⟩ := exists_compact_mem_nhds y
    obtain ⟨O, hO, hUO, hOP⟩ := mem_nhdsSet_iff_exists.1 (hσ' hP)
    obtain ⟨x, hx, rfl⟩ := ((Piece.isCompact_restrict (hU := hU) hQ hO hUO).image
      hσc).isClosed.closure_subset (mem_closure_iff_nhds.2 fun N hN => by
        obtain ⟨_, hz, x, hx, rfl⟩ := mem_closure_iff_nhds.1 hy _ (inter_mem hN hPy)
        exact ⟨σ x, hz.1, x, ⟨hx, fun h => hOP h x.2 hz.2⟩, rfl⟩)
    exact ⟨x, hx.1, rfl⟩
  -- a neighbourhood of the complement of `U`
  obtain ⟨χ, L, hχ, hχG, hL, -, -, hχL, hχZ⟩ := W.isTwist.exists_cutoff hUc
    (fun a x hx h => hx (by simpa using hU a⁻¹ _ h)) isOpen_univ (subset_univ _)
    fun _ _ _ => trivial
  have hχ1 : (U : Set W)ᶜ ⊆ {x | 1 / 2 < χ x} := fun x hx => by
    rw [mem_ofPred, hχZ.self_of_nhdsSet x hx]
    norm_num
  have hO₁ : IsOpen {x | 1 / 2 < χ x} := isOpen_lt continuous_const hχ.continuous
  have hK : IsCompact {x | 1 / 2 ≤ χ x} := hL.of_isClosed_subset
    (isClosed_le continuous_const hχ.continuous) fun x hx => by
      by_contra h
      rw [mem_ofPred, hχL x h] at hx
      norm_num at hx
  let S : Set X.toPiece := σ '' {x | x.1 ∈ {x | 1 / 2 ≤ χ x}}
  have hS : IsClosed S := hcl hK
  have hSo : IsOpen (σ '' {x | x.1 ∈ {x | 1 / 2 < χ x}}) :=
    hσ.isOpenEmbedding.isOpenMap _ (hO₁.preimage continuous_subtype_val)
  obtain ⟨b, hb⟩ := ((Piece.isCompact_restrict (hU := hU) hK hO₁ hχ1).image
    (ht.comp hσc)).bddAbove
  have hSb (x) (hx : x ∈ S) (hbx : b < t x) : x ∈ σ '' {x | x.1 ∈ {x | 1 / 2 < χ x}} := by
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨y, ?_, rfl⟩
    by_contra h
    exact hbx.not_ge (hb ⟨y, ⟨hy, h⟩, rfl⟩)
  have hSG (g : Fin 2 → ℤˣ) (x) : g • x ∈ S ↔ x ∈ S := by
    have h1 (g : Fin 2 → ℤˣ) (x) (hx : x ∈ S) : g • x ∈ S := by
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨g • y, (show (1 : ℝ) / 2 ≤ χ y.1 from hy).trans_eq (hχG g y.1).symm, hσ.map_smul g y⟩
    exact ⟨fun hx => by simpa using h1 g⁻¹ _ hx, h1 g x⟩
  set c : ℝ := |b| + 1
  have hc : 0 ≤ c := by positivity
  have hbc : b < c := (le_abs_self b).trans_lt (lt_add_one _)
  have hSc : {x | x ∉ Sᶜ ∧ c < t x} = σ '' {x | x.1 ∈ {x | 1 / 2 < χ x}} ∩ {x | c < t x} :=
    Set.ext fun x => ⟨fun hx => ⟨hSb x (not_not.1 hx.1) (hbc.trans hx.2), hx.2⟩,
      fun ⟨⟨y, hy, hyx⟩, hx⟩ => ⟨fun h => h ⟨y, (show 1 / 2 < χ y.1 from hy).le, hyx⟩, hx⟩⟩
  obtain ⟨n, Ψ, h1, h2, h3⟩ := hX.exists_ends (V := Sᶜ) hc
    (hS.isOpen_compl.inter (isOpen_lt continuous_const ht))
    (hSc ▸ hSo.inter (isOpen_lt continuous_const ht))
  let τ (x : X.toPiece) : ℝ := if x ∈ S then -1 else lateTime (t x - c)
  have hτS (x) (hx : x ∈ S) : τ x = -1 := if_pos hx
  have hτS' (x) (hx : x ∉ S) : τ x = lateTime (t x - c) := if_neg hx
  have hτs : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ τ := fun x => by
    have h4 : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun x => lateTime (t x - c) :=
      contDiff_lateTime.comp_contMDiff (hX.contMDiff.sub contMDiff_const)
    by_cases hx : x ∈ S
    · refine (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
      rcases lt_or_ge b (t x) with hbx | hbx
      · filter_upwards [hSo.mem_nhds (hSb x hx hbx)] with z hz
        obtain ⟨y, hy, rfl⟩ := hz
        exact hτS _ ⟨y, (show 1 / 2 < χ y.1 from hy).le, rfl⟩
      · filter_upwards [(isOpen_lt ht continuous_const).mem_nhds (hbx.trans_lt hbc)] with z hz
        have hz : t z < c := hz
        by_cases h5 : z ∈ S
        · exact hτS z h5
        · rw [hτS' z h5, lateTime_of_nonpos (by linarith)]
    · refine h4.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hS.isOpen_compl.mem_nhds hx] with z hz using hτS' z hz
  have hτ0 (x) (hx : -1 < τ x) : x ∉ S := fun h => by linarith [hτS x h]
  have hτO {O : Set W} (hO : IsOpen O) (hUO : (U : Set W)ᶜ ⊆ O) : ∃ r, ∀ x ∈ S, r < t x →
      ∃ (y : W) (hy : y ∈ U), y ∈ O ∧ σ ⟨y, hy⟩ = x := by
    obtain ⟨r, hr⟩ := ((Piece.isCompact_restrict (hU := hU) hK hO hUO).image
      (ht.comp hσc)).bddAbove
    refine ⟨r, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ hyr
    by_contra h
    exact hyr.not_ge (hr ⟨y, ⟨hy, fun hyO => h ⟨y.1, y.2, hyO, rfl⟩⟩, rfl⟩)
  refine ⟨τ, n, fun k => (Ψ k).after (c := 2) zero_le_two, c,
    ⟨hσ, hUc, hσ', ?_, fun {O} r hO hUO => ?_⟩,
    ⟨hτs, fun g x => ?_, fun k r y hr => ?_, fun x hx => ?_, fun k l r x y hr h =>
      h3 k l (r + 2) x y (by linarith) h⟩, hc, fun x => ?_, fun O hO hUO => ?_⟩
  · filter_upwards [hO₁.mem_nhdsSet.2 hχ1] with x hx h
    rw [hτS _ ⟨⟨x, h⟩, (show 1 / 2 < χ x from hx).le, rfl⟩]
    norm_num
  · obtain ⟨a, ha⟩ := hτO hO hUO
    have h4 : IsOpen (σ '' {x | x.1 ∈ O}) :=
      hσ.isOpenEmbedding.isOpenMap _ (hO.preimage continuous_subtype_val)
    refine (X.isEndSystem.isCompact_le (max a (|r| + 1 + 2 + c))).of_isClosed_subset ?_
      fun y hy => ?_
    · have h5 : {y | τ y ≤ r ∧ ∀ (x : W) (h : x ∈ U), x ∈ O → σ ⟨x, h⟩ ≠ y} =
          {y | τ y ≤ r} ∩ (σ '' {x | x.1 ∈ O})ᶜ := by
        ext y
        refine and_congr_right fun _ => ⟨?_, fun h x hx hxO hxy => h ⟨⟨x, hx⟩, hxO, hxy⟩⟩
        rintro h ⟨x, hx, rfl⟩
        exact h x.1 x.2 hx rfl
      exact h5 ▸ (isClosed_le hτs.continuous continuous_const).inter h4.isClosed_compl
    · show t y ≤ _
      by_cases hyS : y ∈ S
      · refine (le_of_not_gt fun h => ?_).trans (le_max_left _ _)
        obtain ⟨x, hx, hxO, hxy⟩ := ha y hyS h
        exact hy.2 x hx hxO hxy
      · have h5 := hy.1
        rw [hτS' y hyS] at h5
        have h6 := (lateTime_lt_iff (c := |r| + 1) (by positivity)).1
          (h5.trans_lt ((le_abs_self r).trans_lt (lt_add_one _)))
        exact (show t y ≤ |r| + 1 + 2 + c by linarith).trans (le_max_right _ _)
  · simp only [τ, hSG, hX.smul]
  · obtain ⟨h4, h5⟩ := h1 k (r + 2) y (by linarith)
    show τ ((Ψ k).toFun (r + 2, y)) = r
    rw [hτS' _ h4, h5, add_sub_cancel_right, lateTime_of_ge (by linarith)]
    ring
  · have hxS := hτ0 x (by linarith)
    rw [hτS' x hxS] at hx ⊢
    have h4 := lateTime_pos_iff.1 hx
    obtain ⟨k, y, hk⟩ := h2 x hxS (by linarith)
    refine ⟨k, y, ?_⟩
    show (Ψ k).toFun (lateTime (t x - c) + 2, y) = x
    rw [lateTime_of_ge h4.le, sub_add_cancel, hk]
  · exact (em (x ∈ S)).imp (hτS x) (hτS' x)
  · obtain ⟨r, hr⟩ := hτO hO hUO
    exact ⟨r, fun x hx => (em (x ∈ S)).imp (fun h => hr x h hx) (hτS' x)⟩

/-- **Torus ends are filled** by the piece `W`, if the space has other ends, too. -/
theorem TwistedSpace.exists_filledEnds (hX : X.IsConnected) (hw : Piece.IsField w)
    (hUc : IsCompact (U : Set W)ᶜ) (hUj : ∀ z ∉ U, ∃ y ∈ U, Joined z y) (hσ : Piece.IsPart σ)
    (hσw : Piece.CarriesField σ (fun x : U => w x) X.complexField)
    (hσ' : ∀ {P : Set X.toPiece}, IsCompact P →
      ∀ᶠ x in 𝓝ˢ (U : Set W)ᶜ, ∀ h : x ∈ U, σ ⟨x, h⟩ ∉ P)
    (hend : ∀ r, ∃ x ∉ range σ, r < X.time x) :
    ∃ (Y : TwistedSpace) (F : X.toPiece → Y.toPiece) (s : W → Y.toPiece), Y.IsConnected ∧
      Piece.IsPart F ∧ Piece.CarriesField F X.complexField Y.complexField ∧ Piece.IsPart s ∧
      Piece.CarriesField s w Y.complexField ∧ (∀ x (hx : x ∈ U), F (σ ⟨x, hx⟩) = s x) ∧
      range F = (s '' (U : Set W)ᶜ)ᶜ ∧ ∀ O : Set W, IsOpen O → (U : Set W)ᶜ ⊆ O → ∀ r, ∃ r',
        ∀ x : X.toPiece, r' < X.time x → (∃ (y : W) (hy : y ∈ U), y ∈ O ∧ σ ⟨y, hy⟩ = x) ∨
          r < Y.time (F x) ∧ Piece.IsRotationAt F x := by
  obtain ⟨τ, n, Φ, c, hF, hΦ, hc, hτ, hτO⟩ := exists_isFilling hUc hσ hσ'
  have hfar (r : ℝ) : ∃ x, r < τ x := by
    obtain ⟨r₀, h₀⟩ := hτO univ isOpen_univ (subset_univ _)
    obtain ⟨x, hx, hxr⟩ := hend (max r₀ (|r| + 2 + c))
    have h1 := (h₀ x ((le_max_left _ _).trans_lt hxr)).resolve_left fun ⟨y, hy, _, hyx⟩ =>
      hx ⟨_, hyx⟩
    have h2 := (le_max_right r₀ (|r| + 2 + c)).trans_lt hxr
    refine ⟨x, ?_⟩
    rw [h1, lateTime_of_ge (by linarith [abs_nonneg r])]
    linarith [le_abs_self r]
  have hpos (x) (hx : 0 < τ x) : τ x = X.time x - c - 2 := by
    have h1 := (hτ x).resolve_left (by linarith)
    rw [h1] at hx ⊢
    exact lateTime_of_ge (lateTime_pos_iff.1 hx).le
  have hends : Piece.HasEnds τ := fun D hD hDG hDn r => by
    obtain ⟨x, hx⟩ := hfar r
    exact ⟨x, (hX.2 D hD hDG hDn).superset trivial, hx⟩
  have hv : Piece.IsEndField (V := X.toPiece) X.complexField τ := by
    obtain ⟨r, hr⟩ := X.isEndField.exists_leftCommutator
    refine ⟨X.isEndField.contMDiff, X.isEndField.mul_self, X.isEndField.smul,
      X.isEndField.exists_bound, max r 0, fun x hx => hr x ?_⟩
    linarith [hpos x ((le_max_right r 0).trans_lt hx), le_max_left r 0]
  obtain ⟨Y, F, s, b, hYn, hFp, hs, hFc, hsc, hFs, hFs', hY, hYt, hYr⟩ := hF.exists_twistedSpace hΦ
    (fun z hz => by
      obtain ⟨y, hy, hzy⟩ := hUj z hz
      exact ⟨y, hy, hzy, fun r => hends.exists_joined hΦ.smul r _⟩) hv hw.contMDiff hw.mul_self
    hw.smul hσw
  refine ⟨Y, F, s, ⟨?_, fun D hD hDG hDn => ?_⟩, hFp, hFc, hs, hsc, hFs, ?_,
    fun O hO hUO r => ?_⟩
  · obtain ⟨x, hx⟩ := hfar 0
    obtain ⟨k, -⟩ := hΦ.exists_eq x hx
    exact hYn ▸ k.pos
  · have h1 (z) (hz : z ∉ U) : ∃ x, F x ∈ D ↔ s z ∈ D := by
      obtain ⟨y, hy, hzy⟩ := hUj z hz
      have h2 : Joined (s z) (s y) := hzy.map hs.contMDiff.continuous
      refine ⟨σ ⟨y, hy⟩, ?_⟩
      rw [hFs y hy]
      exact ⟨fun h => hD.connectedComponent_subset h (pathComponent_subset_component _ h2.symm),
        fun h => hD.connectedComponent_subset h (pathComponent_subset_component _ h2)⟩
    have h2 (y : Y.toPiece) : ∃ x, F x ∈ D ↔ y ∈ D := by
      rcases hY y with ⟨x, rfl⟩ | ⟨z, rfl⟩
      · exact ⟨x, Iff.rfl⟩
      · by_cases hz : z ∈ U
        · exact ⟨σ ⟨z, hz⟩, by rw [hFs z hz]⟩
        · exact h1 z hz
    have h3 : F ⁻¹' D = univ := by
      refine hX.2 _ (hD.preimage hFp.contMDiff.continuous) (fun g x hx => ?_) ?_
      · exact (congrArg (· ∈ D) (hFp.map_smul g x)).mpr (hDG g _ hx)
      · obtain ⟨y, hy⟩ := hDn
        obtain ⟨x, hx⟩ := h2 y
        exact ⟨x, hx.2 hy⟩
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨x, hx⟩ := h2 y
    exact hx.1 (h3.superset trivial)
  · ext y
    refine ⟨?_, fun hy => (hY y).elim id ?_⟩
    · rintro ⟨x, rfl⟩ ⟨z, hz, hzx⟩
      exact hz (hFs' x z hzx.symm).1
    · rintro ⟨z, rfl⟩
      have hz : z ∈ U := by
        by_contra h
        exact hy ⟨z, h, rfl⟩
      exact ⟨_, hFs z hz⟩
  · obtain ⟨r₀, h₀⟩ := hτO O hO hUO
    refine ⟨max r₀ (|r| + |b| + c + 4), fun x hx => (h₀ x ((le_max_left _ _).trans_lt hx)).imp_right
      fun h1 => ?_⟩
    have h2 := (le_max_right r₀ (|r| + |b| + c + 4)).trans_lt hx
    have h3 := abs_nonneg r
    have h4 := abs_nonneg b
    rw [lateTime_of_ge (by linarith)] at h1
    have h5 := le_abs_self r
    have h6 := le_abs_self b
    refine ⟨?_, hYr x (by linarith)⟩
    rw [hYt, lateTime_of_ge (by linarith)]
    linarith

end FurtherProofs.PropertyP
