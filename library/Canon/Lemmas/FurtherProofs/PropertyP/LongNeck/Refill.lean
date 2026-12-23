/-
A half in a piece is replaced by another one.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CarriedPart
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Replacement
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.OpenField

/-!
# Refilled pieces

A piece contains a half without torus ends, and another half is put in its place.  If the first
piece is a part of a twisted space, then the second one is a part of another twisted space, which is
the same off the halves.

## Main definitions

* `FurtherProofs.PropertyP.TwistedHalf.IsRefill`: a piece with another half.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsRefill.exists_isPart`: the new piece is a part of the
  union of the new half and the rest of the space.
* `FurtherProofs.PropertyP.TwistedHalf.IsRefill.exists_twistedSpace`: the new space.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {P W : Piece (Fin 2 → ℤˣ) pairTwist}

/-- A half up to a short part of the neck. -/
def core (R : TwistedHalf f A c) : Set R.toPiece := {x | R.neckTime x ≤ 1 / 4}

/-- The piece `W` is the piece `P` with the half `R'` in the place of the half `R`: off the halves
`μ` embeds `W` in `P`, and the necks correspond. -/
structure IsRefill {R R' : TwistedHalf f A c} (s : P → ℍ[ℝ]) (w : W → ℍ[ℝ]) (τ : R.toPiece → P)
    (τ' : R'.toPiece → W) (μ : W → P) : Prop where
  isPart_old : Piece.IsPart τ
  isPart_new : Piece.IsPart τ'
  carriesField_new : Piece.CarriesField τ' R'.complexField w
  isPartOn : Piece.IsPartOn μ (τ' '' R'.core)ᶜ
  mapsTo : MapsTo μ (τ' '' R'.core)ᶜ (τ '' R.core)ᶜ
  apply_neck (t : ℝ) (y : N) : 1 / 4 < t → μ (τ' (R'.neck (t, y))) = τ (R.neck (t, y))
  carriesField : Piece.CarriesField
    (X := W.restrict ⟨(τ' '' R'.core)ᶜ, isPartOn.isOpen⟩ fun g _ => isPartOn.smul_mem g)
    (fun x : (⟨(τ' '' R'.core)ᶜ, isPartOn.isOpen⟩ : Opens W) => μ x)
    (fun x : (⟨(τ' '' R'.core)ᶜ, isPartOn.isOpen⟩ : Opens W) => w x) s
  exists_isCompact : ∃ M, IsCompact M ∧ ∀ x ∉ M, x ∈ τ' '' {z | 0 < R'.time z} ∨
    x ∉ τ' '' R'.core ∧ μ x ∉ closure (range τ)

section

variable {L : TwistedHalf f A c} {R : TwistedHalf f' A' c} {X : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ}

/-- Far out on the right half one is far out in the union. -/
theorem IsUnion.exists_lt_time (h : L.IsUnion R X i k T) (t : ℝ) :
    ∃ r, ∀ y, r < R.time y → t < X.time (k y) := by
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hT := h.one_le
  have hc : Continuous R.time := R.contMDiff_time.continuous
  let O (n : ℕ) : Set X := i.target ∪ k '' (k.source ∩ {y | R.time y < n})
  have hO (n : ℕ) : IsOpen (O n) := i.open_target.union
    (k.isOpen_image_of_subset_source (k.open_source.inter (isOpen_lt hc continuous_const))
      inter_subset_left)
  have hO1 : Monotone O := fun m n hmn => union_subset_union_right _ (image_mono
    (inter_subset_inter_right _ fun y (hy : R.time y < m) => hy.trans_le (Nat.cast_le.2 hmn)))
  obtain ⟨n, hn⟩ := (X.isEndSystem.isCompact_le t).elim_directed_cover O hO (fun x _ => by
    rcases lt_or_ge (σ x) T with h1 | h1
    · exact mem_iUnion.2 ⟨0, .inl (hσ.left.target_eq.superset h1)⟩
    · have h2 : x ∈ k.target := hσ.right.target_eq.superset (show -σ x < T by linarith)
      obtain ⟨n, hn⟩ := exists_nat_gt (R.time (k.symm x))
      exact mem_iUnion.2 ⟨n, .inr ⟨_, ⟨k.map_target h2, hn⟩, k.right_inv h2⟩⟩)
    hO1.directed_le
  refine ⟨n, fun y hy => not_le.1 fun hyt => ?_⟩
  have h0 : 0 < R.time y := (Nat.cast_nonneg n).trans_lt hy
  have h1 : R.neckTime y < 2 * T := by
    rw [R.neckTime_eq_of_time y h0]
    linarith
  rcases hn hyt with h2 | ⟨z, ⟨hz, hzn⟩, hzy⟩
  · have h3 : σ (k y) < T := hσ.left.target_eq.subset h2
    have h4 := hσ.right.apply_eq y h1
    rw [R.neckTime_eq_of_time y h0] at h4
    linarith
  · obtain rfl := k.injOn hz (hσ.right.source_eq.superset h1) hzy
    exact hy.not_gt hzn

/-- Along a torus end of the right half one comes far out. -/
theorem IsUnion.exists_joinedIn (h : L.IsUnion R X i k T) {y : R.toPiece} (hy : 0 < R.time y)
    (t : ℝ) : ∃ x, t < X.time x ∧ JoinedIn (k '' {y | 0 < R.time y}) (k y) x := by
  obtain ⟨r, hr⟩ := h.exists_lt_time t
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hT := h.one_le
  obtain ⟨m, x, hx⟩ := R.exists_toFun_eq y hy
  have hr0 : 0 < max r 0 + 1 := by positivity
  have h1 (s : ℝ) (hs : 0 < s) : 0 < R.time ((R.ends m).toFun (s, x)) :=
    (R.time_toFun m s x hs).symm ▸ hs
  have h2 : ContinuousOn (fun s : ℝ => k ((R.ends m).toFun (s, x))) (Ioi 0) :=
    k.continuousOn.comp ((R.ends m).contMDiffOn_toFun.continuousOn.comp (by fun_prop)
      fun s hs => hs) fun s hs => hσ.right.source_eq.superset
        ((R.neckTime_eq_of_time _ (h1 s hs)).trans_lt (by linarith))
  refine ⟨k ((R.ends m).toFun (max r 0 + 1, x)), hr _ ?_, ?_⟩
  · rw [R.time_toFun m _ x hr0]
    linarith [le_max_left r 0]
  · refine (((convex_Ioi (0 : ℝ)).isPathConnected nonempty_Ioi).image' h2).joinedIn _
      ⟨R.time y, hy, congrArg k hx⟩ _ ⟨_, hr0, rfl⟩ |>.mono ?_
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨_, h1 s hs, rfl⟩

end

variable {L : TwistedHalf f A c} {R R' : TwistedHalf f' A' c} {X X' : TwistedSpace} {s : P → ℍ[ℝ]}
  {w : W → ℍ[ℝ]} {τ : R.toPiece → P} {τ' : R'.toPiece → W} {μ : W → P} {j : P → X.toPiece}
  {l : L.toPiece → X.toPiece} {i : OpenPartialHomeomorph L.toPiece X'}
  {k : OpenPartialHomeomorph R'.toPiece X'} {T : ℝ}

/-- The new piece is a part of the union of the new half and the rest of the space, but for the
complex structure. -/
theorem IsRefill.exists_isPart [Nonempty N] (h : IsRefill s w τ τ' μ) (hj : Piece.IsPart j)
    (hL : L.IsComplement l (j ∘ τ)) (hX' : L.IsUnion R' X' i k T) :
    ∃ (ι : X.toPiece → X'.toPiece) (σ : W → X'.toPiece),
      Piece.IsPartOn ι (j '' (τ '' R.core))ᶜ ∧ Piece.IsPart σ ∧
      ι '' (j '' (τ '' R.core))ᶜ = (σ '' (τ' '' R'.core))ᶜ ∧
      (∀ x, l x ∉ range (j ∘ τ) → ι (l x) = i x) ∧
      (∀ x ∉ τ' '' R'.core, σ x = ι (j (μ x))) ∧ ∀ x, R'.neckTime x < 1 / 2 → σ (τ' x) = k x := by
  obtain ⟨ι, hι, hιR, hιl, hιn⟩ := hL.exists_isPartOn hX'
  obtain ⟨ν, hν⟩ := hX'.exists_isLongNeck
  have hT := hX'.one_le
  have hR : j ∘ τ '' {x | R.neckTime x ≤ 1 / 4} = j '' (τ '' R.core) := image_comp j τ _
  rw [hR] at hι hιR
  have hk : Piece.IsPartOn (X := R'.toPiece) (Y := X'.toPiece) k {x | R'.neckTime x < 1 / 2} := by
    have h1 : ∀ x, R'.neckTime x < 1 / 2 → R'.neckTime x < 2 * T := fun x hx => by linarith
    exact Piece.isPartOn_of_identification hν.right.identification
      (isOpen_lt R'.isNeckTimeFunction.contMDiff.continuous continuous_const)
      (fun x hx => hν.right.source_eq.superset (h1 x hx))
      (fun g x hx => (R'.isNeckTimeFunction.smul g x).trans_lt hx)
      fun g x hx => hν.right.map_smul g x (h1 x hx)
  have hμ : MapsTo (fun x => j (μ x)) (τ' '' R'.core)ᶜ (j '' (τ '' R.core))ᶜ := fun x hx h1 =>
    h.mapsTo hx (hj.injective.mem_set_image.1 h1)
  have : Nonempty R'.toPiece := ⟨R'.neck (1, Classical.arbitrary N)⟩
  obtain ⟨σ, hσ, hσk, hσμ⟩ := h.isPart_new.exists_union (C := R'.core)
    (U := {x | R'.neckTime x < 1 / 2}) (fun x (hx : R'.neckTime x ≤ 1 / 4) => hx.trans_lt (by
      norm_num)) hk (hι.comp ((Piece.isPartOn_univ.2 hj).comp h.isPartOn fun _ _ => trivial) hμ)
    (fun z hz hz' => by
      have h1 : 1 / 4 < R'.neckTime z := not_le.1 hz'
      obtain ⟨y, hy⟩ := R'.isProductEnd.isNeckEnd.exists_eq z (show 0 < R'.neckTime z by linarith)
      have h2 : R'.neckTime z ∈ Ioo (1 / 4 : ℝ) (1 / 2) := ⟨h1, hz⟩
      rw [← hy]
      exact (congrArg (ι ∘ j) (h.apply_neck _ y h1)).trans (hιn _ h2 y)) fun x hx =>
        hιR.subset (mem_image_of_mem ι (hμ hx))
  refine ⟨ι, σ, hι, hσ, hιR.trans (congrArg compl ?_), hιl, hσμ, hσk⟩
  rw [image_image]
  exact image_congr fun x (hx : R'.neckTime x ≤ 1 / 4) => (hσk x (hx.trans_lt (by norm_num))).symm

/-- **A half in a piece is replaced** in a twisted space which contains the piece.  The new space
`Y` is the union of the new half and the rest of the space, up to the frame and the complex
structure. -/
theorem IsRefill.exists_twistedSpace [Nonempty N] (h : IsRefill s w τ τ' μ) (hw : Piece.IsField w)
    (hj : Piece.IsPart j) (hjs : Piece.CarriesField j s X.complexField)
    (hL : L.IsComplement l (j ∘ τ)) (hX' : L.IsUnion R' X' i k T)
    (hd : ∀ x, x ∈ τ' '' R'.core ∨ μ x ∈ closure (range τ) →
      ∃ y, 0 < R'.time y ∧ Joined x (τ' y)) :
    ∃ (Y : TwistedSpace) (ι : X.toPiece → Y.toPiece) (σ : W → Y.toPiece)
      (g : X'.toPiece → Y.toPiece), Piece.IsPartOn ι (j '' (τ '' R.core))ᶜ ∧ Piece.IsPart σ ∧
      Piece.CarriesField σ w Y.complexField ∧
      ι '' (j '' (τ '' R.core))ᶜ = (σ '' (τ' '' R'.core))ᶜ ∧
      (∀ x ∉ τ' '' R'.core, σ x = ι (j (μ x))) ∧ Piece.IsPart g ∧ Function.Surjective g ∧
      (∀ x, l x ∉ range (j ∘ τ) → ι (l x) = g (i x)) ∧
      ∃ K, IsCompact K ∧ ∀ x ∉ K, ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∀ i,
        mfderiv (𝓡 4) (𝓡 4) g x (X'.toPiece.frame i x) = ∑ j, A i j • Y.toPiece.frame j (g x) := by
  obtain ⟨ι, σ, hι, hσ, hισ, hιl, hσμ, hσk⟩ := h.exists_isPart hj hL hX'
  obtain ⟨ν, hν⟩ := hX'.exists_isLongNeck
  have hT := hX'.one_le
  have hτ := h.isPart_old
  -- the part off the halves
  let U₁ : Opens W := ⟨{x | x ∉ τ' '' R'.core ∧ μ x ∉ closure (range τ)},
    h.isPartOn.contMDiffOn.continuousOn.isOpen_inter_preimage h.isPartOn.isOpen
      isClosed_closure.isOpen_compl⟩
  have hcl {Z : Piece (Fin 2 → ℤˣ) pairTwist} {ρ : R.toPiece → Z} (hρ : Piece.IsPart ρ)
      (g : Fin 2 → ℤˣ) {x : Z} (hx : x ∉ closure (range ρ)) : g • x ∉ closure (range ρ) := by
    intro h1
    have h2 := map_mem_closure (t := range ρ) (Z.isTwist.contMDiff_smul g⁻¹).continuous h1 (by
      rintro _ ⟨y, rfl⟩
      exact ⟨g⁻¹ • y, hρ.map_smul _ _⟩)
    exact hx (by rwa [inv_smul_smul] at h2)
  have hU₁ (g : Fin 2 → ℤˣ) : ∀ x ∈ U₁, g • x ∈ U₁ := fun x hx =>
    ⟨h.isPartOn.smul_mem g hx.1, (h.isPartOn.map_smul g hx.1).symm ▸ hcl hτ g hx.2⟩
  have h1 : Piece.CarriesField (X := W.restrict U₁ hU₁) (fun x : U₁ => σ x) (fun x : U₁ => w x)
      X'.complexField := by
    have hμ := h.isPartOn.mono U₁.2 hU₁ fun x hx => hx.1
    have h1 := hjs.comp (h.carriesField.mono h.isPartOn.isPart_restrict hU₁ fun x hx => hx.1) hj
      hμ.isPart_restrict
    let V : Opens X.toPiece := ⟨(closure (range (j ∘ τ)))ᶜ, isClosed_closure.isOpen_compl⟩
    have hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V := fun g x => hcl (hj.comp hτ) g
    have hμV (x : U₁) : j (μ x) ∈ V := fun h2 => x.2.2 (by
      rw [range_comp] at h2
      rwa [hj.isOpenEmbedding.isInducing.closure_eq_preimage_closure_image])
    have hVR : (V : Set X.toPiece) ⊆ (j '' (τ '' R.core))ᶜ := fun x hx hx' => hx (subset_closure (by
      rw [← image_comp] at hx'
      exact image_subset_range _ _ hx'))
    obtain ⟨h2, h3⟩ := hL.isEmbedding_restrict hX' (hι.mono V.2 hV hVR) hιl
      (disjoint_left.2 fun x hx hx' => hx (subset_closure hx'))
    obtain ⟨h4, h5⟩ := (hj.comp hμ.isPart_restrict).codRestrict h1 V hV hμV
    have h6 := (h2.carriesField (s := fun x : V => X.complexField x.1) (s' := X'.complexField)
      fun x : V => h3 x x.2).comp h5 h2.isPart h4
    exact (congrArg (Piece.CarriesField (X := W.restrict U₁ hU₁) · _ _)
      (funext fun x : U₁ => hσμ x x.2.1)).mpr h6
  -- the torus ends of the new half
  let U₂ : Opens W := ⟨τ' '' {x | 0 < R'.time x}, h.isPart_new.isOpenEmbedding.isOpenMap _
    (isOpen_lt continuous_const R'.contMDiff_time.continuous)⟩
  have hU₂ (g : Fin 2 → ℤˣ) : ∀ x ∈ U₂, g • x ∈ U₂ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨g • x, hx.trans_eq (R'.time_smul g x).symm, h.isPart_new.map_smul g x⟩
  have h2 : Piece.CarriesField (X := W.restrict U₂ hU₂) (fun x : U₂ => σ x) (fun x : U₂ => w x)
      X'.complexField := by
    obtain ⟨r, hr, hr1, hr2⟩ := h.isPart_new.exists_inverse h.carriesField_new U₂ hU₂
      (image_subset_range _ _)
    let O : Opens R'.toPiece := ⟨{x | 0 < R'.time x},
      isOpen_lt continuous_const R'.contMDiff_time.continuous⟩
    have hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O := fun g x hx =>
      lt_of_lt_of_eq (show 0 < R'.time x from hx) (R'.time_smul g x).symm
    have hOk (x : O) : R'.neckTime x < 1 / 2 := by
      rw [R'.neckTime_eq_of_time x x.2]
      norm_num
    have hOT (x : O) : R'.neckTime x < 2 * T := (hOk x).trans (by linarith)
    have hrO (y : U₂) : r y ∈ O :=
      h.isPart_new.injective.mem_set_image.1 ((hr y).symm ▸ y.2 : τ' (r y) ∈ τ' '' _)
    obtain ⟨h4, h5⟩ := hr1.codRestrict hr2 O hO hrO
    have h6 : Piece.IsEmbedding (X := R'.toPiece.restrict O hO) (Y := X'.toPiece)
        fun x : O => k x := Piece.isEmbedding_of_identification hν.right.identification
        (fun x hx => hν.right.source_eq.superset (hOT ⟨x, hx⟩)) fun g x hx =>
          hν.right.map_smul g x (hOT ⟨x, hx⟩)
    have h7 := (h6.carriesField (s := fun x : O => R'.complexField x.1) (s' := X'.complexField)
      fun x : O => hX'.complexField_right x (hν.right.source_eq.superset (hOT x))).comp h5 h6.isPart
        h4
    exact (congrArg (Piece.CarriesField (X := W.restrict U₂ hU₂) · _ _) (funext fun x : U₂ =>
      (congrArg σ (hr x)).symm.trans (hσk _ (hOk ⟨_, hrO x⟩)))).mpr h7
  have hσU (U : Opens W) (hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U) :
      Piece.IsPart (X := W.restrict U hU) fun x : U => σ x :=
    hσ.comp (Piece.isEmbedding_val U hU).isPart
  have h3 := h1.union (hσU U₁ hU₁) h2 (hσU U₂ hU₂) (O := U₁ ⊔ U₂) (fun g x => Or.imp (hU₁ g x)
    (hU₂ g x)) rfl (disjoint_left.2 fun x hx hx' => by
      obtain ⟨y, hy, rfl⟩ := hx'
      refine hx.1 ⟨y, ?_, rfl⟩
      rw [core, mem_ofPred, R'.neckTime_eq_of_time y hy]
      norm_num)
  have hUc : IsCompact ((U₁ ⊔ U₂ : Opens W) : Set W)ᶜ := by
    obtain ⟨M, hM, hM'⟩ := h.exists_isCompact
    exact hM.of_isClosed_subset (U₁ ⊔ U₂).2.isClosed_compl fun x hx => by
      by_contra h4
      exact hx (hM' x h4).symm
  have : Nonempty W := ⟨τ' (R'.neck (1, Classical.arbitrary N))⟩
  obtain ⟨Y, g, -, hg, hgs, hgw, -, -, K, hK, hgK⟩ := TwistedSpace.exists_carriesField hσ hw hUc h3
    fun z hz => by
      obtain ⟨y, hy, hzy⟩ := hd z (by
        by_contra! h4
        exact hz (.inl h4))
      refine ⟨τ' y, .inr ⟨y, hy, rfl⟩, hzy, fun t => ?_⟩
      have hk (x) (hx : 0 < R'.time x) : σ (τ' x) = k x := hσk x (by
        rw [R'.neckTime_eq_of_time x hx]
        norm_num)
      obtain ⟨x, hx, hyx⟩ := hX'.exists_joinedIn hy t
      refine ⟨x, hx, (hk y hy).symm ▸ hyx.mono ?_⟩
      rintro _ ⟨v, hv, rfl⟩ ⟨u, hu, huv⟩
      exact hu (.inr ⟨v, hv, hσ.injective ((hk v hv).trans huv.symm)⟩)
  refine ⟨Y, g ∘ ι, g ∘ σ, g, (Piece.isPartOn_univ.2 hg).comp hι (mapsTo_univ _ _), hg.comp hσ, hgw,
    ?_, fun x hx => congrArg g (hσμ x hx), hg, hgs, fun x hx => congrArg g (hιl x hx), K, hK, hgK⟩
  rw [image_comp, hισ, image_compl_eq ⟨hg.injective, hgs⟩, image_comp]

end TwistedHalf

end FurtherProofs.PropertyP
