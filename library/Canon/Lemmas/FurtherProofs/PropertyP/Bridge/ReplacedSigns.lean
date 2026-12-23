/-
Parts of twisted spaces whose frames are compared up to a sign.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ReplacedPart
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ExchangedNumber
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PeriodicTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SignedUnit
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.TurnedSpace

/-!
# Frames up to a sign

The frame of a part may be that of the twisted space up to unit quaternions which change their sign
by a character of the group.  A connected twisted space has a unit function with the same change of
sign, and in the frame which is turned by this function the sign disappears.  So it does not matter
for the exchange of parts.

## Main results

* `FurtherProofs.PropertyP.Piece.CarriesUpToSign.comp`: maps one after the other.
* `FurtherProofs.PropertyP.TwistedSpace.exists_carriesUpToSign`: the turned space.
* `FurtherProofs.PropertyP.TwistedSpace.exists_carriesField_of_sign`: a part without a sign.
* `FurtherProofs.PropertyP.Piece.Replaces.of_carriesUpToSign`,
  `FurtherProofs.PropertyP.Piece.Hides.of_carriesUpToSign`: exchanged parts.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- A common sign of the quaternions does not matter. -/
theorem pairTurn_sign_smul (s : ℤˣ) (u v : ℍ[ℝ]) :
    pairTurn (((s : ℤ) : ℝ) • u) (((s : ℤ) : ℝ) • v) = pairTurn u v := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · simp [pairTurn_neg]

namespace Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y Z : Piece G q} {ε ε' : G →* ℤˣ} {f : X → Y}
  {g : Y → Z} {s : X → ℍ[ℝ]} {s' : Y → ℍ[ℝ]} {s'' : Z → ℍ[ℝ]}

/-- Maps without a change of sign. -/
theorem carriesUpToSign_one : CarriesUpToSign 1 f s s' ↔ CarriesField f s s' := by
  constructor
  · rintro ⟨u, v, γ, ⟨hu, hu1, huG⟩, ⟨hv, hv1, hvG⟩, ⟨hγ, hγ0, hγG, hγ1⟩, hf, hs⟩
    exact ⟨⟨u, v, γ, hu, hv, hγ, hu1, hv1, hγ0, fun g x => by simpa using huG g x,
      fun g x => by simpa using hvG g x, hγG, hγ1⟩, fun i x => hf i x, hs⟩
  · rintro ⟨T, hT, hs⟩
    exact ⟨T.left, T.right, T.path,
      ⟨T.contMDiff_left, T.norm_left, fun g x => by simp [T.left_smul]⟩,
      ⟨T.contMDiff_right, T.norm_right, fun g x => by simp [T.right_smul]⟩,
      ⟨T.contMDiff_path, T.det_ne_zero, T.path_smul, T.path_zero⟩, hT, hs⟩

/-- Maps one after the other. -/
theorem CarriesUpToSign.comp (hg : CarriesUpToSign ε' g s' s'') (hf : CarriesUpToSign ε f s s')
    (hg' : IsPart g) (hf' : IsPart f) : CarriesUpToSign (ε * ε') (g ∘ f) s s'' := by
  obtain ⟨u, v, γ, ⟨hu, hu1, huG⟩, ⟨hv, hv1, hvG⟩, ⟨hγ, hγ0, hγG, hγ1⟩, hf, hs⟩ := hf
  obtain ⟨u', v', γ', ⟨hu', hu1', huG'⟩, ⟨hv', hv1', hvG'⟩, ⟨hγ', hγ0', hγG', hγ1'⟩, hg, hs'⟩ := hg
  have hfG := hf'.map_smul
  refine ⟨fun x => u x * u' (f x), fun x => v x * v' (f x), fun p => γ p *
    (pairTurn (u p.2) (v p.2) * γ' (p.1, f p.2) * (pairTurn (u p.2) (v p.2))ᵀ), ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ⟨fun i j p => ?_, fun p => ?_, fun k t x => ?_, fun x => ?_⟩, fun i x => ?_, ?_⟩
  · exact contDiff_mul.comp_contMDiff (hu.prodMk_space (hu'.comp hf'.contMDiff))
  · exact fun x => by rw [norm_mul, hu1, hu1', one_mul]
  · exact fun k x => by simp [huG, hfG, huG', smul_smul, mul_comm]
  · exact contDiff_mul.comp_contMDiff (hv.prodMk_space (hv'.comp hf'.contMDiff))
  · exact fun x => by rw [norm_mul, hv1, hv1', one_mul]
  · exact fun k x => by simp [hvG, hfG, hvG', smul_smul, mul_comm]
  · have h := contMDiffAt_pairTurn (I := 𝓘(ℝ).prod (𝓡 4)) (x := p)
      ((hu p.2).comp p contMDiffAt_snd) ((hv p.2).comp p contMDiffAt_snd)
    exact contMDiffAt_mul_apply (fun i j => hγ i j p) (contMDiffAt_mul_apply
      (contMDiffAt_mul_apply h fun i j => (hγ' i j).comp
        (contMDiff_fst.prodMk (hf'.contMDiff.comp contMDiff_snd)) p) fun i j => h j i) i j
  · simp only [Matrix.det_mul, Matrix.det_transpose, det_pairTurn, hu1, hv1, one_pow, mul_one,
      one_mul]
    exact mul_ne_zero (hγ0 p) (hγ0' _)
  · simp only [hγG, huG, hvG, hfG, hγG', pairTurn_sign_smul]
  · dsimp only
    rw [hγ1, hγ1', mul_one, one_mul, transpose_pairTurn, pairTurn_mul_star (hu1 _) (hv1 _)]
  · have h := pairTurn_star_mul (hu1 x) (hv1 x)
    rw [← transpose_pairTurn] at h
    rw [mfderiv_comp_apply x ((hg'.contMDiff _).mdifferentiableAt (by simp))
      ((hf'.contMDiff _).mdifferentiableAt (by simp)), hf, map_sum]
    simp only [_root_.map_smul, hg _ (f x), pairTurn_mul]
    refine (sum_smul_sum_smul _ _ _ _).trans ?_
    simp only [mul_assoc]
    rw [← mul_assoc (pairTurn (u x) (v x))ᵀ, h, one_mul]
    rfl
  · exact fun x => by simp only [Function.comp_apply, hs', hs, star_mul, mul_assoc]

end Piece

/-- **A connected twisted space turned by a unit function** which changes its sign. -/
theorem TwistedSpace.exists_carriesUpToSign {X : TwistedSpace} (hX : X.IsConnected)
    (ε : (Fin 2 → ℤˣ) →* ℤˣ) :
    ∃ (Y : TwistedSpace) (F : X.toPiece → Y.toPiece), Y.IsConnected ∧ Piece.IsPart F ∧
      Function.Surjective F ∧ (∃ K, IsCompact K ∧ ∀ x ∉ K,
        ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∀ i,
          mfderiv (𝓡 4) (𝓡 4) F x (X.toPiece.frame i x) = ∑ j, A i j • Y.toPiece.frame j (F x)) ∧
      Piece.CarriesUpToSign ε F X.complexField Y.complexField := by
  have : Nonempty (Fin X.card) := ⟨⟨0, hX.1⟩⟩
  obtain ⟨u, r, hu, hu1, huε, hut⟩ := X.isEndSystem.exists_isSigned_unit X.isLocalFrameOn X.isTwist
    (by simp) hX.2 ε
  have hr := le_max_right 0 r
  let X₁ := X.reframe X.isLocalFrameOn X.isTwist (le_max_left 0 r) fun _ _ _ => rfl
  have hD : X₁.IsEndRotation fun x => pairTurn (u x) (u x) :=
    ⟨fun i j x => contMDiffAt_pairTurn (hu x) (hu x) i j, fun x => pairTurn_mem (hu1 x) (hu1 x),
      fun g x => by
        have h := huε g x
        exact (congrArg₂ pairTurn h h).trans (pairTurn_sign_smul _ _ _),
      fun k t y ht => by
        have h := hut k (t + (max 0 r + 2)) (1 + (max 0 r + 2)) y (by linarith) (by linarith)
        exact congrArg₂ pairTurn h h⟩
  let Y := X₁.turned hD
  let F : X.toPiece → Y.toPiece := (id : X → X)
  have hu' (x : X) : ‖star (u x)‖ = 1 := (norm_star _).trans (hu1 x)
  have hF (i : Fin 4) (x : X.toPiece) : mfderiv (𝓡 4) (𝓡 4) F x (X.toPiece.frame i x) =
      ∑ j, pairTurn (star (u x)) (star (u x)) i j • Y.toPiece.frame j (F x) := by
    refine (congrArg (fun B => B (X.frame i x)) (mfderiv_id (M := X))).trans ?_
    refine Eq.trans ?_ (sum_smul_sum_smul (V := EuclideanSpace ℝ (Fin 4))
      (pairTurn (star (u x)) (star (u x))) (pairTurn (u x) (u x)) (fun j => X.frame j x) i).symm
    have h (v : Fin 4 → EuclideanSpace ℝ (Fin 4)) :
        ∑ k, (1 : Matrix (Fin 4) (Fin 4) ℝ) i k • v k = v i := by simp [Matrix.one_apply]
    rw [pairTurn_star_mul (hu1 x) (hu1 x)]
    exact (h fun j => X.frame j x).symm
  have hs : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => star (u x) :=
    conjugation.contDiff.comp_contMDiff hu
  have hsG (g : Fin 2 → ℤˣ) (x : X) : star (u (g • x)) = ((ε g : ℤ) : ℝ) • star (u x) := by
    rw [huε, Quaternion.star_smul]
  have hu2 := And.intro hs (And.intro hu' hsG)
  refine ⟨Y, F, hX, ?_, Function.surjective_id, ⟨∅, isCompact_empty, fun x _ =>
    ⟨_, pairTurn_mem (hu' x) (hu' x), fun i => hF i x⟩⟩,
    fun x => star (u x), fun x => star (u x), fun _ => 1, hu2, hu2, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact ⟨Function.injective_id, contMDiff_id, fun _ _ => rfl, fun x => ⟨_, by
      rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (pairTurn_mem (hu' x) (hu' x))).2]
      norm_num, fun i => hF i x⟩⟩
  · exact fun _ _ => contMDiff_const
  · simp
  · exact fun _ _ _ => rfl
  · exact fun _ => rfl
  · exact fun i x => (hF i x).trans (by rw [one_mul])
  · intro x
    rw [star_star]
    exact quaternionTurn_pairTurn (hu1 x) (hu1 x) _

variable {P P₁ Q Q₁ : Piece (Fin 2 → ℤˣ) pairTwist} {M : Type*} {b : P → M} {b₁ : P₁ → M}
  {b' : Q → M} {b₁' : Q₁ → M} {s : P → ℍ[ℝ]} {s₁ : P₁ → ℍ[ℝ]} {s' : Q → ℍ[ℝ]} {s₁' : Q₁ → ℍ[ℝ]}
  {K : Set M} {ε ε' : (Fin 2 → ℤˣ) →* ℤˣ} {n : Counting}

open Piece

/-- **A part which is embedded up to a sign** is embedded without a sign in a turned space. -/
theorem TwistedSpace.exists_carriesField_of_sign {X : TwistedSpace} (hX : X.IsConnected)
    {e : P → P₁} (he : IsPart e) (hes : CarriesUpToSign ε e s s₁) {j : P₁ → X.toPiece}
    (hj : IsPart j) (hjs : CarriesField j s₁ X.complexField) :
    ∃ (Y : TwistedSpace) (F : X.toPiece → Y.toPiece), Y.IsConnected ∧ IsPart F ∧
      Function.Surjective F ∧ (∃ K, IsCompact K ∧ ∀ x ∉ K,
        ∃ A ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∀ i,
          mfderiv (𝓡 4) (𝓡 4) F x (X.toPiece.frame i x) = ∑ j, A i j • Y.toPiece.frame j (F x)) ∧
      CarriesField (F ∘ j ∘ e) s Y.complexField := by
  obtain ⟨Y, F, hY, hF, hFs, hFK, hFε⟩ := exists_carriesUpToSign hX ε
  refine ⟨Y, F, hY, hF, hFs, hFK, carriesUpToSign_one.1 ?_⟩
  have h := hFε.comp ((carriesUpToSign_one.2 hjs).comp hes hj he) hF (hj.comp he)
  rwa [mul_one, show ε * ε = 1 from MonoidHom.ext fun g => Int.units_mul_self _] at h

/-- The images of places which do not meet a part. -/
theorem Place.disjoint_zeros_map {X Y : TwistedSpace} {F : X.toPiece → Y.toPiece} (hF : IsPart F)
    {j : P₁ → X.toPiece} {e : P → P₁} (heb : ∀ x, b₁ (e x) = b x) {p : Place X.toPiece}
    (hp : Disjoint p.zeros (j '' (b₁ ⁻¹' K))) :
    Disjoint (p.map hF).zeros ((F ∘ j ∘ e) '' (b ⁻¹' K)) := by
  rw [(p.isImage_map hF).zeros_eq]
  refine ((disjoint_image_iff hF.injective).2 hp).mono_right ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨j (e x), ⟨e x, (congrArg (· ∈ K) (heb x)).mpr hx, rfl⟩, rfl⟩

/-- Both pieces of an exchange may be changed by frames up to a sign. -/
theorem Piece.Replaces.of_carriesUpToSign (hn : IsInvariant n) (h : Replaces n b b' s s' K)
    {e : P → P₁} (he : IsPart e) (hes : Function.Surjective e) (heb : ∀ x, b₁ (e x) = b x)
    (hec : CarriesUpToSign ε e s s₁) {e' : Q₁ → Q} (he' : IsPart e') (heb' : ∀ x, b' (e' x) = b₁' x)
    (hec' : CarriesUpToSign ε' e' s₁' s') : Replaces n b₁ b₁' s₁ s₁' K := by
  intro X j hj hjs hX
  obtain ⟨Y, F, hY, hF, hFs, hFK, hFj⟩ := TwistedSpace.exists_carriesField_of_sign hX he hec hj hjs
  obtain ⟨Y', j', Z, ι, c, hj', hjs', hY', hι, hc, hnum⟩ := h (hF.comp (hj.comp he)) hFj hY
  obtain ⟨W, E, hW, hE, hEs, hEK, hEj⟩ :=
    TwistedSpace.exists_carriesField_of_sign hY' he' hec' hj' hjs'
  obtain ⟨σ, hσ⟩ := hn.part hX hF hFs hFK
  obtain ⟨σ', hσ'⟩ := hn.part hY' hE hEs hEK
  have hF0 (x : P₁) : ∃ p, b p = b₁ x ∧ F (j (e p)) = F (j x) := by
    obtain ⟨p, rfl⟩ := hes x
    exact ⟨p, (heb p).symm, rfl⟩
  refine ⟨W, E ∘ j' ∘ e', F ⁻¹' Z, E ∘ ι ∘ F, ((σ' : ℤ) : ℚ) * c * ((σ : ℤ) : ℚ),
    hE.comp (hj'.comp he'), hEj, hW,
    ⟨?_, fun x hx => ?_, ?_, fun {x y} hxy hx => ?_, fun {x} hx => ?_⟩, ?_,
    fun l l' hl hlZ hll' => ?_⟩
  · exact (hF.isOpenEmbedding.isInducing.isCompact_preimage_iff fun y _ => hFs y).2 hι.isCompact
  · obtain ⟨p, hp, hpx⟩ := hι.subset_image hx
    exact ⟨e p, (congrArg (· ∈ K) (heb p)).mpr hp, hF.injective hpx⟩
  · refine (isPartOn_univ.2 hE).comp (hι.isPartOn.comp ((isPartOn_univ.2 hF).mono ?_ ?_
      (subset_univ _)) fun x hx => hx) (mapsTo_univ _ _)
    · exact hι.isPartOn.isOpen.preimage hF.contMDiff.continuous
    · exact fun g x hx => (congrArg (· ∈ Zᶜ) (hF.map_smul g x)).mpr (hι.isPartOn.smul_mem g hx)
  · obtain ⟨p, hp, hpx⟩ := hF0 x
    obtain ⟨g, hg⟩ := hι.apply_eq (x := p) (y := e' y) (by rw [hp, hxy, heb']) (by rwa [hp])
    refine ⟨g, ?_⟩
    have hg : ι (F (j (e p))) = g • j' (e' y) := hg
    rw [hpx] at hg
    exact (congrArg E hg).trans (hE.map_smul _ _)
  · rintro ⟨y, hy⟩
    refine hι.notMem_range (x := F x) ?_ ⟨e' y, hE.injective hy⟩
    rintro ⟨p, hp⟩
    exact hx ⟨e p, hF.injective hp⟩
  · have h1 (s : ℤˣ) : ((s : ℤ) : ℚ) ≠ 0 := by exact_mod_cast s.ne_zero
    exact mul_ne_zero (mul_ne_zero (h1 _) hc) (h1 _)
  · have h1 : List.Forall₂ (Place.IsImage F) l (l.map (Place.map hF)) :=
      List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ => p.isImage_map hF)
    have h2 : ∀ p ∈ l.map (Place.map hF), p.region ⊆ Zᶜ := by
      rintro _ hp' x hx hxZ
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
      obtain ⟨y, hy, rfl⟩ := hx
      exact disjoint_left.1 (hlZ p hp).2 hy hxZ
    have h3 : ∀ l : List (Place Y.toPiece), (∀ p ∈ l, p.region ⊆ Zᶜ) →
        ∃ l', List.Forall₂ (Place.IsImage ι) l l' := fun l hl => by
      induction l with
      | nil => exact ⟨[], .nil⟩
      | cons p l ih =>
        obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 hl
        obtain ⟨p', hp'⟩ := Place.exists_isImage hι.isPartOn h1
        obtain ⟨l', hl'⟩ := ih h2
        exact ⟨p' :: l', .cons hp' hl'⟩
    obtain ⟨m, hm⟩ := h3 _ h2
    have h4 := (IsSeparated.of_isImage hF h1).1 hl
    have h5 := Place.forall₂_isImage_of_apply_eq (F := E ∘ ι) h1 hll' fun _ _ _ _ => rfl
    have h6 := hσ' m l' ((IsSeparated.of_injOn hι.isPartOn.injOn
      (fun p hp x hx => h2 p hp hx.1) hm).1 h4)
      (Place.forall₂_isImage_of_apply_eq hm h5 fun _ _ _ _ => rfl)
    have h7 := hnum _ m h4 (fun p hp => ⟨?_, disjoint_left.2 (h2 p hp)⟩) hm
    · rw [h6, Int.cast_mul, h7, hσ l _ hl h1, Int.cast_mul]
      ring
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
      exact Place.disjoint_zeros_map hF heb (hlZ r hr).1

/-- A piece which makes all numbers zero does so with another frame up to a sign. -/
theorem Piece.Hides.of_carriesUpToSign (hn : IsInvariant n) (h : Hides n b s K) {e : P → P₁}
    (he : IsPart e) (heb : ∀ x, b₁ (e x) = b x) (hec : CarriesUpToSign ε e s s₁) :
    Hides n b₁ s₁ K := by
  intro X j hj hjs hX l hl hlK
  obtain ⟨Y, F, hY, hF, hFs, hFK, hFj⟩ := TwistedSpace.exists_carriesField_of_sign hX he hec hj hjs
  obtain ⟨σ, hσ⟩ := hn.part hX hF hFs hFK
  have h1 : List.Forall₂ (Place.IsImage F) l (l.map (Place.map hF)) :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ => p.isImage_map hF)
  have h2 := h (hF.comp (hj.comp he)) hFj hY _ ((IsSeparated.of_isImage hF h1).1 hl) fun p hp => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
    exact Place.disjoint_zeros_map hF heb (hlK r hr)
  rw [hσ l _ hl h1] at h2
  exact (mul_eq_zero.1 h2).resolve_left σ.ne_zero

end FurtherProofs.PropertyP
