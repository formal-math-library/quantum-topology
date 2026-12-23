/-
Actions of the circle on halves of twisted spaces and on their unions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionMap

/-!
# Actions of the circle on halves

The line acts on two halves of a twisted space.  If both actions are the same on the neck then the
line acts on the union.

## Main definitions

* `FurtherProofs.PropertyP.TwistedHalf.IsCircleHalf`: an action on a half which is given on the
  neck.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_isUnion_ends`: the torus ends of the union are those
  of the halves.
* `FurtherProofs.PropertyP.TwistedHalf.IsCircleHalf.exists_isUnion`: the action on the union.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The line acts on the twisted space.  The ends are moved along one coordinate, with the speed
`ℓ`. -/
structure TwistedSpace.IsCircleSpace (X : TwistedSpace) (g : Fin 2 → ℤˣ) (Θ : ℝ → X → X)
    (ζ : X → ℂ) (ℓ : ℝ) : Prop extends IsCircleAction (𝓡 4) g Θ ζ where
  isCircleEnd (k : Fin X.card) : (X.ends k).IsCircleEnd Θ ζ ℓ

/-- Images of torus ends. -/
theorem TorusEnd.IsCircleEnd.image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
    [ChartedSpace H M'] {G : Type*} [Group G] [MulAction G M] [MulAction G M']
    {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : M') → TangentSpace I x}
    {Φ : TorusEnd e G} {Φ' : TorusEnd e' G} {Θ : ℝ → M → M} {ζ : M → ℂ} {Θ' : ℝ → M' → M'}
    {ζ' : M' → ℂ} {ℓ : ℝ} (h : Φ.IsCircleEnd Θ ζ ℓ) {j : M → M'} (hl : Φ'.length = Φ.length)
    (hj : ∀ p, Φ'.toFun p = j (Φ.toFun p))
    (hΘ : ∀ t y, 0 < t → (∀ s, Θ' s (j (Φ.toFun (t, y))) = j (Θ s (Φ.toFun (t, y)))) ∧
      ζ' (j (Φ.toFun (t, y))) = ζ (Φ.toFun (t, y))) : Φ'.IsCircleEnd Θ' ζ' ℓ := by
  obtain ⟨k, a, h1, h2, h3⟩ := h
  refine ⟨k, a, by rwa [hl], fun s t y ht => ?_, fun t t' y y' ht ht' hy => ?_⟩
  · rw [hj, hj, (hΘ t y ht).1, h2 s t y ht]
  · rw [hj, hj, (hΘ t y ht).2, (hΘ t' y' ht').2, h3 t t' y y' ht ht' hy]

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- **The union of two halves**, with the torus ends of the halves. -/
theorem exists_isUnion_ends [Nonempty N] (L : TwistedHalf f A c)
    (R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c) {T : ℝ} (hT : 1 ≤ T) :
    ∃ (X : TwistedSpace) (i : OpenPartialHomeomorph L.toPiece X)
      (k : OpenPartialHomeomorph R.toPiece X), L.IsUnion R X i k T ∧
      ∀ m, (∃ n, (X.ends m).length = (L.ends n).length ∧
          ∀ p, (X.ends m).toFun p = i ((L.ends n).toFun p)) ∨
        ∃ n, (X.ends m).length = (R.ends n).length ∧
          ∀ p, (X.ends m).toFun p = k ((R.ends n).toFun p) := by
  obtain ⟨X, i, k, σ, h, h1, h2⟩ := exists_isNeckFamily (fun _ : Unit => L) (fun _ : Unit => R) hT
  have hU : L.IsUnion R (X () ()) (i () ()) (k () ()) T := ⟨hT, ⟨σ () (), h.isLongNeck () ()⟩,
    h.apply_eq () (), fun x hx => (h1 () () x hx).2, fun x hx => (h2 () () x hx).2⟩
  replace h := h.isLongNeck () ()
  replace h1 := h1 () ()
  replace h2 := h2 () ()
  generalize X () () = X, i () () = i, k () () = k, σ () () = σ at *
  have hi (m t x) (ht : 0 < t) : (L.ends m).toFun (t, x) ∈ i.source :=
    h.left.source_eq.superset ((L.neckTime_toFun m ht x).trans_lt (by linarith))
  have hk (m t x) (ht : 0 < t) : (R.ends m).toFun (t, x) ∈ k.source :=
    h.right.source_eq.superset ((R.neckTime_toFun m ht x).trans_lt (by linarith))
  let Ψ : Fin L.card ⊕ Fin R.card → TorusEnd X.frame (Fin 2 → ℤˣ) := Sum.elim
    (fun m => (L.ends m).map h.left.identification
      (fun g x hx => h.left.map_smul g x (h.left.source_eq.subset hx)) (hi m))
    fun m => (R.ends m).map h.right.identification
      (fun g x hx => h.right.map_smul g x (h.right.source_eq.subset hx)) (hk m)
  have hΨ : IsEndSystem X.time Ψ := by
    refine ⟨⟨X.isEndSystem.contMDiff, X.isEndSystem.smul, ?_, fun z hz => ?_, ?_⟩,
      X.isEndSystem.isCompact_le⟩
    · rintro (m | m) t x ht
      · exact (h1 _ (hi m t x ht)).1.trans (L.time_toFun m t x ht)
      · exact (h2 _ (hk m t x ht)).1.trans (R.time_toFun m t x ht)
    · obtain ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ := hU.exists_eq_or z
      · rw [(h1 x (h.left.source_eq.superset hx)).1] at hz ⊢
        obtain ⟨m, y, hy⟩ := L.exists_toFun_eq x hz
        exact ⟨Sum.inl m, y, congrArg i hy⟩
      · rw [(h2 x (h.right.source_eq.superset hx)).1] at hz ⊢
        obtain ⟨m, y, hy⟩ := R.exists_toFun_eq x hz
        exact ⟨Sum.inr m, y, congrArg k hy⟩
    · have key (m n t x y) (ht : 0 < t) :
          i ((L.ends m).toFun (t, x)) ≠ k ((R.ends n).toFun (t, y)) := fun h3 => by
        obtain ⟨s, ⟨hs, -⟩, z, h4, -⟩ := hU.exists_neck_eq (h.left.source_eq.subset (hi m t x ht))
          (h.right.source_eq.subset (hk n t y ht)) h3
        have h5 := L.isProductEnd.height (s, z) hs
        rw [h4, L.neckTime_toFun m ht] at h5
        linarith
      rintro (m | m) (n | n) t x y ht h3
      · exact congrArg _ (L.eq_of_toFun_eq m n t x y ht (i.injOn (hi m t x ht) (hi n t y ht) h3))
      · exact absurd h3 (key m n t x y ht)
      · exact absurd h3.symm (key n m t y x ht)
      · exact congrArg _ (R.eq_of_toFun_eq m n t x y ht (k.injOn (hk m t x ht) (hk n t y ht) h3))
  refine ⟨{ X with
    card := L.card + R.card
    ends := Ψ ∘ finSumFinEquiv.symm
    isEndSystem := ⟨⟨hΨ.contMDiff, hΨ.smul, fun m => hΨ.height _, fun z hz => ?_,
      fun m n t x y ht h3 => finSumFinEquiv.symm.injective (hΨ.disjoint _ _ t x y ht h3)⟩,
      hΨ.isCompact_le⟩ }, i, k, ⟨hT, hU.2, hU.3, hU.4, hU.5⟩, fun m => ?_⟩
  · obtain ⟨m, y, hy⟩ := hΨ.exists_eq z hz
    exact ⟨finSumFinEquiv m, y, by simpa using hy⟩
  · obtain ⟨m | m, rfl⟩ := finSumFinEquiv.surjective m
    · exact .inl ⟨m, by simp [Ψ, TorusEnd.map], fun p => by simp [Ψ, TorusEnd.map]⟩
    · exact .inr ⟨m, by simp [Ψ, TorusEnd.map], fun p => by simp [Ψ, TorusEnd.map]⟩

/-- The line acts on the half.  On the neck the maps are `ρ s` and the angle is `η`, and the torus
ends are moved along one coordinate, with the speed `ℓ`. -/
structure IsCircleHalf (R : TwistedHalf f A c) (g : Fin 2 → ℤˣ) (Θ : ℝ → R.toPiece → R.toPiece)
    (ζ : R.toPiece → ℂ) (ρ : ℝ → N → N) (η : N → ℂ) (ℓ : ℝ) : Prop
    extends IsCircleAction (𝓡 4) g Θ ζ where
  apply_neck (s t : ℝ) (y : N) : 0 < t → Θ s (R.neck (t, y)) = R.neck (t, ρ s y)
  angle_neck (t : ℝ) (y : N) : 0 < t → ζ (R.neck (t, y)) = η y
  isCircleEnd (k : Fin R.card) : (R.ends k).IsCircleEnd Θ ζ ℓ

/-- The action keeps the part before a time of the neck. -/
theorem IsCircleHalf.neckTime_lt {R : TwistedHalf f A c} {g : Fin 2 → ℤˣ}
    {Θ : ℝ → R.toPiece → R.toPiece} {ζ : R.toPiece → ℂ} {ρ : ℝ → N → N} {η : N → ℂ} {ℓ : ℝ}
    (h : R.IsCircleHalf g Θ ζ ρ η ℓ) {a : ℝ} (ha : 0 < a) (s : ℝ) {x : R.toPiece}
    (hx : R.neckTime x < a) : R.neckTime (Θ s x) < a := by
  by_contra! h1
  obtain ⟨y, hy⟩ := R.isProductEnd.isNeckEnd.exists_eq _ (ha.trans_le h1)
  have h2 := h.neg_apply s x
  rw [← hy, h.apply_neck _ _ _ (ha.trans_le h1)] at h2
  rw [← h2, R.isProductEnd.height (_, _) (ha.trans_le h1)] at hx
  exact hx.not_ge h1

/-- **Actions of the circle on unions.** -/
theorem IsCircleHalf.exists_isUnion [Nonempty N] {L : TwistedHalf f A c}
    {R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c} {g : Fin 2 → ℤˣ}
    {Θ : ℝ → L.toPiece → L.toPiece} {ζ : L.toPiece → ℂ} {Θ' : ℝ → R.toPiece → R.toPiece}
    {ζ' : R.toPiece → ℂ} {ρ : ℝ → N → N} {η : N → ℂ} {ℓ : ℝ} (hL : L.IsCircleHalf g Θ ζ ρ η ℓ)
    (hR : R.IsCircleHalf g Θ' ζ' ρ η ℓ) {T : ℝ} (hT : 1 ≤ T) :
    ∃ (X : TwistedSpace) (i : OpenPartialHomeomorph L.toPiece X)
      (k : OpenPartialHomeomorph R.toPiece X), L.IsUnion R X i k T ∧
      ∃ Θ'' ζ'', X.IsCircleSpace g Θ'' ζ'' ℓ := by
  obtain ⟨X, i, k, hU, hX⟩ := exists_isUnion_ends L R hT
  obtain ⟨σ, h⟩ := hU.exists_isLongNeck
  obtain ⟨Θ'', ζ'', h1, h2, h3⟩ := Piece.exists_isCircleAction (X := L.toPiece) (Y := R.toPiece)
    (W := X.toPiece) (U := {x | L.neckTime x < 2 * T}) (V := {x | R.neckTime x < 2 * T})
    (l := i) (r := k)
    (Piece.isPartOn_of_identification h.left.identification
      (isOpen_lt L.isNeckTimeFunction.contMDiff.continuous continuous_const)
      h.left.source_eq.superset (fun g x hx => (L.isNeckTimeFunction.smul g x).trans_lt hx)
      h.left.map_smul)
    (Piece.isPartOn_of_identification h.right.identification
      (isOpen_lt R.isNeckTimeFunction.contMDiff.continuous continuous_const)
      h.right.source_eq.superset (fun g x hx => (R.isNeckTimeFunction.smul g x).trans_lt hx)
      h.right.map_smul)
    hU.exists_eq_or hL.toIsCircleAction (fun s x hx => hL.neckTime_lt (by linarith) s hx)
    hR.toIsCircleAction (fun s x hx => hR.neckTime_lt (by linarith) s hx) fun x hx y hy hxy => by
      obtain ⟨t, ⟨ht, ht'⟩, z, rfl, rfl⟩ := hU.exists_neck_eq hx hy hxy
      have ht2 : 0 < 2 * T - t := by linarith
      exact ⟨fun s => by rw [hL.apply_neck _ _ _ ht, hR.apply_neck _ _ _ ht2,
        hU.apply_neck _ _ ht ht'], by rw [hL.angle_neck _ _ ht, hR.angle_neck _ _ ht2]⟩
  refine ⟨X, i, k, hU, Θ'', ζ'', h1, fun m => ?_⟩
  obtain ⟨n, h4, h5⟩ | ⟨n, h4, h5⟩ := hX m
  · exact (hL.isCircleEnd n).image h4 h5 fun t y ht => h2 _ <|
      (L.neckTime_toFun n ht y).trans_lt (by linarith)
  · exact (hR.isCircleEnd n).image h4 h5 fun t y ht => h3 _ <|
      (R.neckTime_toFun n ht y).trans_lt (by linarith)

end TwistedHalf

end FurtherProofs.PropertyP
