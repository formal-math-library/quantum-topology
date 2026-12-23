/-
The rest of a space without a separating neck of genus two, as a piece of a net.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.EvenFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetDegree
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetSum

/-!
# Rests with even limits

A separating neck of genus two is taken out of a twisted space, and the rest has two sides.  With
data in general position it is a piece of a net.  If the degree of one side is even, then so are the
limits of all solutions at the end of this side.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsSum.exists_neck_mem`: the components of the parts.
* `FurtherProofs.PropertyP.TwistedHalf.IsSum.exists_forall_isRegular_even`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (Form OrientedFrame chernSimons)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [MulAction (Fin 2 → ℤˣ) N] [ConnectedSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {ht : IsTwist f.toFun pairTwist}
  {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N} {V : Set N}
  {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
  {T : NeckTerm f.isFrame (Fin 3 → ℤˣ)} {δ : ℝ}
  {e : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf e A c} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] {ϑ : Type}
  [Fintype ϑ] {l : List (Place L.toPiece)} {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ} {Z : Type} [Fintype Z]
  {k : Z → Unit → Fin 3 → ℤˣ}
  {z : Z → (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece)}
  {ξ : Z → Fin 4 → L.toPiece → ℍ[ℝ]} {w : Z → N → ℍ[ℝ]}

/-- The limits are even on a half with one end and even degree. -/
private theorem apply_zero_eq_of_isRegular (hN : IsGenusTwoNeck (𝓡 3) d d' up low)
    (hq : IsNeckTwist pairTwist d d') (hef : e = f.toFun)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {r : ℝ≥0}
    (h : (L.netPiece he (fun _ : Unit => id) P C k z ξ w).IsRegular r (fun _ => 1) (fun _ => T) V
      (SliceTerm.signFlow ht K₀ δ 1 - L.degree δ))
    (hT : T.IsRegular ht V K₀) (hK₀ : K₀ ∈ symmOps _)
    (hTs : ∀ s, ∃ g g', IsNeckFrame f.isFrame pairTwist d d' up low (T.point s) s g g')
    (hTδ : ∀ s, ∃ n : ℤ, boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _)
        (connectionTerm ht f.isFrame (hT.isNeckSystem.isQuietSystem.isCritical s).1 +
          T.term.operator (hT.isNeckSystem.isQuietSystem.isCritical s).1) =
            4 * n - Finset.card {k : Fin 2 | s (![1, 0] k) = -1})
    (hL : Even (L.degree δ)) (v : Z) : k v () 0 = k v () 1 := by
  subst hef
  obtain ⟨S, X, hTX, -, hSX, hF⟩ := h
  have hX : ∀ k, X k = T.point (k ()) := fun k => by
    funext i y
    refine (hTX.form_eq k () i y).trans ?_
    simp
  obtain ⟨m, hm⟩ := hL
  refine hF.apply_zero_eq hN ht hq (fun k => (hSX.isQuietSystem.isCritical k).1)
    (s := fun k => k ()) (fun k => ?_) (e := m) (fun k => ?_) v
  · rw [hX]
    exact hTs _
  · obtain ⟨n, hn⟩ := hTδ (k ())
    refine ⟨n, ?_⟩
    have h1 : T.term.level ht K₀ (hT.isNeckSystem.isQuietSystem.isCritical (k ())).1 =
        SliceTerm.signFlow ht K₀ δ 1 + T.term.level ht (δ • ContinuousLinearMap.id ℝ _)
          (hT.isNeckSystem.isQuietSystem.isCritical (k ())).1 :=
      (SliceTerm.level_eq_add hK₀ (smul_id_mem_symmOps δ) _).trans (by
        simp only [SliceTerm.signFlow, Units.val_one, Int.cast_one, one_mul]
        rfl)
    have h2 : T.term.level ht (δ • ContinuousLinearMap.id ℝ _)
        (hT.isNeckSystem.isQuietSystem.isCritical (k ())).1 =
        ((4 * n - Finset.card {i : Fin 2 | k () (![1, 0] i) = -1} : ℤ) : ℝ) -
          2 * chernSimons f (T.point (k ())) :=
      congrArg (fun F : ℤ => (F : ℝ) - 2 * chernSimons f (T.point (k ()))) hn
    rw [hX, hm, Fintype.sum_unique]
    rw [show (default : Unit) = () from rfl, hT.level_eq, h1, h2]
    push_cast
    ring

/-- A half with one end has data in general position. -/
private theorem exists_forall_isRegular_side {s : ℤˣ}
    (hes : e = fun i y => ((s : ℤ) : ℝ) • f.toFun i y) (hT : T.IsRegular ht V K₀)
    (hK₀ : K₀ ∈ symmOps _)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    {κ : Type*} [Finite κ] {Ψ : κ → TorusColumn (𝓡 3) N (Fin 2 → ℤˣ)} (hΨ : IsColumnSystem V Ψ)
    (hV : IsOpen V) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V)
    (hL : ∀ y, ∃ z, L.neck (1, z) ∈ connectedComponent y) (hl : IsSeparated l)
    (hlV : ∀ p ∈ l, p.zeros ⊆ L.startPart V) (hlz : ∀ p ∈ l, ∃ z, p.zeros ⊆ connectedComponent z)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    (L.weightedOperator δ).IsFredholm ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ b₀ : ℝ≥0, ∀ r ≥ b₀,
      ∃ (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
        (C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) (Fin n) ℂ) (Z : Type)
        (_ : Fintype Z) (k : Z → Unit → Fin 3 → ℤˣ) (z : _) (ξ : _) (w : _),
        (L.netPiece he (fun _ : Unit => id) P C k z ξ w).IsRegular r (fun _ => s) (fun _ => T) V
          (SliceTerm.signFlow ht K₀ δ s - L.degree δ) := by
  obtain ⟨o', ⟨e', he', he''⟩, hF⟩ := exists_orientedFrame he
  obtain rfl : e' = e := hF
  have hts : IsTwist e' pairTwist := by
    rw [hes]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using ht
    · simpa using ht.neg
  have hid : IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ) (fun i y => ((s : ℤ) : ℝ) • f.toFun i y) e'
      id := by
    rw [← hes]
    exact ⟨(Diffeomorph.refl (𝓡 3) N ∞).isLocalDiffeomorph, injective_id, fun _ _ => rfl,
      fun i y => by simp⟩
  have hb := (Equiv.uniqueSigma fun _ : Unit => N).bijective
  have h1 : ⋃ _ : Unit, id '' V = V := (iUnion_const _).trans (image_id V)
  obtain ⟨n₀, h⟩ := TwistedHalf.exists_forall_isRegular_netPiece (g := ⟨e', he', he''⟩)
    (E := Unit) (φ := fun _ => id) (σ := fun _ => s) (T := fun _ => T) (ι := Unit)
    (L := fun _ => L) (fun _ => hid) hb hts (fun _ => hT) hK₀ hδ hΨ hV hVG (fun _ => hL)
    (l := fun _ => l) (fun _ => hl) (fun _ => by rwa [h1]) fun _ => hlz
  refine ⟨isFredholm_copies (fun _ => hid) hb hδ he hts L, n₀, fun n hn => ?_⟩
  obtain ⟨b₀, h⟩ := h n hn
  refine ⟨b₀, fun r hr => ?_⟩
  simpa using h r hr ()

/-- The components of the parts of a half meet the neck if those of the half do. -/
theorem TwistedHalf.IsSum.exists_neck_mem {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [MulAction (Fin 2 → ℤˣ) N]
    {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
    {α : Type} {K : α → Type} [∀ a, TopologicalSpace (K a)]
    [∀ a, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (K a)] [∀ a, MulAction (Fin 2 → ℤˣ) (K a)]
    {e : ∀ a, Fin 3 → (y : K a) → TangentSpace (𝓡 3) y} {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ}
    {b : ∀ a, K a → ℍ[ℝ]} {O : TwistedHalf f A c} {M : ∀ a, TwistedHalf (e a) (B a) (b a)}
    {φ : ∀ a, K a → N} {j : ∀ a, (M a).toPiece → O.toPiece} (h : O.IsSum M φ j)
    (hO : ∀ y, ∃ z, O.neck (1, z) ∈ connectedComponent y) (a : α) (y : (M a).toPiece) :
    ∃ z, (M a).neck (1, z) ∈ connectedComponent y := by
  obtain ⟨z, hz⟩ := hO (j a y)
  rw [connectedComponent_eq_image (h.isEmbedding a).isOpenEmbedding
    (Piece.isClosedEmbedding_sigma h.isEmbedding h.bijective a).isClosed_range] at hz
  obtain ⟨x, hx, hxz⟩ := hz
  obtain ⟨⟨b, z⟩, rfl⟩ := h.bijective_slices.2 z
  have h1 := h.bijective.1 (a₁ := ⟨a, x⟩) (a₂ := ⟨b, (M b).neck (1, z)⟩)
    (hxz.trans (h.neck_eq b 1 z one_pos))
  cases h1
  exact ⟨z, hx⟩

/-- **The rest of a space without a separating neck** as a piece of a net, if the degree of one of
its sides is even.  All solutions have even limits at the end of this side. -/
theorem TwistedHalf.IsSum.exists_forall_isRegular_even [MeasurableSpace (Sheets ℤˣ N)]
    [BorelSpace (Sheets ℤˣ N)] {B : Sheets ℤˣ N → Matrix (Fin 4) (Fin 4) ℝ}
    {b : Sheets ℤˣ N → ℍ[ℝ]} {O : TwistedHalf (sheetsFrame id f.toFun) B b}
    [MeasurableSpace O.toPiece] [BorelSpace O.toPiece] {A : ℤˣ → N → Matrix (Fin 4) (Fin 4) ℝ}
    {c : ℤˣ → N → ℍ[ℝ]}
    {M : ∀ s : ℤˣ, TwistedHalf (fun i y => ((s : ℤ) : ℝ) • f.toFun i y) (A s) (c s)}
    [∀ s, MeasurableSpace (M s).toPiece] [∀ s, BorelSpace (M s).toPiece]
    {j : ∀ s, (M s).toPiece → O.toPiece} (hM : O.IsSum M Sheets.mk j)
    (hO : ∀ y, ∃ z, O.neck (1, z) ∈ connectedComponent y)
    (hN : IsGenusTwoNeck (𝓡 3) d d' up low) (hq : IsNeckTwist pairTwist d d')
    {T : ℤˣ → NeckTerm f.isFrame (Fin 3 → ℤˣ)} (hT : ∀ s, (T s).IsRegular ht V K₀)
    (hK₀ : K₀ ∈ symmOps _)
    (hTs : ∀ s, ∃ g g', IsNeckFrame f.isFrame pairTwist d d' up low ((T 1).point s) s g g')
    (hTδ : ∀ s, ∃ n : ℤ, boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _)
        (connectionTerm ht f.isFrame ((hT 1).isNeckSystem.isQuietSystem.isCritical s).1 +
          (T 1).term.operator ((hT 1).isNeckSystem.isQuietSystem.isCritical s).1) =
            4 * n - Finset.card {k : Fin 2 | s (![1, 0] k) = -1})
    (hE : Even ((M 1).degree δ))
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    {κ : Type*} [Finite κ] {Ψ : κ → TorusColumn (𝓡 3) N (Fin 2 → ℤˣ)} (hΨ : IsColumnSystem V Ψ)
    (hV : IsOpen V) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V)
    {n : ∀ s, List (Place (M s).toPiece)} (hn : ∀ s, IsSeparated (n s))
    (hnM : ∀ s, ∀ p ∈ n s, p.region ⊆ {x | (M s).neckTime x < 1 / 2})
    {l : List (Place O.toPiece)} {i : (Σ s, Fin (n s).length) ≃ Fin l.length}
    (hl : ∀ s m, ((n s).get m).IsImage (j s) (l.get (i ⟨s, m⟩)))
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (sheetsFrame id f.toFun) univ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ b₀ : ℝ≥0, ∀ r ≥ b₀,
      ∃ (P : Perturbation (I := 𝓡 4) O.toPiece.frame pairTwist)
        (C : Insertions O.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) (Fin n) ℂ) (Z : Type)
        (_ : Fintype Z) (k : Z → ℤˣ → Fin 3 → ℤˣ) (z : _) (ξ : _) (w : _),
        (O.netPiece hf Sheets.mk P C k z ξ w).IsRegular r (fun s => s) T V
          (∑ s, SliceTerm.signFlow ht K₀ δ s - O.degree δ) ∧ ∀ v, k v 1 0 = k v 1 1 := by
  have he : ∀ s : ℤˣ, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i y => ((s : ℤ) : ℝ) • f.toFun i y) univ := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using f.isFrame
    · simpa using isLocalFrameOn_neg_fun f.isFrame
  choose hF n₀ h using fun s => exists_forall_isRegular_side (L := M s) rfl (hT s) hK₀ hδ hΨ hV hVG
    (hM.exists_neck_mem hO s) (hn s) (fun p hp x hx h => (h.not_gt (hnM s p hp hx.1)).elim)
    (fun p _ => ⟨(M s).neck (1, up 0), fun x _ => by
      obtain ⟨z, hz⟩ := hM.exists_neck_mem hO s x
      have h1 : (M s).neck (1, z) ∈ connectedComponent ((M s).neck (1, up 0)) :=
        (M s).neck_mem_connectedComponent one_pos one_pos
          (PreconnectedSpace.connectedComponent_eq_univ (up 0) ▸ trivial)
      rw [connectedComponent_eq h1, ← connectedComponent_eq hz]
      exact mem_connectedComponent⟩) (he s)
  refine ⟨Finset.univ.sup n₀, fun n hn => ?_⟩
  choose b₀ h using fun s => h s n ((Finset.le_sup (Finset.mem_univ s)).trans hn)
  refine ⟨Finset.univ.sup b₀, fun r hr => ?_⟩
  choose P C Z hZ k z ξ w h using fun s => h s r ((Finset.le_sup (Finset.mem_univ s)).trans hr)
  obtain ⟨P', C', k', z', ξ', w', h1, h2, -⟩ := NetPiece.exists_sum (O := O) (φ := Sheets.mk)
    (p := fun s => (M s).netPiece (he s) (fun _ : Unit => id) (P s) (C s) (k s) (z s) (ξ s) (w s))
    (ν := Equiv.sigmaUnique ℤˣ fun _ => Unit) (χ := Sheets.mk) (σ := fun s => s) (T := T) hM hf
    (isTwist_sheetsFrame ht) (fun a e y => rfl) hl fun s => h s
  have h3 : ∑ s, SliceTerm.signFlow ht K₀ δ s - O.degree δ =
      ∑ s, (SliceTerm.signFlow ht K₀ δ s - (M s).degree δ) := by
    rw [hM.degree_eq_sum hF, Finset.sum_sub_distrib, Int.cast_sum]
  rw [h3]
  refine ⟨P', C', ∀ s, Z s, inferInstance, k', z', ξ', w', h2, fun v => ?_⟩
  have h4 := apply_zero_eq_of_isRegular hN hq (by simp) (he 1) (h 1) (hT 1) hK₀ hTs hTδ hE (v 1)
  have h5 := h1 v 1 ()
  exact (congrFun h5 0).trans (h4.trans (congrFun h5 1).symm)

end FurtherProofs.PropertyP
