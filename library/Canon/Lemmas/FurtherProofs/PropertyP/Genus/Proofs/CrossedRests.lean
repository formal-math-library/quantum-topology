/-
The rests of twisted spaces which are joined crosswise at a neck of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ExchangeJoin
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SumExchange
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.JoinedCylinder
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SplitRests
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumJoins

/-!
# Rests of spaces which are joined crosswise

Two twisted spaces contain the same neck of genus two, and they are joined crosswise at these necks
to a third space.  Then this space without its two necks is the disjoint union of the two spaces
without their necks.

## Main result

* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder.exists_isRest_exchange`
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold TopologicalSpace
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MulAction (Fin 2 → ℤˣ) N] [CompactSpace N] [T2Space N] [Nonempty N]
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {K : SurfaceNeck} {Φ : ℝ × N → K.piece}
  {X : Bool → TwistedSpace} {Z Y : TwistedSpace} {e : ∀ i, (X i).toPiece → Z.toPiece}
  {k : ∀ i, K.piece → (X i).toPiece} {d : Bool → K.piece → Y.toPiece} {V : Opens Z.toPiece}
  {hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V} {ι : Z.toPiece.restrict V hV → Y.toPiece}

/-- **The rest of a space which is joined crosswise** from two other ones is the disjoint union of
their rests.  The ends of the neck of the space `X a` become those of the necks `π a l` of `Y`. -/
theorem SurfaceNeck.IsCylinder.exists_isRest_exchange (hK : K.IsCylinder Φ f)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) (ht : IsTwist f pairTwist)
    (hZ : Z.IsSum X e) (hX : ∀ i, (X i).IsConnected) (hY : Y.IsConnected)
    (hk : ∀ i, K.IsIn (X i) (k i)) (hkc : ∀ i, (K.cut (hk i).isPart).IsConnected)
    (hVe : ∀ i x, e i x ∈ V ↔ x ∈ K.outside (hk i).isPart)
    (h : K.IsExchange (fun i => e i ∘ k i) (fun i => e (!i) ∘ k (!i)) d ι) :
    ∃ (A : N → Matrix (Fin 4) (Fin 4) ℝ) (b : N → ℍ[ℝ]) (π : Bool → Unit × Bool → Bool)
      (L : TwistedHalf (sheetsFrame Prod.snd f) (turnAtEnd Prod.snd fun _ : Bool × ℤˣ => A)
        fun y => b (Sheets.proj y))
      (M : ∀ _ : Bool, TwistedHalf (sheetsFrame (fun l : Unit × Bool => tubeEnd.symm l.2) f)
        (turnAtEnd (fun l : Unit × Bool => tubeEnd.symm l.2) fun _ => A)
        fun y => b (Sheets.proj y)) (m : ∀ a, (M a).toPiece → L.toPiece)
      (p : L.toPiece → Y.toPiece) (p' : ∀ a, (M a).toPiece → (X a).toPiece) (ε : ℤˣ)
      (ε' : Bool → ℤˣ),
      ((∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A y i k) ∧
        (∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) ∧
        ∀ (g : Fin 2 → ℤˣ) y, A (g • y) = A y) ∧
      (ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ b ∧ (∀ y, b y * b y = -1) ∧
        ∀ (g : Fin 2 → ℤˣ) y, b (g • y) = b y) ∧
      (∀ a, Bijective (π a)) ∧ (∀ a l, π (!a) l = !π a l) ∧
      L.IsSum M (fun a => Sheets.map (fun l => (π a l, tubeEnd.symm l.2)) id) m ∧
      L.IsRest (sheetsFrame (fun _ => 1) f) (fun y => A (Sheets.proj y))
        (fun y => b (Sheets.proj y)) (fun s => Sheets.map (fun a => (a, s)) id) Y
        (fun q => d (Sheets.index q.2) (Φ (q.1, Sheets.proj q.2))) p ε ∧
      ∀ a, (M a).IsRest (sheetsFrame (fun _ => 1) f) (fun y => A (Sheets.proj y))
        (fun y => b (Sheets.proj y)) (fun s => Sheets.map (fun i => (i, tubeEnd s)) id) (X a)
        (fun q => k a (Φ (q.1, Sheets.proj q.2))) (p' a) (ε' a) := by
  have he : ∀ i, Piece.IsPart (e i) := fun i => (hZ.isEmbedding i).isPart
  have hee : ∀ {i j x y}, e i x = e j y → i = j := fun {i j x y} h =>
    congrArg Sigma.fst (hZ.bijective.1 (a₁ := ⟨i, x⟩) (a₂ := ⟨j, y⟩) h)
  obtain ⟨V', -, hcut, -, hVe'⟩ :=
    SurfaceNeck.exists_isCut_of_isSum hZ (fun i => (hk i).isPart) hkc fun i => (hX i).1
  obtain rfl : V' = V := Opens.ext (Set.ext fun z => by
    obtain ⟨⟨i, x⟩, rfl⟩ := hZ.bijective.2 z
    exact (hVe' i x).trans (hVe i x).symm)
  have hlog : ∀ x : K.piece, Real.log ‖K.plane x‖ = 0 ↔ ‖K.plane x‖ = 1 := fun x => by
    have h0 : 0 < ‖K.plane x‖ := norm_pos_iff.2 (SurfaceNeck.plane_ne_zero x)
    rw [Real.log_eq_zero]
    constructor
    · rintro (h1 | h1 | h1) <;> linarith
    · exact fun h1 => .inr (.inl h1)
  have h1 := h.isJoin (G := id) (τ := fun x => Real.log ‖K.plane x‖) (κ := fun j => e j ∘ k j)
    (i := false) Piece.IsPart.id surjective_id (fun x => by
      have h0 : 0 < ‖K.plane x‖ := norm_pos_iff.2 (SurfaceNeck.plane_ne_zero x)
      exact ⟨Real.log_neg_iff h0, Real.log_pos_iff h0.le⟩)
    (fun i j hij => disjoint_left.2 fun z ⟨x, hx⟩ ⟨y, hy⟩ => hij (hee (hx.trans hy.symm))) rfl rfl
    (fun j hj => by
      obtain rfl : j = true := Bool.eq_true_of_not_eq_false hj
      exact ⟨rfl, rfl⟩) hcut
  obtain ⟨τ, s, hτ, hτ0, h2⟩ := hK.exists_isJoin h1
  have hτ1 : ∀ x, τ x = 0 ↔ ‖K.plane x‖ = 1 := fun x => (hτ0 x).trans (hlog x)
  have hD : ∀ a D, Piece.IsSide {x | ∀ y, τ y = 0 → k a y ≠ x} D → D.Nonempty →
      ∀ t, ∃ x ∈ D, t < (X a).time x := fun a D hD ⟨w, hw⟩ t => by
    have h3 : ∀ x, x ∈ K.outside (hk a).isPart ↔ ∀ y, τ y = 0 → k a y ≠ x := fun x =>
      ⟨fun h3 y hy hyx => h3 ⟨y, (hτ1 y).1 hy, hyx⟩,
        fun h3 ⟨y, hy, hyx⟩ => h3 y ((hτ1 y).2 hy) hyx⟩
    have h4 := (hkc a).forall_mem (Piece.isEmbedding_val (K.outside (hk a).isPart)
      (K.smul_mem_outside (hk a).isPart)).isPart hD.isOpen hD.isOpen_diff disjoint_sdiff_right
      hD.smul_mem (fun x => or_iff_not_imp_left.2 fun h4 => ⟨(h3 _).1 x.2, h4⟩)
      ⟨⟨w, (h3 w).2 (hD.subset hw)⟩, hw⟩
    obtain ⟨y, hy⟩ := TwistedSpace.exists_notMem_of_isCompact (hX a).1
      (((X a).isEndSystem.isCompact_le t).union (K.isCompact_middle.image
        (hk a).isPart.contMDiff.continuous))
    exact ⟨y, h4 ⟨y, fun h5 => hy (.inr h5)⟩, not_le.1 fun h5 => hy (.inl h5)⟩
  let π : Bool → Unit × Bool → Bool := fun a l => if a = false then s l.2 else !s l.2
  obtain ⟨U, hU, ι', h3, h4, h5, h6, h7⟩ := hZ.exists_isJoin (k := k) (π' := π)
    (fun a => (hk a).isPart) h2 (fun z => by
      obtain ⟨⟨i, x⟩, rfl⟩ := hZ.bijective.2 z
      refine (hVe i x).trans ⟨fun h3 a y hy hyx => ?_, fun h3 ⟨y, hy, hyx⟩ => ?_⟩
      · obtain rfl := hee hyx
        exact h3 ⟨y, (hτ1 y).1 hy, (he _).injective hyx⟩
      · exact h3 i y ((hτ1 y).2 hy) (congrArg (e i) hyx))
    (fun a l => by cases a <;> simp [π]) hD h.exists_time
  obtain ⟨A, b, hA, hA', hAg, hb, hb', hbg, hAb⟩ := hK.exists_turn hf ht
    (hF := K.piece.isLocalFrameOn) (hFt := K.piece.isTwist) (fun i => (h.isIn i).isPart)
    fun i => (h.isIn i).carriesField
  have hπ : ∀ a, Bijective (π a)
    | false => s.bijective.comp (Equiv.uniqueProd Bool Unit).bijective
    | true => Equiv.boolNot.bijective.comp (s.bijective.comp (Equiv.uniqueProd Bool Unit).bijective)
  obtain ⟨L, M, m, p, p', ε, ε', h8, h9, h10⟩ := Piece.exists_isRest_of_forall_isJoin
    hK.isCylinderMap hK.surjective hK.exists_matrix hτ h3 hY hX (fun ⟨i, c⟩ => by
      obtain h8 | h8 : s c = i ∨ (!s c) = i := by cases s c <;> cases i <;> simp
      exacts [⟨false, ((), c), Prod.ext h8 rfl⟩, ⟨true, ((), c), Prod.ext h8 rfl⟩]) h4 h5 h6 h7
    finrank_euclideanSpace_fin hf ht (A := fun _ => A) (fun _ => hA) (fun _ => hA') (fun _ => hAg)
    (b := fun _ => b) (fun _ => hb) (fun _ => hb') (fun _ => hbg) (fun _ _ => rfl) (fun _ _ => rfl)
    hAb
  exact ⟨A, b, π, L, M, m, p, p', ε, ε', ⟨hA, hA', hAg⟩, ⟨hb, hb', hbg⟩, hπ,
    fun a l => by cases a <;> simp [π], h8, h9,
    fun a => (h10 a).1⟩

end FurtherProofs.PropertyP
