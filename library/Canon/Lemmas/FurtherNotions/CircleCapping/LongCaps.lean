/-
Capping with long strips and annuli.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.Precaps
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.CompositeExists

/-!
# Long caps

A family of surfaces gets constant annuli when long strips and annuli are glued between it and the
surfaces that cap its closed boundaries.

## Main results

* `FurtherNotions.CircleCapping.IsLongCapping.exists_isCapped`
-/

open Set Filter Topology Function Manifold OpenClosedTFT StatementNotions.OpenModuli
open ChainFactorization
open FurtherNotions.OpenClosedModuli (collarCentre collarRadius_eq exists_isComposite_eq)
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

section Extent

variable {c o : ℕ}

/-- The part of the half-plane that caps a boundary: for a closed one the half-disc `annulus ρ`, which
has a round hole, and for an open one a half-annulus. -/
def extent (k : Fin c ⊕ Fin o) (ρ : ℝ) : Set (EuclideanHalfSpace 2) :=
  {x | ρ < collarRadius k x ∧ ‖x.1‖ < k.elim (fun _ => 160) fun _ => 8}

/-- The collar of the open boundary of this part is dilated if the other boundary is closed. -/
def widen (k : Fin c ⊕ Fin o) : EuclideanHalfSpace 2 → EuclideanHalfSpace 2 :=
  k.elim (fun _ => dilate) fun _ => id

theorem continuous_collarRadius (k : Fin c ⊕ Fin o) : Continuous fun x => collarRadius k x := by
  simp only [collarRadius_eq]
  fun_prop

theorem isOpen_extent (k : Fin c ⊕ Fin o) (ρ : ℝ) : IsOpen (extent k ρ) :=
  (isOpen_lt continuous_const (continuous_collarRadius k)).inter
    (isOpen_lt continuous_subtype_val.norm continuous_const)

theorem mem_extent_of_collarRadius {k : Fin c ⊕ Fin o} {ρ : ℝ} {x : EuclideanHalfSpace 2}
    (h : ρ < collarRadius k x) (h' : collarRadius k x < 8) : x ∈ extent k ρ := by
  refine ⟨h, ?_⟩
  rcases k with k | k
  · have h1 : ‖!₂[(9 : ℝ), 0]‖ = 9 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp
    have h2 := norm_le_norm_sub_add x.1 !₂[9, 0]
    have h3 : ‖x.1 - !₂[9, 0]‖ < 8 := h'
    show ‖x.1‖ < 160
    linarith
  · exact h'

theorem widen_mem (k : Fin c ⊕ Fin o) {ρ : ℝ} (hρ : 4 / 5 ≤ ρ)
    {z : EuclideanHalfSpace 2} (h : ρ < ‖z.1‖) (h' : ‖z.1‖ < 8) : widen k z ∈ extent k ρ := by
  rcases k with k | k
  · refine ⟨?_, ?_⟩
    · have h1 : ‖!₂[(9 : ℝ), 0]‖ = 9 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp
      have h2 := norm_sub_norm_le (dilate z).1 !₂[9, 0]
      rw [norm_dilate] at h2
      show ρ < ‖(dilate z).1 - !₂[9, 0]‖
      linarith
    · show ‖(dilate z).1‖ < 160
      rw [norm_dilate]
      linarith
  · exact ⟨h, h'⟩

theorem injective_widen (k : Fin c ⊕ Fin o) : Injective (widen k) := by
  rcases k with k | k
  exacts [dilate.injective, injective_id]

theorem isConformalAt_widen (k : Fin c ⊕ Fin o) (x : EuclideanHalfSpace 2) :
    IsConformalAt (fun _ => planeI) (widen k) x := by
  rcases k with k | k
  · exact isConformalAt_dilation _ x
  · exact .of_hasDerivAt ((Diffeomorph.refl (𝓡∂ 2) _ ∞).isLocalDiffeomorph x) (hasDerivAt_id _)
      (.of_forall fun _ => rfl)

end Extent

variable {L : Type u} {α : OpenClosedBoundary L} {β γ : OpenBoundary L} {m n : ℕ}
  {e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin β.1.numOpen}

/-- One coordinate for each boundary of a family that consists of annuli and strips which cap the
boundaries and do not move. -/
structure IsLongCapping (A : OpenClosedFamily α β.1 n)
    (e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin β.1.numOpen)
    (H : Fin α.numClosed ⊕ Fin α.numOpen → EuclideanHalfSpace 2 → A.carrier) : Prop where
  incoming : ∀ k b z, A.incoming k b z = H k (contract k z.1)
  outgoing : ∀ k b (z : halfAnnulus), A.outgoing (.inr (e k)) b z = H k (widen k z.1)
  isConformalAt : ∀ k b, ∀ w ∈ extent k (1 / 5), IsConformalAt (A.J b) (H k) w
  eq_of_eq : ∀ k k', ∀ w ∈ extent k (1 / 5), ∀ w' ∈ extent k' (1 / 5), H k w = H k' w' →
    k = k' ∧ w = w'

theorem IsLongCapping.comap {A : OpenClosedFamily α β.1 n}
    {H : Fin α.numClosed ⊕ Fin α.numOpen → EuclideanHalfSpace 2 → A.carrier}
    (h : IsLongCapping A e H) (θ : Fin (m + 1) → Fin (n + 1)) : IsLongCapping (A.comap θ) e H :=
  ⟨fun k _ => h.incoming k _, fun k _ => h.outgoing k _, fun k _ => h.isConformalAt k _, h.eq_of_eq⟩

theorem IsCapping.exists_isLongCapping {A : OpenClosedFamily α β.1 0}
    {g : Fin α.numClosed → EuclideanHalfSpace 2 → A.carrier} (hA : IsCapping A e g)
    {T : OpenClosedFamily α α 0} (hT : IsLong T) {A' : OpenClosedFamily α β.1 0}
    {i : ExtendedSimplex 0 → T.carrier → A'.carrier}
    {j : ExtendedSimplex 0 → A.carrier → A'.carrier}
    (h : OpenClosedFamily.IsComposite T A A' i j) : ∃ H, IsLongCapping A' e H := by
  classical
  have b₀ : ExtendedSimplex 0 := Classical.arbitrary _
  have hi : IsEmbeddingFamily i := h.left.1.1
  have hj : IsEmbeddingFamily j := h.right.1.1
  obtain ⟨t, ht⟩ := hT.exists_coordinates
  let a : Fin α.numClosed ⊕ Fin α.numOpen → EuclideanHalfSpace 2 → A.carrier
    | .inl k => g k
    | .inr k => fun w => A.incoming (.inr k) b₀ (toHalfAnnulus w)
  have ha1 : ∀ k (z : collar k), a k z.1 = A.incoming k b₀ z
    | .inl k, z => (hA.incoming_closed k b₀ z).symm
    | .inr k, z => congrArg (A.incoming (.inr k) b₀) (Subtype.ext (coe_toHalfAnnulus z.2))
  have ha2 : ∀ k (z : halfAnnulus), a k (widen k z.1) = A.outgoing (.inr (e k)) b₀ z
    | .inl k, z => (hA.outgoing_closed k b₀ z).symm
    | .inr k, z => (congrArg (A.incoming (.inr k) b₀) (Subtype.ext (coe_toHalfAnnulus z.2))).trans
        (hA.outgoing_open k b₀ z).symm
  have ha3 : ∀ k, ∀ w ∈ extent k 1, IsConformalAt (A.J b₀) (a k) w
    | .inl k, w, hw => ⟨hA.isLocalDiffeomorphAt k w hw, hA.holomorphic b₀ k w hw⟩
    | .inr k, w, hw => .of_opens ((A.isCollar_incoming (.inr k)).1.isLocalDiffeomorph_apply b₀)
        ((A.isCollar_incoming (.inr k)).2.1 b₀) (ha1 (.inr k)) ⟨w, hw⟩
  have ha4 : ∀ k k', ∀ w ∈ extent k 1, ∀ w' ∈ extent k' 1, a k w = a k' w' → k = k' ∧ w = w' := by
    rintro (k | k) (k' | k') w hw w' hw' h
    · exact (hA.eq_of_eq k k' w hw w' hw' h).imp_left (congrArg _)
    · exact (hA.ne_incoming k w hw k' b₀ _ h).elim
    · exact (hA.ne_incoming k' w' hw' k b₀ _ h.symm).elim
    · have h1 : a (.inr k) w = A.incoming (.inr k) b₀ ⟨w, hw⟩ := ha1 (.inr k) ⟨w, hw⟩
      have h2 : a (.inr k') w' = A.incoming (.inr k') b₀ ⟨w', hw'⟩ := ha1 (.inr k') ⟨w', hw'⟩
      rw [h1, h2] at h
      obtain rfl : k = k' := by_contra fun hk => A.incoming_ne _ _ (by simpa using hk) b₀ _ _ h
      exact ⟨rfl, congrArg Subtype.val ((A.isCollar_incoming (.inr k)).1.injective b₀ h)⟩
  let H : Fin α.numClosed ⊕ Fin α.numOpen → EuclideanHalfSpace 2 → A'.carrier := fun k w =>
    if w ∈ extent k 1 then j b₀ (a k w) else i b₀ (t k w)
  have hHj : ∀ k, ∀ w ∈ extent k 1, H k w = j b₀ (a k w) := fun k w hw => if_pos hw
  have hHi : ∀ k w, 1 / 5 < collarRadius k w → collarRadius k w < 8 → H k w = i b₀ (t k w) :=
    fun k w hw hw' => by
      by_cases h1 : w ∈ extent k 1
      · rw [hHj k w h1]
        exact ((h.eq_iff b₀ _ _).2 ⟨k, ⟨w, h1.1, hw'⟩, ht.outgoing k b₀ _, (ha1 k _).symm⟩).symm
      · exact if_neg h1
  have hw : ∀ k : Fin α.numClosed ⊕ Fin α.numOpen, ∀ w ∈ extent k (1 / 5), w ∈ extent k 1 ∨
      collarRadius k w ≤ 1 := fun k w hw => by
    by_cases h1 : 1 < collarRadius k w
    exacts [.inl ⟨h1, hw.2⟩, .inr (not_lt.1 h1)]
  have hij : ∀ k k', ∀ w ∈ extent k 1, ∀ w', 1 / 5 < collarRadius k' w' → collarRadius k' w' ≤ 1 →
      j b₀ (a k w) ≠ i b₀ (t k' w') := fun k k' w hw w' h1 h2 h3 => by
    obtain ⟨m, z, h4, -⟩ := (h.eq_iff b₀ _ _).1 h3.symm
    have hz1 : 1 < collarRadius m z.1 := z.2.1
    have hz8 : collarRadius m z.1 < 8 := z.2.2
    obtain ⟨rfl, rfl⟩ := ht.eq_of_eq m k' z.1 w' (by linarith) hz8 h1 (by linarith)
      ((ht.outgoing m b₀ z).symm.trans h4)
    linarith
  refine ⟨H, fun k b z => ?_, fun k b z => ?_, fun k b w hw' => ?_, fun k k' w h1 w' h1' h2 => ?_⟩
  · have hz1 : 1 < collarRadius k z.1 := z.2.1
    have hz8 : collarRadius k z.1 < 8 := z.2.2
    obtain rfl := Subsingleton.elim b b₀
    have h1 := collarRadius_contract k z.1
    rw [h.incoming, ht.incoming, hHi k _ (by linarith) (by linarith)]
  · obtain rfl := Subsingleton.elim b b₀
    refine (h.outgoing (.inr (e k)) b z).trans ?_
    rw [hHj k _ (widen_mem k (by norm_num) z.2.1 z.2.2), ha2]
  · obtain rfl := Subsingleton.elim b b₀
    rcases hw k w hw' with h1 | h1
    · exact ((ha3 k w h1).comp (hj.isLocalDiffeomorph_apply b _) (h.right.2 b _)).congr
          (eventually_of_mem ((isOpen_extent k 1).mem_nhds h1) (hHj k))
    · refine ((ht.isConformalAt k b w hw'.1 (by linarith)).comp (hi.isLocalDiffeomorph_apply b _)
        (h.left.2 b _)).congr ?_
      filter_upwards [(continuous_collarRadius k).continuousAt.eventually_const_lt hw'.1,
        (continuous_collarRadius k).continuousAt.eventually_lt_const (u := 8) (by linarith)]
        with y hy hy'
      exact hHi k y hy hy'
  · rcases hw k w h1 with h3 | h3 <;> rcases hw k' w' h1' with h3' | h3'
    · rw [hHj k w h3, hHj k' w' h3'] at h2
      exact ha4 k k' w h3 w' h3' (hj.injective b₀ h2)
    · rw [hHj k w h3, hHi k' w' h1'.1 (by linarith)] at h2
      exact (hij k k' w h3 w' h1'.1 h3' h2).elim
    · rw [hHi k w h1.1 (by linarith), hHj k' w' h3'] at h2
      exact (hij k' k w' h3' w h1.1 h3 h2.symm).elim
    · rw [hHi k w h1.1 (by linarith), hHi k' w' h1'.1 (by linarith)] at h2
      exact ht.eq_of_eq k k' w w' h1.1 (by linarith) h1'.1 (by linarith) (hi.injective b₀ h2)

/-- Long strips and annuli after the caps of incoming boundaries. -/
theorem IsPrecapping.exists_isLongCapping {W : OpenClosedFamily β.1 α 0}
    {g : Fin α.numClosed → EuclideanHalfSpace 2 → W.carrier} (hW : IsPrecapping W e g)
    {T : OpenClosedFamily α α 0} (hT : IsLong T) {W' : OpenClosedFamily β.1 α 0}
    {i : ExtendedSimplex 0 → W.carrier → W'.carrier}
    {j : ExtendedSimplex 0 → T.carrier → W'.carrier}
    (h : OpenClosedFamily.IsComposite W T W' i j) :
    ∃ H, IsLongCapping (α := turned α) (β := turnedOpen β)
      (turnFamily W' (isTurnable_of_open W')) e H :=
  let ⟨h₀, hW⟩ := hW
  hW.exists_isLongCapping (hT.turn hT.isTurnable) (isComposite_turn h h₀ hT.isTurnable _)

/-- **Long caps**: long strips and annuli between a family and the caps on both sides make the
annuli of the capped family constant. -/
theorem IsLongCapping.exists_isCapped {A : OpenClosedFamily α β.1 n}
    {H : Fin α.numClosed ⊕ Fin α.numOpen → EuclideanHalfSpace 2 → A.carrier}
    (hA : IsLongCapping A e H) {δ : OpenClosedBoundary L} {W : OpenClosedFamily γ.1 δ n}
    {hW₀ : IsTurnable W} {e₀ : Fin δ.numClosed ⊕ Fin δ.numOpen ≃ Fin γ.1.numOpen}
    {T : Fin δ.numClosed ⊕ Fin δ.numOpen → EuclideanHalfSpace 2 → W.carrier}
    (hW : IsLongCapping (α := turned δ) (β := turnedOpen γ) (turnFamily W hW₀) e₀ T)
    (X : OpenClosedFamily δ α n) :
    ∃ (Y : OpenClosedFamily γ.1 α n) (Z : OpenClosedFamily γ.1 β.1 n) (i : _) (j : _) (i' : _)
      (j' : _), OpenClosedFamily.IsComposite W X Y i j ∧ OpenClosedFamily.IsComposite Y A Z i' j' ∧
        IsCapped Z.toOpen (Sum.elim (fun k => .inl (e₀ (.inl k))) fun k => .inr (e (.inl k))) := by
  obtain ⟨Y, i, j, hY, ⟨f, hf⟩, -⟩ := exists_isComposite_eq W X
  obtain ⟨Z, i', j', hZ, ⟨f', hf'⟩, g', hg'⟩ := exists_isComposite_eq Y A
  refine ⟨Y, Z, i, j, i', j', hY, hZ, ?_⟩
  have b₀ : ExtendedSimplex n := Classical.arbitrary _
  have hi : IsEmbeddingFamily i := hY.left.1.1
  have hi' : IsEmbeddingFamily i' := hZ.left.1.1
  have hj' : IsEmbeddingFamily j' := hZ.right.1.1
  have hlt : ∀ k, ∀ w ∈ extent k (4 / 5), ∀ m b u, W.outgoing m b u = T k w →
      collarRadius m u.1 < 2 := fun k w hw m b u h => by
    have hu1 : 1 < collarRadius m u.1 := u.2.1
    have hu8 : collarRadius m u.1 < 8 := u.2.2
    have h1 := hW.incoming m b (turnCollar u)
    have h2 := (collarRadius_contract m (turnCollar u).1).trans
      (congrArg (· / 5) (collarRadius_turnCollar u))
    have h3 : 1 < 8 / collarRadius m u.1 := (one_lt_div (by linarith)).2 hu8
    have h4 : 8 / collarRadius m u.1 < 8 := div_lt_self (by norm_num) hu1
    obtain ⟨rfl, rfl⟩ := hW.eq_of_eq m k _ (mem_extent_of_collarRadius (by linarith) (by linarith))
      w ⟨lt_trans (by norm_num) hw.1, hw.2⟩ (h1.symm.trans
        ((congrArg (W.outgoing m b) (turnCollar_turnCollar u)).trans h))
    have h5 : 4 / 5 < 8 / collarRadius m u.1 / 5 := h2 ▸ hw.1
    rw [lt_div_iff₀ (by norm_num), lt_div_iff₀ (by linarith)] at h5
    linarith
  have hin₀ : ∀ k b (z : halfAnnulus), W.incoming (.inr (e₀ k)) b z =
      T k (widen k (halfTurn z.1)) := fun k b z =>
    (congrArg (W.incoming (.inr (e₀ k)) b) (turnCollar_turnCollar _)).symm.trans
      ((hW.outgoing k b _).trans (congrArg (fun x => T k (widen k x)) (coe_turnCollar _)))
  -- where the incoming annuli and strips meet the outgoing collars
  have hYo : ∀ b k, ∀ w ∈ extent k (4 / 5), ∀ m v, Y.outgoing m b v = i b (T k w) →
      collarRadius m v.1 < 2 := fun b k w hw m v h => by
    rw [hY.outgoing] at h
    obtain ⟨m', u, h3, h4⟩ := (hY.eq_iff b _ _).1 h.symm
    exact (X.radius_le_radius _ m b u v h4).trans_lt (hlt k w hw m' b u h3)
  have hin : ∀ m (v : collar m) b k, ∀ w ∈ extent k (4 / 5), A.incoming m b v = H k w →
      4 < collarRadius m v.1 := fun m v b k w hw h => by
    have hv1 : 1 < collarRadius m v.1 := v.2.1
    have hv8 : collarRadius m v.1 < 8 := v.2.2
    have h1 := collarRadius_contract m v.1
    obtain ⟨rfl, rfl⟩ := hA.eq_of_eq m k _
      (mem_extent_of_collarRadius (by linarith) (by linarith)) w
        ⟨lt_trans (by norm_num) hw.1, hw.2⟩ ((hA.incoming m b v).symm.trans h)
    linarith [hw.1]
  -- the parts that do not move
  let K := (Fin δ.numClosed ⊕ Fin δ.numOpen) ⊕ (Fin α.numClosed ⊕ Fin α.numOpen)
  let U : K → Set (EuclideanHalfSpace 2) := Sum.elim (extent · (4 / 5)) (extent · (4 / 5))
  let P : K → EuclideanHalfSpace 2 → Z.carrier :=
    Sum.elim (fun k w => f' (f (T k w))) fun k w => g' (H k w)
  have hQ : ∀ b k, ∀ w ∈ extent k (4 / 5), i' b (i b (T k w)) = P (.inl k) w := fun b k w hw => by
    rw [hf' b _ fun m v hv h => hv.not_gt (hYo b k w hw m v h),
      hf b _ fun m u hu h => hu.not_gt (hlt k w hw m b u h)]
    rfl
  have hP : ∀ b k, ∀ w ∈ extent k (4 / 5), j' b (H k w) = P (.inr k) w := fun b k w hw =>
    hg' b _ fun m v hv h => hv.not_gt (hin m v b k w hw h)
  have hPQ : ∀ k, ∀ w ∈ extent k (4 / 5), ∀ k', ∀ w' ∈ extent k' (4 / 5),
      P (.inl k) w ≠ P (.inr k') w' := fun k w hw k' w' hw' h => by
    rw [← hQ b₀ k w hw, ← hP b₀ k' w' hw'] at h
    obtain ⟨m, v, h3, h4⟩ := (hZ.eq_iff b₀ _ _).1 h
    linarith [hYo b₀ k w hw m v h3, hin m v b₀ k' w' hw' h4]
  obtain ⟨q, ho⟩ := Z.toOpen.exists_isComplexOrientation b₀
  have hJ := Z.isComplexFamily.comp_self b₀
  -- the coordinates are holomorphic and injective
  have hPc : ∀ b k, ∀ w ∈ U k, IsConformalAt (Z.J b) (P k) w := by
    rintro b (k | k) w hw
    · exact (((hW.isConformalAt k b w ⟨lt_trans (by norm_num) hw.1, hw.2⟩).comp
        (hi.isLocalDiffeomorph_apply b _) (hY.left.2 b _)).comp
          (hi'.isLocalDiffeomorph_apply b _) (hZ.left.2 b _)).congr
          (eventually_of_mem ((isOpen_extent k _).mem_nhds hw) fun y hy => (hQ b k y hy).symm)
    · exact ((hA.isConformalAt k b w ⟨lt_trans (by norm_num) hw.1, hw.2⟩).comp
        (hj'.isLocalDiffeomorph_apply b _) (hZ.right.2 b _)).congr
          (eventually_of_mem ((isOpen_extent k _).mem_nhds hw) fun y hy => (hP b k y hy).symm)
  have hPi : ∀ k k', ∀ w ∈ U k, ∀ w' ∈ U k', P k w = P k' w' → k = k' ∧ w = w' := by
    rintro (k | k) (k' | k') w hw w' hw' h
    · rw [← hQ b₀ k w hw, ← hQ b₀ k' w' hw'] at h
      exact (hW.eq_of_eq k k' w ⟨lt_trans (by norm_num) hw.1, hw.2⟩ w'
        ⟨lt_trans (by norm_num) hw'.1, hw'.2⟩ (hi.injective b₀ (hi'.injective b₀ h))).imp_left
          (congrArg _)
    · exact (hPQ k w hw k' w' hw' h).elim
    · exact (hPQ k' w' hw' k w hw h.symm).elim
    · rw [← hP b₀ k w hw, ← hP b₀ k' w' hw'] at h
      exact (hA.eq_of_eq k k' w ⟨lt_trans (by norm_num) hw.1, hw.2⟩ w'
        ⟨lt_trans (by norm_num) hw'.1, hw'.2⟩ (hj'.injective b₀ h)).imp_left (congrArg _)
  let ε : Fin γ.1.numOpen ⊕ Fin β.1.numOpen ≃ K := e₀.symm.sumCongr e.symm
  let wid : K → EuclideanHalfSpace 2 → EuclideanHalfSpace 2 := Sum.elim widen widen
  have hwid : ∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < 10 → wid k (halfTurn z) ∈ U k := fun k z h1 h2 => by
    have h3 : 4 / 5 < ‖(halfTurn z).1‖ ∧ ‖(halfTurn z).1‖ < 8 := by
      rw [norm_halfTurn, lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
      constructor <;> linarith
    rcases k with k | k
    exacts [widen_mem _ le_rfl h3.1 h3.2, widen_mem _ le_rfl h3.1 h3.2]
  have hvi : ∀ k, Injective (wid k) := by
    rintro (k | k)
    exacts [injective_widen k, injective_widen k]
  have hvc : ∀ k x, IsConformalAt (fun _ => planeI) (wid k) x := by
    rintro (k | k)
    exacts [isConformalAt_widen k, isConformalAt_widen k]
  let E : Fin γ.1.numOpen ⊕ Fin β.1.numOpen → EuclideanHalfSpace 2 → Z.carrier := fun l z =>
    P (ε l) (wid (ε l) (halfTurn z))
  have hE : ∀ b k z, 1 < ‖z.1‖ → ‖z.1‖ < 8 → Z.toOpen.ends b k z = E k z := by
    rintro b (l | l) z h1 h2
    · refine (hZ.incoming (.inr l) b _).trans
        ((congrArg (i' b) (hY.incoming (.inr l) b _)).trans ?_)
      have h4 := hin₀ (e₀.symm l) b (toHalfAnnulus z)
      rw [coe_toHalfAnnulus ⟨h1, h2⟩, e₀.apply_symm_apply] at h4
      exact (congrArg (i' b ∘ i b) h4).trans (hQ b _ _ (hwid (.inl _) z h1 (by linarith)))
    · refine (hZ.outgoing (.inr l) b _).trans ?_
      have h4 := hA.outgoing (e.symm l) b (toHalfAnnulus (halfTurn z))
      rw [coe_toHalfAnnulus (SurfaceFamily.halfTurn_mem h1 h2), e.apply_symm_apply] at h4
      exact (congrArg (j' b) h4).trans (hP b _ _ (hwid (.inr _) z h1 (by linarith)))
  have hEc : ∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < 10 → IsConformalAt (Z.J b₀) (E k) z := fun k z h1 h2 => by
    have h4 := hPc b₀ (ε k) _ (hwid _ z h1 h2)
    have h5 := hvc (ε k) (halfTurn z)
    exact ((isConformalAt_halfTurn (norm_pos_iff.1 (one_pos.trans h1))).comp
      (J' := fun _ => planeI) h5.1 h5.2).comp h4.1 h4.2
  let κ : Fin δ.numClosed ⊕ Fin α.numClosed → K := Sum.map .inl .inl
  have hκ : ∀ k, U (κ k) = annulus (4 / 5) := by
    rintro (k | k) <;> rfl
  have hs : ∀ k,
      ε (Sum.elim (fun k => .inl (e₀ (.inl k))) (fun k => .inr (e (.inl k))) k) = κ k := by
    rintro (k | k)
    exacts [congrArg Sum.inl (e₀.symm_apply_apply _), congrArg Sum.inr (e.symm_apply_apply _)]
  refine ⟨10, 4 / 5, q, E, fun k => P (κ k), by norm_num, by norm_num,
    (SurfaceFamily.isEnds ho).of_eqOn one_lt_two
      (fun k z h1 h2 => (hE b₀ k z h1 (by linarith)).symm) (fun k z h1 h2 => (hEc k z h1 h2).1)
        (fun k z h1 h2 => (hEc k z h1 h2).preservesAt ho hJ) ?_,
    hE, ⟨fun k w hw => (hPc b₀ _ w (hκ k ▸ hw)).1,
      fun k w hw => (hPc b₀ _ w (hκ k ▸ hw)).preservesAt ho hJ,
      fun k k' w hw w' hw' h => ?_, fun k z h1 h2 => ?_, fun k w hw l hl z h1 h2 h => ?_⟩,
    fun b k w hw => (hPc b _ w (hκ k ▸ ⟨lt_trans (by norm_num) hw.1, hw.2⟩)).2⟩
  · intro k k' z w hz hz' hw hw' h
    obtain ⟨h1, h2⟩ := hPi _ _ _ (hwid _ z hz hz') _ (hwid _ w hw hw') h
    obtain rfl := ε.injective h1
    refine ⟨rfl, ?_⟩
    rw [← halfTurn_halfTurn (norm_pos_iff.1 (one_pos.trans hz)), hvi _ h2,
      halfTurn_halfTurn (norm_pos_iff.1 (one_pos.trans hw))]
  · obtain ⟨h1, h2⟩ := hPi _ _ w (hκ k ▸ hw) w' (hκ k' ▸ hw') h
    exact ⟨Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩ h1, h2⟩
  · show _ = P (ε _) _
    rw [hs k]
    rcases k with k | k <;> rfl
  · have h3 := (hPi _ _ w (hκ k ▸ hw) _ (hwid _ z h1 h2) h).1
    exact hl ⟨k, ε.injective ((hs k).trans h3)⟩

end FurtherNotions.CircleCapping
