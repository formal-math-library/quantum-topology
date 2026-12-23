/-
The law for necks of higher genus which are joined crosswise.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ExchangeJoin
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.DividedPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.JoinedTrade
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.ConjNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.EvenComplexity
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TradedNumbers
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TopRate

/-!
# Exchanged necks of higher genus

Two necks around a surface of higher genus are cut and joined crosswise.  The old and the new necks
are replaced by coverings in which the sheets are separate, so that necks of genus two are joined in
another way.  If the largest rate contributes to the old necks, then it contributes to the new ones.

## Main results

* `FurtherProofs.PropertyP.HasTrades.hasExchange`
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- A property is carried along a relation between the members of two lists. -/
private theorem forall_of_forall₂ {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {P : α → Prop} {P' : β → Prop} (hP : ∀ a b, R a b → P a → P' b)
    (hl : ∀ a ∈ l, P a) : ∀ b ∈ l', P' b := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨hl, hl'⟩ := List.forall_mem_cons.1 hl
    exact List.forall_mem_cons.2 ⟨hP _ _ h hl, ih hl'⟩

open SurfaceNeck in
/-- **The law for necks which are joined crosswise.** -/
theorem HasTrades.hasExchange {n : Counting} (hT : HasTrades n) (hn : IsInvariant n)
    (hv : VanishesOnTori n) (hN : HasNetSigns n) {B : BandedSurface} {R : ℚ}
    (hB : B.neck.HasRate n R) (hR : R ≠ 0) : HasExchange n (topRate R) (rateSums R) := by
  classical
  intro K X Y k k' hk hk' ν _ a b c V hV ι i hc l r hX hY hkk' ha hb hab hcut hE hex hl hlk hK0 hr
    hr' h0
  obtain ⟨k₀, hk₀⟩ := K.exists_complexity_eq
  have : NeZero k₀ := ⟨by rintro rfl; simp [hk₀] at hK0⟩
  rw [hk₀] at hr hr' h0 ⊢
  obtain ⟨B', hB', G, v, hM⟩ := K.exists_isModel hk₀ B
  have hB'R : B'.neck.HasRate n R := by
    rcases hB' with rfl | rfl
    · exact hB
    · exact hB.reframe_neg hn
  obtain ⟨U, hU⟩ := exists_isPlug
  obtain ⟨f, F, hF, hFt, w, hf, hTr⟩ := hT.exists_isFamilyTrade hn hM hU
    K.isStableFrame.contMDiff_normalField K.isStableFrame.normal_mul_self
  let κ : Bool → K.piece → X.toPiece := fun j => bif j then k' else k
  have hκ : ∀ j, K.IsIn X (κ j) := by
    rintro (_ | _)
    exacts [hk, hk']
  have hκd : Pairwise (Disjoint on fun j => range (κ j)) := by
    rintro (_ | _) (_ | _) h
    exacts [(h rfl).elim, hkk', hkk'.symm, (h rfl).elim]
  obtain ⟨hfar, X', e', W, hW, ξ, hX', hXT⟩ := hTr hX (fun j => (hκ j).isPart)
    (fun j => (hκ j).carriesField) hκd
  obtain ⟨-, Y', c', W', hW', η, hY', hYT⟩ := hTr hY (fun j => (hex.isIn j).isPart)
    (fun j => (hex.isIn j).carriesField) fun i j hij => hex.disjoint hij
  replace hfar := hfar ⟨false⟩
  have hc0 := BandedSurface.isCompact_abs_time_le_five (B := B') (k := k₀) (hV := hU.isPlaneFun)
  -- the spaces in which the sheets are separate are joined in the same way
  have hJ := hex.isJoin hM.isPart hM.surjective hM.time_iff hκd ha hb hab hcut
  obtain ⟨V', hV', ι', hJ', hιξ⟩ := hJ.swap hfar hXT.toIsSwap hYT.toIsSwap
  obtain ⟨s, hs⟩ := B'.exists_isSheets hU k₀
  have hhalf (k x b) : x ∈ Piece.half (fun x => Real.log ‖B'.neck.plane x‖) b ↔
      s k x ∈ Piece.half (B'.time hU.isPlaneFun k₀) b := by
    have h1 := hs.time_eq k x
    cases b
    · show Real.log ‖B'.neck.plane x‖ < 0 ↔ B'.time hU.isPlaneFun k₀ (s k x) < 0
      constructor <;> intro h <;> linarith
    · show 0 < Real.log ‖B'.neck.plane x‖ ↔ 0 < B'.time hU.isPlaneFun k₀ (s k x)
      constructor <;> intro h <;> linarith
  have hJs := hJ'.comp hs.isPart hs.disjoint hhalf fun x hx => by
    have h1 : x ∈ ⋃ k, range (s k) := by
      rw [hs.iUnion_range, mem_ofPred, hx, abs_zero]
      norm_num
    simpa using h1
  have hτ := (B'.contMDiff_time isPlaneFun_one (k := k₀)).continuous
  have hmid : {x | ∀ (t : Bool × Fin k₀) y, Real.log ‖B'.neck.plane y‖ = 0 →
      (e' t.1 ∘ s t.2) y ≠ x} = {x | ∀ j y, B'.time hU.isPlaneFun k₀ y = 0 → e' j y ≠ x} := by
    ext x
    refine ⟨fun hx j y hy => ?_, fun hx t y hy => hx t.1 _ ?_⟩
    · have h1 : y ∈ ⋃ k, range (s k) := by
        rw [hs.iUnion_range, mem_ofPred, hy, abs_zero]
        norm_num
      obtain ⟨k, y, rfl⟩ := mem_iUnion.1 h1
      have h2 := hs.time_eq k y
      exact hx (j, k) y (by linarith)
    · have h2 := hs.time_eq t.2 y
      linarith
  obtain ⟨t₀, ht₀⟩ := hex.exists_time
  have hrot := hXT.exists_isCompact_isRotationAt hfar (fun x hx => (hιξ x hx).1) hτ hc0.1 hc0.2 hJ
    hJ' hYT (fun x hx => (hιξ x hx).2)
    ⟨_, X.isEndSystem.isCompact_le t₀, fun x hx => (ht₀ x).2 (not_le.1 hx)⟩
  -- the other insertions are divided
  have hκ' := fun j => (hκ j).isPart
  have hle : ∀ p ∈ l, ∀ j, Disjoint p.zeros (range (κ j)) := by
    rintro p hp (_ | _)
    exacts [(hlk p hp).mono_right subset_union_left, (hlk p hp).mono_right subset_union_right]
  have h1 : neckForm hκ' l n (∏ j, Polynomial.aeval (MvPolynomial.X j)
      (Lagrange.basis (rateSums R (2 * k₀)) id r)) ≠ 0 := by
    rw [Fintype.prod_bool, mul_comm, ← sequenceForm_sequenceForm hκ' hκd hn hX hl hle
      (t := false) (t' := true) (by simp)]
    exact h0
  have hlW {l : List (Place X.toPiece)} (h : ∀ p ∈ l, ∀ j, Disjoint p.zeros (range (κ j)))
      (p) (hp : p ∈ l) : p.zeros ⊆ W := fun x hx => (hXT.mem_iff x).2 fun j z _ hz =>
    disjoint_left.1 (h p hp j) hx ⟨G z, hz⟩
  obtain ⟨m, hm, hml, h1⟩ :=
    exists_neckForm_ne_zero_of_isPreconnected hκ' hκd hn hX W.isOpen hW hl hle (hlW hle) h1
  have hme (p) (hp : p ∈ m) (j) : Disjoint p.zeros (range (κ j)) := by
    obtain ⟨⟨p', hp', h2⟩, -⟩ := hml p hp
    exact (hle p' hp' j).mono_left h2
  obtain ⟨l₀, l₁, h2, h3, h4, h5, h6⟩ := exists_neckForm_ne_zero hκ' hκd hn hX V.isOpen
    hJ.isOpen_rest hV (fun g y hy => ⟨fun h2 => hy.1 (by simpa using hV g⁻¹ _ h2), fun j x hx h2 =>
      hy.2 j (g⁻¹ • x) ((B'.time_smul _ _ _).trans hx) (by
        rw [(hJ.isPart_old j).map_smul, h2, inv_smul_smul])⟩)
    (disjoint_left.2 fun x hx hx' => hx'.1 hx) hm hme (fun p hp x hx =>
      or_iff_not_imp_left.2 fun h2 => ⟨h2, fun j z _ hz =>
        disjoint_left.1 (hme p hp j) hx ⟨G z, hz⟩⟩) h1
  have hle₁ : ∀ p ∈ l₀ ++ l₁, ∀ j, Disjoint p.zeros (range (κ j)) := fun p hp j => by
    obtain ⟨p', hp', h7⟩ := h5 p hp
    exact (hme p' hp' j).mono_left h7
  replace hlW := hlW hle₁
  -- the common part
  let Q : Opens X.toPiece := V ⊓ W
  have hQ : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ Q, g • x ∈ Q := fun g x hx => ⟨hV g x hx.1, hW g x hx.2⟩
  have hQX := Piece.isEmbedding_val Q hQ
  have hWX := (Piece.isEmbedding_val W hW).isPart
  have jV := (Piece.isEmbedding_codRestrict hQX V hV fun x => x.2.1).isPart
  have jW := (Piece.isEmbedding_codRestrict hQX W hW fun x => x.2.2).isPart
  have hg := (hXT.isPart.comp jW).isPart_codRestrict V' hV' fun x => (hιξ x.1 x.2.2).1.2 x.2.1
  have hgι (x : Q) := (hιξ x.1 x.2.2).2 x.2.1 ((hιξ x.1 x.2.2).1.2 x.2.1)
  have hg' := (hex.isPart.comp jV).isPart_codRestrict W' hW' fun x => (hgι x).choose
  obtain ⟨m₀, h7, h8⟩ := Place.exists_comap hWX (l := l₀) fun p hp x hx =>
    ⟨⟨x, hlW p (List.mem_append_left _ hp) hx⟩, rfl⟩
  obtain ⟨m₁, h9, h10⟩ := Place.exists_comap hQX.isPart (l := l₁) fun p hp x hx =>
    ⟨⟨x, h4 p hp hx, hlW p (List.mem_append_right _ hp) hx⟩, rfl⟩
  let LX := m₀.map (Place.map hWX) ++ m₁.map (Place.map hQX.isPart)
  let LX' := m₀.map (Place.map hXT.isPart) ++ m₁.map (Place.map (hXT.isPart.comp jW))
  have hLX : List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') (l₀ ++ l₁) LX :=
    List.rel_append h7 h9
  have h11 : neckForm hκ' (l₀ ++ l₁) n = neckForm hκ' LX n :=
    (MvPolynomial.basisMonomials Bool ℂ).ext fun m => by
      rw [MvPolynomial.coe_basisMonomials, neckForm_monomial, neckForm_monomial,
        (hn.append_congr hX hLX (isSeparated_allPlaces hκ' hκd h2 hle₁ m)).2]
  have hLXe : ∀ p ∈ LX, ∀ j, Disjoint p.zeros (range (κ j)) := by
    have h12 (j) (p) (hp : p ∈ l₀ ++ l₁) (x) (hx : x ∈ p.zeros) : x ∉ range (κ j) :=
      disjoint_left.1 (hle₁ p hp j) hx
    exact List.forall_mem_append.2 ⟨fun p hp j => disjoint_left.2 <| (Place.forall_zeros_iff
      (Place.forall₂_isImage hWX m₀) (P := (· ∉ range (κ j)))).2
        (h8 _ fun p hp => h12 j p (List.mem_append_left _ hp)) p hp,
      fun p hp j => disjoint_left.2 <| (Place.forall_zeros_iff
        (Place.forall₂_isImage hQX.isPart m₁) (P := (· ∉ range (κ j)))).2
          (h10 _ fun p hp => h12 j p (List.mem_append_right _ hp)) p hp⟩
  obtain ⟨α, hα, h12⟩ := hXT.exists_neckForm_eq hn hv hM hs hf hX hX' hκ' hκd hfar
  have F1 := List.rel_append (Place.forall₂_isImage hWX m₀)
    (Place.forall₂_map_isImage jW (Place.forall₂_isImage hQX.isPart m₁))
  have F2 := List.rel_append (Place.forall₂_isImage hXT.isPart m₀)
    (Place.forall₂_map_isImage jW (Place.forall₂_isImage (hXT.isPart.comp jW) m₁))
  have hM' := (IsSeparated.of_isImage hWX F1).2 (hn.append_congr hX (m := []) hLX h2).1
  have hLX' := (IsSeparated.of_isImage hXT.isPart F2).1 hM'
  have hLXr : ∀ p ∈ LX', p.IsInRest fun t : Bool × Fin k₀ => e' t.1 ∘ s t.2 := by
    let P (Z : Set X.toPiece) : Prop := ∃ C ⊆ (W : Set X.toPiece), IsPreconnected C ∧
      ∀ x ∈ Z, ∃ g : Fin 2 → ℤˣ, g • x ∈ C
    refine forall_of_forall₂ F2 ?_ (forall_of_forall₂ F1.flip (P := fun p => P p.zeros)
      (P' := fun p => P (Subtype.val '' p.zeros)) (fun p p' hp h => hp.zeros_eq ▸ h)
      (forall_of_forall₂ hLX (P := fun p => P p.zeros) (fun p p' hp h => hp.1 ▸ h) fun p hp => ?_))
    · rintro p p' hp ⟨C, hC, hC', h13⟩
      have h14 : IsPreconnected (Subtype.val ⁻¹' C : Set W) :=
        Topology.IsInducing.subtypeVal.isPreconnected_image.1
          (((Subtype.image_preimage_coe (W : Set X.toPiece) C).trans
            (inter_eq_right.2 hC)).symm ▸ hC')
      refine ⟨ξ '' (Subtype.val ⁻¹' C), h14.image ξ hXT.isPart.contMDiff.continuous.continuousOn,
        fun t => disjoint_left.2 ?_, ?_⟩
      · rintro _ ⟨x, -, rfl⟩ ⟨y, hy⟩
        refine (hXT.mem_range_iff _).1 ⟨x, rfl⟩ t.1 (s t.2 y) ?_ hy
        have h15 : s t.2 y ∈ ⋃ k, range (s k) := mem_iUnion_of_mem _ ⟨y, rfl⟩
        rw [hs.iUnion_range, mem_ofPred] at h15
        linarith
      · rw [hp.zeros_eq]
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨g, hg⟩ := h13 x.1 ⟨x, hx, rfl⟩
        exact ⟨g, g • x, hg, hXT.isPart.map_smul g x⟩
    · obtain ⟨p', hp', h13⟩ := h5 p hp
      obtain ⟨-, C, hC, hC', h14⟩ := hml p' hp'
      exact ⟨C, hC, hC', fun x hx => h14 x (h13 hx)⟩
  have hLXe' := fun p hp => (hLXr p hp).disjoint hJs.isPart_old
  -- the largest rate contributes to all necks of genus two
  obtain ⟨ρ, hρ, hρ0, h14⟩ := exists_mem_rateSet hR hr (by rw [hr']; push_cast; ring)
  have h15 : neckForm hJs.isPart_old LX' n (∏ t, Polynomial.aeval (MvPolynomial.X t)
      (Lagrange.basis (rateSet R) id ρ)) ≠ 0 := by
    rw [← h14 _ fun t => prod_mem_formIdeal hR
      (HasRate.exists_mem_formIdeal _ hJs.disjoint_old hLX' hLXe' hB'R hn hX' t)]
    refine (h12 _ _ _ hM' F1 F2 hLXe _).trans_ne (mul_ne_zero hα ?_)
    rw [← h11]
    exact h6
  have : Nonempty ν := ⟨i⟩
  have h16 := hN.neckForm_ne_zero hn B'.complexity_neck hB'R hJs (θ := Prod.snd)
    (fun t => ⟨((i, t.2), t.1), by simp⟩) hX' hY'
    (fun D hD hD0 => hXT.exists_late_of_isSide hfar.continuous hX' (fun b E h1 h2 h3 h4 C =>
      BandedSurface.exists_notMem_of_half (hU := hU) h1 h2 h3 h4) (hmid ▸ hD) hD0) hrot
    (fun _ => rfl) (fun k => by
      obtain ⟨F', hF', hFt', hem⟩ := (hs.isPart k).exists_reframe hF hFt
      refine ⟨F', hF', hFt', w ∘ s k, ?_⟩
      rintro ⟨j, k⟩ rfl
      exact (hXT.carriesField_new j).comp (hem.carriesField fun _ => rfl) (hXT.isPart_reframe j)
        hem.isPart) hLX'
    (fun p hp => disjoint_left.2 ((Place.forall_zeros_iff (Place.forall₂_isImage hXT.isPart m₀)
      (P := (· ∉ V'))).2 (fun p hp x hx hxV => h8 (· ∉ V) (fun p hp y hy => (h3 p hp hy).1) p hp x
        hx ((hιξ x.1 x.2).1.1 hxV)) p hp)) hLXr
    (Place.forall₂_map_isImage hg (Place.forall₂_isImage (hXT.isPart.comp jW) m₁))
    (Place.forall₂_isImage hJ'.isPart (m₁.map (Place.map hg))) hρ hρ0 h15
  -- back to the other space
  obtain ⟨β, hβ, h17⟩ := hYT.exists_neckForm_eq hn hv hM hs hf hY hY' (fun j => (hex.isIn j).isPart)
    (fun i j hij => hex.disjoint hij) hfar
  let LY := m₁.map (Place.map (hex.isPart.comp jV))
  have F3 : List.Forall₂
      (Place.IsImage (X := Y.toPiece.restrict W' hW') (Subtype.val : W' → Y.toPiece))
      (m₁.map (Place.map hg')) LY :=
    Place.forall₂_map_isImage hg' (Place.forall₂_isImage (hex.isPart.comp jV) m₁)
  have F4 : List.Forall₂ (Place.IsImage η) (m₁.map (Place.map hg'))
      ((m₁.map (Place.map hg)).map (Place.map hJ'.isPart)) := by
    refine Place.forall₂_map_isImage hg' ?_
    convert Place.forall₂_isImage_map hJ'.isPart (Place.forall₂_isImage hg m₁) using 2
    exact funext fun x => (hgι x).choose_spec.symm
  have hm₁ : IsSeparated m₁ := (IsSeparated.of_isImage jW (Place.forall₂_isImage jW m₁)).2
    (List.pairwise_append.1 hM').2.1
  have hMY := (IsSeparated.of_isImage hg' (Place.forall₂_isImage hg' m₁)).1 hm₁
  have hLY := (IsSeparated.of_isImage (Piece.isEmbedding_val W' hW').isPart F3).1 hMY
  have hLYe (p) (hp : p ∈ LY) (j : ν) : Disjoint p.zeros (range (c j)) := disjoint_left.2
    ((Place.forall_zeros_iff (Place.forall₂_isImage (hex.isPart.comp jV) m₁)
      (P := (· ∉ range (c j)))).2 (fun p hp x hx ⟨z, hz⟩ => by
        obtain ⟨z, rfl⟩ := hM.surjective z
        obtain ⟨b', -, h18⟩ := (hJ.apply_eq_iff ⟨x.1, x.2.1⟩ j z).1 hz.symm
        exact h10 (· ∉ range (κ _)) (fun p hp y hy => disjoint_left.1
          (hle₁ p (List.mem_append_right _ hp) _) hy) p hp x hx ⟨G z, h18⟩) p hp)
  have h18 : neckForm (fun j => (hex.isIn j).isPart) LY n (∏ j, Polynomial.aeval
      (MvPolynomial.X j) (Lagrange.basis (rateSums R (2 * k₀)) id r)) ≠ 0 := by
    rw [← h14 _ fun t => prod_mem_formIdeal hR (HasRate.exists_mem_formIdeal _
      hJs.disjoint_new ((IsSeparated.of_isImage hYT.isPart F4).1 hMY) (fun p hp t =>
        (hYT.toIsSwap.disjoint_zeros hfar F3 F4 (fun p hp j => (hLYe p hp j).mono_right
          (range_comp_subset_range _ _)) p hp t.1).mono_right (range_comp_subset_range _ _))
      hB'R hn hY' t)] at h16
    exact right_ne_zero_of_mul ((h17 _ _ _ hMY F3 F4 hLYe _).symm.trans_ne h16)
  obtain ⟨m, hm, h19⟩ := exists_sequenceForm_ne_zero _ (fun i j hij => hex.disjoint hij) hn hY hLY
    hLYe i h18
  refine ⟨_, isSeparated_allPlaces _ (fun i j hij => hex.disjoint hij) hLY hLYe m,
    List.forall_mem_append.2 ⟨fun p hp y hy => .inr ?_, fun p hp y hy => .inl ?_⟩, h19⟩
  · obtain ⟨j, hj⟩ := (mem_allPlaces _).1 hp
    refine ⟨j, ?_, zeros_subset_of_mem_places _ hj hy⟩
    rintro rfl
    rw [hm] at hj
    exact List.not_mem_nil hj
  · exact (Place.forall_zeros_iff (Place.forall₂_isImage (hex.isPart.comp jV) m₁)
      (P := fun y => ∃ x : V, ι x = y ∧ ∃ p ∈ l, x.1 ∈ p.zeros)).2 (fun p hp x hx =>
        ⟨⟨x.1, x.2.1⟩, rfl, h10 (fun y => ∃ p ∈ l, y ∈ p.zeros) (fun p hp y hy => by
          obtain ⟨p', hp', h20⟩ := h5 p (List.mem_append_right _ hp)
          exact (hml p' hp').1.imp fun _ h => ⟨h.1, h.2 (h20 hy)⟩) p hp x hx⟩) p hp y hy

end FurtherProofs.PropertyP
