/-
The corrections at a parallel bigon do not depend on the corner they go through.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMoveChain
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.PlacedSplit

/-!
# The two corners of a parallel bigon

From both crossings smoothed one gets to both thick up at either crossing and by the corner map
of the other, and back likewise.  The two ways agree.  For, down again at a crossing the two ways
are the round trips at the two crossings, which are one difference of pigments as the strands
keep their sides, and a colouring with both crossings smoothed is known from outside, so that
step down loses nothing.

* `KhovanovStudies.LasagnaBraid.KeepsOutside`: matrices that keep what is outside the bigon.
* `KhovanovStudies.LasagnaBraid.riseMap_fallMap_corner`: the two round trips agree.
* `KhovanovStudies.LasagnaBraid.cornerUp_riseMap_comm`,
  `KhovanovStudies.LasagnaBraid.fallMap_cornerDown_comm`: the two ways up and down agree.
-/

open GlFoam GlFoam.DrawnDiagram

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3

variable {D : DrawnDiagram} {N : ℕ} {A B c c' : Fin D.numCrossings} {s s' s'' t r ra rb : D.State}

/-- **Membranes down at two crossings commute.** -/
theorem fallMap_fallMap {d : Fin D.numCrossings} (hcd : c ≠ d)
    (hc : ∀ e, e ≠ c → t e = ra e) (vc : (t c : ℕ) = ra c + 1)
    (hd : ∀ e, e ≠ d → t e = rb e) (vd : (t d : ℕ) = rb d + 1)
    (hd' : ∀ e, e ≠ d → ra e = r e) (vd' : (ra d : ℕ) = r d + 1)
    (hc' : ∀ e, e ≠ c → rb e = r e) (vc' : (rb c : ℕ) = r c + 1)
    (x : StateSpace N ℤ (D.resolution t)) :
    fallMap N hd' vd' (fallMap N hc vc x) = fallMap N hc' vc' (fallMap N hd vd x) :=
  LinearMap.congr_fun (StateSpace.foamMap_comp_eq_of_colourMatrix _ _ _ _
    (D.colourMatrix_exchange (u₁ := D.isSquareStep_resolution_symm hc vc)
      (u₂ := D.isSquareStep_resolution_symm hd' vd') (v₁ := D.isSquareStep_resolution_symm hd vd)
      (v₂ := D.isSquareStep_resolution_symm hc' vc') hcd (fun e he => (hc e he).symm)
      (fun e he => (hd' e he).symm) (fun e he => (hd e he).symm) (fun e he => (hc' e he).symm)
      (.inr vc) (.inr vd') (.inr vc') (.inr vd) (hd' c hcd) (hc' d hcd.symm)
      (isSquareOf_ladder c).2 (isSquareOf_ladder d).2 (isSquareOf_ladder d).2
      (isSquareOf_ladder c).2)) x

/-- A matrix keeps the outside if it joins only colourings that agree outside the bigon. -/
def KeepsOutside (A B : Fin D.numCrossings) (W : SlabFoam (D.resolution s) (D.resolution s'))
    (N : ℕ) : Prop :=
  ∀ (γ : Fin (D.resolution s).numEdges → Finset (Fin N))
    (δ : Fin (D.resolution s').numEdges → Finset (Fin N)),
    SlabFoam.colourMatrix N W γ δ ≠ 0 →
      (D.resolution s).IsColouring γ ∧ (D.resolution s').IsColouring δ ∧
        Set.EqOn (D.webColour (D.pieceThickness s) γ) (D.webColour (D.pieceThickness s') δ)
          (D.bigonLocal A B)ᶜ

/-- A stack keeps the outside. -/
theorem KeepsOutside.stack {W : SlabFoam (D.resolution s) (D.resolution s')}
    {W' : SlabFoam (D.resolution s') (D.resolution s'')} (hW : KeepsOutside A B W N)
    (hW' : KeepsOutside A B W' N) : KeepsOutside A B (W.stack W') N := by
  intro γ ε hne
  rw [SlabFoam.colourMatrix_stack _ _ (D.isFillable_resolution s'), Matrix.mul_apply] at hne
  obtain ⟨δ, -, hδ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨k, -, e₁⟩ := hW γ δ (mul_ne_zero_iff.1 hδ).1
  obtain ⟨-, k'', e₂⟩ := hW' δ ε (mul_ne_zero_iff.1 hδ).2
  exact ⟨k, k'', e₁.trans e₂⟩

variable (h : D.IsParallelBigon A B) (hD : ∀ e, D.colour e = 1)

include hD in
/-- The membranes at the bigon keep the outside. -/
theorem keepsOutside_membrane (hcc : c = A ∨ c = B) (hne : ∀ d, d ≠ c → s' d = s d)
    (hc : (s' c : ℕ) = s c + 1) :
    KeepsOutside A B (riseSlab hne hc) N ∧ KeepsOutside A B (fallSlab hne hc) N := by
  obtain ⟨up, down⟩ := isPieceStep_riseSlab (N := N) hD hne hc
  constructor <;> intro γ δ hγδ
  · obtain ⟨k, k', a, ha⟩ := up.exists_of_ne_zero hγδ
    exact ⟨k, k', fun x hx => (eqOn_of_step hcc hne hD ha hx).symm⟩
  · obtain ⟨k, k', a, ha⟩ := down.exists_of_ne_zero hγδ
    exact ⟨k, k', fun x hx => (eqOn_of_step hcc (fun d hd => (hne d hd).symm) hD ha hx).symm⟩

include h in
/-- The pinch keeps the outside. -/
theorem keepsOutside_pinch (hA : (t A : ℕ) = 1) (hB : (t B : ℕ) = 1) :
    KeepsOutside A B (h.pinch hD hA hB) N :=
  (h.isPathMatrix_pinch (N := N) hD hA hB).related

section Corners

variable (hA : (t A : ℕ) = 1) (hB : (t B : ℕ) = 1) (hcc : c = A ∨ c = B)
  (hcc' : c' = A ∨ c' = B) (hcd : c ≠ c')
  (hne : ∀ d, d ≠ c → t d = ra d) (hc : (t c : ℕ) = ra c + 1)
  (hne' : ∀ d, d ≠ c' → t d = rb d) (hc' : (t c' : ℕ) = rb c' + 1)
  (hs : ∀ d, d ≠ c' → ra d = r d) (vs : (ra c' : ℕ) = r c' + 1)
  (hs' : ∀ d, d ≠ c → rb d = r d) (vs' : (rb c : ℕ) = r c + 1)

include h hD in
/-- Behind a smoothed first crossing the strands keep their sides. -/
theorem colour_ends (hcc' : c' = A ∨ c' = B) (h0 : c' = B → (s A : ℕ) = 0)
    {κ : D.Piece → Finset (Fin N)} (hκ : D.IsPieceColouring (D.pieceThickness s) κ) :
    κ (.inr (c', 0)) = κ (.inr (A, 0)) ∧ κ (.inr (c', 1)) = κ (.inr (A, 1)) := by
  rcases hcc' with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · obtain ⟨e0, e1⟩ := h.side_ends hD (D.isThinning_pieceThickness s) hκ
    obtain ⟨s1, s7, -, -⟩ := hκ.straight (c := A) (by simp [pieceThickness_smooth hD (h0 rfl)])
      (by simp [pieceThickness_smooth hD (h0 rfl)])
    exact ⟨e0.trans s7.symm, e1.trans s1.symm⟩

include hA hB hcc hcc' hcd hne hc hs vs in
/-- The choices at the two crossings. -/
theorem corner_values : (ra c : ℕ) = 0 ∧ (ra c' : ℕ) = 1 ∧ (r c : ℕ) = 0 ∧ (r c' : ℕ) = 0 ∧
    (r A : ℕ) = 0 ∧ (r B : ℕ) = 0 ∧ (c' = B → (ra A : ℕ) = 0) := by
  have t1 : (t c : ℕ) = 1 := by rcases hcc with rfl | rfl <;> assumption
  have t1' : (t c' : ℕ) = 1 := by rcases hcc' with rfl | rfl <;> assumption
  have h1 : (ra c' : ℕ) = 1 := by rw [← hne c' hcd.symm, t1']
  have h0 : (r c : ℕ) = 0 := by rw [← hs c hcd]; omega
  have h0' : (r c' : ℕ) = 0 := by omega
  refine ⟨by omega, h1, h0, h0', ?_, ?_, fun e => ?_⟩ <;>
    rcases hcc with rfl | rfl <;> rcases hcc' with rfl | rfl <;>
      first | assumption | omega

include h hD in
/-- With both crossings smoothed the colouring is known from outside. -/
theorem eq_of_both_smooth (h0 : (r A : ℕ) = 0) (h0' : (r B : ℕ) = 0)
    {γ γ' : Fin (D.resolution r).numEdges → Finset (Fin N)} (hγ : (D.resolution r).IsColouring γ)
    (hγ' : (D.resolution r).IsColouring γ')
    (he : Set.EqOn (D.webColour (D.pieceThickness r) γ) (D.webColour (D.pieceThickness r) γ')
      (D.bigonLocal A B)ᶜ) : γ = γ' := by
  have k := (isPieceColouring_webColour_iff (D.isThinning_pieceThickness r)).2 hγ
  have k' := (isPieceColouring_webColour_iff (D.isThinning_pieceThickness r)).2 hγ'
  refine webColour_injective (h.eq_of_eqOn hD (D.isThinning_pieceThickness r) (fun d hd => .inr ?_)
    k k' (fun x hx => he hx) ?_)
  · rcases hd with rfl | rfl <;> simp [pieceThickness_smooth hD, h0, h0']
  · rw [(h.right_of_smooth hD k).1 h0, (h.right_of_smooth hD k').1 h0, he h.not_mem_local.2.1]

include h hD hA hB hcc hne hc in
/-- With one crossing smoothed the colouring is known from outside. -/
theorem eq_of_one_smooth {δ δ' : Fin (D.resolution ra).numEdges → Finset (Fin N)}
    (hδ : (D.resolution ra).IsColouring δ) (hδ' : (D.resolution ra).IsColouring δ')
    (he : Set.EqOn (D.webColour (D.pieceThickness ra) δ) (D.webColour (D.pieceThickness ra) δ')
      (D.bigonLocal A B)ᶜ) : δ = δ' :=
  webColour_injective (h.eq_of_smooth hD hA hB hcc (fun d hd => (hne d hd).symm)
    (by have : (t c : ℕ) = 1 := by rcases hcc with rfl | rfl <;> assumption
        omega)
    ((isPieceColouring_webColour_iff (D.isThinning_pieceThickness ra)).2 hδ)
    ((isPieceColouring_webColour_iff (D.isThinning_pieceThickness ra)).2 hδ') he)

include h hD hA hB hcc hcc' hcd hne hc hs vs in
/-- Colourings that agree outside are joined by the step at the second crossing. -/
theorem step_ne_zero {γ : Fin (D.resolution r).numEdges → Finset (Fin N)}
    {δ : Fin (D.resolution ra).numEdges → Finset (Fin N)} (hγ : (D.resolution r).IsColouring γ)
    (hδ : (D.resolution ra).IsColouring δ)
    (he : Set.EqOn (D.webColour (D.pieceThickness r) γ) (D.webColour (D.pieceThickness ra) δ)
      (D.bigonLocal A B)ᶜ) :
    SlabFoam.colourMatrix N (riseSlab hs vs) γ δ ≠ 0 ∧
      SlabFoam.colourMatrix N (fallSlab hs vs) δ γ ≠ 0 := by
  obtain ⟨a0, a1, -, -, r0, -, ha⟩ := corner_values hA hB hcc hcc' hcd hne hc hs vs
  have k := (isPieceColouring_webColour_iff (D.isThinning_pieceThickness r)).2 hγ
  have k' := (isPieceColouring_webColour_iff (D.isThinning_pieceThickness ra)).2 hδ
  obtain ⟨n0, n1, -, -⟩ := h.not_mem_local
  obtain ⟨e0, e1⟩ := colour_ends h hD hcc' (fun _ => r0) k
  obtain ⟨e0', e1'⟩ := colour_ends h hD hcc' ha k'
  have hd : Disjoint (D.webColour (D.pieceThickness r) γ (.inr (c', 0)))
      (D.webColour (D.pieceThickness r) γ (.inr (c', 1))) := by
    rw [e0, e1, he n0, he n1, ← e0', ← e1']
    exact (k'.disjoint (by simp [pieceThickness_crossing hD a1])).1
  obtain ⟨a, κ, hκ, hch⟩ := exists_thicken hD hs (by omega) a1 k hd
  obtain rfl : κ = D.webColour (D.pieceThickness ra) δ :=
    h.eq_of_smooth hD hA hB hcc (fun d hd => (hne d hd).symm) a0 hκ k'
      fun x hx => (eqOn_of_step hcc' hs hD hch hx).trans (he hx)
  obtain ⟨up, down⟩ := isPieceStep_riseSlab (N := N) hD hs vs
  exact ⟨up.isPathMatrix.ne_zero γ δ hγ hδ ⟨a, hch⟩,
    down.isPathMatrix.ne_zero δ γ hδ hγ ⟨a, hch.symm⟩⟩

include h hD hA hB hcc hcc' hcd hne hc hs vs in
open Classical in
/-- The round trip at the second crossing is diagonal, with the difference of the pigments from
the right and from the left. -/
theorem roundTrip_corner {γ γ' : Fin (D.resolution r).numEdges → Finset (Fin N)}
    (hγ : (D.resolution r).IsColouring γ) {p q : Fin N}
    (hp : D.webColour (D.pieceThickness r) γ (.inr (A, 1)) = {p})
    (hq : D.webColour (D.pieceThickness r) γ (.inr (A, 0)) = {q}) :
    (SlabFoam.colourMatrix N (riseSlab hs vs) * SlabFoam.colourMatrix N (fallSlab hs vs)) γ γ' =
      if γ = γ' then algebraMap (MvPolynomial (Fin N) ℤ) _ (MvPolynomial.X p - MvPolynomial.X q)
      else 0 := by
  obtain ⟨-, a1, -, c0, r0, r0', ha⟩ := corner_values hA hB hcc hcc' hcd hne hc hs vs
  obtain ⟨ku, kd⟩ := keepsOutside_membrane (N := N) hD hcc' hs vs
  have k := (isPieceColouring_webColour_iff (D.isThinning_pieceThickness r)).2 hγ
  obtain ⟨e0, e1⟩ := colour_ends h hD hcc' (fun _ => r0) k
  have hu : ∀ δ δ', SlabFoam.colourMatrix N (riseSlab hs vs) γ δ ≠ 0 →
      SlabFoam.colourMatrix N (riseSlab hs vs) γ δ' ≠ 0 → δ = δ' := fun δ δ' hd hd' =>
    eq_of_one_smooth h hD hA hB hcc hne hc (ku γ δ hd).2.1 (ku γ δ' hd').2.1
      ((ku γ δ hd).2.2.symm.trans (ku γ δ' hd').2.2)
  by_cases hex : ∃ δ, SlabFoam.colourMatrix N (riseSlab hs vs) γ δ ≠ 0
  · obtain ⟨δ, hδ⟩ := hex
    rw [Matrix.mul_apply, Finset.sum_eq_single δ (fun δ' _ hne' => by
      rw [show SlabFoam.colourMatrix N (riseSlab hs vs) γ δ' = 0 from
        by_contra fun hd => hne' (hu δ' δ hd hδ), zero_mul])
      fun hn => absurd (Finset.mem_univ _) hn]
    split_ifs with e
    · subst e
      erw [webColour_pieceThickness] at e0 e1 hp hq
      exact roundTrip_membrane hD hs vs c0 hδ (e1.trans hp) (e0.trans hq)
    · refine mul_eq_zero_of_right _ (by_contra fun hd => e ?_)
      exact eq_of_both_smooth h hD r0 r0' hγ (kd δ γ' hd).2.1
        ((ku γ δ hδ).2.2.trans (kd δ γ' hd).2.2)
  · push Not at hex
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun δ _ => by rw [hex δ, zero_mul]]
    obtain rfl : p = q := by
      by_contra hpq
      obtain ⟨a, κ, hκ, hch⟩ := exists_thicken hD hs c0 a1 k (by
        rw [e0, e1, hp, hq, Finset.disjoint_singleton]
        exact Ne.symm hpq)
      obtain ⟨δ, hδ, rfl⟩ := hκ.exists_colouring (D.isThinning_pieceThickness ra)
      exact (isPieceStep_riseSlab (N := N) hD hs vs).1.isPathMatrix.ne_zero γ δ hγ hδ ⟨a, hch⟩
        (hex δ)
    simp

include h hD hA hB hcc hcc' hcd hne hc hne' hc' hs vs hs' vs' in
/-- **The round trips at the two crossings agree** where both are smoothed. -/
theorem riseMap_fallMap_corner (x : StateSpace N ℤ (D.resolution r)) :
    fallMap N hs vs (riseMap N hs vs x) = fallMap N hs' vs' (riseMap N hs' vs' x) := by
  classical
  have hr := D.isDualWeb_resolution N r
  have e : ((riseSlab hs vs).stack (fallSlab hs vs)).map hr hr =
      ((riseSlab hs' vs').stack (fallSlab hs' vs')).map hr hr := by
    refine SlabFoam.map_congr _ _ fun γ γ' hγ _ => ?_
    have k := (isPieceColouring_webColour_iff (D.isThinning_pieceThickness r)).2 hγ
    obtain ⟨-, -, -, -, r0, -, -⟩ := corner_values hA hB hcc hcc' hcd hne hc hs vs
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 ((k.card (.inr (A, 1))).trans
      (pieceThickness_smooth hD r0 1))
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1 ((k.card (.inr (A, 0))).trans
      (pieceThickness_smooth hD r0 0))
    rw [SlabFoam.colourMatrix_stack _ _ (D.isFillable_resolution ra),
      SlabFoam.colourMatrix_stack _ _ (D.isFillable_resolution rb),
      roundTrip_corner h hD hA hB hcc hcc' hcd hne hc hs vs hγ hp hq,
      roundTrip_corner h hD hA hB hcc' hcc hcd.symm hne' hc' hs' vs' hγ hp hq]
  rw [SlabFoam.map_stack _ (D.isDualWeb_resolution N ra),
    SlabFoam.map_stack _ (D.isDualWeb_resolution N rb), SlabFoam.map_toSlab, SlabFoam.map_toSlab,
    SlabFoam.map_toSlab, SlabFoam.map_toSlab] at e
  exact LinearMap.congr_fun e x

open Classical in
/-- An entry of a vector times a matrix with one entry in its column. -/
theorem vecMul_apply_of_col {α β R : Type*} [Fintype α] [CommRing R] (v : α → R)
    (M : Matrix α β R) {a : α} {b : β} (hone : ∀ a', M a' b ≠ 0 → a' = a) :
    Matrix.vecMul v M b = v a * M a b :=
  Finset.sum_eq_single a (fun a' _ hne =>
    mul_eq_zero_of_right _ (by_contra fun hM => hne (hone a' hM)))
    fun hn => absurd (Finset.mem_univ _) hn

include h hD hA hB hcc hcc' hcd hne hc hs vs in
/-- **The step down loses nothing** of what comes from both crossings smoothed. -/
theorem map_eq_of_fallMap {W W' : SlabFoam (D.resolution r) (D.resolution ra)}
    (hW : KeepsOutside A B W N) (hW' : KeepsOutside A B W' N)
    (e : ∀ x, fallMap N hs vs
        (W.map (D.isDualWeb_resolution N r) (D.isDualWeb_resolution N ra) x) =
      fallMap N hs vs (W'.map (D.isDualWeb_resolution N r) (D.isDualWeb_resolution N ra) x))
    (x : StateSpace N ℤ (D.resolution r)) :
    W.map (D.isDualWeb_resolution N r) (D.isDualWeb_resolution N ra) x =
      W'.map (D.isDualWeb_resolution N r) (D.isDualWeb_resolution N ra) x := by
  classical
  obtain ⟨v, rfl⟩ := classOfVector_surjective x
  have e' := sub_eq_zero.2 (e (classOfVector N _ v))
  rw [← map_sub, fallMap, ← SlabFoam.map_toSlab (D.isDualWeb_resolution N ra)
    (D.isDualWeb_resolution N r), SlabFoam.map_classOfVector, SlabFoam.map_classOfVector,
    ← map_sub, SlabFoam.map_classOfVector_eq_zero_iff] at e'
  rw [SlabFoam.map_classOfVector, SlabFoam.map_classOfVector]
  refine congrArg _ (Subtype.ext (funext fun δ => ?_))
  by_contra hδ
  obtain ⟨γ, hγ⟩ : ∃ γ, SlabFoam.colourMatrix N W γ δ ≠ 0 ∨ SlabFoam.colourMatrix N W' γ δ ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hδ (Finset.sum_congr rfl fun γ _ =>
      congrArg (v.1 γ * ·) ((hno γ).1.trans (hno γ).2.symm))
  obtain ⟨kγ, kδ, he⟩ := hγ.elim (hW γ δ) (hW' γ δ)
  have hM := (step_ne_zero h hD hA hB hcc hcc' hcd hne hc hs vs kγ kδ he).2
  have key := congrFun e' γ
  rw [vecMul_apply_of_col _ _ (a := δ) fun δ' hδ' => ?_] at key
  · exact hδ (sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_right hM))
  · obtain ⟨kδ', -, he'⟩ := (keepsOutside_membrane (N := N) hD hcc' hs vs).2 δ' γ hδ'
    exact eq_of_one_smooth h hD hA hB hcc hne hc kδ' kδ (he'.trans he)

include h hD hA hB hcc hcc' hcd hne hc hs vs in
/-- **Maps to both crossings smoothed** are known from their composites with the step up. -/
theorem map_eq_of_riseMap {W W' : SlabFoam (D.resolution ra) (D.resolution r)}
    (hW : KeepsOutside A B W N) (hW' : KeepsOutside A B W' N)
    (e : ∀ x, W.map (D.isDualWeb_resolution N ra) (D.isDualWeb_resolution N r)
        (riseMap N hs vs x) =
      W'.map (D.isDualWeb_resolution N ra) (D.isDualWeb_resolution N r) (riseMap N hs vs x))
    (x : StateSpace N ℤ (D.resolution ra)) :
    W.map (D.isDualWeb_resolution N ra) (D.isDualWeb_resolution N r) x =
      W'.map (D.isDualWeb_resolution N ra) (D.isDualWeb_resolution N r) x := by
  classical
  obtain ⟨-, -, -, -, r0, r0', -⟩ := corner_values hA hB hcc hcc' hcd hne hc hs vs
  obtain ⟨ku, kd⟩ := keepsOutside_membrane (N := N) hD hcc' hs vs
  obtain ⟨v, rfl⟩ := classOfVector_surjective x
  have e' := e (fallMap N hs vs (classOfVector N _ v))
  rw [fallMap, riseMap, ← SlabFoam.map_toSlab (D.isDualWeb_resolution N ra)
    (D.isDualWeb_resolution N r), ← SlabFoam.map_toSlab (D.isDualWeb_resolution N r)
    (D.isDualWeb_resolution N ra), SlabFoam.map_classOfVector, SlabFoam.map_classOfVector,
    SlabFoam.map_classOfVector, SlabFoam.map_classOfVector] at e'
  replace e' := congrArg Subtype.val
    ((D.isDualWeb_resolution N r).separate.classOfVector_injective e')
  rw [SlabFoam.map_classOfVector, SlabFoam.map_classOfVector]
  refine congrArg _ (Subtype.ext (funext fun γ => ?_))
  by_contra hγ
  obtain ⟨δ, hδ⟩ : ∃ δ, SlabFoam.colourMatrix N W δ γ ≠ 0 ∨ SlabFoam.colourMatrix N W' δ γ ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hγ (Finset.sum_congr rfl fun δ _ =>
      congrArg (v.1 δ * ·) ((hno δ).1.trans (hno δ).2.symm))
  obtain ⟨kδ, kγ, he⟩ := hδ.elim (hW δ γ) (hW' δ γ)
  obtain ⟨hU, hM⟩ := step_ne_zero h hD hA hB hcc hcc' hcd hne hc hs vs kγ kδ he.symm
  have one : ∀ {W : SlabFoam (D.resolution ra) (D.resolution r)}, KeepsOutside A B W N →
      ∀ δ', SlabFoam.colourMatrix N W δ' γ ≠ 0 → δ' = δ := fun hW δ' hδ' =>
    eq_of_one_smooth h hD hA hB hcc hne hc (hW δ' γ hδ').1 kδ ((hW δ' γ hδ').2.2.trans he.symm)
  have key := congrFun e' γ
  dsimp only at key
  rw [vecMul_apply_of_col _ _ (one hW), vecMul_apply_of_col _ _ (one hW'),
    vecMul_apply_of_col _ _ (a := γ) (fun γ' hγ' => eq_of_both_smooth h hD r0 r0'
      (ku γ' δ hγ').1 kγ ((ku γ' δ hγ').2.2.trans he)),
    vecMul_apply_of_col _ _ (one kd)] at key
  refine hγ ?_
  show Matrix.vecMul v.1 (SlabFoam.colourMatrix N W) γ =
    Matrix.vecMul v.1 (SlabFoam.colourMatrix N W') γ
  rw [vecMul_apply_of_col _ _ (one hW), vecMul_apply_of_col _ _ (one hW')]
  exact mul_left_cancel₀ (mul_ne_zero hM hU) (by linear_combination key)

include hcc hcc' hcd hs vs hs' vs' in
/-- **Up at either crossing**, round at the other, through the pinch: the two ways agree. -/
theorem pinch_riseMap_round_comm (x : StateSpace N ℤ (D.resolution r)) :
    h.bigonPinchMap N hD hA hB (riseMap N hne hc
        (h.roundMap N hD hA hB hne hc (riseMap N hs vs x))) =
      h.bigonPinchMap N hD hA hB (riseMap N hne' hc'
        (h.roundMap N hD hA hB hne' hc' (riseMap N hs' vs' x))) := by
  have inv := fun y => LinearMap.congr_fun (h.roundMap_involutive (N := N) hD hA hB hcc hne hc) y
  have inv' := fun y =>
    LinearMap.congr_fun (h.roundMap_involutive (N := N) hD hA hB hcc' hne' hc') y
  simp only [IsParallelBigon.roundMap, LinearMap.comp_apply, LinearMap.id_apply] at inv inv' ⊢
  -- down at the first crossing, the way by the second is the step up
  obtain ⟨uu, dd⟩ := keepsOutside_membrane (N := N) hD hcc hne hc
  obtain ⟨uu', dd'⟩ := keepsOutside_membrane (N := N) hD hcc' hne' hc'
  have kp := keepsOutside_pinch (N := N) h hD hA hB
  have side : ∀ y, fallMap N hne hc (h.bigonPinchMap N hD hA hB (riseMap N hne' hc'
      (fallMap N hne' hc' (h.bigonPinchMap N hD hA hB (riseMap N hne' hc'
        (riseMap N hs' vs' y)))))) = riseMap N hs vs y := by
    intro y
    have := map_eq_of_fallMap h hD hA hB hcc hcc' hcd hne hc hs vs
      ((((((keepsOutside_membrane (N := N) hD hcc hs' vs').1.stack uu').stack kp).stack dd').stack
        uu').stack kp |>.stack dd) (keepsOutside_membrane (N := N) hD hcc' hs vs).1
      (fun z => ?_) y
    all_goals simp only [SlabFoam.map_stack _ (D.isDualWeb_resolution N t),
      SlabFoam.map_stack _ (D.isDualWeb_resolution N rb), SlabFoam.map_toSlab,
      LinearMap.comp_apply] at *
    · exact this
    · exact (fallMap_fallMap hcd hne hc hne' hc' hs vs hs' vs' _).trans
        ((congrArg (fallMap N hs' vs') (inv' (riseMap N hs' vs' z))).trans
          (riseMap_fallMap_corner h hD hA hB hcc hcc' hcd hne hc hne' hc' hs vs hs' vs' z).symm)
  refine sub_eq_zero.1 (h.eq_zero_of_fallMap hD hA hB hcc hne hc hcc hne hc ?_ ?_)
  · rw [map_sub, inv, side, sub_self]
  · have cross := fun y =>
      LinearMap.congr_fun (h.crossMap_eq_zero (N := N) hD hA hB hcc hne hc hcc hne hc) y
    have cross' := fun y =>
      LinearMap.congr_fun (h.crossMap_eq_zero (N := N) hD hA hB hcc' hne' hc' hcc hne hc) y
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at cross cross'
    rw [map_sub, map_sub, cross, cross', sub_self]

include hcc hcc' hcd hs vs hs' vs' in
/-- **Down at either crossing**, through the pinch and round at the other: the two ways agree. -/
theorem fallMap_round_pinch_comm (v : StateSpace N ℤ (D.resolution t)) :
    fallMap N hs vs (h.roundMap N hD hA hB hne hc (fallMap N hne hc
        (h.bigonPinchMap N hD hA hB v))) =
      fallMap N hs' vs' (h.roundMap N hD hA hB hne' hc' (fallMap N hne' hc'
        (h.bigonPinchMap N hD hA hB v))) := by
  have inv := fun y => LinearMap.congr_fun (h.roundMap_involutive (N := N) hD hA hB hcc hne hc) y
  have inv' := fun y =>
    LinearMap.congr_fun (h.roundMap_involutive (N := N) hD hA hB hcc' hne' hc') y
  have cross := fun y =>
    LinearMap.congr_fun (h.crossMap_eq_zero (N := N) hD hA hB hcc' hne' hc' hcc hne hc) y
  have cross' := fun y =>
    LinearMap.congr_fun (h.crossMap_eq_zero (N := N) hD hA hB hcc' hne' hc' hcc' hne' hc') y
  simp only [IsParallelBigon.roundMap, LinearMap.comp_apply, LinearMap.id_apply,
    LinearMap.zero_apply] at inv inv' cross cross' ⊢
  set P := h.bigonPinchMap N hD hA hB
  -- up at the first crossing, the way down by the second is the step down
  obtain ⟨uu, dd⟩ := keepsOutside_membrane (N := N) hD hcc hne hc
  obtain ⟨uu', dd'⟩ := keepsOutside_membrane (N := N) hD hcc' hne' hc'
  have kp := keepsOutside_pinch (N := N) h hD hA hB
  have side : ∀ y, fallMap N hs' vs' (fallMap N hne' hc' (P (riseMap N hne' hc'
      (fallMap N hne' hc' (P (riseMap N hne hc y)))))) = fallMap N hs vs y := by
    intro y
    have := map_eq_of_riseMap h hD hA hB hcc hcc' hcd hne hc hs vs
      ((((((uu.stack kp).stack dd').stack uu').stack kp).stack dd').stack
        (keepsOutside_membrane (N := N) hD hcc hs' vs').2)
      (keepsOutside_membrane (N := N) hD hcc' hs vs).2 (fun z => ?_) y
    all_goals simp only [SlabFoam.map_stack _ (D.isDualWeb_resolution N t),
      SlabFoam.map_stack _ (D.isDualWeb_resolution N rb), SlabFoam.map_toSlab,
      LinearMap.comp_apply] at *
    · exact this
    · refine Eq.trans (b := fallMap N hs' vs' (fallMap N hne' hc' (P (riseMap N hne' hc'
        (fallMap N hne' hc' (P (riseMap N hne' hc' (riseMap N hs' vs' z)))))))) ?_ ?_
      · rw [← riseMap_riseMap hcd.symm hs vs hne hc hs' vs' hne' hc']
        rfl
      · exact (congrArg (fallMap N hs' vs') (inv' (riseMap N hs' vs' z))).trans
          (riseMap_fallMap_corner h hD hA hB hcc hcc' hcd hne hc hne' hc' hs vs hs' vs' z).symm
  -- the classes come up at the first crossing and through the pinch at the second
  set u := fallMap N hne hc (P (riseMap N hne hc (fallMap N hne hc (P v))))
  set v' := v - riseMap N hne hc u with hv'
  set w := fallMap N hne' hc' v'
  set m := fallMap N hne' hc' (P (riseMap N hne' hc' w))
  have hv : v = riseMap N hne hc u + P (riseMap N hne' hc' m) := by
    rw [← sub_eq_zero, ← sub_sub, ← hv']
    refine h.eq_zero_of_fallMap hD hA hB hcc' hne' hc' hcc hne hc ?_ ?_
    · rw [map_sub]
      exact sub_eq_zero.2 (inv' w).symm
    · rw [map_sub, map_sub, cross, sub_zero, hv', map_sub, map_sub]
      exact sub_eq_zero.2 (inv (fallMap N hne hc (P v))).symm
  rw [hv]
  simp only [map_add, cross', add_zero, side]

end Corners

section Bigon

variable {p : ℕ} {E : DrawnDiagram} {A B : Fin E.numCrossings} (h : E.IsParallelBigon A B)
  (hE : ∀ x, E.colour x = 1) (e : Fin p ⊕ Fin 2 ≃ Fin E.numCrossings)
  (hA : e (.inr 0) = A) (hB : e (.inr 1) = B) {i j : Fin 2} (o : Fin p → Fin 2)
  (hi : ∀ k, k ≠ j → Function.update (fun _ : Fin 2 => (1 : Fin 2)) i 0 k = 0)
  (hi1 : Function.update (fun _ : Fin 2 => (1 : Fin 2)) i 0 j = 1)
  (hj : ∀ k, k ≠ i → Function.update (fun _ : Fin 2 => (1 : Fin 2)) j 0 k = 0)
  (hj1 : Function.update (fun _ : Fin 2 => (1 : Fin 2)) j 0 i = 1)

/-- **The corrections into both crossings thick agree**: up at one crossing and by the corner map
of the other does not depend on the crossings' roles. -/
theorem cornerUp_riseMap_comm
    (x : StateSpace N ℤ (E.resolution (splitState hE e (o, fun _ => 0)))) :
    h.cornerUp N hE e hA hB i o
        (riseMap N (FoamCat.splitState_local hE e o hi rfl hi1).1
          (FoamCat.splitState_local hE e o hi rfl hi1).2 x) =
      h.cornerUp N hE e hA hB j o
        (riseMap N (FoamCat.splitState_local hE e o hj rfl hj1).1
          (FoamCat.splitState_local hE e o hj rfl hj1).2 x) :=
  pinch_riseMap_round_comm h hE (IsParallelBigon.splitState_thick hE e hA hB o).1
    (IsParallelBigon.splitState_thick hE e hA hB o).2 (IsParallelBigon.corner_eq e hA hB i)
    (IsParallelBigon.corner_eq e hA hB j)
    (fun hh => by cases Sum.inr.inj (e.injective hh); simp at hi1)
    (splitState_update hE e i o).1 (splitState_update hE e i o).2
    (splitState_update hE e j o).1 (splitState_update hE e j o).2 _ _ _ _ x

/-- **The corrections out of both crossings thick agree**: by the corner map of one crossing and
down at the other does not depend on the crossings' roles. -/
theorem fallMap_cornerDown_comm
    (v : StateSpace N ℤ (E.resolution (splitState hE e (o, fun _ => 1)))) :
    fallMap N (FoamCat.splitState_local hE e o hi rfl hi1).1
        (FoamCat.splitState_local hE e o hi rfl hi1).2 (h.cornerDown N hE e hA hB i o v) =
      fallMap N (FoamCat.splitState_local hE e o hj rfl hj1).1
        (FoamCat.splitState_local hE e o hj rfl hj1).2 (h.cornerDown N hE e hA hB j o v) :=
  fallMap_round_pinch_comm h hE (IsParallelBigon.splitState_thick hE e hA hB o).1
    (IsParallelBigon.splitState_thick hE e hA hB o).2 (IsParallelBigon.corner_eq e hA hB i)
    (IsParallelBigon.corner_eq e hA hB j)
    (fun hh => by cases Sum.inr.inj (e.injective hh); simp at hi1)
    (splitState_update hE e i o).1 (splitState_update hE e i o).2
    (splitState_update hE e j o).1 (splitState_update hE e j o).2 _ _ _ _ v

end Bigon

end KhovanovStudies.LasagnaBraid
