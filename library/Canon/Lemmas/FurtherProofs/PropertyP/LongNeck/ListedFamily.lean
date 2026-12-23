/-
Families of solutions with given signs on halves in general position.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CommonLimit
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LaterNumber
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ListedHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SignedSystem
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SolutionFamily

/-!
# Families of solutions with given signs

On a half without torus ends let the solutions of the smallest index be listed with signs, in
finitely many classes with different limits on the neck.  Then there are data in general position
with representatives of all solutions in the same classes and with the same relative signs.  Those
in one class have the same limit.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsStartTerm.exists_isSolutionFamily`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold MeasureTheory Filter Function

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

open InstantonFloer.Closed (OrientedFrame)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [Nonempty N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} {L : TwistedHalf f.toFun A c}
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] {S : SliceTerm f.isFrame pairTwist} {V : Set N}
  {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {a : ℝ}
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist} {l : List (Place L.toPiece)} {ϑ : Type}
  [Fintype ϑ] {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ}
  [Unique (Fin l.length)] {β : Type*} {α : β → Type*} [Fintype β] [∀ j, Fintype (α j)]
  {A₀ : β → Fin 4 → L.toPiece → ℍ[ℝ]} {ε : ∀ j, α j → ℤ} {k₀ : β → κ}

open scoped Classical in
/-- The solutions on the lists represent all solutions of the smallest index. -/
private theorem IsLateEndTerm.isSolutionSystem {b : ℝ≥0} (h : L.IsLateEndTerm S b P)
    (ht : IsTwist f.toFun pairTwist) (hS : S.IsNeckSystem V x m) (hi : L.HasIndexFormula S x m a)
    (hC : C.IsAdmissible P) (hA₀ : ∀ j, ∃ b, ∀ i y, ‖A₀ j i y‖ ≤ b)
    (hk₀ : Injective k₀)
    (hcl : ∀ {k b z}, z ∈ insertionsToward L.toPiece.isLocalFrameOn P f.isFrame A L.neck C (x k) b →
      2 * b + m k - a = 2 → ∃ j, InClass L.toPiece.frame pairTwist (A₀ j) z.1)
    {B B' : ∀ j, α j → Fin 4 → L.toPiece → ℍ[ℝ]} {y : ∀ j, α j → Fin l.length → L.toPiece}
    (hs : ∀ j, IsSignedList L.toPiece.isLocalFrameOn P C (A₀ j) (B j) (y j) (ε j))
    (hk : ∀ j i, IsAsymptotic pairTwist f.isFrame A L.neck (B j i) (x (k₀ j)))
    (hB' : ∀ j i, IsGaugeEquivalent L.toPiece.frame pairTwist (B j i) (B' j i))
    (hb' : ∀ j i, ∃ b, ∀ k y, ‖B' j i k y‖ ≤ b) :
    L.IsSolutionSystem f.isFrame x m a P C fun k =>
      ({s : Σ j, α j | k₀ s.1 = k} : Finset _).image fun s => (B' s.1 s.2, y s.1 s.2) := by
  have he := L.toPiece.isLocalFrameOn
  have ht' := L.toPiece.isTwist
  have hsol := fun j i => ((hs j).mem i).1.1
  rintro k c hc
  rw [Fintype.card_unique, Nat.cast_one, mul_one] at hc
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨⟨j, i⟩, hj, rfl⟩ := Finset.mem_image.1 hz
    obtain rfl : k₀ j = k := (Finset.mem_filter.1 hj).2
    obtain ⟨g, hg, hgB⟩ := hB' j i
    obtain ⟨⟨D, l'⟩, hl, hinv⟩ := (hs j).isRegularInsertion i
    have h1 := (hi h (hsol j i) (((hs j).mem i).1.2.exists_norm_le_of_bounded (hA₀ j)) (hk j i)
      hl.isLinearization).2
    rw [index_of_border hinv] at h1
    have h2 : charge L.toPiece.isLocalFrameOn (B j i) = c := by
      simp [Module.finrank_pi_fintype, Quaternion.finrank_eq_four] at h1
      linarith
    refine ⟨hgB ▸ (hsol j i).gaugeTransform hg ht', hb' j i,
      hgB ▸ (hk j i).gaugeTransform L.isProductEnd he ht' (hsol j i).isConnection hg,
      hgB ▸ (charge_gaugeTransform hg (hsol j i).isConnection).trans h2, ((hs j).mem i).2.1, ?_⟩
    rw [← hgB, hC.value_gaugeTransform ht' he (hsol j i).isConnection hg, ((hs j).mem i).2.2,
      map_zero]
  · obtain ⟨j, u, hu, hn⟩ := hcl hz hc
    obtain ⟨hz, -, hzk, -, hzd, hz0⟩ := hz
    have hzu := hz.gaugeTransform hu ht'
    obtain ⟨i, ⟨hi, hiy⟩, huniq⟩ := (hs j).existsUnique
      (z := (gaugeTransform L.toPiece.frame u z.1, z.2)) ⟨⟨hzu, hn⟩, hzd, by
        rw [hC.value_gaugeTransform ht' he hz.isConnection hu, hz0, map_zero]⟩
    have hzg : IsGaugeEquivalent L.toPiece.frame pairTwist z.1
      (gaugeTransform L.toPiece.frame u z.1) := ⟨u, hu, rfl⟩
    obtain rfl : k₀ j = k := hS.eq_of_isGaugeEquivalent
      (L.isProductEnd.isGaugeEquivalent_of_isNear f.isFrame he ht' ht
        L.continuous_neckTime.measurable (hsol j i).isConnection hzu.isConnection
        (((hs j).mem i).1.2.trans hn.symm)
        (hS.isQuietSystem.isCritical _).1 (hS.isQuietSystem.isCritical _).1 (hk j i)
        (hzk.gaugeTransform L.isProductEnd he ht' hz.isConnection hu))
    refine ⟨(B' j i, y j i), ⟨Finset.mem_image.2 ⟨⟨j, i⟩, by simp, rfl⟩,
      (hzg.trans hi).trans (hB' j i), hiy⟩, ?_⟩
    rintro w ⟨hw, h1, h2⟩
    obtain ⟨⟨j', i'⟩, hj, rfl⟩ := Finset.mem_image.1 hw
    obtain rfl : j' = j := hk₀ (Finset.mem_filter.1 hj).2
    rw [huniq i' ⟨(hzg.symm.trans h1).trans (hB' _ _).symm, h2⟩]

variable {κ' : Type*} [Finite κ'] {Ψ : κ' → TorusColumn (𝓡 3) N (Fin 2 → ℤˣ)}
  {ht : IsTwist f.toFun pairTwist} [Finite κ] [PreconnectedSpace L.toPiece] [∀ j, Nonempty (α j)]

/-- **General position with the same solutions.**  If the solutions of the smallest index are listed
with the signs `ε j` in the classes of the connections `A₀ j`, then there are data in general
position with representatives in the same classes and with the same relative signs.  Those in one
class are near each other and have the same limit on the neck. -/
theorem IsStartTerm.exists_isSolutionFamily (hP : L.IsStartTerm S V P) (h0 : L.card = 0)
    (hS : S.IsNeckSystem V x m) (hi : L.HasIndexFormula S x m a) (hSl : S.IsLoopSum ht V)
    (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V)
    (hC : C.IsAdmissible P) (hCl : C.IsAt l) (hCb : ∀ i, C.base i ∈ C.region i)
    (hCr : ∀ i k, (C.path i k).RunsIn (C.region i)) {T₀ : ℝ}
    (hCT : ∀ i, ∀ y ∈ C.region i, L.neckTime y < T₀)
    (h4 : ∀ {B k}, IsSolution L.toPiece.isLocalFrameOn P B → (∃ b, ∀ i y, ‖B i y‖ ≤ b) →
      IsAsymptotic pairTwist f.isFrame A L.neck B (x k) →
        -4 ≤ 2 * charge L.toPiece.isLocalFrameOn B + m k - a)
    (h2 : ∀ {k b z},
      z ∈ insertionsToward L.toPiece.isLocalFrameOn P f.isFrame A L.neck C (x k) b →
        2 ≤ 2 * b + m k - a ∧
          (2 * b + m k - a = 2 → ∃ j, InClass L.toPiece.frame pairTwist (A₀ j) z.1))
    (hA₀ : ∀ j, ∃ b, ∀ i y, ‖A₀ j i y‖ ≤ b) (hA₀c : ∀ j, IsConnection (𝓡 4) pairTwist (A₀ j))
    (hk₀ : Injective k₀) (hk : ∀ j, IsAsymptotic pairTwist f.isFrame A L.neck (A₀ j) (x (k₀ j)))
    (hs : ∀ j, ∃ B y, IsSignedList L.toPiece.isLocalFrameOn P C (A₀ j) B y (ε j)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (P' : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
      (C' : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) (Fin n) ℂ) (b₀ : ℝ≥0)
      (z : (Σ j, α j) → (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece))
      (ξ : β → Fin 4 → L.toPiece → ℍ[ℝ]) (w : β → N → ℍ[ℝ]),
      (∀ b ≥ b₀, (L.later b).IsSolutionFamily S V x m a P' C' (fun s => k₀ s.1) z (fun s => ξ s.1)
        fun s => w s.1) ∧
      ∀ j i i', IsNear L.toPiece.frame (z ⟨j, i⟩).1 (z ⟨j, i'⟩).1 ∧
        HasRelativeSign L.toPiece.isLocalFrameOn P' C' (z ⟨j, i⟩).1 (z ⟨j, i⟩).2 (z ⟨j, i'⟩).1
          (z ⟨j, i'⟩).2 (ε j i * ε j i') := by
  have he := L.toPiece.isLocalFrameOn
  have ht' := L.toPiece.isTwist
  obtain ⟨S₁, hS₁⟩ := L.exists_isSobolevPiece_univ
  have hK₀ := L.isExhaustion.isEmbedded he hS₁ pairTwist
  have hd := denseRange_smoothJet (he := he) ht' ht'.isIsometricAction_twistForm.isTwistedProjection
    L.isExhaustion
  have hL : ∀ y, ∃ z, L.neck (1, z) ∈ connectedComponent y := fun y =>
    ⟨Classical.arbitrary N, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial⟩
  obtain ⟨n₀, hn₀⟩ := hP.exists_isRegularData_isSignedList hS hi hC hA₀ h4 h2 hs h0 hSl hΨ hV hVG
    hCl hCb hCr hCT
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨P', C', b₀, hreg, ⟨b', hb'⟩, hcl, hs'⟩ := hn₀ n hn
  choose B y hs' using hs'
  have hC' := (hreg b₀ le_rfl).isCountData.isAdmissible
  have hsol := fun j i => ((hs' j).mem i).1.1
  have hBk : ∀ j i, IsAsymptotic pairTwist f.isFrame A L.neck (B j i) (x (k₀ j)) := fun j i => by
    obtain ⟨k, h1⟩ := hb'.exists_isAsymptotic ht hS.isQuietSystem (hsol j i)
    exact IsAsymptotic.of_isGaugeEquivalent h1 (L.isProductEnd.isGaugeEquivalent_of_isNear f.isFrame
      he ht' ht L.continuous_neckTime.measurable (hsol j i).isConnection (hA₀c j)
      ((hs' j).mem i).1.2 (hS.isQuietSystem.isCritical _).1 (hS.isQuietSystem.isCritical _).1 h1
      (hk j))
  choose w hw ξ B' hBB' hnear hrel r₀ hr₀ using fun j =>
    exists_hasRegularLimit_of_isSignedList (L.isExhaustion_neckTime h0) (b := b₀) (S := S) (x := x)
      (fun r hr => (hreg r hr).isCountData.isQuietHalf ht hS.isQuietSystem fun U hU =>
        exists_one_lt_endTime_later hL r hU) hC'
      (fun hB hB' hb hb'' hn D D' hD hD' => hb'.sub_mem_approximable h0 hK₀ hd hB.isConnection
        hB'.isConnection hb hb'' hn hD hD') (hA₀ j) (hs' j) (hBk j)
  obtain ⟨r₁, hr₁⟩ := (finite_range r₀).bddAbove
  have hr₁' := fun r (hr : r₁ ≤ r) j => hr₀ j r ((hr₁ ⟨j, rfl⟩).trans hr)
  refine ⟨P', C', max b₀ r₁, fun s => (B' s.1 s.2, y s.1 s.2), ξ, w, fun b hb => ?_, fun j i i' =>
    ⟨hnear j i i', hrel j i i'⟩⟩
  exact {
    isRegularData := hreg b ((le_max_left _ _).trans hb)
    injective := by
      rintro ⟨j, i⟩ ⟨j', i'⟩ h h'
      obtain rfl := hk₀ h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
      rw [((hs' j).existsUnique ((hs' j).mem i)).unique ⟨.refl _, rfl⟩
        ⟨(show B' j i = B' j i' from h1) ▸ hBB' j i |>.trans (hBB' j i').symm, h2⟩]
    isSolutionSystem := isSolutionSystem_later.2 (hb'.isSolutionSystem ht hS hi hC' hA₀ hk₀ hcl hs'
      hBk hBB' fun j i => (hr₁' r₁ le_rfl j i).isRegularToward.exists_norm_le)
    mem_gaugeGroup := fun s => hw s.1
    hasRegularLimit := fun s => hr₁' b ((le_max_right _ _).trans hb) s.1 s.2 }

end FurtherProofs.PropertyP.TwistedHalf
