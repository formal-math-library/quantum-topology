/-
Admissible diagrams with a pair of circles pulled apart.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.EndClassTest
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.GraphCut
import Canon.Lemmas.FurtherProofs.ContactClass.NullAnnulus.PartedBook
import Canon.Lemmas.FurtherProofs.ContactClass.PageAdmissible
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.TurnedBook

/-!
# Admissible diagrams with a pair of circles pulled apart

When the circles of one strip of an open book are pulled apart, the page meets the other circles
alone.  The diagram is still admissible when the region of the basepoint, with the other circles,
touches the moved lower circle from both sides.

## Main results

* `FurtherProofs.ContactClass.isAdmissible_of_isPage_compl`: the diagrams are admissible.
* `FurtherProofs.ContactClass.IsParted.disjoint_circles`: the moved lower circle meets one upper
  circle alone.
* `FurtherProofs.ContactClass.IsParted.isAdmissible`: the case of an open book.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Contact FarFloer.Contact
open Manifold3 (circleSet)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **A diagram whose page meets all circles but one lower and one upper one is admissible**, if the
region of the basepoint, with the other circles, touches the lower one from both sides. -/
theorem isAdmissible_of_isPage_compl [T2Space M] {D : AnalyticDiagram o}
    {i : Fin (D.genus + 1 - 1)} {Q : Set D.Surface} {G : Fin (D.genus + 1 - 1) → ℂ → D.Surface}
    (h : IsPage (range ∘ D.lower) (range ∘ D.upper) D.basepoint {i}ᶜ Q G) {K : Set D.Surface}
    (hKo : IsOpen K) (hK : IsPreconnected K)
    (hKi : Disjoint K (range (D.lower i) ∪ range (D.upper i))) (hz : D.basepoint ∈ K)
    {p : D.Surface} (hp : p ∈ range (D.lower i))
    (hpK : ∀ᶠ y in 𝓝 p, y ∉ range (D.lower i) → y ∉ range (D.upper i) → y ∈ K) :
    D.IsAdmissible := by
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have hzoff : D.basepoint ∉ (⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k) :=
    (AnalyticBridge.pointed D i.pos).w_notMem 0
  refine isAdmissible_of_jump_eq_zero i.pos fun f A B hf h0 hfz hA hB => ?_
  -- no jump across the circles in the page
  have hmid := fun k (hk : k ≠ i) => h.eventually_eq_zero ha hb hab hf h0 hfz hk (hA k)
  have hA0 : ∀ k ≠ i, A k = 0 := fun k hk =>
    jump_eq_zero_of_eventually ha hb hab hf (h.apply_half_mem hk).1 (hmid k hk) (hA k)
  have hB0 : ∀ k ≠ i, B k = 0 := fun k hk =>
    jump_eq_zero_of_eventually hb ha (Duality.crosses_symm hab) (by rwa [union_comm])
      (h.apply_half_mem hk).2 (by
        filter_upwards [hmid k hk] with y hy hy'
        exact hy (by rwa [union_comm])) (hB k)
  -- the domain vanishes in the given part of the surface
  have hK0 : ∀ y ∈ K, y ∉ (⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k) → f y = 0 := by
    intro y hy hy'
    rw [← hfz]
    have hU : (⋃ l, circleSet (![D.lower, D.upper] l)) =
        (⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k) := by
      refine Subset.antisymm (iUnion_subset fun l => ?_) (union_subset
        (subset_iUnion (fun l => circleSet (![D.lower, D.upper] l)) 0)
        (subset_iUnion (fun l => circleSet (![D.lower, D.upper] l)) 1))
      fin_cases l
      exacts [subset_union_left, subset_union_right]
    have hoff : ∀ {x}, x ∉ (⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k) →
        x ∉ (⋃ l, circleSet (![D.lower, D.upper] l)) ∪
          (⋃ k, range (D.lower k)) ∩ ⋃ k, range (D.upper k) := fun {x} hx h => by
      rcases h with h | h
      · exact hx (hU ▸ h)
      · exact hx (Or.inl h.1)
    refine HS.eq_of_hasJump_zero_on (C := ![D.lower, D.upper]) (Fin.forall_fin_two.2 ⟨ha, hb⟩)
      (finite_curves_inter ha hb hab) ?_ (by rwa [hU]) hKo hK ?_ hy (hoff hy') hz (hoff hzoff)
    · intro l l' hne
      fin_cases l <;> fin_cases l'
      exacts [absurd rfl hne, subset_rfl, (inter_comm _ _).subset, absurd rfl hne]
    · intro l k θ hk hkZ
      fin_cases l
      · have hki : k ≠ i := by
          rintro rfl
          exact hKi.le_bot ⟨hk, Or.inl (mem_range_self _)⟩
        exact hA0 k hki ▸ hA k θ fun j hj =>
          hkZ ⟨mem_iUnion.2 ⟨k, mem_range_self _⟩, mem_iUnion.2 ⟨j, hj⟩⟩
      · have hki : k ≠ i := by
          rintro rfl
          exact hKi.le_bot ⟨hk, Or.inr (mem_range_self _)⟩
        exact hB0 k hki ▸ hB k θ fun j hj =>
          hkZ ⟨mem_iUnion.2 ⟨j, hj⟩, mem_iUnion.2 ⟨k, mem_range_self _⟩⟩
  intro k
  by_cases hk : k = i
  · rw [hk]
    refine jump_eq_zero_of_eventually ha hb hab hf hp ?_ (hA i)
    filter_upwards [hpK] with y hy hy'
    exact hK0 y (hy (fun h => hy' (Or.inl (mem_iUnion.2 ⟨i, h⟩)))
      fun h => hy' (Or.inr (mem_iUnion.2 ⟨i, h⟩))) hy'
  · exact hA0 k hk

variable {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {ρ : M → ℂ} {δ : ℝ}
  {F : Fin d → ℝ × ℝ → M} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {i₀ i₁ : Fin d}

/-- The points of the strips, turned by half the circle, are no other points of the strips. -/
theorem IsTurnedBook.turn_strip_ne (hH : IsTurnedBook o T ρ H) (hF : IsStripSystem ρ T δ F)
    {i j : Fin d} {p q : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (h : F i p ≠ F j q) : H π (F i p) ≠ F j q := by
  have hpage : ∀ {i p}, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 → F i p ∉ (⋃ i, range (L i)) →
      ρ (F i p) = -1 := fun {i p} hp hL => by
    rw [strip_mem_binding_iff hF i hp, not_or] at hL
    exact (hF.mem_page i p ⟨⟨hp.1.1.lt_of_ne' hL.1, hp.1.2.lt_of_ne hL.2⟩, hp.2⟩).1
  intro he
  by_cases hpL : F i p ∈ ⋃ i, range (L i)
  · exact h ((hH.turn_of_mem π hpL).symm.trans he)
  · have h1 := hH.angle_turn π hpL
    rw [he, hpage hq (he ▸ hH.turn_notMem π hpL), hpage hp hpL, Circle.coe_exp,
      Complex.exp_pi_mul_I] at h1
    norm_num [Complex.ext_iff] at h1

/-- **Circles pulled apart.**  The lower circle over a high line of the strip `i₁` meets no upper
circle over a line of a strip other than `i₀`, if the line is low in the strip `i₁`. -/
theorem IsParted.disjoint_circles (hP : IsParted L ρ H F i₀ i₁) (hH : IsTurnedBook o T ρ H)
    (hF : IsStripSystem ρ T δ F) {h h' : ℝ} (hh : h ∈ Icc (1 / 4 : ℝ) (1 / 2)) {j : Fin d}
    (hj : j ≠ i₀) (hh' : h' ∈ Icc (-1 / 2 : ℝ) (1 / 2)) (hji : j = i₁ → h' ≤ -1 / 4) :
    Disjoint ((fun s => F i₁ (s, h)) '' Icc 0 1 ∪ H π '' ((fun s => F i₁ (s, h)) '' Icc 0 1))
      ((fun s => F j (s, h')) '' Icc 0 1 ∪ H π ⁻¹' ((fun s => F j (s, h')) '' Icc 0 1)) := by
  have hbox : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → (s, h) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun hs =>
    ⟨hs, by linarith [hh.1], by linarith [hh.2]⟩
  have hbox' : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → (s, h') ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun hs => ⟨hs, by linarith [hh'.1], by linarith [hh'.2]⟩
  have hne : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → F i₁ (s, h) ≠ F j (t, h') :=
    fun hs ht he => by
      obtain ⟨h1, h2⟩ := hF.eq_of_apply_eq (hbox hs) (hbox' ht) he
      have h3 : h = h' := congrArg Prod.snd h2
      linarith [hji h1.symm, hh.1]
  refine disjoint_left.2 ?_
  rintro _ (⟨s, hs, rfl⟩ | ⟨_, ⟨s, hs, rfl⟩, rfl⟩) (⟨t, ht, he⟩ | ⟨t, ht, he⟩)
  · exact hne hs ht he.symm
  · exact hH.turn_strip_ne hF (hbox hs) (hbox' ht) (hne hs ht) he.symm
  · exact hH.turn_strip_ne hF (hbox hs) (hbox' ht) (hne hs ht) he.symm
  · refine hP.apply_ne j hj (s, h) ⟨hs, hh⟩ (t, h') ⟨ht, hh'⟩ hji ?_
    show _ = H (-π) (F j (t, h'))
    rw [show F j (t, h') = H π (H π (F i₁ (s, h))) from he, ← hH.map_add, neg_add_cancel,
      hH.turn_zero]

/-- **A diagram with a pair of circles pulled apart is admissible.**  Its page meets the other
circles. -/
theorem IsParted.isAdmissible [T2Space M] (hP : IsParted L ρ H F i₀ i₁) (hH : IsTurnedBook o T ρ H)
    (hF : IsStripSystem ρ T δ F) {D : AnalyticDiagram (-o)} {i : Fin (D.genus + 1 - 1)}
    (hr : range D.inclusion =
      ((⋃ i, range (L i)) ∪ {q | ρ q = -1}) ∪ ((⋃ i, range (L i)) ∪ {q | ρ q = 1}))
    {h h' : ℝ} (hh : h ∈ Icc (1 / 4 : ℝ) (1 / 2)) (hh' : h' ∈ Icc (-1 / 2 : ℝ) (-1 / 4))
    (hlow : range (D.inclusion ∘ D.lower i) =
      (fun s => F i₁ (s, h)) '' Icc 0 1 ∪ H π '' ((fun s => F i₁ (s, h)) '' Icc 0 1))
    (hup : range (D.inclusion ∘ D.upper i) =
      (fun s => F i₁ (s, h')) '' Icc 0 1 ∪ H π ⁻¹' ((fun s => F i₁ (s, h')) '' Icc 0 1))
    {Q : Set D.Surface} {G : Fin (D.genus + 1 - 1) → ℂ → D.Surface}
    (hQ : IsPage (range ∘ D.lower) (range ∘ D.upper) D.basepoint {i}ᶜ Q G)
    (hQF : ∀ x, D.inclusion x ∈ openPage L ρ \ ⋃ i, F i '' (Icc 0 1 ×ˢ Icc (-1) 1) →
      x ∈ Q \ ⋃ j ∈ ({i}ᶜ : Set (Fin (D.genus + 1 - 1))), G j '' midLine) {v : ℝ}
    (hv : v ∈ Ioo h 1) (hQv : ∀ x, D.inclusion x = F i₁ (1 / 2, v) →
      x ∈ Q \ ⋃ j ∈ ({i}ᶜ : Set (Fin (D.genus + 1 - 1))), G j '' midLine) :
    D.IsAdmissible := by
  have hι := D.isDiagram.complexStructure.isEmbedding
  obtain ⟨hcl, hcu, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram (a := D.lower)
    (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  set X := (range (D.lower i) ∪ range (D.upper i))ᶜ with hX
  have hXo : IsOpen X := ((hcl.isClosed_range i).union (hcu.isClosed_range i)).isOpen_compl
  set K := connectedComponentIn X D.basepoint with hK
  -- the page
  have hQX : Q ⊆ X := fun x hx h => disjoint_left.1 (hQ.other i fun h => h rfl) h hx
  have hzQ : D.basepoint ∈ Q \ ⋃ j ∈ ({i}ᶜ : Set (Fin (D.genus + 1 - 1))), G j '' midLine := by
    refine ⟨hQ.basepoint_mem, fun h => ?_⟩
    obtain ⟨j, hj, w, hw, he⟩ := mem_iUnion₂.1 h
    exact hQ.basepoint_notMem j hj ⟨w, hw.1, he⟩
  have hQK : Q \ ⋃ j ∈ ({i}ᶜ : Set (Fin (D.genus + 1 - 1))), G j '' midLine ⊆ K :=
    hQ.isPreconnected.subset_connectedComponentIn hzQ (sdiff_subset.trans hQX)
  -- connected sets off the two circles
  have hadd : ∀ S ⊆ range D.inclusion, IsPreconnected S →
      Disjoint S (range (D.inclusion ∘ D.lower i) ∪ range (D.inclusion ∘ D.upper i)) →
      (∃ x ∈ K, D.inclusion x ∈ S) → ∀ y, D.inclusion y ∈ S → y ∈ K := by
    rintro S hS hSc hSd ⟨x, hx, hxS⟩ y hy
    rw [← image_preimage_eq_of_subset hS, hι.isInducing.isPreconnected_image] at hSc
    rw [hK, connectedComponentIn_eq hx]
    have hSX : D.inclusion ⁻¹' S ⊆ X := fun z hz h => disjoint_left.1 hSd hz <|
      h.imp (fun ⟨u, hu⟩ => ⟨u, congrArg D.inclusion hu⟩)
        fun ⟨u, hu⟩ => ⟨u, congrArg D.inclusion hu⟩
    exact hSc.subset_connectedComponentIn hxS hSX hy
  have hbox : ∀ {s v : ℝ}, s ∈ Icc (0 : ℝ) 1 → v ∈ Icc (-1 : ℝ) 1 →
      (s, v) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun hs hv => ⟨hs, hv⟩
  have hh1 : h ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hh1' : h' ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hh'.1], by linarith [hh'.2]⟩
  have hFr : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F i₁ p ∈ range D.inclusion := fun p hp =>
    hr.ge (Or.inl (Or.inr (hF.mem_page i₁ p hp).1))
  -- the parts of the strip
  have hpart : ∀ {u₀ u₁ : ℝ}, -1 ≤ u₀ → u₁ ≤ 1 → h ∉ Ioo u₀ u₁ → h' ∉ Ioo u₀ u₁ →
      (∃ x ∈ K, ∃ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo u₀ u₁, D.inclusion x = F i₁ q) →
      ∀ y, ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo u₀ u₁, D.inclusion y = F i₁ q → y ∈ K := by
    rintro u₀ u₁ hu₀ hu₁ hhu hhu' ⟨x, hx, q, hq, he⟩ y q' hq' he'
    have hsub : Ioo (0 : ℝ) 1 ×ˢ Ioo u₀ u₁ ⊆ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun p hp =>
      ⟨hp.1, hu₀.trans hp.2.1.le, hp.2.2.le.trans hu₁⟩
    have hsub' := hsub.trans (prod_mono_left (t := Icc (-1 : ℝ) 1) Ioo_subset_Icc_self)
    refine hadd (F i₁ '' (Ioo 0 1 ×ˢ Ioo u₀ u₁)) (image_subset_iff.2 fun p hp => hFr p (hsub hp))
      (((convex_Ioo 0 1).prod (convex_Ioo u₀ u₁)).isPreconnected.image _
        ((hF.continuousOn i₁).mono hsub')) ?_ ⟨x, hx, q, hq, he.symm⟩ y ⟨q', hq', he'.symm⟩
    have hne : ∀ {s t p}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (-1 : ℝ) 1 → t ∉ Ioo u₀ u₁ →
        p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo u₀ u₁ → F i₁ (s, t) ≠ F i₁ p := fun {s t p} hs ht ht' hp he => by
      rw [← hF.injOn i₁ (hbox hs ht) (hsub' hp) he] at hp
      exact ht' hp.2
    rw [hlow, hup]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ((⟨s, hs, he⟩ | ⟨_, ⟨s, hs, rfl⟩, he⟩) | ⟨s, hs, he⟩ | ⟨s, hs, he⟩)
    · exact hne hs hh1 hhu hp he
    · exact hH.turn_strip_ne hF (hbox hs hh1) (hsub' hp) (hne hs hh1 hhu hp) he
    · exact hne hs hh1' hhu' hp he
    · exact hH.turn_strip_ne hF (hsub' hp) (hbox hs hh1') (hne hs hh1' hhu' hp).symm he.symm
  -- the connection in the book
  obtain ⟨S, hS, hSc, hS1, hS2, ⟨p₀, hp₀, hp₀S⟩, _, hy₀S, hy₀⟩ := hP.exists_isPreconnected
  have hSr : S ⊆ range D.inclusion := hS.trans fun x hx => hr.ge <| by
    rcases hx with hx | hx | hx
    exacts [Or.inl (Or.inl hx), Or.inl (Or.inr hx), Or.inr (Or.inr hx)]
  have hSK : ∀ y, D.inclusion y ∈ S → y ∈ K := by
    obtain ⟨y₀, rfl⟩ := hSr hy₀S
    refine hadd S hSr hSc ?_ ⟨y₀, hQK (hQF y₀ hy₀), hy₀S⟩
    rw [hlow, hup]
    refine disjoint_left.2 ?_
    rintro x hx ((⟨s, hs, rfl⟩ | ⟨_, ⟨s, hs, rfl⟩, rfl⟩) | ⟨s, hs, rfl⟩ | ⟨s, hs, he⟩)
    · exact (hS1 (s, h) ⟨hs, hh⟩).1 hx
    · exact (hS1 (s, h) ⟨hs, hh⟩).2 hx
    · exact (hS2 (s, h') ⟨hs, hh'⟩).1 hx
    · refine (hS2 (s, h') ⟨hs, hh'⟩).2 ?_
      rwa [show F i₁ (s, h') = H π x from he, ← hH.map_add, neg_add_cancel, hH.turn_zero]
  -- both sides of the lower circle
  have hlo : ∀ y, ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo h' h, D.inclusion y = F i₁ q → y ∈ K := by
    obtain ⟨x, hx⟩ := hSr hp₀S
    exact hpart hh1'.1 hh1.2 (fun h => lt_irrefl _ h.2) (fun h => lt_irrefl _ h.1)
      ⟨x, hSK x (hx ▸ hp₀S), p₀, ⟨hp₀.1, by linarith [hp₀.2.1, hh'.2], by linarith [hp₀.2.2, hh.1]⟩,
        hx⟩
  have hhi : ∀ y, ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo h 1, D.inclusion y = F i₁ q → y ∈ K := by
    have hv' : ((1 / 2 : ℝ), v) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo h 1 := ⟨by norm_num, hv⟩
    obtain ⟨x, hx⟩ := hFr (1 / 2, v) ⟨hv'.1, by linarith [hv.1, hh1.1], hv.2.le⟩
    exact hpart hh1.1 le_rfl (fun h => lt_irrefl _ h.1) (fun h => by linarith [h.1, hh.1, hh'.2])
      ⟨x, hQK (hQv x hx), _, hv', hx⟩
  -- a point of the lower circle
  have hmaps : MapsTo (F i₁) (Icc 0 1 ×ˢ Icc (-1) 1) (range D.inclusion) := fun p hp => by
    by_cases hL : F i₁ p ∈ ⋃ i, range (L i)
    · exact hr.ge (Or.inl (Or.inl hL))
    · rw [strip_mem_binding_iff hF i₁ hp, not_or] at hL
      exact hFr p ⟨⟨hp.1.1.lt_of_ne' hL.1, hp.1.2.lt_of_ne hL.2⟩, hp.2⟩
  have hne : Nonempty D.Surface := ⟨D.basepoint⟩
  set W : Set ℂ := Complex.re ⁻¹' Ioo 0 1 ∩ Complex.im ⁻¹' Ioo h' 1 with hW
  have hWc : W ⊆ closedStrip := fun w hw =>
    ⟨Ioo_subset_Icc_self hw.1, by linarith [hw.2.1, hh1'.1], hw.2.2.le⟩
  have hWo : IsOpen (stripMap D.inclusion (F i₁) '' W) :=
    isOpen_image_plane ((isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im))
      ((continuousOn_stripMap hι hmaps (hF.continuousOn i₁)).mono hWc)
      ((injOn_stripMap hmaps (hF.injOn i₁)).mono hWc)
  have hmid : (⟨1 / 2, h⟩ : ℂ) ∈ W := ⟨by norm_num, by linarith [hh.1, hh'.2],
    by linarith [hh.2]⟩
  obtain ⟨u, hu⟩ := hlow.ge (Or.inl ⟨1 / 2, by norm_num, rfl⟩)
  have hp : stripMap D.inclusion (F i₁) ⟨1 / 2, h⟩ = D.lower i u :=
    hι.injective ((comp_stripMap hmaps (hWc hmid)).trans hu.symm)
  have hzX : D.basepoint ∈ X := hQX hQ.basepoint_mem
  refine isAdmissible_of_isPage_compl hQ hXo.connectedComponentIn
    isPreconnected_connectedComponentIn
    (disjoint_left.2 fun x hx hx' => connectedComponentIn_subset _ _ hx hx')
    (mem_connectedComponentIn hzX) (mem_range_self u) ?_
  filter_upwards [hWo.mem_nhds ⟨_, hmid, hp⟩]
  rintro _ ⟨w, hw, rfl⟩ hwl -
  have he := comp_stripMap hmaps (hWc hw)
  rcases lt_trichotomy w.im h with hlt | heq | hgt
  · exact hlo _ (w.re, w.im) ⟨hw.1, hw.2.1, hlt⟩ he
  · obtain ⟨t, ht⟩ := hlow.ge (Or.inl ⟨w.re, Ioo_subset_Icc_self hw.1, rfl⟩)
    refine absurd ⟨t, hι.injective (ht.trans ?_)⟩ hwl
    rw [he, heq]
  · exact hhi _ (w.re, w.im) ⟨hw.1, hgt, hw.2.2⟩ he

end FurtherProofs.ContactClass
