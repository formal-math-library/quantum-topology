import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.WindowCells
import Canon.Lemmas.Links2.Proofs.PetalPath.Picture

/-!
# States in the cells of a path with petals

A state of a coloured banded graph is cut by the discs and strips of the graph into planar tangles.
In a vertical strip this is the tangle of the diagram of the edge, in a disc with one window below
and two above it is the fork without turnbacks, and in an arch over a hole it consists of nested
strands.

## Main results

* `Published2.Links.PetalPath.exists_bar_tangle`: vertical strips.
* `Published2.Links.PetalPath.exists_windowBox_tangle`: discs with three windows.
* `Published2.Links.PetalPath.exists_arch_strands`: arches.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Function Sum Real

namespace Published2.Links.PetalPath

open Canon (PlanarMatching)
open Canon.Skein (IsPlanarTangle stripEnd)
open Canon.BHMVPlanar (stripSquare cableRow strictMono_cableRow cableRow_mem strictMono_append)
open Skein (cableCentre cableCentre_mem_Ioo)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {nV nE : ℕ}
  {G : Skein.StripGraph F nV nE} {colour : Fin nE → ℕ}
  {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)} {C : Set F}

/-- A strip of colour zero holds nothing of a state. -/
theorem inter_strip_eq_empty (hC : G.IsState colour D C) {e : Fin nE} (he : colour e = 0) :
    C ∩ G.strip e '' (Icc 0 1 ×ˢ Icc (-1) 1) = ∅ :=
  eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨i | i, -⟩ := hC.2.2.1 e x hx <;> exact (Fin.cast he i).elim0

/-- A disc at which all colours are zero holds nothing of a state. -/
theorem inter_disc_eq_empty (hC : G.IsState colour D C) {v : Fin nV}
    (hv : ∀ h ∈ G.halfEdges v, colour h.1 = 0) : C ∩ G.disc v = ∅ :=
  eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨h, hh, -, -, -, k, -⟩ := hC.2.2.2 v x hx
    exact (Fin.cast (hv h hh) k).elim0

variable [IsManifold (𝓡 2) ∞ F] [T2Space F] {K : Type*} [Field K] (δ : K)
  {L : Skein.FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} {φ : F → ℝ × ℝ}

/-- In a vertical strip a state is the tangle of its diagram. -/
theorem exists_bar_tangle (hC : G.IsState colour D C)
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) (hφ : Continuous φ) (hφi : Injective φ)
    {e : Fin nE} {n : ℕ} (hn : colour e = n) {x lo hi : ℝ} (h : lo < hi)
    (he : ∀ q ∈ stripSquare, φ (G.strip e q) = bar x lo hi q) :
    ∃ M : PlanarMatching n n,
      IsPlanarTangle (cableRow n x) (cableRow n x) lo hi (φ '' C ∩ bar x lo hi '' stripSquare) M 0 ∧
      Canon.TL.stableOf (Canon.TL.diagram δ M) = Canon.EdgeTree.edgeState δ colour D e := by
  subst hn
  refine ⟨TemperleyLiebB.Diagram.toMatching (D e), ?_, rfl⟩
  have himg : φ '' (G.strip e '' stripSquare) = bar x lo hi '' stripSquare := by
    rw [image_image]
    exact image_congr he
  rw [← himg]
  refine Canon.BHMVPlanar.isPlanarTangle_rising_strip hC hL hφ hφi rfl (D e) (fun z => by simp) h
    (fun s hs => ?_) fun q hq => ?_
  · rw [he (0, s) ⟨by simp, hs⟩, he (1, s) ⟨by simp, hs⟩]
    exact ⟨bar_zero _ _ _ _, bar_one _ _ _ _⟩
  · obtain ⟨-, h2, h3, h4⟩ := bar_mem (x := x) h hq
    rw [he q hq]
    exact ⟨h2, fun e => .inl (h3 e), fun e => .inr (h4 e)⟩

/-- In a disc with one window below and two above a state is the fork without turnbacks. -/
theorem exists_windowBox_tangle (hC : G.IsState colour D C)
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) (hφ : Continuous φ) (hφi : Injective φ)
    {v : Fin nV} {q₀ q₁ q₂ : Fin nE × Bool} (h₀ : q₀ ∈ G.halfEdges v) (h₁ : q₁ ∈ G.halfEdges v)
    (h₂ : q₂ ∈ G.halfEdges v) (hall : ∀ h ∈ G.halfEdges v, h = q₀ ∨ h = q₁ ∨ h = q₂) {c a b : ℕ}
    (hc : colour q₀.1 = c) (ha : colour q₁.1 = a) (hb : colour q₂.1 = b) {l r lo hi : ℝ}
    (hlr : l + 1 / 10 < r) (h : lo < hi)
    (he : ∀ s ∈ Icc (-1 : ℝ) 1, φ (G.strip q₀.1 (if q₀.2 then 1 else 0, s)) = (r + s / 20, lo) ∧
      φ (G.strip q₁.1 (if q₁.2 then 1 else 0, s)) = (l + s / 20, hi) ∧
      φ (G.strip q₂.1 (if q₂.2 then 1 else 0, s)) = (r + s / 20, hi))
    (hbox : φ '' G.disc v = windowBox l r lo hi) :
    ∃ M : PlanarMatching c (a + b),
      IsPlanarTangle (cableRow c r) (Fin.append (cableRow a l) (cableRow b r)) lo hi
        (φ '' C ∩ windowBox l r lo hi) M 0 ∧
      Canon.TL.stableOf (Canon.TL.diagram δ M) = Canon.EdgeTree.forkState δ a b c := by
  subst hc ha hb
  set row := Fin.append (cableRow (colour q₁.1) l) (cableRow (colour q₂.1) r)
  have hrow : StrictMono row :=
    strictMono_append (strictMono_cableRow _ _) (strictMono_cableRow _ _) fun i j => by
      have h1 := (cableRow_mem l i).2
      have h2 := (cableRow_mem r j).1
      linarith
  let P : Fin (colour q₀.1) ⊕ Fin (colour q₁.1 + colour q₂.1) →
      Σ h : G.halfEdges v, Fin (colour h.1.1) :=
    Sum.elim (fun i => ⟨⟨q₀, h₀⟩, i⟩)
      (Fin.addCases (fun j => ⟨⟨q₁, h₁⟩, j⟩) fun j => ⟨⟨q₂, h₂⟩, j⟩)
  have hk : ∀ {n : ℕ} (k : Fin n), cableCentre n k ∈ Icc (-1 : ℝ) 1 := fun k =>
    Ioo_subset_Icc_self (cableCentre_mem_Ioo k)
  have hPl : ∀ j, P (inr (Fin.castAdd _ j)) = ⟨⟨q₁, h₁⟩, j⟩ := fun j => by
    simp only [P, Sum.elim_inr, Fin.addCases_left]
  have hPr : ∀ j, P (inr (Fin.natAdd _ j)) = ⟨⟨q₂, h₂⟩, j⟩ := fun j => by
    simp only [P, Sum.elim_inr, Fin.addCases_right]
  let pt : (Σ h : G.halfEdges v, Fin (colour h.1.1)) → ℝ × ℝ := fun i =>
    φ (G.endPoint colour i.1.1.1 i.1.1.2 i.2)
  have hP : ∀ z, pt (P z) = stripEnd (cableRow _ r) row lo hi z := by
    rintro (i | t)
    · exact (he _ (hk i)).1
    · cases t using Fin.addCases with
      | left j => rw [hPl]; exact (he _ (hk j)).2.1.trans (by simp [row, stripEnd, cableRow])
      | right j => rw [hPr]; exact (he _ (hk j)).2.2.trans (by simp [row, stripEnd, cableRow])
  have hinj : Injective P := fun z w e => by
    have e := (hP z).symm.trans ((congrArg pt e).trans (hP w))
    rcases z with i | t <;> rcases w with i' | t' <;>
      simp only [stripEnd, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, and_true] at e
    · rw [(strictMono_cableRow _ _).injective e]
    · exact absurd e.2 h.ne
    · exact absurd e.2 h.ne'
    · rw [hrow.injective e]
  have hsurj : Surjective P := by
    rintro ⟨⟨q, hq⟩, k⟩
    rcases hall q hq with rfl | rfl | rfl
    exacts [⟨inl k, rfl⟩, ⟨inr (Fin.castAdd _ k), hPl k⟩, ⟨inr (Fin.natAdd _ k), hPr k⟩]
  have hd : ∀ p ∈ G.disc v, φ p ∈ windowBox l r lo hi := fun p hp => hbox ▸ mem_image_of_mem φ hp
  obtain ⟨M, hM, hT⟩ := Canon.BHMVPlanar.exists_disc_tangle hC hL v hφ.continuousOn hφi.injOn h
    (strictMono_cableRow _ _) hrow (Equiv.ofBijective P ⟨hinj, hsurj⟩) hP
    (fun p hp => (mem_windowBox h (hd p hp)).2.1) fun p hp hlev => by
      obtain ⟨-, -, hl, hh⟩ := mem_windowBox h (hd p hp.2)
      have key : ∀ {q : Fin nE × Bool} {x y : ℝ}, q ∈ G.halfEdges v →
          (∀ s ∈ Icc (-1 : ℝ) 1, φ (G.strip q.1 (if q.2 then 1 else 0, s)) = (x + s / 20, y)) →
          |(φ p).1 - x| ≤ 1 / 20 → (φ p).2 = y → p ∈ G.vertexPoints colour v := by
        intro q x y hv he hx hy
        obtain ⟨hx1, hx2⟩ := abs_le.1 hx
        have hs : 20 * ((φ p).1 - x) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
        obtain ⟨k, hk⟩ := (hC.2.1 q.1 q.2).subset
          ⟨hp.1, _, hs, hφi ((he _ hs).trans (Prod.ext (by ring) hy.symm))⟩
        exact ⟨q, hv, k, hk⟩
      rcases hlev with e | e
      · exact key h₀ (fun s hs => (he s hs).1) (hl e) e
      · exact (hh e).elim (fun hx => key h₁ (fun s hs => (he s hs).2.1) hx e)
          fun hx => key h₂ (fun s hs => (he s hs).2.2) hx e
  refine ⟨M, by rwa [← hbox, ← image_inter hφi], Canon.EdgeTree.stableOf_diagram_eq_forkState M
    (fun i i' e => ?_) fun t t' e hiff => ?_⟩
  · have := hM (inl i)
    rw [e] at this
    exact this rfl
  · have := hM (inr t)
    rw [e] at this
    cases t using Fin.addCases with
    | left j =>
      cases t' using Fin.addCases with
      | left j' => exact this (by show (P _).1 = (P _).1; rw [hPl, hPl])
      | right j' => simp at hiff
    | right j =>
      cases t' using Fin.addCases with
      | left j' => simp at hiff
      | right j' => exact this (by show (P _).1 = (P _).1; rw [hPr, hPr])

/-- In a disc that is an arch over a hole a state consists of nested strands. -/
theorem exists_arch_strands (hC : G.IsState colour D C)
    (hL : (L : Set (F × ℝ)) = C ×ˢ Icc (-1 : ℝ) 1) (hφ : Continuous φ) (hφi : Injective φ)
    {v : Fin nV} {q₁ q₂ : Fin nE × Bool} (h₁ : q₁ ∈ G.halfEdges v) (h₂ : q₂ ∈ G.halfEdges v)
    (hall : ∀ h ∈ G.halfEdges v, h = q₁ ∨ h = q₂) {n : ℕ} (hn₁ : colour q₁.1 = n)
    (hn₂ : colour q₂.1 = n) {c : ℝ}
    (he : ∀ s ∈ Icc (-1 : ℝ) 1,
      φ (G.strip q₁.1 (if q₁.2 then 1 else 0, s)) = (c - 9 / 8 + s / 20, -(101 / 100)) ∧
      φ (G.strip q₂.1 (if q₂.2 then 1 else 0, s)) = (c + 9 / 8 + s / 20, -(101 / 100)))
    (hdisc : φ '' G.disc v = archPoint c '' archSquare) :
    ∃ H : Fin n → Set (ℝ × ℝ), φ '' C ∩ archPoint c '' archSquare = ⋃ k, H k ∧
      (∀ k, IsCompact (H k) ∧ IsConnected (H k) ∧
        (cableRow n (c - 9 / 8) k, -(101 / 100)) ∈ H k ∧
        (cableRow n (c + 9 / 8) k.rev, -(101 / 100)) ∈ H k ∧ ∀ q ∈ H k, q.2 = -(101 / 100) →
          q = (cableRow n (c - 9 / 8) k, -(101 / 100)) ∨
          q = (cableRow n (c + 9 / 8) k.rev, -(101 / 100))) ∧
      Pairwise (Disjoint on H) := by
  have hlohi : -(101 / 100) < π + 101 / 100 := by linarith [pi_pos]
  have hinv : ∀ q ∈ archSquare, invFunOn (archPoint c) archSquare (archPoint c q) = q :=
    (archPoint_injOn c).leftInvOn_invFunOn
  have hmem : ∀ p ∈ G.disc v, invFunOn (archPoint c) archSquare (φ p) ∈ archSquare ∧
      archPoint c (invFunOn (archPoint c) archSquare (φ p)) = φ p := fun p hp => by
    have := hdisc ▸ mem_image_of_mem φ hp
    exact ⟨invFunOn_mem this, invFunOn_eq this⟩
  have hcont : ContinuousOn (fun p => invFunOn (archPoint c) archSquare (φ p)) (G.disc v) :=
    (Jordan.continuousOn_invFunOn (isCompact_Icc.prod isCompact_Icc)
      (continuous_archPoint c).continuousOn (archPoint_injOn c)).comp hφ.continuousOn
      fun p hp => hdisc ▸ mem_image_of_mem φ hp
  have hinj : InjOn (fun p => invFunOn (archPoint c) archSquare (φ p)) (G.disc v) :=
    fun p hp q hq e =>
      hφi ((hmem p hp).2.symm.trans ((congrArg (archPoint c) e).trans (hmem q hq).2))
  have hk : ∀ {n : ℕ} (k : Fin n), cableCentre n k ∈ Icc (-1 : ℝ) 1 := fun k =>
    Ioo_subset_Icc_self (cableCentre_mem_Ioo k)
  have hsq : ∀ k : Fin n, (cableCentre n k, -(101 / 100)) ∈ archSquare ∧
      (cableCentre n k, π + 101 / 100) ∈ archSquare := fun k =>
    ⟨⟨hk k, le_rfl, hlohi.le⟩, hk k, hlohi.le, le_rfl⟩
  let P : Fin n ⊕ Fin n → Σ h : G.halfEdges v, Fin (colour h.1.1) :=
    Sum.elim (fun i => ⟨⟨q₁, h₁⟩, i.cast hn₁.symm⟩) fun i => ⟨⟨q₂, h₂⟩, i.rev.cast hn₂.symm⟩
  let pt : (Σ h : G.halfEdges v, Fin (colour h.1.1)) → F := fun i =>
    G.endPoint colour i.1.1.1 i.1.1.2 i.2
  have hP : ∀ z, invFunOn (archPoint c) archSquare (φ (pt (P z))) =
      stripEnd (cableCentre n) (cableCentre n) (-(101 / 100)) (π + 101 / 100) z := by
    rintro (i | i)
    · have e := hinv _ (hsq i).1
      rw [archPoint_left] at e
      exact (congrArg _ ((he _ (hk (i.cast hn₁.symm))).1.trans (by
        rw [Skein.cableCentre_cast]))).trans e
    · have e := hinv _ (hsq i).2
      rw [archPoint_right] at e
      exact (congrArg _ ((he _ (hk (i.rev.cast hn₂.symm))).2.trans (by
        rw [Skein.cableCentre_cast, Canon.BHMVPlanar.cableCentre_rev, neg_div,
          sub_eq_add_neg]))).trans e
  have hPi : Injective P := fun z w e => by
    have e := (hP z).symm.trans ((congrArg (fun i => invFunOn (archPoint c) archSquare (φ (pt i)))
      e).trans (hP w))
    rcases z with i | t <;> rcases w with i' | t' <;>
      simp only [stripEnd, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, and_true] at e
    · rw [(Skein.strictMono_cableCentre n).injective e]
    · exact absurd e.2 hlohi.ne
    · exact absurd e.2 hlohi.ne'
    · rw [(Skein.strictMono_cableCentre n).injective e]
  have hPs : Surjective P := by
    rintro ⟨⟨q, hq⟩, k⟩
    rcases hall q hq with rfl | rfl
    exacts [⟨inl (k.cast hn₁), by simp [P]⟩, ⟨inr (k.cast hn₂).rev, by simp [P]⟩]
  obtain ⟨M, hM, hT⟩ := Canon.BHMVPlanar.exists_disc_tangle hC hL v hcont hinj hlohi
    (Skein.strictMono_cableCentre n) (Skein.strictMono_cableCentre n)
    (Equiv.ofBijective P ⟨hPi, hPs⟩) hP (fun p hp => (hmem p hp).1.2) fun p hp hlev => by
      obtain ⟨⟨⟨hs1, hs2⟩, -⟩, hpe⟩ := hmem p hp.2
      generalize invFunOn (archPoint c) archSquare (φ p) = q at hs1 hs2 hpe hlev
      obtain ⟨s, θ⟩ := q
      obtain rfl | rfl := hlev
      · rw [archPoint_left, ← (he s ⟨hs1, hs2⟩).1] at hpe
        obtain ⟨k, hk⟩ := (hC.2.1 q₁.1 q₁.2).subset ⟨hp.1, s, ⟨hs1, hs2⟩, hφi hpe⟩
        exact ⟨q₁, h₁, k, hk⟩
      · have hs : -s ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg hs2, neg_le.1 hs1⟩
        rw [archPoint_right, sub_eq_add_neg, ← neg_div, ← (he _ hs).2] at hpe
        obtain ⟨k, hk⟩ := (hC.2.1 q₂.1 q₂.2).subset ⟨hp.1, -s, hs, hφi hpe⟩
        exact ⟨q₂, h₂, k, hk⟩
  obtain rfl : M = PlanarMatching.id n :=
    PlanarMatching.eq_of_three_bundles (a := n) (b := 0) (D := M) (D' := PlanarMatching.id n)
      (fun i i' e => by
        have := hM (inl i)
        rw [e] at this
        exact this rfl)
      (fun t t' e => by
        have := hM (inr t)
        rw [e] at this
        exact absurd rfl this) (fun i i' e => by simp at e) fun t t' e => by simp at e
  obtain ⟨W, O, hW, hK, -, hKK, -, -⟩ := hT.exists_pieces
  have hinr : ∀ k : Fin n, W (inr k) = W (inl k) := fun k => by
    simpa using (hK (inl k)).2.2.2.1
  have hU : (fun p => invFunOn (archPoint c) archSquare (φ p)) '' (C ∩ G.disc v) =
      ⋃ k, W (inl k) := by
    rw [hW, iUnion_sum]
    simp [hinr]
  have hsub : ∀ k, W (inl k) ⊆ archSquare := fun k q hq => by
    obtain ⟨p, hp, rfl⟩ := hU.symm.subset (mem_iUnion.2 ⟨k, hq⟩)
    exact (hmem p hp.2).1
  refine ⟨fun k => archPoint c '' W (inl k), ?_, fun k => ?_, fun k k' hkk => ?_⟩
  · rw [← image_iUnion, ← hU, ← hdisc, ← image_inter hφi, image_image]
    exact image_congr fun p hp => (hmem p hp.2).2.symm
  · obtain ⟨h1, h2, h3, -, h5⟩ := hK (inl k)
    have h4 := hinr k ▸ (hK (inr k)).2.2.1
    have hl : archPoint c (cableCentre n k, -(101 / 100)) =
        (cableRow n (c - 9 / 8) k, -(101 / 100)) := archPoint_left _ _
    have hr : archPoint c (cableCentre n k, π + 101 / 100) =
        (cableRow n (c + 9 / 8) k.rev, -(101 / 100)) := by
      rw [archPoint_right, cableRow, Canon.BHMVPlanar.cableCentre_rev, neg_div, sub_eq_add_neg]
    refine ⟨h1.image (continuous_archPoint c), h2.image _ (continuous_archPoint c).continuousOn,
      ⟨_, h3, hl⟩, ⟨_, h4, hr⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩ e
    rcases (h5 q hq).2 ((archPoint_mem c (hsub k hq)).2 e) with rfl | rfl
    exacts [.inl hl, .inr hr]
  · refine (hKK _ _ (fun e => hkk (inl_injective e).symm) (by simp)).image (archPoint_injOn c)
      (hsub k) (hsub k')

end Published2.Links.PetalPath
