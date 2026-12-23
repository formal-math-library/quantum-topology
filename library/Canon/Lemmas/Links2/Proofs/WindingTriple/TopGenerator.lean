/-
The distinguished generator of a winding frame is the top generator.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.SubordinateValue
import Canon.Lemmas.FloerAnalysis.SURG.WindingRelation
import Canon.Lemmas.FloerAnalysis.SURG.WindingThetaGrading
import Canon.Published2.WindingTriple

/-!
# The top generator of the triple diagram of a surgery

The winding family of a frame and the cores of its bands make a diagram in which every circle meets
only the circle of the same number, the wound longitude once and every translate in the two corners
of a lens.  So its generators are the choices of corners, and moving a point from the first corner
of a lens to the second lowers the degree by one.  The choice of all first corners is the
distinguished generator of the frame, and it is the only generator of top degree.

## Main results

* `Published2.Links.WindingTriple.exists_hasTopDegree`: diagrams of lenses and single crossings.
* `Published2.Links.WindingTriple.hasTopDegree_iff_eq_thetaGenerator`: the link for
  `FloerAnalysis.Surgery.WindingFrame.thetaGenerator`.
* `Published2.Links.WindingTriple.hasTopDegree_iff_eq_theta`: the link for
  `FloerAnalysis.Surgery.WindingFrame.theta`.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
open FloerTheory.AbsoluteGrading
open scoped Manifold Real

namespace Published2.Links.WindingTriple

/-- If every lower circle meets only the upper circle of the same number, in one point or in the two
corners of a lens without basepoints, then some generator has top degree. -/
theorem exists_hasTopDegree {D : PointedDiagram}
    (hne : ∀ i j, i ≠ j → Disjoint (range (D.lower i)) (range (D.upper j)))
    (h : ∀ i, (∃ x, range (D.lower i) ∩ range (D.upper i) = {x}) ∨
      ∃ R top bot, HS.IsLens D i R top bot ∧ ∀ m, D.w m ∉ R) :
    ∃ θ : D.Generator, Published2.WindingTriple.HasTopDegree D θ := by
  classical
  have h' : ∀ i, ∃ top bot, range (D.lower i) ∩ range (D.upper i) = {top, bot} ∧
      (top = bot ∨ ∃ R, HS.IsLens D i R top bot ∧ ∀ m, D.w m ∉ R) := fun i => by
    obtain ⟨x, hx⟩ | ⟨R, top, bot, hR, hw⟩ := h i
    · exact ⟨x, x, by rw [hx, pair_eq_singleton], Or.inl rfl⟩
    · exact ⟨top, bot, hR.inter_eq, Or.inr ⟨R, hR, hw⟩⟩
  choose top bot hinter hlens using h'
  let pick : Finset (Fin D.d) → Fin D.d → D.Surface := fun s i => if i ∈ s then bot i else top i
  have hpick : ∀ s i, pick s i ∈ range (D.lower i) ∩ range (D.upper i) := fun s i => by
    rw [hinter]
    simp only [pick]
    split_ifs
    exacts [mem_insert_of_mem _ rfl, mem_insert _ _]
  let gen : Finset (Fin D.d) → D.Generator := fun s =>
    ⟨SymmetricProductSpace.mk (pick s), ⟨pick s, fun i => (hpick s i).1, rfl⟩,
      ⟨pick s, fun i => (hpick s i).2, rfl⟩⟩
  have hchain : ∀ s : Finset (Fin D.d), (∀ i ∈ s, top i ≠ bot i) →
      D.HasDegreeDifference (gen ∅) (gen s) (s.card : ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => by simpa using D.hasDegreeDifference_self (gen ∅)
    | insert i s his ih =>
      intro hs
      rw [Finset.card_insert_of_notMem his, Nat.cast_add_one]
      refine (ih fun j hj => hs j (Finset.mem_insert_of_mem hj)).trans ?_
      obtain ⟨R, hR, hw⟩ := (hlens i).resolve_left (hs i (Finset.mem_insert_self i s))
      refine hasDegreeDifference_of_lens hne hR hw (fun k => (hpick s k).1) (by simp [pick, his])
        rfl (congrArg SymmetricProductSpace.mk (funext fun k => ?_))
      by_cases h : k = i <;> simp [pick, h]
  refine ⟨gen ∅, fun y hy => ?_⟩
  obtain ⟨P, hP, hPy⟩ := y.2.1
  have hPu : ∀ i, P i = top i ∨ P i = bot i := fun i => by
    obtain ⟨Q, hQ, hQy⟩ := y.2.2
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hQy.trans hPy.symm)
    have hi : P i ∈ range (D.upper (σ i)) := by
      rw [show P i = Q (σ i) from congrFun hσ i]
      exact hQ _
    have hσi : σ i = i := by
      by_contra h
      exact disjoint_left.1 (hne i (σ i) (Ne.symm h)) (hP i) hi
    rw [hσi] at hi
    have hmem : P i ∈ range (D.lower i) ∩ range (D.upper i) := ⟨hP i, hi⟩
    rwa [hinter] at hmem
  set s : Finset (Fin D.d) := Finset.univ.filter fun i => P i ≠ top i with hs
  have hys : y = gen s := Subtype.ext <| hPy.symm.trans <| congrArg SymmetricProductSpace.mk <|
    funext fun i => by
      by_cases h : P i = top i
      · simp [pick, hs, h]
      · simpa [pick, hs, h] using (hPu i).resolve_left h
  refine ⟨s.card, ?_, hys ▸ hchain s fun i hi e => ?_⟩
  · rw [Int.natCast_pos, Finset.card_pos, Finset.nonempty_iff_ne_empty]
    exact fun h => hy (by rw [hys, h])
  · have := (Finset.mem_filter.1 hi).2
    exact (hPu i).elim this fun h => this (h.trans e.symm)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) (a b : ℕ)

/-- In the diagram of the winding family and the cores, with the basepoint anywhere on the middle
radius, the distinguished generator of a winding frame is the one generator of top degree. -/
theorem hasTopDegree_iff_eq_theta {t : ℝ} (ht : |t| ≤ 1 / 4) (h0 : t ≠ 0)
    (θ : (F.thetaDiagram a b ht h0).Generator) :
    Published2.WindingTriple.HasTopDegree (F.thetaDiagram a b ht h0) θ ↔ θ.1 = F.theta a b := by
  let D : PointedDiagram := F.thetaDiagram a b ht h0
  have ht1 : |t| < 1 := ht.trans_lt (by norm_num)
  -- the winding family and the cores meet in pairs
  have hne : ∀ i j, i ≠ j → Disjoint (range (D.lower i)) (range (D.upper j)) := by
    rintro i j hij
    rw [disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact hij (F.winding_core_cases a b (i := i) (j := j) (u := u) (v := v) hv.symm).1
  obtain ⟨n, em, G, -, hemr, hG, -, hlow, hup, -⟩ := F.exists_lensBands a b
  have hstrip : ∀ {x}, x ∈ range (F.winding a b F.μ) ∪ range (F.core F.μ) →
      x ∈ F.band F.μ '' {p | |p.2| < 1} ∪ range F.long := by
    rintro x (⟨u, rfl⟩ | ⟨u, rfl⟩)
    · rcases F.winding_cases a b F.μ u with ⟨h, -⟩ | ⟨-, θ, hθ, -, hw⟩ | ⟨-, -, hw⟩
      · exact absurd rfl h
      · exact Or.inl ⟨(_, θ), hθ.trans (by norm_num), hw.symm⟩
      · exact Or.inr ⟨u, hw.symm⟩
    · obtain ⟨s, -, hs⟩ := F.exists_core_eq F.μ u
      exact Or.inl ⟨(s, 0), by simp, hs.symm⟩
  have hpair : ∀ i, (∃ x, range (D.lower i) ∩ range (D.upper i) = {x}) ∨
      ∃ R top bot, HS.IsLens D i R top bot ∧ ∀ m, D.w m ∉ R := by
    intro i
    by_cases hi : i = F.μ
    · subst hi
      refine Or.inl ⟨F.winding a b F.μ (Circle.exp 0), eq_singleton_iff_unique_mem.2
        ⟨⟨mem_range_self _, Circle.exp (F.s₀ + windingShift (1 / 2) (1 / 4) a b 0), ?_⟩, ?_⟩⟩
      · show F.core F.μ _ = _
        rw [F.core_exp, F.winding_self,
          F.isRadius.windingCurve_exp (F.isBand _) a b (θ := 0) (by norm_num)]
      · rintro _ ⟨⟨u, rfl⟩, v, hv⟩
        obtain ⟨-, s, r, rfl, -, ⟨h, -⟩ | ⟨-, rfl, -⟩⟩ :=
          F.winding_core_cases a b (i := F.μ) (j := F.μ) (u := u) (v := v) hv.symm
        · exact absurd rfl h
        · rfl
    · obtain ⟨k, rfl⟩ : i ∈ range em := hemr.symm ▸ hi
      have hoff : ∀ p : ℝ × ℝ, |p.2| < 1 → G k p ∉ othersOfPair D (em k) := by
        intro p hp h
        have hcirc : ∀ j ≠ em k, G k p ∉ range (F.winding a b j) ∪ range (F.core j) := by
          intro j hj h
          by_cases hjμ : j = F.μ
          · exact hG.notMem k p hp (hstrip (hjμ ▸ h))
          · obtain ⟨l, rfl⟩ : j ∈ range em := hemr.symm ▸ hjμ
            rw [hlow, hup] at h
            rcases h with ⟨u, hu⟩ | ⟨u, hu⟩
            · exact hj (congrArg em (hG.eq_of_apply_eq l k (u, 0) p (by simp) hp hu))
            · exact hj (congrArg em (hG.eq_of_apply_eq l k (u, _) p
                ((Isotopy.abs_lensHeight_lt u).trans (by norm_num)) hp hu))
        rcases h with ⟨m, hm⟩ | ⟨h | h⟩ | ⟨h | h⟩
        · exact hG.notMem k p hp (Or.inl ⟨(F.s₀, t), ht1, hm⟩)
        · exact h
        · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
          exact hcirc j hj (Or.inl h)
        · exact h
        · obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 h
          exact hcirc j hj (Or.inr h)
      obtain ⟨R, top, bot, -, hR, hw, -⟩ := exists_bandPairSwap (D := D) (hG.isBand k) hoff
        (hlow k) (hup k)
      exact Or.inr ⟨R, top, bot, hR, hw⟩
  obtain ⟨θ₀, hθ₀⟩ := exists_hasTopDegree hne hpair
  obtain ⟨M, hM⟩ := F.exists_grading_thetaDiagram a b ht h0
  have hdeg : ∀ {x y : D.Generator} {m : ℤ}, D.HasDegreeDifference x y m → m = M x - M y := by
    rintro x y m ⟨φ, μ, nw, hμ, hn, rfl⟩
    rw [← hM x y φ μ _ hμ (hn ⟨0, one_pos⟩), maslovDifference]
    exact congrArg (fun s => μ - 2 * s) (Fin.sum_univ_one nw)
  have hle := F.grading_le_theta a b ht h0 hM
  have key : ∀ θ : D.Generator, Published2.WindingTriple.HasTopDegree D θ →
      θ = ⟨F.theta a b, F.theta_mem a b⟩ := fun θ hθ => by
    by_contra h
    obtain ⟨m, hm, hdm⟩ := hθ _ (Ne.symm h)
    have := hdeg hdm
    have := hle θ
    omega
  refine ⟨fun h => congrArg Subtype.val (key θ h), fun h => ?_⟩
  obtain rfl : θ = θ₀ := (Subtype.ext h).trans (key θ₀ hθ₀).symm
  exact hθ₀

/-- **The distinguished generator of a winding frame is the top generator** of the winding family
and the cores. -/
theorem hasTopDegree_iff_eq_thetaGenerator (θ : (F.tripleW a b).Generator 1 2) :
    Published2.WindingTriple.HasTopDegree ((F.tripleW a b).pair 1 2 (by decide)) θ ↔
      θ = F.thetaGenerator a b :=
  (hasTopDegree_iff_eq_theta F a b _ _ θ).trans
    ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

end Published2.Links.WindingTriple
