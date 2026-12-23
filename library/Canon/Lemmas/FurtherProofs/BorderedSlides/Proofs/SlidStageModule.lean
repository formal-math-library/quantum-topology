/-
One module for a stage before and after a slide inside the tip of a finger.
-/
import Canon.Lemmas.FurtherProofs.BorderedNice.Proofs.Admissible
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlidAlphaCurves
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlidHalf
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlidStageCurves
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.SlideEquivalence
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.StageReading

/-!
# Slides of stages keep the module

In a based stage of bigons and squares a free circle, or a lower circle over an α-circle, is slid
inside the tip of a finger.  One module serves the diagrams before and after the slide.

## Main results

* `FurtherProofs.BorderedNice.IsBased.exists_haveNearModule`: slides of the free circles.
* `FurtherProofs.BorderedNice.IsBased.exists_haveNearModule_alpha`: slides of the lower circles.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open FurtherProofs.BorderedSlides FurtherProofs.BorderedInvariance Sutured.Nice
open FloerTheory.BorderedMoves (AlphaCurves BetaCurves)
open FloerTheory.BorderedUniqueness.Glue

noncomputable section

namespace FurtherProofs.BorderedNice

attribute [local implicit_reducible] cappedFrame CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {γ : Fin C.genus → Circle → Capped C H} {n : ℕ}
  {w : Fin n → Capped C H} {b₀ b b' : Fin H.genus → Circle → Capped C H} {ρ : ℝ}

/-- The marks of opposite quadrants along an isomorphism. -/
theorem marked_opposite {M N : SquareMap} (φ : M.Iso N) (x : M.Dart) :
    N.marked (N.fA (N.fB (φ.toEquiv x))) ↔ M.marked (M.fA (M.fB x)) := by
  rw [← φ.map_fB, ← φ.map_fA, φ.map_marked]

/-- A dart of a sector stays one in a stage where its crossing, its parity and the marks stay. -/
theorem IsSectorDart.congr {w' : Fin n → Capped C H}
    {G : (stageSystem γ b w).CurveFrame (cappedFrame C H).orientation}
    {G' : (stageSystem γ b' w').CurveFrame (cappedFrame C H).orientation} {j : Fin (4 * k + 1)}
    {d : (stageSystem γ b w).Dart} (hd : IsSectorDart G j d) {d' : (stageSystem γ b' w').Dart}
    (hp : (d'.1 : Capped C H) = d.1) (hpar : G'.toSquareMap.parity d' = G.toSquareMap.parity d)
    (hm : G'.toSquareMap.marked d' ↔ G.toSquareMap.marked d)
    (hm' : G'.toSquareMap.marked (G'.toSquareMap.fA (G'.toSquareMap.fB d')) ↔
      G.toSquareMap.marked (G.toSquareMap.fA (G.toSquareMap.fB d))) : IsSectorDart G' j d' := by
  obtain ⟨q, hq, hj, hd⟩ := hd
  exact ⟨q, hp.trans hq, by rwa [hpar], fun h => hm'.2 (hd (hm.1 h))⟩

/-- **A slide of a free circle of a stage** over another one inside the tip of a finger keeps the
module of the diagram. -/
theorem IsBased.exists_haveNearModule (h : IsBased γ w b₀ b ρ) (hp : IsPolygonal γ w b ρ)
    {G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation}
    (hhalf : ∀ x, ¬ G.toSquareMap.marked x → G.toSquareMap.half x ≤ 2)
    {site : (stageSystem γ b (stageBase C H ρ w)).SlideSite (cappedFrame C H).orientation}
    (hsub : site.map '' bridgeDomain site.width ⊆ workSet C H ρ) {i : Fin H.genus}
    (hi : upperIndex C H site.src = .inr i)
    {t e : (stageSystem γ b (stageBase C H ρ w)).Dart}
    (hs : IsBasedSlide site G t e (range (stageBase C H ρ w)))
    (ht : IsTipSite (stageCurves G) t e) (hsign : dartSign (M := G.toSquareMap) e = -1) :
    ∃ (b' : Fin H.genus → Circle → Capped C H) (h' : IsBased γ w b' b' ρ),
      range (b' i) = site.slidCircle ∧ (∀ l, l ≠ i → b' l = b l) ∧
        h'.isFreeSystem.bordered.IsProvinciallyAdmissible ∧
        HaveNearModule h.isFreeSystem.bordered h'.isFreeSystem.bordered := by
  have : NeZero k := ⟨h.isFreeSystem.isCapSystem.pos.ne'⟩
  obtain ⟨b', h', hp', hr, hne, G', φ, hφ, hk⟩ := h.exists_slid_curves hsub hi hs
  have hhalf' : ∀ x, ¬ G'.toSquareMap.marked x → G'.toSquareMap.half x ≤ 2 := fun x hx => by
    obtain ⟨x, rfl⟩ := φ.toEquiv.surjective x
    rw [φ.half_eq]
    exact half_slid_le ht.canSlide ht.eq_sA ht.marked_beyond hhalf
      fun hm => hx ((φ.map_marked x).2 hm)
  choose z hz using h.exists_isSectorDart G
  have hfree : ∀ j, (stageCurves G).beta (z j) ≠ (stageCurves G).beta e := fun j hj =>
    IsBased.notMem_outer_of_isSectorDart G (hz j) (ht.free _ hj)
  have hadm : h'.isFreeSystem.bordered.IsProvinciallyAdmissible :=
    fun n hn _ => h'.isAdmissible_bordered G' hp' hhalf' n hn
  refine ⟨b', h', hr, hne, hadm, ht.haveNearModule C (h.isNiceBordered_bordered G hp hhalf)
    (h'.isNiceBordered_bordered G' hp' hhalf')
    (fun n hn _ => h.isAdmissible_bordered G hp hhalf n hn) hadm hsign
    (h.isReading G hp hhalf hz) (IsReading.comap hk (h'.isReading G' hp' hhalf' fun j => ?_))⟩
  have hside : ∀ x, (stageCurves G).beta x ≠ (stageCurves G).beta e →
      (G'.toSquareMap.marked (φ.toEquiv (oldDart ht.canSlide x)) ↔ G.toSquareMap.marked x) :=
    fun x hx => by
      rw [φ.map_marked, ← placeDart_of_notMem ht.canSlide fun hxe => hx (beta_of_mem_side _ hxe)]
      exact slid_marked_old ht.canSlide x
  refine (hz j).congr (hφ (z j)) (hk.parity _) (hside _ (hfree j)) ((marked_opposite φ _).trans
    ((φ.map_marked _).symm.trans (hside _ ?_)))
  rw [(stageCurves G).beta_fA, (stageCurves G).beta_fB]
  exact hfree j

/-- The diagram of a stage is read on the map of the exchanged system. -/
theorem IsBased.exists_isReading_dual (h : IsBased γ w b₀ b ρ) (hp : IsPolygonal γ w b ρ)
    (G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation)
    (hhalf : ∀ x, ¬ G.toSquareMap.marked x → G.toSquareMap.half x ≤ 2)
    {z : Fin (4 * k + 1) → (stageSystem γ b (stageBase C H ρ w)).swap.Dart}
    (hz : ∀ j, IsSectorDart G j ((dualEquiv G).symm (z j))) :
    ∃ g, IsReading h.isFreeSystem.bordered (dualCurves G).swap g .inr z :=
  ⟨_, IsReading.comap (keepsCurves_dualMapIso G).swap.symm (h.isReading G hp hhalf hz)⟩

variable {A : AlphaCurves H 1} {B : BetaCurves H 1} (hx : A.Crosses B)

/-- **A slide of a lower circle of a stage** over an α-circle inside the tip of a finger keeps the
module of the diagram. -/
theorem IsBased.exists_haveNearModule_alpha (h : IsBased γ w b₀ b ρ) (hp : IsPolygonal γ w b ρ)
    {G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation}
    (hhalf : ∀ x, ¬ G.toSquareMap.marked x → G.toSquareMap.half x ≤ 2)
    {site : (stageSystem γ b (stageBase C H ρ w)).swap.SlideSite (-(cappedFrame C H).orientation)}
    {j : Fin H.alphaCount} (hj : lowerIndex C H site.over = .inl (.inr j))
    {t e : (stageSystem γ b (stageBase C H ρ w)).swap.Dart}
    (hs : IsBasedSlide site (dualFrame G) t e (range (stageBase C H ρ w)))
    (hA : ∀ l, range (lowerFamily C (curvesDiagram A B hx) l) = site.slidSystem.beta l)
    (ht : IsTipSite (dualCurves G) t e)
    (hsign : dartSign (M := (dualFrame G).toSquareMap) e = -1) :
    ∃ h' : IsBased (H := curvesDiagram A B hx) γ w b b ρ,
      h'.isFreeSystem.bordered.IsProvinciallyAdmissible ∧
      HaveNearModule h.isFreeSystem.bordered h'.isFreeSystem.bordered := by
  have : NeZero k := ⟨h.isFreeSystem.isCapSystem.pos.ne'⟩
  obtain ⟨h', hp', G', φ, hφ, hk⟩ := h.exists_slid_alpha_curves hx hj hs hA
  have hhalf₂ : ∀ x, ¬ (dualFrame G).toSquareMap.marked x →
      (dualFrame G).toSquareMap.half x ≤ 2 := fun x hx => by
    obtain ⟨x, rfl⟩ := (dualMapIso G).toEquiv.surjective x
    rw [(dualMapIso G).half_eq, half_swapMap]
    exact hhalf x fun hm => hx (((dualMapIso G).map_marked x).2 hm)
  have hhalf' : ∀ x, ¬ G'.toSquareMap.marked x → G'.toSquareMap.half x ≤ 2 := fun x hx => by
    obtain ⟨y, hy⟩ := φ.toEquiv.surjective ((dualMapIso G').toEquiv x)
    refine (((half_swapMap _ x).symm.trans ((dualMapIso G').half_eq x).symm).trans
      ((congrArg _ hy.symm).trans (φ.half_eq y))).trans_le ?_
    exact half_slid_le ht.canSlide ht.eq_sA ht.marked_beyond hhalf₂
      fun hm => hx (((dualMapIso G').map_marked x).1 (hy ▸ (φ.map_marked y).2 hm))
  choose z hz using h.exists_isSectorDart G
  have hfree : ∀ j, (dualCurves G).beta (dualEquiv G (z j)) ≠ (dualCurves G).beta e := fun j hj =>
    IsBased.notMem_outer_of_isSectorDart G (hz j)
      ((mem_free_dualCurves G _).1 (ht.free _ hj))
  have hside : ∀ x, (dualCurves G).beta x ≠ (dualCurves G).beta e →
      ((dualFrame G').toSquareMap.marked (φ.toEquiv (oldDart ht.canSlide x)) ↔
        (dualFrame G).toSquareMap.marked x) := fun x hx => by
    refine (φ.map_marked _).trans ?_
    rw [← placeDart_of_notMem ht.canSlide fun hxe => hx (beta_of_mem_side _ hxe)]
    exact slid_marked_old ht.canSlide x
  obtain ⟨g, hg⟩ := h.exists_isReading_dual hp G hhalf (z := fun j => dualEquiv G (z j))
    fun j => ((dualEquiv G).symm_apply_apply (z j)).symm ▸ hz j
  have hz' : ∀ j, IsSectorDart G' j
      ((dualEquiv G').symm (φ.toEquiv (oldDart ht.canSlide (dualEquiv G (z j))))) := fun j => by
    obtain ⟨q, hq, hj, hm⟩ := hz j
    set x := (dualEquiv G').symm (φ.toEquiv (oldDart ht.canSlide (dualEquiv G (z j))))
    have hx' : dualEquiv G' x = φ.toEquiv (oldDart ht.canSlide (dualEquiv G (z j))) :=
      (dualEquiv G').apply_symm_apply _
    have hpar : G'.toSquareMap.parity x = G.toSquareMap.parity (z j) :=
      (parity_dualDart G' x).symm.trans ((congrArg (dualFrame G').toSquareMap.parity hx').trans
        ((hk.parity _).trans (parity_dualDart G (z j))))
    refine ⟨q, (congrArg (fun y => (y.1 : Capped C H)) hx').trans ((hφ _).trans hq),
      hj.trans (congrArg (fun v => cond v q.succ q.castSucc) hpar.symm), fun hxm => ?_⟩
    have h₁ := (hside _ (hfree j)).1 (hx' ▸ ((dualMapIso G').map_marked x).2 hxm)
    have h₂ := hm (((dualMapIso G).map_marked _).1 h₁)
    have hopp : ∀ {M : SquareMap} {d : M.Dart}, M.marked (M.fA (M.fB d)) →
        M.marked (M.fB (M.fA d)) := fun {M d} h => M.fA_fB d ▸ h
    refine hopp ((marked_opposite (dualMapIso G') x).1 ?_)
    refine (congrArg (fun y => (dualFrame G').toSquareMap.marked ((dualFrame G').toSquareMap.fA
      ((dualFrame G').toSquareMap.fB y))) hx').mpr ((marked_opposite φ _).2 ?_)
    refine (φ.map_marked _).1 ((hside _ ?_).2 ((marked_opposite (dualMapIso G) (z j)).2 (hopp h₂)))
    rw [(dualCurves G).beta_fA, (dualCurves G).beta_fB]
    exact hfree j
  obtain ⟨g', hg'⟩ := h'.exists_isReading_dual hp' G' hhalf' hz'
  have hadm : h'.isFreeSystem.bordered.IsProvinciallyAdmissible :=
    fun n hn _ => h'.isAdmissible_bordered G' hp' hhalf' n hn
  exact ⟨h', hadm, ht.haveNearModule_swap C (h.isNiceBordered_bordered G hp hhalf)
    (h'.isNiceBordered_bordered G' hp' hhalf')
    (fun n hn _ => h.isAdmissible_bordered G hp hhalf n hn) hadm hsign hg
    (IsReading.comap hk.swap hg')⟩

end FurtherProofs.BorderedNice
