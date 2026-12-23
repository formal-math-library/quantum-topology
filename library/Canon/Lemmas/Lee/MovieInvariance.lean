/-
Rasmussen's invariant along a movie of labelled codes.
-/
import Canon.Lemmas.Lee.TrackedInvariance
import Canon.Lemmas.Lee.MovieStep
import Canon.Lemmas.Lee.Assembly
import Canon.Lemmas.Khovanov.Rasmussen

/-!
# Rasmussen's invariant along a movie of labelled codes

The levels of a movie of labelled codes are planar oriented codes whose components carry labels,
consecutive levels differing by a step of a movie (`Diagram.PD.IsMovieStep`): a tracked chain of
Reidemeister moves, then a birth, a death, a saddle or nothing, then a tracked chain again.
Every step induces a map of Lee homologies whose matrix in the canonical bases has an exact
pattern for the relation of the step between the labels; the map can be chosen with a nonzero
entry at any two given canonical classes on the oriented states of the two codes
(`KhovanovB.exists_linearMap_of_isMovieStep`).  If the surface of the movie is connected and the
movie begins and ends with a knot diagram, then Rasmussen's invariant of the last diagram is at
least that of the first plus the sum of the degrees of the steps, the Euler characteristic of
the surface (`KhovanovB.rasmussenS_add_degree_le_of_isMovieStep`); at the end of a connected movie
from a knot diagram to a link diagram the canonical classes on the oriented state are as high
(`KhovanovB.leeCanonical_mem_leeFiltration_of_isMovieStep`).
-/

namespace KhovanovB

open Diagram Diagram.PD FilteredComplex

variable {ι : Type*}

/-- **The map of a step of a movie.**  A step of kind `κ` between planar labelled codes induces
a map of Lee homologies that shifts the filtration by the degree of `κ` and whose matrix in the
canonical bases has an exact pattern for the relation of `κ` between the labels, with a nonzero
entry at some alternating enhanced states on the oriented states of the two codes. -/
theorem exists_linearMap_of_isLabelledStep {κ : StepKind ι} {X Y : LabelledCode ι}
    (h : IsLabelledStep κ X Y) (hX : X.code.IsPlanar) (hY : Y.code.IsPlanar) :
    ∃ Φ : LeeHomology X.code →ₗ[ℚ] LeeHomology Y.code,
      (∀ n v, v ∈ leeFiltration X.code X.orient n →
        Φ v ∈ leeFiltration Y.code Y.orient (n + κ.degree)) ∧
      IsExactPattern hX hY Φ (fun C C' => κ.Rel (X.label C) (Y.label C')) ∧
      ∃ (x : {x : EnhancedState X.code // x.IsAlternating})
        (y : {y : EnhancedState Y.code // y.IsAlternating}),
        x.1.state = X.code.orientedState X.orient ∧ y.1.state = Y.code.orientedState Y.orient ∧
          leeCoordEquiv hY (Φ (leeCanonical hX x)) y ≠ 0 := by
  by_cases hκ : κ = .chain
  · subst hκ
    cases h with
    | chain hc =>
      obtain ⟨Φ, hfilt, hpat, hor⟩ := exists_isExactPattern_of_trackedChain hc hX hY
      refine ⟨Φ, fun n v hv => ?_, hpat, hor⟩
      have hd : StepKind.degree (StepKind.chain : StepKind ι) = 0 := rfl
      rw [hd, add_zero]
      exact hfilt n v hv
  · exact exists_linearMap_of_isLabelledStep_of_ne_chain h hκ hX hY

/-- **The map of a step of a movie between chains.**  A step of kind `κ` of a movie, with its
chains of Reidemeister moves before and after, induces a map of Lee homologies that shifts the
filtration by the degree of `κ` and whose matrix in the canonical bases has an exact pattern for
the relation of `κ` between the labels.  For any two alternating enhanced states on the oriented
states of the two codes, the map can be chosen with a nonzero entry at their canonical
classes. -/
theorem exists_linearMap_of_isMovieStep {κ : StepKind ι} {X Y : LabelledCode ι}
    (h : IsMovieStep κ X Y) (hX : X.code.IsPlanar) (hY : Y.code.IsPlanar)
    (x : {x : EnhancedState X.code // x.IsAlternating})
    (y : {y : EnhancedState Y.code // y.IsAlternating})
    (hx : x.1.state = X.code.orientedState X.orient)
    (hy : y.1.state = Y.code.orientedState Y.orient) :
    ∃ Φ : LeeHomology X.code →ₗ[ℚ] LeeHomology Y.code,
      (∀ n v, v ∈ leeFiltration X.code X.orient n →
        Φ v ∈ leeFiltration Y.code Y.orient (n + κ.degree)) ∧
      IsExactPattern hX hY Φ (fun C C' => κ.Rel (X.label C) (Y.label C')) ∧
      leeCoordEquiv hY (Φ (leeCanonical hX x)) y ≠ 0 := by
  obtain ⟨X₁, Y₁, h₀, hstep, h₁⟩ := h
  have hX₁ : X₁.code.IsPlanar := h₀.isPlanar hX
  have hY₁ : Y₁.code.IsPlanar := h₁.isPlanar_left hY
  obtain ⟨Φ, hfilt, hpat, u, v, hu, hv, huv⟩ := exists_linearMap_of_isLabelledStep hstep hX₁ hY₁
  obtain ⟨Φ₀, γ₀, hfilt₀, hγ₀, hmon₀, c₀, hc₀, hΦ₀⟩ :=
    exists_isMonomialAlong_of_trackedChain h₀ hX hX₁ x u hx hu
  obtain ⟨Φ₁, γ₁, hfilt₁, hγ₁, hmon₁, c₁, hc₁, hΦ₁⟩ :=
    exists_isMonomialAlong_of_trackedChain h₁ hY₁ hY v y hv hy
  refine ⟨Φ₁.toLinearMap ∘ₗ Φ ∘ₗ Φ₀.toLinearMap, fun n v hv => ?_, ?_, ?_⟩
  · exact (hfilt₁ _ _).1 (hfilt n _ ((hfilt₀ n v).1 hv))
  · refine ((hpat.comp_isMonomialAlong hmon₀).isMonomialAlong_comp hmon₁).congr fun C C' => ?_
    have h1 : X₁.label (γ₀ C) = X.label C := hγ₀ C
    have h2 : Y₁.label (γ₁.symm C') = Y.label C' := by
      rw [← hγ₁ (γ₁.symm C'), Equiv.apply_symm_apply]
    rw [h1, h2]
  · have h3 : leeCoordEquiv hY₁ (Φ (Φ₀ (leeCanonical hX x))) v ≠ 0 := by
      rw [hΦ₀, map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
      exact mul_ne_zero hc₀ huv
    exact (hmon₁.coord_ne_zero_iff_of_eq hc₁ hΦ₁ _).2 h3

/-- **The classes at the end of a connected movie.**  Let `X 0, …, X N` be planar labelled
codes, the first with one component, consecutive ones differing by a step of a movie, so that
every family of functions of the components that agrees on components related by a step is
constant.  Then every canonical class of the last code on its oriented state lies in the term of
the filtration of index `s_min` of the first code plus the Euler characteristic of the movie. -/
theorem leeCanonical_mem_leeFiltration_of_isMovieStep {N : ℕ} (X : Fin (N + 1) → LabelledCode ι)
    (κ : Fin N → StepKind ι) (hP : ∀ k, (X k).code.IsPlanar)
    (hstep : ∀ k : Fin N, IsMovieStep (κ k) (X k.castSucc) (X k.succ))
    (hconn : ∀ f : ∀ k, (X k).code.Component → ZMod 2,
      (∀ (k : Fin N) C C', (κ k).Rel ((X k.castSucc).label C) ((X k.succ).label C') →
        f k.castSucc C = f k.succ C') →
      ∀ k C k' C', f k C = f k' C')
    (h0 : (X 0).code.numComponentsB = 1) [Nonempty (X (Fin.last N)).code.Component]
    (x : {x : EnhancedState (X (Fin.last N)).code // x.IsAlternating})
    (hx : x.1.state = (X (Fin.last N)).code.orientedState (X (Fin.last N)).orient) :
    leeCanonical (hP _) x ∈ leeFiltration (X (Fin.last N)).code (X (Fin.last N)).orient
      (sMin (X 0).code (X 0).orient + ∑ k, (κ k).degree) := by
  classical
  choose z₀ hz₀ using fun k => exists_isAlternating_orientedState (hP k) (X k).orient
  let z : ∀ k, {x : EnhancedState (X k).code // x.IsAlternating} :=
    Function.update z₀ (Fin.last N) x
  have hz : ∀ k, (z k).1.state = (X k).code.orientedState (X k).orient := fun k => by
    by_cases hk : k = Fin.last N
    · subst hk
      simpa [z] using hx
    · simpa [z, hk] using hz₀ k
  choose Φ hΦfilt hΦpat hΦz using fun k : Fin N =>
    exists_linearMap_of_isMovieStep (hstep k) (hP k.castSucc) (hP k.succ) (z k.castSucc)
      (z k.succ) (hz k.castSucc) (hz k.succ)
  have key := leeCanonical_mem_leeFiltration_of_exactPatterns (P := fun k => (X k).code) hP
    (fun k => (X k).orient) Φ (fun k => (κ k).degree) hΦfilt
    (fun k C C' => (κ k).Rel ((X k.castSucc).label C) ((X k.succ).label C'))
    hΦpat hconn z hΦz h0
  simpa [z] using key

/-- **The algebra of the bound by the Euler characteristic.**  Let `X 0, …, X N` be planar
labelled codes, the first and the last with one component, consecutive ones differing by a step
of a movie: a chain of Reidemeister moves, then a birth, a death, a saddle or nothing, then a
chain again.  Suppose that every family of functions of the components that agrees on components
related by a step is constant, so that the surface of the movie is connected.  Then Rasmussen's
invariant of the last code is at least that of the first plus the sum of the degrees of the
steps, the Euler characteristic of the surface. -/
theorem rasmussenS_add_degree_le_of_isMovieStep {N : ℕ} (X : Fin (N + 1) → LabelledCode ι)
    (κ : Fin N → StepKind ι) (hP : ∀ k, (X k).code.IsPlanar)
    (hstep : ∀ k : Fin N, IsMovieStep (κ k) (X k.castSucc) (X k.succ))
    (hconn : ∀ f : ∀ k, (X k).code.Component → ZMod 2,
      (∀ (k : Fin N) C C', (κ k).Rel ((X k.castSucc).label C) ((X k.succ).label C') →
        f k.castSucc C = f k.succ C') →
      ∀ k C k' C', f k C = f k' C')
    (h0 : (X 0).code.numComponentsB = 1) (hN : (X (Fin.last N)).code.numComponentsB = 1) :
    rasmussenS (X 0).code (X 0).orient + ∑ k, (κ k).degree ≤
      rasmussenS (X (Fin.last N)).code (X (Fin.last N)).orient := by
  choose z hz using fun k => exists_isAlternating_orientedState (hP k) (X k).orient
  choose Φ hΦfilt hΦpat hΦz using fun k : Fin N =>
    exists_linearMap_of_isMovieStep (hstep k) (hP k.castSucc) (hP k.succ) (z k.castSucc)
      (z k.succ) (hz k.castSucc) (hz k.succ)
  have key := sMin_add_le_of_exactPatterns (P := fun k => (X k).code) hP
    (fun k => (X k).orient) Φ (fun k => (κ k).degree) hΦfilt
    (fun k C C' => (κ k).Rel ((X k.castSucc).label C) ((X k.succ).label C'))
    hΦpat hconn z hΦz h0 hN
  rw [(rasmussen_of_isPlanar (X 0).orient (hP 0) h0).2.2.2.2.1,
    (rasmussen_of_isPlanar (X (Fin.last N)).orient (hP _) hN).2.2.2.2.1]
  omega

end KhovanovB
