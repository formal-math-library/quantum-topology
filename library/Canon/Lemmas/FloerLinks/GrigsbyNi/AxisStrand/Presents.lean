/-
The grid with an axis presents a partially closed braid with the axis.
-/
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.FloerLinks.GrigsbyNi.AxisStrand.AxisMotion
import Canon.Lemmas.FloerLinks.GrigsbyNi.AxisStrand.GridWordDown
import Canon.Lemmas.Grid.ClosedBraid
import Canon.Lemmas.Grid.GridCurve
import Canon.Lemmas.Grid.StandardCurve
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.LinkPoly.MortonCromwell.SphereMirror

/-!
# The link of the grid with the axis

Let an annular link be annularly isotopic to the closed braid of `w` squashed about the vertical
line between the positions `n - 1` and `n`.  In the sphere it makes, with the axis of the annulus,
the link presented by the designed grid of `w` with the rectangle of the axis.  For the upward axis
this is the motion of the axis to a strand of the braid; the downward axis is its mirror image.

## Main results

* `FloerLinks.GrigsbyNi.presents_of_markovEquiv`: a grid presents a closed braid of every braid
  Markov equivalent to its own.
* `FloerLinks.GrigsbyNi.exists_presents_axisDiagram`: the link of the grid with the axis.
-/

noncomputable section

open Knot Metric Real Grid Grid.BraidGrid FloerLinks.GrigsbyNi.Braiding
open scoped ContDiff Manifold

namespace FloerLinks.GrigsbyNi

/-- A grid presents the closed braid of every word whose braid is Markov equivalent to that of
the grid. -/
theorem presents_of_markovEquiv {N M k : ℕ} {G : Diagram N} {u : List (Fin (M - 1) × Bool)}
    {C : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (hC : Braid.IsClosedBraid u C)
    (h : Braid.MarkovEquiv ⟨M, Braid.BraidGroup.mk M (FreeGroup.mk u)⟩
      ⟨G.braidStrands, Braid.BraidGroup.mk _ (FreeGroup.mk G.braidWord)⟩) :
    G.Presents C.toSphere := by
  obtain ⟨start, hstart⟩ := G.exists_start
  set L := G.gridLink start hstart.1
  have hL : G.IsGridLink L start := ⟨hstart, Diagram.isGridCurve_gridLink G start hstart.1⟩
  obtain ⟨C₁, hC₁, hiso⟩ := G.exists_isClosedBraid_isotopic L start hL
  obtain ⟨hk, hequiv⟩ := h.exists_equivalent (Braid.ClosedBraid.isClosure_of_isClosedBraid hC)
    (Braid.ClosedBraid.isClosure_of_isClosedBraid hC₁)
  subst hk
  exact (Diagram.presentsAt_toSphere hstart hL.2).presents.of_equivalent
    (Knot.Link.equivalent_toSphere_iff.2 (hiso.equivalent.trans hequiv.symm))

variable {m n l : ℕ}

/-- A link and its image under the reflection of the slab in its middle plane. -/
theorem exists_flip (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l) :
    ∃ L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
      ∀ i t, L' i t = !₂[L i t 0, L i t 1, 1 - L i t 2] := by
  set v : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1] with hv
  have hm : ∀ i t, L.mirror i t + v = !₂[L i t 0, L i t 1, 1 - L i t 2] := fun i t => by
    rw [show L.mirror i t = !₂[L i t 0, L i t 1, -L i t 2] from Knot.mirrorMap_apply _]
    ext j
    fin_cases j <;> simp [hv]
    ring
  refine ⟨Knot.Link.ofContDiff (fun i t => L.mirror i t + v)
    (fun i => (L.mirror.contDiff i).add contDiff_const)
    (fun i t => by simp [L.mirror.periodic i t]) (fun i t => ?_)
    (fun i j s t h => L.mirror.injective (add_right_cancel h)), hm⟩
  rw [deriv_add_const]
  exact L.mirror.deriv_ne_zero i t

/-- The reflection keeps the slab. -/
theorem isAnnular_flip {L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    (h : ∀ i t, L' i t = !₂[L i t 0, L i t 1, 1 - L i t 2]) (hL : L.IsAnnular) :
    L'.IsAnnular := fun i t => by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hL i t
  rw [h]
  exact ⟨⟨by simpa using h1, by simpa using h2⟩, by simpa using h4, by simpa using h3⟩

/-- The reflection carries annular isotopies to annular isotopies. -/
theorem annularIsotopic_flip {L L' K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    (hL : ∀ i t, L' i t = !₂[L i t 0, L i t 1, 1 - L i t 2])
    (hK : ∀ i t, K' i t = !₂[K i t 0, K i t 1, 1 - K i t 2]) (h : L.AnnularIsotopic K) :
    L'.AnnularIsotopic K' := by
  obtain ⟨τ, F, hc, h0, h1, ha⟩ := h
  choose F' hF' using fun u => exists_flip (F u)
  refine ⟨τ, F', fun i => ?_, ?_, ?_, fun u => isAnnular_flip (hF' u) (ha u)⟩
  · rw [Knot.Link.contMDiff_prod_iff_contDiff]
    have hp : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2 j := fun j =>
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
        (Knot.Link.contMDiff_prod_iff_contDiff.1 (hc i))
    simp only [hF']
    refine (contDiff_piLp 2).2 fun j => ?_
    fin_cases j <;> simp
    · exact hp 0
    · exact hp 1
    · exact contDiff_const.sub (hp 2)
  · refine Knot.Link.ext fun i t => ?_
    rw [hF', h0]
    exact (hL (τ i) t).symm
  · refine Knot.Link.ext fun i t => ?_
    rw [hF', h1, hK]

/-- Running the vertical axis from another point, in either direction, gives an axis. -/
theorem isAxis_axisCurve_const_sub (c : ℝ) : IsAxis fun t => axisCurve (c - t) where
  smooth := isAxis_axisCurve.smooth.comp (contDiff_const.sub contDiff_id)
  norm_eq t := isAxis_axisCurve.norm_eq _
  periodic t := by
    show axisCurve (c - (t + 2 * π)) = axisCurve (c - t)
    rw [← isAxis_axisCurve.periodic (c - (t + 2 * π))]
    congr 1
    ring
  deriv_ne t := by
    rw [deriv_comp_const_sub]
    exact neg_ne_zero.2 (isAxis_axisCurve.deriv_ne _)
  eq_imp s t h := by
    obtain ⟨k, hk⟩ := isAxis_axisCurve.eq_imp _ _ h
    exact ⟨-k, by push_cast; linarith⟩

/-- The mirror image in the sphere carries equivalent links to equivalent links. -/
theorem equivalent_sphereMirror {k : ℕ}
    {J J' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k} (h : J.Equivalent J') :
    J.sphereMirror.Equivalent J'.sphereMirror := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ, ?_⟩
  rw [show J.sphereMirror.reindex σ = (J.reindex σ).sphereMirror from
    Knot.Link.ext fun i t => rfl]
  exact LinkPoly.MortonCromwell.isotopic_sphereMirror hσ

/-- **The grid with the axis presents an annular link with the axis of the annulus**, when the
link is annularly isotopic to the squashed closed braid of the word. -/
theorem exists_presents_axisDiagram {w : List (Fin (m - 1) × Bool)} (hn : 0 < n) (hnm : n ≤ m)
    {f : Fin l → Fin m} {C K L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}
    (hC : Braid.IsClosedBraidFrom w f C)
    (hK : ∀ i t, K i t = pushMap ((m : ℝ) - n + 1 / 2) 0 (C i t)) (hL : L.IsAnnular)
    (hiso : L.AnnularIsotopic K) (e : Bool) :
    ∃ Λ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (l + 1),
      IsJoin (fun θ => axisCurve (if e then θ else -θ)) L Λ ∧
        (axisDiagram w hnm (crossings w) e).Presents Λ := by
  cases e with
  | true =>
    obtain ⟨J, C', hJ, hC', hJC⟩ := exists_closedBraid_axisJoin hn hnm hC hK hL hiso
    exact ⟨J, by simpa using hJ,
      (presents_of_markovEquiv hC' (markovEquiv_axisDiagram w hnm)).of_equivalent hJC.symm⟩
  | false =>
    obtain ⟨Lb, hLb⟩ := exists_flip L
    obtain ⟨Kb, hKb⟩ := exists_flip K
    obtain ⟨f', hCb⟩ := (show Braid.IsClosedBraid w C from ⟨f, hC⟩).mirror
    have hKb' : ∀ i t, Kb i t = pushMap ((m : ℝ) - n + 1 / 2) 0 (C.mirror i t) := fun i t => by
      rw [hKb, hK, pushMap_zero, pushMap_zero,
        show C.mirror i t = !₂[C i t 0, C i t 1, -C i t 2] from Knot.mirrorMap_apply _]
      ext j
      fin_cases j <;> simp [squash]
      ring
    obtain ⟨J, C', hJ, hC', hJC⟩ := exists_closedBraid_axisJoin hn hnm hCb hKb'
      (isAnnular_flip hLb hL) (annularIsotopic_flip hLb hKb hiso)
    have hP := presents_of_markovEquiv hC'.mirror (markovEquiv_axisDiagram_false w hnm)
    rw [LinkPoly.MortonCromwell.toSphere_mirror] at hP
    -- the mirror image is moved up into the slab
    set A : ℝ → ℝ → EuclideanSpace ℝ (Fin 4) := fun u t =>
      axisCurve (π * (1 - smoothTransition u) - t) with hA
    have hoff : ∀ c s t, ∀ p : ℝ, (stereoInv (!₂[L c s 0, L c s 1, p]) :
        EuclideanSpace ℝ (Fin 4)) ≠ axisCurve t := fun c s t p =>
      stereoInv_ne_axisCurve (by simpa using lt_trans one_pos (hL c s).1.1) t
    obtain ⟨Λ, hΛ⟩ := exists_isJoin (isAxis_axisCurve_const_sub 0) L fun c s t =>
      stereoInv_ne_axisCurve (by linarith [(hL c s).1.1]) _
    refine ⟨Λ, by simpa using hΛ, (hP.of_equivalent (equivalent_sphereMirror hJC.symm)).of_isotopic
      ?_⟩
    obtain ⟨Lm, hLm⟩ : ∃ Lm : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
        Lm = Lb.mirror := ⟨_, rfl⟩
    have hLm' : ∀ c t, Lm c t = !₂[L c t 0, L c t 1, L c t 2 - 1] := fun c t => by
      rw [hLm, show Lb.mirror c t = !₂[Lb c t 0, Lb c t 1, -Lb c t 2] from Knot.mirrorMap_apply _,
        hLb]
      ext j
      fin_cases j <;> simp
    have hJm : IsJoin (fun t => axisCurve (π - t)) Lm J.sphereMirror := by
      refine ⟨fun t => ?_, fun c t => Subtype.ext ?_⟩
      · show Knot.sphereMirrorMap (J 0 t : EuclideanSpace ℝ (Fin 4)) = _
        rw [hJ.1 t, Knot.sphereMirrorMap_apply]
        ext j
        fin_cases j <;> simp [axisCurve]
      · show Knot.sphereMirrorMap (J c.succ t : EuclideanSpace ℝ (Fin 4)) = _
        rw [hJ.2 c t, hLm, ← Knot.Link.toSphere_apply, ← Knot.Link.toSphere_apply,
          LinkPoly.MortonCromwell.toSphere_mirror]
        rfl
    set v : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1] with hv
    have hQ : ∀ u c t, Lm c t + smoothTransition u • v =
        !₂[L c t 0, L c t 1, L c t 2 - 1 + smoothTransition u] := fun u c t => by
      rw [hLm']
      ext j
      fin_cases j <;> simp [hv]
    exact isotopicB_of_joinFamily A (fun u c t => Lm c t + smoothTransition u • v)
      (isAxis_axisCurve.smooth.comp (((contDiff_const.mul (contDiff_const.sub
        (smoothTransition.contDiff.comp contDiff_fst)))).sub contDiff_snd))
      (fun c => ((Lm.contDiff c).comp contDiff_snd).add
        ((smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const))
      (fun u _ => isAxis_axisCurve_const_sub _)
      (fun u _ c t => by simp [Lm.periodic c t])
      (fun u _ c t => by rw [deriv_add_const]; exact Lm.deriv_ne_zero c t)
      (fun u _ i j s t h => Lm.injective (add_right_cancel h))
      (fun u _ c s t => by rw [hQ]; exact hoff c s _ _) hJm hΛ
      (fun t => by simp [hA]) (fun t => by simp [hA]) (fun c t => by simp)
      fun c t => by
        rw [hQ, smoothTransition.one]
        ext j
        fin_cases j <;> simp

end FloerLinks.GrigsbyNi
