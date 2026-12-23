import Canon.Bridge.Proofs.Heegaard.Moves
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Export.Surgery.SlideSite
import Canon.Lemmas.Links3.Heegaard.PantsArcs

/-!
# Slides of circles at a site

The algorithm of Sarkar and Wang slides a circle over another one at a site, a neighbourhood of
the two circles and of a bridge between them, read in the plane.  Its sites are the official ones of
`Canon.Export.Surgery.SlideSite` in which no curve crosses the bridge.  Its slid circle runs partly
along the circle that it replaces, where the official one runs along a parallel; up to an isotopy of
the circle replaced it arises by an official handleslide.

## Main results

* `Published3.Links.SlideSites.exists_slideSite_iff`: the sites.
* `Published3.Links.SlideSites.isSlidSystem_iff`: the official system of curves after a slide.
* `Published3.Links.SlideSites.exists_isHandleslideAlong`: the slid circle arises by a handleslide
  along an arc.
* `Published3.Links.SlideSites.exists_isHandleslide`: on a Heegaard surface, the system after a
  slide arises by an isotopy and a handleslide of Heegaard diagrams.
-/

open Set Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Published3.Links.SlideSites

open Canon.Floer.Heegaard Published3.Heegaard

section Site

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ}

/-- A map of pairs of numbers preserves orientations exactly when it does as a map of the plane. -/
theorem preservesAt_iff (o : Manifold.Orientation (𝓡 2) S) {g : ℝ × ℝ → S}
    {q : EuclideanSpace ℝ (Fin 2)}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (Nice.pairEquiv q)) :
    (Manifold.Orientation.euclidean 2).PreservesAt o (g ∘ Nice.pairEquiv) q ↔
      Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace Nice.pairOrientation)
        o.toOther g (Nice.pairEquiv q) := by
  have hd : Canon.differential (𝓡 2) (𝓡 2) (g ∘ Nice.pairEquiv) q =
      (Canon.differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g (Nice.pairEquiv q)).comp
        (Nice.pairEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ) := by
    have h := mfderiv_comp (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓡 2) q hg
      (Nice.pairEquiv.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    rw [mfderiv_eq_fderiv, Nice.pairEquiv.fderiv] at h
    exact h
  have he : (Manifold.Orientation.euclidean 2).toFun q = Canon.euclideanOrientation 2 :=
    congrArg (fun p : Canon.ManifoldOrientation _ _ => p.orient q)
      (Manifold.Orientation.toOther_euclidean 2)
  have hp := Canon.preservesOrientation_push Nice.pairEquiv.toLinearEquiv
    (Canon.euclideanOrientation 2)
  rw [Manifold.Orientation.preservesAt_iff_other, he, hd]
  exact ⟨hp.of_comp_right, hp.comp⟩

/-- The system of curves given by two families of parametrised circles and the base points. -/
def curveSystem (α β : Fin m → Circle → S) (w : Fin k → S) : CurveSystem S m k :=
  ⟨fun i => range (α i), fun i => range (β i), w⟩

/-- **Slide sites.**  The sites for a slide of the circle `β src` over the circle `β ov` are the
official ones that avoid the base points and have no point of a circle `α` on the bridge. -/
theorem exists_slideSite_iff (o : Manifold.Orientation (𝓡 2) S) {α β : Fin m → Circle → S}
    {w : Fin k → S} {src ov : Fin m} {r : ℝ} {f : EuclideanSpace ℝ (Fin 2) → S} :
    (∃ site : (curveSystem α β w).SlideSite o.toOther, site.src = src ∧ site.over = ov ∧
        site.width = r ∧ ∀ q, f q = site.map (q 0, q 1)) ↔
      Export.IsSlideSite o α β (range w) src ov r f ∧
        ∀ y ∈ Icc (1 : ℝ) 2, f !₂[0, y] ∉ Manifold3.circleSet α := by
  constructor
  · rintro ⟨site, rfl, rfl, rfl, hf⟩
    obtain rfl : f = site.map ∘ Nice.pairEquiv := funext hf
    have hα : ∀ y ∈ Icc (1 : ℝ) 2, site.map (0, y) ∉ Manifold3.circleSet α := fun y hy h => by
      rcases (site.alpha_iff (0, y) (Or.inr (Or.inr ⟨0, by simpa using site.width_pos⟩))).1 h with
        ⟨h, -⟩ | ⟨h, -⟩
      · exact h.not_ge hy.1
      · exact h.not_ge hy.2
    exact ⟨{
      ne := site.src_ne_over
      width_pos := site.width_pos
      width_le := site.width_le
      contMDiffAt := fun q hq =>
        (site.contMDiffAt _ hq).comp q Nice.pairEquiv.contDiff.contMDiff.contMDiffAt
      periodic := fun x y => by simpa using site.periodic x y
      injective_mod := fun p hp q hq he => site.injective_mod _ hp _ hq he
      preservesAt := fun q hq => (preservesAt_iff o
        ((site.contMDiffAt _ hq).mdifferentiableAt (by simp))).2 (site.preservesOrientationAt _ hq)
      disjoint := by
        refine disjoint_left.2 ?_
        rintro _ ⟨q, hq, rfl⟩ ⟨l, hl⟩
        exact site.base_notMem l ⟨_, hq, hl.symm⟩
      mem_alpha_iff := fun q hq => (site.alpha_iff _ hq).trans
        (or_congr Iff.rfl (or_iff_left fun h => hα _ h.1 h.2).symm)
      notMem_alpha := site.alpha_notMem
      mem_beta_iff := fun q hq => site.beta_iff _ hq
      range_src := site.range_src
      range_over := site.range_over }, hα⟩
  · rintro ⟨h, hα⟩
    let g : ℝ × ℝ → S := f ∘ Nice.pairEquiv.symm
    have hg : g ∘ Nice.pairEquiv = f :=
      funext fun q => congrArg f (Nice.pairEquiv.symm_apply_apply q)
    have hs (q : ℝ × ℝ) (hq : q ∈ bridgeDomain r) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g q :=
      (h.contMDiffAt (Nice.pairEquiv.symm q) hq).comp q
        Nice.pairEquiv.symm.contDiff.contMDiff.contMDiffAt
    have hp (q : ℝ × ℝ) (hq : q ∈ bridgeDomain r) : Canon.PreservesOrientationAt
        (Canon.ManifoldOrientation.ofVectorSpace Nice.pairOrientation) o.toOther g q := by
      refine (preservesAt_iff o (q := Nice.pairEquiv.symm q)
        ((hs q hq).mdifferentiableAt (by simp))).1 ?_
      rw [hg]
      exact h.preservesAt _ hq
    refine ⟨⟨src, ov, h.ne, r, h.width_pos, h.width_le, g, hs, h.periodic,
      fun p hp q hq he => h.injective_mod _ hp _ hq he, fun q hq => (hp q hq).bijective, hp,
      fun q hq => (h.mem_alpha_iff _ hq).trans
        (or_congr Iff.rfl (or_iff_left fun h => hα _ h.1 h.2)), h.notMem_alpha,
      fun q hq => h.mem_beta_iff _ hq, h.range_src, h.range_over, ?_⟩,
      rfl, rfl, rfl, fun q => (congrFun hg q).symm⟩
    rintro l ⟨q, hq, hl⟩
    exact disjoint_left.1 h.disjoint ⟨Nice.pairEquiv.symm q, hq, hl⟩ ⟨l, rfl⟩

/-- The slid circle is the image of the official model loop, once this loop is stretched from the
strip `1/2 ≤ y ≤ 5/2` to the strip `0 ≤ y ≤ 5/2`. -/
theorem range_slideLoop {H : CurveSystem S m k} {o : Canon.ManifoldOrientation (𝓡 2) S}
    (site : H.SlideSite o) : (range fun s => site.map (Export.slideLoop site.width s 0,
      5 / 4 * (Export.slideLoop site.width s 1 - 1 / 2))) = site.slidCircle := by
  have h (s : ℝ) : (Export.slideLoop site.width s 0,
      5 / 4 * (Export.slideLoop site.width s 1 - 1 / 2)) = Slide.loop site.width s := by
    refine Prod.ext rfl ?_
    change 5 / 4 * (1 / 2 + 2 * Real.smoothTransition (2 * Real.sin s / site.width + 1 / 2) -
      1 / 2) = 5 / 2 * Real.smoothTransition (2 * Real.sin s / site.width + 1 / 2)
    ring
  refine (congrArg range (funext fun s => congrArg site.map (h s))).trans ?_
  exact (Surjective.range_comp (f := fun u : ℝ => 2 * π * u)
    (fun s => ⟨s / (2 * π), mul_div_cancel₀ s Real.two_pi_pos.ne'⟩)
    fun s => site.map (Slide.loop site.width s)).symm

/-- **The system after a slide.**  Families of circles are the official slid system of a site
exactly when they are parametrisations of the circles that the official slide at this site gives:
the old ones, with the image of the official model loop in the place of the circle slid. -/
theorem isSlidSystem_iff (o : Manifold.Orientation (𝓡 2) S) {α β α' β' : Fin m → Circle → S}
    {w : Fin k → S} (site : (curveSystem α β w).SlideSite o.toOther) :
    Export.IsSlidSystem o α β (range w) site.src site.over site.width
        (fun q => site.map (q 0, q 1)) α' β' ↔
      curveSystem α' β' w = (⟨fun i => range (α i),
        update (fun i => range (β i)) site.src (range fun s : ℝ => site.map
          (Export.slideLoop site.width s 0, Export.slideLoop site.width s 1)), w⟩ :
        CurveSystem S m k) := by
  constructor
  · intro h
    refine Prod.ext (funext h.range_alpha) (Prod.ext (funext fun i => ?_) rfl)
    change range (β' i) = update (fun i => range (β i)) site.src (range fun s : ℝ => site.map
      (Export.slideLoop site.width s 0, Export.slideLoop site.width s 1)) i
    rcases eq_or_ne i site.src with rfl | hi
    · rw [update_self]
      exact h.range_slid
    · rw [update_of_ne hi, h.range_beta i hi]
  · intro h
    have hβ (i : Fin m) : range (β' i) = update (fun i => range (β i)) site.src
        (range fun s : ℝ => site.map
          (Export.slideLoop site.width s 0, Export.slideLoop site.width s 1)) i :=
      congrFun (congrArg CurveSystem.beta h) i
    exact {
      site := ((exists_slideSite_iff o).1 ⟨site, rfl, rfl, rfl, fun _ => rfl⟩).1
      range_alpha := congrFun (congrArg CurveSystem.alpha h)
      range_beta := fun i hi => by rw [hβ, update_of_ne hi]
      range_slid := by rw [hβ, update_self] }

/-- **The slid circle.**  Let the circles `β` of a system be disjoint and off the base points.  The
circle that a slide at a site puts in the place of one of them arises from this circle by an
official handleslide over the other circle of the site, along some arc and away from the remaining
circles and the base points, after an isotopy of the family that carries every other circle to
itself. -/
theorem exists_isHandleslideAlong [T2Space S] {H : CurveSystem S m k}
    {o : Canon.ManifoldOrientation (𝓡 2) S} (site : H.SlideSite o) {β : Fin m → Circle → S}
    (hβ : ∀ i, IsEmbedding (β i)) (hr : ∀ i, range (β i) = H.beta i)
    (hd : Pairwise (Disjoint on H.beta)) (hb : ∀ l, H.base l ∉ H.betaUnion) :
    ∃ (β₁ : Fin m → Circle → S) (a : unitInterval → S) (γ : Circle → S),
      Manifold3.IsCircleIsotopy univ (range H.base) β β₁ ∧
      (∀ l, l ≠ site.src → range (β₁ l) = range (β l)) ∧
      (∀ u, γ (Circle.exp (2 * π * u)) = site.slidCurve.toFun u) ∧ range γ = site.slidCircle ∧
      IsHandleslideAlong
        (range H.base ∪ ⋃ l, ⋃ (_ : l ≠ site.src ∧ l ≠ site.over), range (β l))
        (β₁ site.src) (β site.over) a γ := by
  obtain ⟨δ, hδ, -, Φ, hΦ, h0, hw, -, -, hΦβ⟩ := site.exists_push hd
  obtain ⟨γ, hγ, hγu⟩ := site.slidCurve.exists_isSmoothEmbedding_circle o
  have hγr : range γ = site.slidCircle := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective z
      refine ⟨s / (2 * π), (hγu _).symm.trans ?_⟩
      rw [mul_div_cancel₀ s Real.two_pi_pos.ne']
    · rintro _ ⟨u, rfl⟩
      exact ⟨_, hγu u⟩
  have h1 (i : Fin m) : range (Φ 1 ∘ β i) = (site.parallelSystem δ).beta i := by
    rw [range_comp, hr]
    exact congrFun hΦβ i
  have hsrc : range (Φ 1 ∘ β site.src) = range fun x => site.map (x, -δ) :=
    (h1 _).trans (update_self _ _ _)
  have hconn (c : ℝ) (hc : c < 1 ∨ 2 < c) : IsConnected (range fun x => site.map (x, c)) :=
    isConnected_range (site.continuousOn_map.comp_continuous (by fun_prop)
      fun x => hc.imp id Or.inl)
  -- the pair of pants between the moved circle, the circle slid over and the slid circle
  obtain ⟨φ⟩ := site.nonempty_homeomorph_pantsImage hδ
  obtain ⟨Q, hQ, hQr, h3⟩ := Bridge.exists_pantsMap IsEmbedding.id φ
    (site.image_manifoldBoundary_pantsImage hδ)
    (site.range_over ▸ hconn 3 (Or.inr (by norm_num))) (hconn (-δ) (Or.inl (by linarith)))
    (isConnected_range site.contMDiff_slidParam.continuous)
  rw [image_id, image_id, image_id] at h3
  rw [image_id] at hQr
  obtain ⟨a, ha⟩ := exists_isHandleslideAlong_of_pants
    (avoid := range H.base ∪ ⋃ l, ⋃ (_ : l ≠ site.src ∧ l ≠ site.over), range (β l))
    ((Φ 1).toHomeomorph.isEmbedding.comp (hβ site.src)) (hβ site.over) hγ.isEmbedding hQ (by
      rw [hQr, disjoint_union_right, disjoint_iUnion₂_right]
      refine ⟨disjoint_right.2 ?_, fun l hl => ?_⟩
      · rintro _ ⟨l, rfl⟩
        exact site.base_notMem_pantsImage l
      · rw [hr]
        exact site.disjoint_pantsImage_beta hd hl.1 hl.2)
    (h3.trans (by
      rw [← hsrc, ← hr, ← hγr, insert_comm]
      rfl))
  refine ⟨fun i => Φ 1 ∘ β i, a, γ, ⟨fun i p => Φ (p.1 : ℝ) (β i p.2), fun i => ?_, fun i => ?_,
    fun i => rfl, fun t => ⟨fun i => ⟨(Φ t).toHomeomorph.isEmbedding.comp (hβ i), ?_⟩, ?_⟩⟩,
    fun l hl => ?_, hγu, hγr, ha⟩
  · exact hΦ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      ((hβ i).continuous.comp continuous_snd))
  · simp only [Set.Icc.coe_zero, h0]
  · rintro _ ⟨u, rfl⟩
    refine ⟨trivial, ?_⟩
    rintro ⟨l, hl⟩
    refine hb l (mem_iUnion.2 ⟨i, ?_⟩)
    rw [← hr, (Φ t).injective ((hw t l).trans hl)]
    exact mem_range_self u
  · intro i j hij
    change Disjoint (range (Φ t ∘ β i)) (range (Φ t ∘ β j))
    rw [range_comp, range_comp, hr, hr]
    exact disjoint_image_of_injective (Φ t).injective (hd hij)
  · rw [h1, hr]
    exact update_of_ne hl _ _

end Site

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- **Slides of Heegaard diagrams.**  Let the surface of the diagram `H` be a Heegaard surface in
`M`, such that its circles form a pointed Heegaard diagram `(α, β)` of the splitting.  The system
after a slide at a site is, in `M`, the result of an isotopy of the upper circles `β` followed by an
official handleslide of them. -/
theorem exists_isHandleslide {M : Type*} [TopologicalSpace M] [T2Space M]
    {H : PointedHeegaardDiagram} {ι : H.surface → M} {H₁ H₂ : Set M} (hι : IsEmbedding ι)
    (hr : range ι = H₁ ∩ H₂) {α β : Fin (H.genus + H.numBasepoints - 1) → Circle → M}
    (hα : ∀ i, range (α i) = ι '' H.curves.alpha i) (hβ : ∀ i, range (β i) = ι '' H.curves.beta i)
    (hD : Manifold3.IsPointedHeegaardDiagram H.genus H.numBasepoints H₁ H₂ α β
      (ι ∘ H.curves.base))
    (site : H.curves.SlideSite H.orientation) :
    ∃ β₁ β₂, Manifold3.IsDiagramIsotopy H.genus H.numBasepoints H₁ H₂ (ι ∘ H.curves.base)
        (α, β) (α, β₁) ∧
      Manifold3.IsHandleslide H.genus H.numBasepoints H₁ H₂ (ι ∘ H.curves.base)
        (α, β₁) (α, β₂) ∧
      ∀ i, range (β₂ i) = ι '' site.slidSystem.beta i := by
  have hιT (x : H.surface) : ι x ∈ H₂ := (hr ▸ mem_range_self x : ι x ∈ H₁ ∩ H₂).2
  obtain ⟨H', hd, -⟩ := PointedHeegaardDiagram.exists_slideMove_of_site H site
  obtain ⟨δ, hδ, -, Φ, hΦ, h0, hw, ho, ha, hΦβ⟩ := site.exists_push H.beta_disjoint
  obtain ⟨H'', hc, -⟩ := H.exists_betaMove_of_push (d := site.parallelSystem δ) hΦ h0 hw
    (by rw [hΦβ]; rfl) (by
      have h := H.isTransverse.image_beta (Φ 1) ho ha
      rwa [hΦβ] at h)
  obtain ⟨β₁, hD₁, hβ₁⟩ := Bridge.exists_diagram_of_system hι hr hα hD hc rfl rfl fun i => by
    obtain ⟨f, hf, hfr⟩ := H.beta_circle i
    rw [← hΦβ]
    refine .of_homotopy hι hιT (Φ := fun t => Φ t) hΦ.continuous h0
      (Φ 1).toHomeomorph.isEmbedding hf.isEmbedding hfr ?_
    rw [← hβ]
    exact Bridge.boundsSingularDisc_of_attaching (hD.upper_isEmbedding i) (hD.upper_bounds i)
  have hiso := Bridge.isDiagramIsotopy_of_ambient hι hr hD hD₁ hΦ.continuous h0 hw hβ
    fun i => by rw [hβ₁, ← hΦβ]
  rcases (site.isHandleslide_parallel H.beta_disjoint hδ).2 with ⟨-, h⟩ | ⟨h, -⟩
  · -- the slid circle is not the moved circle
    have h1 : site.slidCircle = range fun x => site.map (x, -δ) := by
      simpa [CurveSystem.SlideSite.slidSystem, CurveSystem.SlideSite.parallelSystem] using
        congrFun h site.src
    obtain ⟨x, hx⟩ : site.slidParam 0 ∈ range fun x => site.map (x, -δ) := h1 ▸ mem_range_self _
    have h2 : -δ = Slide.loopY site.width (2 * π * 0) :=
      (site.injective_mod _ (site.parallel_mem hδ) _ (site.loop_mem _) hx).1
    linarith [(Slide.loopY_mem_Icc site.width (2 * π * 0)).1]
  · obtain ⟨β₂, hs, -, hβ₂⟩ := Bridge.exists_handleslide (c := site.parallelSystem δ) hι hr hα hD₁
      hd rfl rfl rfl hβ₁ h
    exact ⟨β₁, β₂, hiso, hs, hβ₂⟩

end Published3.Links.SlideSites

end
