import Canon.Bridge.Proofs.Manifold3.YFiltration.Straight

/-!
# The flat Y-clasper and the standard handlebody embed in one another

The flat Y-clasper has six solid tori in the region covered by its charts; the standard handlebody
of genus three contains six standard tubes.  There are standard tubes, an embedding `K` of the
region in the handlebody and an embedding `J` of the handlebody in the region which carry the solid
tori to the tubes and the tubes to the solid tori.  The isotopy of the cores behind this is the one
with which `Clasper.map_yFiltration_eq` compares the filtrations by Y-graphs; here the embeddings
themselves are kept, so that single families of Y-graphs can be compared.

## Main definitions and results

* `Published3.Links.YGraphModel`: standard tubes with the two embeddings.
* `Published3.Links.exists_yGraphModel`: they exist.
-/

open Set Function Clasper
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

/-- Standard tubes `θ` in the standard handlebody, an embedding `J` of the handlebody in the region
of the flat Y-clasper and an embedding `K` of this region in the handlebody, which carry the tubes
to the solid tori and the solid tori to the tubes, with the numbering `σ`. -/
structure YGraphModel (θ : Bool × Fin 3 → Circle × ℂ → EuclideanSpace ℝ (Fin 3))
    (σ : Bool × Fin 3 ≃ Bool × Fin 3) (J : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ)
    (K : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The tubes are standard. -/
  standard : Canon.IsStandardYGraphTubes θ
  injOn_J : InjOn J Canon.yGraphDomain
  contMDiffOn_J : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ J Canon.yGraphDomain
  preservesAt_J : ∀ p ∈ Canon.yGraphDomain,
    (Manifold.Orientation.euclidean 3).PreservesAt stdOr J p
  mapsTo_J : MapsTo J Canon.yGraphDomain flatYDomain
  J_tube : ∀ c q, J (θ c q) = tubeCircleForm flatYTube (σ c) q
  injOn_K : InjOn K flatYDomain
  contMDiffOn_K : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ K flatYDomain
  preservesAt_K : ∀ y ∈ flatYDomain, stdOr.PreservesAt (Manifold.Orientation.euclidean 3) K y
  mapsTo_K : MapsTo K flatYDomain Canon.yGraphDomain
  tube_eq : ∀ c q, θ c q = K (tubeCircleForm flatYTube (σ c) q)

/-- The embeddings from an isotopy of the six cores, inside the handlebody, to the six standard
curves: an ambient isotopy, fixed outside the handlebody, carries the solid tori to standard
tubes. -/
theorem exists_yGraphModel_of_isotopy {K : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hKinj : Injective K) (hK : ContDiff ℝ ∞ K)
    (hKo : ∀ y, stdOr.PreservesAt (Manifold.Orientation.euclidean 3) K y)
    (hKD : MapsTo K flatYDomain Canon.yGraphDomain)
    {J₀ : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ} (hJinj : InjOn J₀ Canon.yGraphDomain)
    (hJ : ContDiffOn ℝ ∞ J₀ Canon.yGraphDomain)
    (hJo : ∀ p ∈ Canon.yGraphDomain, (Manifold.Orientation.euclidean 3).PreservesAt stdOr J₀ p)
    (hJD : MapsTo J₀ Canon.yGraphDomain flatYDomain)
    (hJK : ∀ c q, J₀ (K (flatYTube c q)) = flatYTube c q)
    {σ : Bool × Fin 3 ≃ Bool × Fin 3} {H : Bool × Fin 3 → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hH : ∀ c, ContDiff ℝ ∞ (uncurry (H c))) (hHp : ∀ c u, Periodic (H c u) 1)
    (hHD : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, H c u t ∈ Canon.yGraphDomain)
    (hHd : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, deriv (H c u) t ≠ 0)
    (hHi : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c d s t, H c u s = H d u t → c = d ∧ ∃ k : ℤ, t = s + k)
    (hH0 : ∀ c t, H c 0 t = K (flatYTube (σ c) (2 * Real.pi * t, 0)))
    (hH1 : ∀ c, range (H c 1) = Canon.yGraphComponent c) :
    ∃ θ J K', YGraphModel θ σ J K' := by
  obtain ⟨n, ⟨η⟩⟩ := Finite.exists_equiv_fin (Bool × Fin 3)
  -- the ambient isotopy, fixed outside the handlebody
  let track : Set (EuclideanSpace ℝ (Fin 3)) :=
    ⋃ c, (uncurry (H c)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have htrack : IsCompact track :=
    isCompact_iUnion fun c => (isCompact_Icc.prod isCompact_Icc).image (hH c).continuous
  have hmem : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, H c u t ∈ track := fun c u hu t => by
    obtain ⟨s, hs, e⟩ := (hHp c u).exists_mem_Ico₀ one_pos t
    exact mem_iUnion.2 ⟨c, ⟨(u, s), ⟨hu, Ico_subset_Icc_self hs⟩, e.symm⟩⟩
  obtain ⟨ψ, hψ, hfix⟩ := Canon.Link.exists_ambientIsotopy_of_family_fixing
    (H := fun i => H (η.symm i)) (fun i => hH _) (a := 0) (b := 1)
    (fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu
      refine ⟨⟨n, fun i => H (η.symm i) u, fun i => (hH _).comp (contDiff_prodMk_right u),
        fun i => hHp _ u, fun i => hHd _ u hu, fun i j s t e => ?_⟩, Equiv.refl _, fun i => rfl⟩
      obtain ⟨h1, h2⟩ := hHi u hu _ _ s t e
      exact ⟨η.symm.injective h1, h2⟩)
    (F := Canon.yGraphDomainᶜ) (U := trackᶜ) Canon.isOpen_yGraphDomain.isClosed_compl
    htrack.isClosed.isOpen_compl
    (compl_subset_compl.2 fun p hp => by
      obtain ⟨c, ⟨u, t⟩, ⟨hu, -⟩, rfl⟩ := mem_iUnion.1 hp
      exact hHD c u hu t)
    (fun i u hu t h => absurd (hmem _ u (by rwa [uIcc_of_le zero_le_one] at hu) t) h)
  let Φ := ψ.toFun 1
  let Ψ := ψ.invFun 1
  have hΦ : ContDiff ℝ ∞ Φ := ψ.smooth.comp (contDiff_prodMk_right 1)
  have hΨ : ContDiff ℝ ∞ Ψ := ψ.smooth_inv.comp (contDiff_prodMk_right 1)
  have hΦo : ∀ p, (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) Φ p := fun p =>
    (PlaneDiscs.euclidean_preservesAt_iff _ _).2 (ψ.det_fderiv_pos 1 p)
  have hΨo : ∀ p, (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.euclidean 3) Ψ p := fun p =>
    (PlaneDiscs.euclidean_preservesAt_iff _ _).2 (ψ.symm.det_fderiv_pos 1 p)
  have hΦD : ∀ p ∈ Canon.yGraphDomain, Φ p ∈ Canon.yGraphDomain := fun p hp => by
    by_contra h
    have e : Φ p = p := by
      have := congrArg Ψ (hfix _ h)
      simpa [Φ, Ψ, ψ.left_inv] using this
    exact h (e.symm ▸ hp)
  have hΨD : ∀ p ∈ Canon.yGraphDomain, Ψ p ∈ Canon.yGraphDomain := fun p hp => by
    by_contra h
    have e : Φ (Ψ p) = Ψ p := hfix _ h
    rw [show Φ (Ψ p) = p from ψ.right_inv 1 p] at e
    exact h (e ▸ hp)
  have hΦi : Injective Φ := fun p q e => by
    simpa [Φ, Ψ, ψ.left_inv] using congrArg Ψ e
  -- the standard tubes
  let K' : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := Φ ∘ K
  have hK' : ContDiff ℝ ∞ K' := hΦ.comp hK
  have hK'i : Injective K' := hΦi.comp hKinj
  have hK'o : ∀ y, stdOr.PreservesAt (Manifold.Orientation.euclidean 3) K' y := fun y =>
    Manifold.Orientation.PreservesAt.comp (hΦo _) (hKo y)
      (hΦ.contMDiff.mdifferentiableAt (by simp)) (hK.contMDiff.mdifferentiableAt (by simp))
  let θ : Bool × Fin 3 → Circle × ℂ → EuclideanSpace ℝ (Fin 3) := fun c =>
    K' ∘ tubeCircleForm flatYTube (σ c)
  have hl := isFramedLinkTubes_comp_flatYTube hK'i.injOn hK'.contMDiff.contMDiffOn
    fun y _ => hK'o y
  have hcore : ∀ c, Canon.coreCircle (θ c) = Canon.yGraphComponent c := fun c => by
    have e : ∀ t, H c 1 t = K' (flatYTube (σ c) (2 * Real.pi * t, 0)) := fun t => by
      have := hψ (η c) t
      simp only [Equiv.symm_apply_apply] at this
      rw [← this, hH0]
      rfl
    rw [← hH1, Canon.coreCircle]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      refine ⟨Complex.arg (z : ℂ) / (2 * Real.pi), ?_⟩
      rw [e, mul_div_cancel₀ _ (by positivity)]
      rfl
    · rintro _ ⟨t, rfl⟩
      refine ⟨Circle.exp (2 * Real.pi * t), ?_⟩
      rw [e]
      exact congrArg K' (flatYTube_eq_of_exp_eq _ (Circle.exp_arg _) _)
  refine ⟨θ, J₀ ∘ Ψ, K', ⟨⟨fun c => ⟨hcore c ▸ isSeifertFramedTube_comp_flatYTube hK'.continuous
      hK'i (σ c) (hl.tube (σ c)), ?_⟩, fun a b hab => hl.disjoint (σ.injective.ne hab)⟩,
    fun p hp q hq e => ψ.symm.left_inv 1 p ▸ ψ.symm.left_inv 1 q ▸
      congrArg Φ (hJinj (hΨD p hp) (hΨD q hq) e),
    (hJ.comp hΨ.contDiffOn hΨD).contMDiffOn,
    fun p hp => Manifold.Orientation.PreservesAt.comp (hJo _ (hΨD p hp)) (hΨo p)
      ((hJ.contDiffAt (Canon.isOpen_yGraphDomain.mem_nhds
        (hΨD p hp))).contMDiffAt.mdifferentiableAt (by simp))
      (hΨ.contMDiff.mdifferentiableAt (by simp)),
    fun p hp => hJD (hΨD p hp), fun c q => ?_, hK'i.injOn, hK'.contMDiff.contMDiffOn,
    fun y _ => hK'o y, fun y hy => hΦD _ (hKD hy), fun c q => rfl⟩⟩
  · rintro _ ⟨q, rfl⟩
    exact hΦD _ (hKD (flatYTube_mem_flatYDomain _ _))
  · show J₀ (Ψ (Φ (K _))) = _
    rw [show ∀ x, Ψ (Φ x) = x from fun x => ψ.left_inv 1 x]
    exact hJK _ _

/-- The embeddings from an isotopy of the six cores, moved by an orientation-preserving
diffeomorphism `R` of `ℝ × ℂ` that carries space less the three vertical lines to itself, with
inverse `R'`, and straightened. -/
theorem exists_yGraphModel_of_loops {R R' : ℝ × ℂ → ℝ × ℂ} (hl : LeftInverse R' R)
    (hr : RightInverse R' R)
    (hR : ∀ x, SmoothPosAt R x) (hR' : ∀ x, SmoothPosAt R' x)
    (hRD : MapsTo R flatYPunctured flatYPunctured)
    (hR'D : MapsTo R' flatYPunctured flatYPunctured)
    {σ : Bool × Fin 3 ≃ Bool × Fin 3} {H : Bool × Fin 3 → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hH : ∀ c, ContDiff ℝ ∞ (uncurry (H c))) (hHp : ∀ c u, Periodic (H c u) 1)
    (hHD : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, H c u t ∈ Canon.yGraphDomain)
    (hHd : ∀ c, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, deriv (H c u) t ≠ 0)
    (hHi : ∀ u ∈ Icc (0 : ℝ) 1, ∀ c d s t, H c u s = H d u t → c = d ∧ ∃ k : ℤ, t = s + k)
    (hH0 : ∀ c t, H c 0 t =
      yGraphUnstraighten (R (flatYTube (σ c) (2 * Real.pi * t, 0))))
    (hH1 : ∀ c, range (H c 1) = Canon.yGraphComponent c) :
    ∃ θ J K, YGraphModel θ σ J K := by
  obtain ⟨S, hSi, hS, hSo, hSD, hSid⟩ := exists_flatYSqueeze
  have hRc : ContDiff ℝ ∞ R := contDiff_iff_contDiffAt.2 fun x => (hR x).1
  have hR'c : ContDiff ℝ ∞ R' := contDiff_iff_contDiffAt.2 fun x => (hR' x).1
  have hG := contMDiff_iff_contDiff.1 contMDiff_yGraphStraighten
  have hG' := contMDiff_iff_contDiff.1 contMDiff_yGraphUnstraighten
  have hdom : MapsTo (R' ∘ yGraphStraighten) Canon.yGraphDomain flatYPunctured :=
    hR'D.comp mapsTo_yGraphStraighten
  have hSc : ContDiffOn ℝ ∞ S flatYPunctured := contMDiffOn_iff_contDiffOn.1 hS
  refine exists_yGraphModel_of_isotopy (K := yGraphUnstraighten ∘ R)
    ((LeftInverse.injective yGraphStraighten_unstraighten).comp hl.injective) (hG'.comp hRc)
    (fun y => Manifold.Orientation.PreservesAt.comp (preservesAt_yGraphUnstraighten _)
      (hR y).preservesAt (contMDiff_yGraphUnstraighten.mdifferentiableAt (by simp))
      ((hR y).contMDiffAt.mdifferentiableAt (by simp)))
    (fun y hy => mapsTo_yGraphUnstraighten (hRD (flatYDomain_subset_flatYPunctured hy)))
    (J₀ := S ∘ R' ∘ yGraphStraighten) ?_ (hSc.comp (hR'c.comp hG).contDiffOn hdom) ?_
    (hSD.comp hdom) ?_ hH hHp hHD hHd hHi hH0 hH1
  · intro p hp q hq h
    have h1 : R' (yGraphStraighten p) = R' (yGraphStraighten q) := hSi (hdom hp) (hdom hq) h
    have h2 : Injective R' := hr.injective
    exact (LeftInverse.injective yGraphUnstraighten_straighten) (h2 h1)
  · intro p hp
    exact Manifold.Orientation.PreservesAt.comp (hSo _ (hdom hp))
      (Manifold.Orientation.PreservesAt.comp (hR' _).preservesAt (preservesAt_yGraphStraighten p)
        ((hR' _).contMDiffAt.mdifferentiableAt (by simp))
        (contMDiff_yGraphStraighten.mdifferentiableAt (by simp)))
      ((hS.contMDiffAt (isOpen_flatYPunctured.mem_nhds (hdom hp))).mdifferentiableAt (by simp))
      ((hR'c.comp hG).contMDiff.mdifferentiableAt (by simp))
  · intro c q
    show S (R' (yGraphStraighten (yGraphUnstraighten (R (flatYTube c q))))) = flatYTube c q
    rw [yGraphStraighten_unstraighten, hl]
    exact hSid (flatYTube_mem_flatYTubeRegion c q)

/-- The turn of the cores in the first half of the time, then the straight move to the standard
curves in the second, both slowed down smoothly at their ends. -/
def joinedFamily (c : Bool × Fin 3) (u t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 - Real.smoothTransition (2 * u - 1)) •
      spaceMap (turnedFamily c (Real.smoothTransition (2 * u)) (2 * Real.pi * t)) +
    Real.smoothTransition (2 * u - 1) • targetCurve c (2 * Real.pi * t)

/-- At each time the joined move is at one of its two stages. -/
theorem joinedFamily_cases (c : Bool × Fin 3) (u : ℝ) :
    (joinedFamily c u = fun t =>
        spaceMap (turnedFamily c (Real.smoothTransition (2 * u)) (2 * Real.pi * t))) ∨
      joinedFamily c u =
        fun t => straightFamily c (Real.smoothTransition (2 * u - 1)) (2 * Real.pi * t) := by
  rcases le_total u (1 / 2) with h | h
  · refine Or.inl (funext fun t => ?_)
    rw [joinedFamily, Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · refine Or.inr (funext fun t => ?_)
    rw [joinedFamily, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * u by linarith),
      turnedFamily_one, straightFamily]

/-- Parameters with the same point of the circle differ by an integer. -/
theorem exists_int_of_exp_eq {s t : ℝ}
    (h : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t)) : ∃ k : ℤ, t = s + k := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h.symm
  refine ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_⟩
  rw [hm]
  ring

/-- **The flat Y-clasper and the standard handlebody embed in one another**, the solid tori and
some standard tubes going to one another. -/
theorem exists_yGraphModel : ∃ θ J K, YGraphModel θ (Equiv.refl _) J K := by
  have hα : ContDiff ℝ ∞ flipAngle := contDiff_flipAngle
  have hneg : ContDiff ℝ ∞ fun x => -flipAngle x := hα.neg
  have hs : Real.sin (flipAngle (26 / 5)) = 0 := by
    rw [flipAngle_hole, Real.sin_neg, Real.sin_pi, neg_zero]
  have hf : flipAngle (-(13 / 5)) = 0 := flipAngle_far
  have hm := mapsTo_heightMap_flatYPunctured
  have hmem : ∀ u, Real.smoothTransition (2 * u - 1) ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hG : ContDiff ℝ ∞ spaceMap := by
    rw [funext spaceMap_eq]
    exact (contMDiff_iff_contDiff.1 contMDiff_yGraphUnstraighten).comp
      (contDiff_heightMap ((contDiff_const.mul contDiff_id).add contDiff_const))
  -- the change of coordinates undone
  let L : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ :=
    heightMap (fun h => 7 / 5 * (h - 10 / 3)) ∘ yGraphStraighten
  have hL : ∀ p, L (spaceMap p) = p := fun p => by
    simp only [L, comp_apply, spaceMap_eq, yGraphStraighten_unstraighten, heightMap]
    ring_nf
  have hLc : ContDiff ℝ ∞ L :=
    (contDiff_heightMap (contDiff_const.mul (contDiff_id.sub contDiff_const))).comp
      (contMDiff_iff_contDiff.1 contMDiff_yGraphStraighten)
  refine exists_yGraphModel_of_loops
    (R := heightMap (fun h => 5 / 7 * h + 10 / 3) ∘ axisTurns fun _ => flipAngle)
    (R' := axisTurnsInv (fun _ => flipAngle) ∘
      heightMap fun h => (5 / 7)⁻¹ * h + -((5 / 7)⁻¹ * (10 / 3)))
    (fun p => ?_) (fun p => ?_) (fun p => ?_) (fun p => ?_) (fun p hp => ?_) (fun p hp => ?_)
    (H := joinedFamily) (fun c => ?_) (fun c u t => ?_) (fun c u _ t => ?_) (fun c u _ t => ?_)
    (fun u _ c e s t h => ?_) (fun c t => ?_) (fun c => ?_)
  · have h := leftInverse_axisTurnsInv (fun _ => flipAngle) p
    refine Eq.trans (congrArg (axisTurnsInv fun _ => flipAngle) ?_) h
    exact Prod.ext (by simp only [comp_apply, heightMap]; ring) rfl
  · have h := rightInverse_axisTurnsInv (fun _ => flipAngle)
      (heightMap (fun h => (5 / 7)⁻¹ * h + -((5 / 7)⁻¹ * (10 / 3))) p)
    refine Eq.trans (congrArg (heightMap fun h => 5 / 7 * h + 10 / 3) h) ?_
    exact Prod.ext (by simp only [heightMap]; ring) rfl
  · exact (smoothPosAt_heightMap_affine (by norm_num) _ _).comp ((smoothPosAt_axisTurn 2 hα _).comp
      ((smoothPosAt_axisTurn 1 hα _).comp (smoothPosAt_axisTurn 0 hα p)))
  · exact ((smoothPosAt_axisTurn 0 hneg _).comp ((smoothPosAt_axisTurn 1 hneg _).comp
      (smoothPosAt_axisTurn 2 hneg _))).comp (smoothPosAt_heightMap_affine (by norm_num) _ p)
  · exact hm _ (axisTurn_mem_flatYPunctured hs hf (axisTurn_mem_flatYPunctured hs hf
      (axisTurn_mem_flatYPunctured hs hf hp)))
  · exact axisTurn_mem_flatYPunctured (by simp [hs]) (by simp [hf])
      (axisTurn_mem_flatYPunctured (by simp [hs]) (by simp [hf])
        (axisTurn_mem_flatYPunctured (by simp [hs]) (by simp [hf]) (hm _ hp)))
  · have hv : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition (2 * p.1 - 1) :=
      Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const)
    exact ((contDiff_const.sub hv).smul (hG.comp ((contDiff_turnedFamily c).comp
      ((Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)).prodMk
        (contDiff_const.mul contDiff_snd))))).add
      (hv.smul ((contDiff_targetCurve c).comp (contDiff_const.mul contDiff_snd)))
  · simp only [joinedFamily, mul_add, mul_one, periodic_turnedFamily c _ _,
      periodic_targetCurve c _]
  · rcases joinedFamily_cases c u with e | e <;> rw [e]
    · beta_reduce
      rw [spaceMap_eq]
      exact mapsTo_yGraphUnstraighten (hm _ (turnedFamily_mem c _ _))
    · exact straightFamily_mem c _ (hmem u) _
  · rcases joinedFamily_cases c u with e | e <;> rw [e]
    · intro h0
      have hF : ContDiff ℝ ∞ fun t => turnedFamily c (Real.smoothTransition (2 * u)) t :=
        (contDiff_turnedFamily c).comp (contDiff_prodMk_right _)
      have hK : ContDiff ℝ ∞ fun t =>
          spaceMap (turnedFamily c (Real.smoothTransition (2 * u)) (2 * Real.pi * t)) :=
        hG.comp (hF.comp (contDiff_const.mul contDiff_id))
      have h1 := (hLc.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (hK.differentiable (by simp) t).hasDerivAt
      rw [comp_def, h0, map_zero] at h1
      have h2 : HasDerivAt
          (fun t => turnedFamily c (Real.smoothTransition (2 * u)) (2 * Real.pi * t)) 0 t := by
        simpa only [hL] using h1
      have h3 := h2.unique (HasDerivAt.scomp t (hF.differentiable (by simp) _).hasDerivAt
        ((hasDerivAt_id t).const_mul (2 * Real.pi)))
      rw [mul_one, eq_comm, smul_eq_zero] at h3
      exact deriv_turnedFamily_ne_zero c _ _ (h3.resolve_left Real.two_pi_pos.ne')
    · intro h0
      rw [deriv_comp_mul_left] at h0
      exact deriv_straightFamily_ne_zero c _ (hmem u) _
        ((smul_eq_zero.1 h0).resolve_left Real.two_pi_pos.ne')
  · rcases le_total u (1 / 2) with hu | hu
    · simp only [joinedFamily,
        Real.smoothTransition.zero_of_nonpos (show 2 * u - 1 ≤ 0 by linarith),
        sub_zero, one_smul, zero_smul, add_zero] at h
      obtain ⟨h1, h2⟩ := eq_of_turnedFamily_eq ((LeftInverse.injective hL) h)
      exact ⟨h1, exists_int_of_exp_eq h2⟩
    · simp only [joinedFamily, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * u by linarith),
        turnedFamily_one] at h
      obtain ⟨h1, h2⟩ := eq_of_straightFamily_eq _ (hmem u) c e _ _ h
      exact ⟨h1, exists_int_of_exp_eq h2⟩
  · simp only [joinedFamily, mul_zero, zero_sub,
      Real.smoothTransition.zero_of_nonpos (show (-1 : ℝ) ≤ 0 by norm_num),
      Real.smoothTransition.zero_of_nonpos (le_refl (0 : ℝ)), sub_zero, one_smul, zero_smul,
      add_zero, spaceMap_eq, turnedFamily_zero, Equiv.refl_apply, comp_apply]
  · have e : joinedFamily c 1 = targetCurve c ∘ fun t => 2 * Real.pi * t := funext fun t => by
      norm_num [joinedFamily, Real.smoothTransition.one]
    rw [e, Surjective.range_comp (mul_left_surjective₀ Real.two_pi_pos.ne'), range_targetCurve]

end Published3.Links

end
