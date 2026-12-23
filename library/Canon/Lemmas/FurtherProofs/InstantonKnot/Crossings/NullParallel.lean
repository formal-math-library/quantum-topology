/-
Circles that link a link zero times in all, in the closures of the link.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.CircleClosure
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.LinkFilling
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.PieceClass

/-!
# Circles that link zero times in all

Let a circle of framing zero link the components of a link zero times in all. In a closure of the
link the parallel of this circle has finite order in the complement of the circle, and the map dual
to the grading surface has degree zero on the circle.

## Main results

* `FurtherProofs.InstantonKnot.hom_parallel_eq_zero`: homomorphisms with one value on all
  meridians are zero on the parallel.
* `FurtherProofs.InstantonKnot.IsCircleClosure.linkParallel_eq_zero`: the parallel in a closure.

Route: the meridians of the link are orbits of the circle action on a connected piece, so they have
one class in the closure, and the class of the parallel is that class times the sum of the linking
numbers. The grading has degree one on every meridian, and the same argument gives its degree on the
parallel.
-/

open scoped Manifold ContDiff
open Set Knot SingularHomology SeibergWitten.TorsionSide AlgebraicTopology

noncomputable section

namespace FurtherProofs.InstantonKnot

private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

/-- A homomorphism with one value on all meridians but the last is zero on the parallel of a last
component of framing zero that links the others zero times in all. -/
theorem hom_parallel_eq_zero {n : ℕ} {LS : Link (𝓡 3) S3 (n + 1)} (TS : Tube LS)
    (hTS : TS.PreservesOrientation o3)
    (hzero : (TS.corePair (Fin.last n)).sphereLinkingNumber 0 1 = 0)
    (hsum : ∑ j : Fin n, LS.sphereLinkingNumber (Fin.last n) j.castSucc = 0)
    {G : Type} [AddCommGroup G] [IsAddTorsionFree G] (Φ : integralH1 LS.complement →+ G) (m : G)
    (hm : ∀ j : Fin n, Φ (integralH1.map (((linkPiece TS o3).torus j.castSucc).comp meridianCurve)
      integralH1.circleGenerator) = m) :
    Φ (integralH1.map (((linkPiece TS o3).torus (Fin.last n)).comp parallelCurve)
      integralH1.circleGenerator) = 0 := by
  let φ : (linkPiece TS o3).H →+ G := QuotientAddGroup.lift _ Φ fun x hx =>
    (isOfFinAddOrder_iff_eq_zero _).1 (Φ.isOfFinAddOrder hx)
  have hφm : ∀ j : Fin n, φ (linkMeridian TS o3 j.castSucc) = m := fun j => by
    rw [← hm j, integralH1.map_comp_apply]
    rfl
  have hφp : φ (linkParallel TS o3 (Fin.last n)) =
      Φ (integralH1.map (((linkPiece TS o3).torus (Fin.last n)).comp parallelCurve)
        integralH1.circleGenerator) := by
    rw [integralH1.map_comp_apply]
    rfl
  rw [← hφp]
  obtain ⟨c, hc, hp⟩ := exists_linkPiece_hom TS (o := o3) hTS fun i => φ (linkMeridian TS o3 i)
  have hoff : ∀ j : Fin n, LS.linkingMatrix (fun i => (TS.corePair i).sphereLinkingNumber 0 1)
      (Fin.last n) j.castSucc = LS.sphereLinkingNumber (Fin.last n) j.castSucc := fun j =>
    if_neg (Fin.castSucc_lt_last j).ne'
  have hdiag : LS.linkingMatrix (fun i => (TS.corePair i).sphereLinkingNumber 0 1)
      (Fin.last n) (Fin.last n) = 0 := (if_pos rfl).trans hzero
  rw [linkPiece_hom_ext TS (c := φ) (d := c) fun i => (hc i).symm, hp, Fin.sum_univ_castSucc]
  simp only [hoff, hdiag, hφm, ← Finset.sum_smul, hsum, zero_smul, add_zero]

/-- The orbits of a circle action on a connected open part of a manifold are homotopic. -/
theorem IsFreeCircleAction.homotopic {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {act : Circle → Y → Y} {P S : Set Y}
    (h : IsFreeCircleAction act P) (hP : IsOpen P) (hc : IsConnected P) (hPS : P ⊆ S) {y z : Y}
    (hy : y ∈ P) (hz : z ∈ P) {f g : C(Circle, S)} (hf : ∀ c, f c = act c y)
    (hg : ∀ c, g c = act c z) : f.Homotopic g := by
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨γ, hγ⟩ := (hP.isConnected_iff_isPathConnected.1 hc).joinedIn y hy z hz
  have hcont : Continuous fun p : unitInterval × Circle => act p.2 (γ p.1) :=
    h.contMDiffOn.continuousOn.comp_continuous
      (continuous_snd.prodMk (γ.continuous.comp continuous_fst)) fun p => ⟨mem_univ _, hγ p.1⟩
  exact ⟨{
    toFun := fun p => ⟨act p.2 (γ p.1), hPS (h.mapsTo p.2 (hγ p.1))⟩
    continuous_toFun := hcont.subtype_mk _
    map_zero_left := fun c => Subtype.ext (by simp [hf])
    map_one_left := fun c => Subtype.ext (by simp [hg]) }⟩

/-- The meridian of half the radius. -/
def halfMeridian {n : ℕ} {L : Link (𝓡 3) S3 n} (T : Tube L) (i : Fin n) :
    C(Circle, L.complement) where
  toFun z := ⟨T i (0, z / 2),
    T.mem_complement i 0 (div_ne_zero (Circle.coe_ne_zero z) two_ne_zero)⟩
  continuous_toFun := ((T.continuous i).comp (by fun_prop)).subtype_mk _

/-- The meridian on the torus of an end is homotopic to that of half the radius. -/
theorem homotopic_halfMeridian {n : ℕ} {L : Link (𝓡 3) S3 n} (T : Tube L) (i : Fin n) :
    (((linkPiece T o3).torus i).comp meridianCurve).Homotopic (halfMeridian T i) := by
  have hne : ∀ p : unitInterval × Circle, (1 - (p.1 : ℝ) / 2) • (p.2 : ℂ) ≠ 0 := fun p =>
    smul_ne_zero (by linarith [p.1.2.2]) (Circle.coe_ne_zero p.2)
  exact ⟨{
    toFun := fun p => ⟨T i (0, (1 - (p.1 : ℝ) / 2) • (p.2 : ℂ)), T.mem_complement i 0 (hne p)⟩
    continuous_toFun := ((T.continuous i).comp (by fun_prop)).subtype_mk _
    map_zero_left := fun z => Subtype.ext (by
      show _ = punctMap T i ((1, z), 0)
      simp [punctMap])
    map_one_left := fun z => Subtype.ext (congrArg (fun w : ℂ => T i (0, w)) (by
      show (1 - ((1 : unitInterval) : ℝ) / 2) • (z : ℂ) = z / 2
      rw [Complex.real_smul, Icc.coe_one]
      push_cast
      ring)) }⟩

/-- **A circle that links zero times in all** has a parallel of finite order in a closure, and the
grading has degree zero on it. -/
theorem IsCircleClosure.linkParallel_eq_zero {n : ℕ} {L : Link (𝓡 3) S3 n} {T : Tube L}
    {A : Marked} [SecondCountableTopology A.Y] {incl : S3 → A.Y} {act : Circle → A.Y → A.Y}
    (h : IsCircleClosure o3 T A incl act) {LS : Link (𝓡 3) S3 (n + 1)} (TS : Tube LS)
    (hTS : TS.PreservesOrientation o3) (hT : ∀ j p, TS j.castSucc p = T j p)
    (hzero : (TS.corePair (Fin.last n)).sphereLinkingNumber 0 1 = 0)
    (hsum : ∑ j : Fin n, LS.sphereLinkingNumber (Fin.last n) j.castSucc = 0)
    {K : Link (𝓡 3) A.Y 1} (TK : Tube K) (hTK : ∀ p, TK 0 p = incl (TS (Fin.last n) p)) :
    linkParallel TK A.orientation 0 = 0 ∧ ∃ g : ℝ → ℝ, Continuous g ∧
      g.Periodic (2 * Real.pi) ∧ ∀ t, A.grading (K 0 t) = Complex.exp (g t * Complex.I) := by
  have hLS : ∀ {x : S3}, x ∈ LS.complement → x ∉ L.carrier := fun {x} hx hxL => by
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hxL
    refine (Link.mem_complement LS _).1 hx j.castSucc t ?_
    rw [← T.core, ← TS.core, hT]
  have hlast : ∀ p, TS (Fin.last n) p ∈ T.exterior := fun p hp => by
    obtain ⟨j, q, -, hq⟩ := mem_iUnion.1 hp
    rw [← hT] at hq
    exact (Fin.castSucc_lt_last j).ne (TS.injective hq).1
  have hlast' : ∀ p, TS (Fin.last n) p ∉ L.carrier := fun p =>
    exterior_subset_compl_carrier T (hlast p)
  have hincl : ∀ x ∉ L.carrier, ContinuousAt incl x := fun x hx =>
    (h.isLocalDiffeomorphAt x hx).contMDiffAt.continuousAt
  have hK : ∀ t, K 0 t = incl (TS (Fin.last n) (t, 0)) := fun t => by rw [← TK.core, hTK]
  have hmem : ∀ x ∈ LS.complement, incl x ∈ K.complement := fun x hx => by
    refine (Link.mem_complement K _).2 fun j t e => ?_
    rw [Subsingleton.elim j 0, hK] at e
    have := h.injOn (hlast' _) (hLS hx) e
    rw [TS.core] at this
    exact (Link.mem_complement LS _).1 hx _ t this
  have hF : Continuous fun x : LS.complement => incl x := continuous_iff_continuousAt.2 fun x =>
    (hincl x (hLS x.2)).comp continuous_subtype_val.continuousAt
  refine ⟨?_, ?_⟩
  · -- the inclusion of the complements, and the orbits
    let F : C(LS.complement, K.complement) := ⟨fun x => ⟨incl x, hmem x x.2⟩, hF.subtype_mk _⟩
    have hP : IsOpen (incl '' T.exterior)ᶜ :=
      (T.isClosed_exterior.isCompact.image_of_continuousOn fun x hx =>
        (hincl x (exterior_subset_compl_carrier T hx)).continuousWithinAt).isClosed.isOpen_compl
    have hPK : (incl '' T.exterior)ᶜ ⊆ K.complement := fun y hy =>
      (Link.mem_complement K _).2 fun j t e => hy ⟨_, hlast (t, 0), by
        rw [← hK, ← e, Subsingleton.elim j 0]⟩
    obtain ⟨y, hy⟩ := h.isConnected.nonempty
    let a : C(Circle, K.complement) := ⟨fun c => ⟨act c y, hPK (h.isFreeCircleAction.mapsTo c hy)⟩,
      (h.isFreeCircleAction.contMDiffOn.continuousOn.comp_continuous (.prodMk_left y) fun c =>
        ⟨mem_univ _, hy⟩).subtype_mk _⟩
    have hTS' : ∀ j, T j (0, 1 / 2) ∈ LS.complement := fun j => by
      rw [← hT]
      exact TS.mem_complement _ _ (by norm_num)
    have hT' : ∀ j, incl (T j (0, 1 / 2)) ∈ (incl '' T.exterior)ᶜ := fun j => by
      rintro ⟨x, hx, e⟩
      rw [h.injOn (exterior_subset_compl_carrier T hx) (hLS (hTS' j)) e,
        T.apply_mem_exterior_iff] at hx
      norm_num at hx
    have key := hom_parallel_eq_zero TS hTS hzero hsum
      ((linkPiece TK A.orientation).classMap.comp (integralH1.map F).toAddMonoidHom)
      ((linkPiece TK A.orientation).classMap (integralH1.map a integralH1.circleGenerator))
      fun j => by
        rw [integralH1.map_eq_of_homotopic (homotopic_halfMeridian TS j.castSucc)]
        refine congrArg (linkPiece TK A.orientation).classMap
          ((integralH1.map_comp_apply F _ _).symm.trans ?_)
        rw [integralH1.map_eq_of_homotopic (h.isFreeCircleAction.homotopic (g := a) hP
          h.isConnected hPK (hT' j) hy (fun c => ?_) fun c => rfl)]
        show incl (TS j.castSucc (0, c / 2)) = _
        rw [h.act_incl c j 0 _ (by norm_num) (by norm_num), hT, mul_one_div]
    refine Eq.trans ?_ key
    refine congrArg (linkPiece TK A.orientation).classMap ?_
    refine Eq.trans ?_ (integralH1.map_comp_apply F _ _)
    rw [← integralH1.map_comp_apply]
    refine congrArg (fun u => integralH1.map u _) (ContinuousMap.ext fun z => Subtype.ext ?_)
    exact hTK _
  · -- the degree of the grading
    let θ : C(LS.complement, Circle) := ⟨fun x => ⟨A.grading (incl x),
      mem_sphere_zero_iff_norm.2 (A.norm_grading _)⟩,
        (A.contMDiff_grading.continuous.comp hF).subtype_mk _⟩
    have hdeg : ∀ γ : C(Circle, LS.complement), Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)
        (integralH1.map θ (integralH1.map γ integralH1.circleGenerator)) =
          Circle.degree (θ.comp γ) := fun γ => by
      rw [← integralH1.map_comp_apply, integralH1.map_circleGenerator]
      refine (Hurewicz.circleHomologyOneEquiv_loopClass (coeffEquiv.{0} ℤ) _ _).trans ?_
      rw [Circle.fundamentalGroupEquiv_circleClass]
      rfl
    have key := hom_parallel_eq_zero TS hTS hzero hsum
      ((Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)).toLinearMap.comp
        (integralH1.map θ)).toAddMonoidHom 1 fun j => by
        rw [integralH1.map_eq_of_homotopic (homotopic_halfMeridian TS j.castSucc)]
        refine (hdeg _).trans ?_
        obtain ⟨η, hη, hη'⟩ := h.grading_incl j
        refine Circle.degree_eq_of_lift (F := fun t => t + η (Circle.exp t))
          (continuous_id.add ((continuousOn_univ.1 hη).comp Circle.exp.continuous))
          (fun t => Subtype.ext ?_) (t := 0) ?_
        · show _ = A.grading (incl (TS j.castSucc (0, (Circle.exp t : ℂ) / 2)))
          rw [hT]
          refine Eq.trans ?_ (hη' (Circle.exp t) (mem_univ _)).symm
          show _ = (Circle.exp t : ℂ) * Complex.exp (η (Circle.exp t) * Complex.I)
          rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
          push_cast
          ring_nf
        · simp [add_comm]
    -- the parallel is homotopic to the circle
    have hc : Continuous fun p => A.grading (incl (solidMap TS (Fin.last n) p)) :=
      A.contMDiff_grading.continuous.comp (continuous_iff_continuousAt.2 fun p =>
        ContinuousAt.comp (f := solidMap TS (Fin.last n)) (hincl _ (hlast' _))
          (isLocalDiffeomorph_solidMap TS _).contMDiff.continuous.continuousAt)
    let k : C(Circle × ℂ, Circle) := ⟨fun p => ⟨A.grading (incl (solidMap TS (Fin.last n) p)),
      mem_sphere_zero_iff_norm.2 (A.norm_grading _)⟩, hc.subtype_mk _⟩
    have hk : (θ.comp (((linkPiece TS o3).torus (Fin.last n)).comp parallelCurve)).Homotopic
        (k.comp (zeroSection Circle ℂ)) := ⟨{
      toFun := fun p => k (p.2, ((1 - (p.1 : ℝ) : ℝ) : ℂ))
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Subtype.ext (by
        show A.grading (incl (TS (Fin.last n) (_, ((1 - ((0 : unitInterval) : ℝ) : ℝ) : ℂ)))) =
          A.grading (incl (punctMap TS (Fin.last n) ((z, 1), 0)))
        simp [punctMap])
      map_one_left := fun z => by simp [zeroSection] }⟩
    obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero
      ((Circle.degree_eq_of_homotopic hk).symm.trans ((hdeg _).symm.trans key))
    refine ⟨fun t => φ (Circle.exp t), by fun_prop, fun t => congrArg φ (Circle.periodic_exp t),
      fun t => ?_⟩
    rw [hK, ← solidMap_exp, ← Circle.coe_exp, ← hφ]
    rfl

end FurtherProofs.InstantonKnot
