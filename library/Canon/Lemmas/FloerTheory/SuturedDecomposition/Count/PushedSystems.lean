/-
Systems on two surfaces whose signs a local biholomorphism between open pieces keeps.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.CoherentSigns
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.EmbeddedSigns
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming
import Canon.Lemmas.FloerAnalysis.Stab.MapPoints

/-!
# Systems for a local biholomorphism between pieces of surfaces

A map of surfaces that is a local biholomorphism near the circles of a family of curves and carries
them one to one onto those of another pulls the framed tori back.  The systems of the transported
signs of the two framed tori then give a holomorphic disk whose points lie where the map is one to
one and its image the same sign at the complex structure.

## Main results

* `FarFloer.Sutured.exists_piece`: a partial biholomorphism around a compact set where the map is
  one to one.
* `FarFloer.Sutured.exists_systems_push`: the two systems.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Orientation SymmetricProductSpace
open FarFloer.Signs (pushDeriv)

noncomputable section

namespace FarFloer.Sutured

variable {S' S : Type} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S']
  {π : S' → S} {Ω : Set S'}

omit [RiemannSurface S'] in
/-- Around a compact set on which a local biholomorphism of an open set is one to one it is a
partial biholomorphism. -/
theorem exists_piece (hΩ : IsOpen Ω) (hπ : IsLocalDiffeomorphOn 𝓘(ℂ) 𝓘(ℂ) ω π Ω) {K : Set S'}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hinj : InjOn π K) :
    ∃ e : OpenPartialHomeomorph S' S, K ⊆ e.source ∧ e.source ⊆ Ω ∧ ⇑e = π ∧
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source ∧ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target := by
  classical
  have hcont : ∀ x ∈ Ω, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω π x := fun x hx => (hπ ⟨x, hx⟩).contMDiffAt
  have hloc : ∀ x ∈ K, ∃ u ∈ 𝓝 x, InjOn π u := fun x hx => by
    obtain ⟨Φ, hxΦ, heq⟩ := hπ ⟨x, hKΩ hx⟩
    exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, (heq.injOn_iff).2 Φ.toPartialEquiv.injOn⟩
  obtain ⟨t, ht, htinj⟩ := hinj.exists_mem_nhdsSet hK
    (fun x hx => (hcont x (hKΩ hx)).continuousAt) hloc
  obtain ⟨U, hU, hKU, hUt⟩ := mem_nhdsSet_iff_exists.1 ht
  set W := U ∩ Ω
  have hW : IsOpen W := hU.inter hΩ
  have hopen : IsOpenMap (W.domRestrict π) := by
    refine IsOpenMap.of_nhds_le fun x => ?_
    obtain ⟨Φ, hxΦ, heq⟩ := hπ ⟨x.1, x.2.2⟩
    intro s hs
    rw [Filter.mem_map] at hs
    obtain ⟨v, hv, hvs⟩ := mem_nhds_subtype _ _ _ |>.1 hs
    have himg : Φ '' (v ∩ (W ∩ Φ.source)) ∈ 𝓝 (Φ x.1) :=
      Φ.toOpenPartialHomeomorph.image_mem_nhds hxΦ
        (inter_mem hv ((hW.inter Φ.open_source).mem_nhds ⟨x.2, hxΦ⟩))
    rw [Set.domRestrict_apply, heq hxΦ]
    refine mem_of_superset himg ?_
    rintro _ ⟨y, ⟨hyv, hyW, hyΦ⟩, rfl⟩
    have := hvs (show (⟨y, hyW⟩ : W) ∈ Subtype.val ⁻¹' v from hyv)
    rwa [mem_preimage, Set.domRestrict_apply, heq hyΦ] at this
  set e := OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((htinj.mono fun y (hy : y ∈ W) => hUt hy.1).toPartialEquiv π W)
    (fun y hy => (hcont y hy.2).continuousAt.continuousWithinAt) hopen hW
  refine ⟨e, fun x hx => ⟨hKU hx, hKΩ hx⟩, fun x hx => hx.2, rfl,
    fun y hy => (hcont y hy.2).contMDiffWithinAt, ?_⟩
  rintro w hw
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ e.source, e y = w := ⟨e.symm w, e.map_target hw, e.right_inv hw⟩
  obtain ⟨Φ, hyΦ, heq⟩ := hπ ⟨y, hy.2⟩
  have hmem : e '' (e.source ∩ Φ.source) ∈ 𝓝 (e y) :=
    e.image_mem_nhds hy (inter_mem (e.open_source.mem_nhds hy) (Φ.open_source.mem_nhds hyΦ))
  have hey : (e y : S) = Φ y := heq hyΦ
  refine ((Φ.contMDiffOn_invFun.contMDiffAt ?_).congr_of_eventuallyEq ?_).contMDiffWithinAt
  · rw [hey]
    exact Φ.open_target.mem_nhds (Φ.map_source hyΦ)
  · filter_upwards [hmem] with w' hw'
    obtain ⟨z, ⟨hz, hzΦ⟩, rfl⟩ := hw'
    rw [e.left_inv hz]
    show z = Φ.toPartialEquiv.symm (π z)
    rw [heq hzΦ]
    exact (Φ.toPartialEquiv.left_inv hzΦ).symm

variable {d : ℕ}

omit [ChartedSpace ℂ S'] [RiemannSurface S'] [ChartedSpace ℂ S] [RiemannSurface S]
  [Nonempty S'] in
/-- The torus of a family carried circle by circle is the image of the torus. -/
theorem image_torus_piece {a' : Fin d → Set S'} {a : Fin d → Set S} {e : S' → S}
    (h : ∀ k, e '' a' k = a k) :
    SymmetricProductSpace.map e '' torus a' = torus a := by
  ext x
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨e ∘ p, fun k => h k ▸ mem_image_of_mem e (hp k), (map_mk e p).symm⟩
  · rintro ⟨q, hq, rfl⟩
    choose p hp hpq using fun k => (h k).symm.subset (hq k)
    exact ⟨SymmetricProductSpace.mk p, ⟨p, hp, rfl⟩, (map_mk e p).trans (congrArg _ (funext hpq))⟩

omit [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] in
/-- The points of a tuple of a torus lie on the sets of the family. -/
theorem forall_points_mem_of_mem_torus {a : Fin d → Set S'} {z : SymmetricProductSpace S' d}
    (hz : z ∈ torus a) : ∀ p ∈ points z, p ∈ ⋃ k, a k := by
  obtain ⟨q, hq, rfl⟩ := hz
  intro p hp
  rw [points_mk, Multiset.mem_coe, List.mem_ofFn] at hp
  obtain ⟨k, rfl⟩ := hp
  exact mem_iUnion.2 ⟨k, hq k⟩

variable [Nonempty S]

/-- **Two systems with one sign at a disk and its image.** -/
theorem exists_systems_push {a' b' : Fin d → Circle → S'} {a b : Fin d → Circle → S}
    (ha' : ∀ k, Continuous (a' k)) (hb' : ∀ k, Continuous (b' k))
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hΩ : IsOpen Ω) (hπ : IsLocalDiffeomorphOn 𝓘(ℂ) 𝓘(ℂ) ω π Ω)
    (haΩ : ∀ k, range (a' k) ⊆ Ω) (hbΩ : ∀ k, range (b' k) ⊆ Ω)
    (hainj : InjOn π (⋃ k, range (a' k))) (hbinj : InjOn π (⋃ k, range (b' k)))
    (hπa : ∀ k, π '' range (a' k) = range (a k)) (hπb : ∀ k, π '' range (b' k) = range (b k))
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d))}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (hT' : ∀ J ∈ 𝒥', IsTamedPath (torus (range ∘ a')) (torus (range ∘ b')) J)
    (hT : ∀ J ∈ 𝒥, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J)
    (hJ' : complexPath d (SymmetricProductSpace S' d) ∈ 𝒥')
    (hJ : complexPath d (SymmetricProductSpace S d) ∈ 𝒥) :
    ∃ (o' : CoherentOrientation 𝒥' (torus (range ∘ a')) (torus (range ∘ b')))
      (o : CoherentOrientation 𝒥 (torus (range ∘ a)) (torus (range ∘ b))),
      ∀ (x' y' : ↥(torus (range ∘ a') ∩ torus (range ∘ b')))
        (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))),
        points x.1 = (points x'.1).map π → points y.1 = (points y'.1).map π →
      ∀ (φ' : WhitneyClass (torus (range ∘ a')) (torus (range ∘ b')) x'.1 y'.1)
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1)
        (u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' d)) (K : Set S'),
        IsCompact K → K ⊆ Ω → InjOn π K → (∀ z, ∀ p ∈ points (u' z), p ∈ K) →
      ∀ v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
        (∀ z, points (v z) = (points (u' z)).map π) →
        v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (complexPath d _) (torus (range ∘ a)) (torus (range ∘ b))
          x.1 y.1 φ →
      ∀ ε, o'.HasDiskSign (x := x') (y := y') (complexPath d _) φ' {w | IsTranslate u' w} ε →
        o.HasDiskSign (x := x) (y := y) (complexPath d _) φ {w | IsTranslate v w} ε := by
  obtain ⟨eA, hAs, -, hAe, hAd, hAd'⟩ := exists_piece hΩ hπ
    (isCompact_iUnion fun k => isCompact_range (ha' k)) (iUnion_subset haΩ) hainj
  obtain ⟨eB, hBs, -, hBe, hBd, hBd'⟩ := exists_piece hΩ hπ
    (isCompact_iUnion fun k => isCompact_range (hb' k)) (iUnion_subset hbΩ) hbinj
  have hsrc : ∀ {c : Fin d → Circle → S'} {e : OpenPartialHomeomorph S' S},
      (⋃ k, range (c k)) ⊆ e.source → torus (range ∘ c) ⊆ (Stab.mapPoints d e).source :=
    fun hc z hz p hp => hc (forall_points_mem_of_mem_torus hz p hp)
  set Θα := Stab.mapPoints d eA with hΘα
  set Θβ := Stab.mapPoints d eB with hΘβ
  have hmd : ∀ {e : OpenPartialHomeomorph S' S}, ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source →
      ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target →
      (Stab.mapPoints d e).MDifferentiable 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) := fun h h' =>
    ⟨(Stab.contMDiffOn_mapPoints h h').mdifferentiableOn (by simp),
      (Stab.contMDiffOn_mapPoints_symm h h').mdifferentiableOn (by simp)⟩
  have hcoe : ∀ {e : OpenPartialHomeomorph S' S}, ⇑e = π →
      ∀ z, Stab.mapPoints d e z = SymmetricProductSpace.map π z := fun he z => by
    show SymmetricProductSpace.map _ z = _
    rw [he]
  have himα : Θα '' torus (range ∘ a') = torus (range ∘ a) :=
    image_torus_piece fun k => by rw [hAe]; exact hπa k
  have himβ : Θβ '' torus (range ∘ b') = torus (range ∘ b) :=
    image_torus_piece fun k => by rw [hBe]; exact hπb k
  have hα := hsrc hAs
  have hβ := hsrc hBs
  have hagree : ∀ z ∈ torus (range ∘ a') ∩ torus (range ∘ b'), Θα =ᶠ[𝓝 z] Θβ := fun z _ =>
    Eventually.of_forall fun w => (hcoe hAe w).trans (hcoe hBe w).symm
  obtain ⟨F, hF⟩ := exists_framedTori ha hb hab has hbs
  have hdA := Stab.contMDiffOn_mapPoints_real (d := d) hAd hAd'
  have hdA' := Stab.contMDiffOn_mapPoints_symm_real (d := d) hAd hAd'
  have hdB := Stab.contMDiffOn_mapPoints_real (d := d) hBd hBd'
  have hdB' := Stab.contMDiffOn_mapPoints_symm_real (d := d) hBd hBd'
  set F' := pullTori (hmd hAd hAd') hdA hdA' (hmd hBd hBd') hdB hdB' hα hβ himα himβ hagree F
    with hF'def
  have hF' : F'.ExtendsLocally :=
    extendsLocally_pullTori (hmd hAd hAd') hdA hdA' (hmd hBd hBd') hdB hdB' hα hβ himα himβ
      hagree F hF
  obtain ⟨sgn, hsgn, hex⟩ := exists_coherentOrientation_sign_eq (d := d)
  obtain ⟨o', ho'⟩ := hex F' hF' hT'
  obtain ⟨o, ho⟩ := hex F hF hT
  refine ⟨o', o, fun x' y' x y hx hy φ' φ u' K hK hKΩ hKinj hu' v hv hvm ε hε => ?_⟩
  obtain ⟨e, hKs, -, hee, hed, hed'⟩ := exists_piece hΩ hπ hK hKΩ hKinj
  set Θ := Stab.mapPoints d e
  have hpush : ∀ {Ξ : OpenPartialHomeomorph (SymmetricProductSpace S' d)
      (SymmetricProductSpace S d)}, (∀ w, Ξ w = SymmetricProductSpace.map π w) → ∀ z,
      pushDeriv (m := d) Θ z = pushDeriv Ξ z := fun hΞ z =>
    pushDeriv_congr (Eventually.of_forall fun w => (hcoe hee w).trans (hΞ w).symm)
  have hcar : CarriesTori Θ F' F :=
    { holomorphic := hmd hed hed'
      contMDiffOn := Stab.contMDiffOn_mapPoints_real hed hed'
      contMDiffOn_symm := Stab.contMDiffOn_mapPoints_symm_real hed hed'
      mapsTo_α := fun z hz => himα ▸ ⟨z, hz.1, (hcoe hAe z).trans (hcoe hee z).symm⟩
      mapsTo_β := fun z hz => himβ ▸ ⟨z, hz.1, (hcoe hBe z).trans (hcoe hee z).symm⟩
      frameα_eq := fun z hz w => by
        rw [hpush (hcoe hAe) z, hcoe hee z, ← hcoe hAe z]
        exact pushDeriv_pullFrame (hmd hAd hAd') F.frameα (hα hz.1) w
      frameβ_eq := fun z hz w => by
        rw [hpush (hcoe hBe) z, hcoe hee z, ← hcoe hBe z]
        exact pushDeriv_pullFrame (hmd hBd hBd') F.frameβ (hβ hz.1) w
      angle_eq := fun z hz => by
        rw [hcoe hee z, ← hcoe hBe z]
        rfl }
  exact hasDiskSign_push hcar (hT' _ hJ') (hT _ hJ) hF' hF hsgn hJ o' o ho' ho
    (SymmetricProductSpace.ext (hx.trans (by rw [hcoe hee, points_map])))
    (SymmetricProductSpace.ext (hy.trans (by rw [hcoe hee, points_map])))
    (fun z p hp => hKs (hu' z p hp))
    (fun z => SymmetricProductSpace.ext ((hv z).trans (by rw [hcoe hee, points_map]))) hvm hε

/-- The two systems when the curves are numbered by an equal number of indices. -/
theorem exists_systems_push_cast {d' : ℕ} (hd : d' = d) {a' b' : Fin d' → Circle → S'}
    {a b : Fin d → Circle → S}
    (ha' : ∀ k, Continuous (a' k)) (hb' : ∀ k, Continuous (b' k))
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hΩ : IsOpen Ω) (hπ : IsLocalDiffeomorphOn 𝓘(ℂ) 𝓘(ℂ) ω π Ω)
    (haΩ : ∀ k, range (a' k) ⊆ Ω) (hbΩ : ∀ k, range (b' k) ⊆ Ω)
    (hainj : InjOn π (⋃ k, range (a' k))) (hbinj : InjOn π (⋃ k, range (b' k)))
    (hπa : ∀ k, π '' range (a' k) = range (a (Fin.cast hd k)))
    (hπb : ∀ k, π '' range (b' k) = range (b (Fin.cast hd k)))
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d'))}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (hT' : ∀ J ∈ 𝒥', IsTamedPath (torus (range ∘ a')) (torus (range ∘ b')) J)
    (hT : ∀ J ∈ 𝒥, IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J)
    (hJ' : complexPath d' (SymmetricProductSpace S' d') ∈ 𝒥')
    (hJ : complexPath d (SymmetricProductSpace S d) ∈ 𝒥) :
    ∃ (o' : CoherentOrientation 𝒥' (torus (range ∘ a')) (torus (range ∘ b')))
      (o : CoherentOrientation 𝒥 (torus (range ∘ a)) (torus (range ∘ b))),
      ∀ (x' y' : ↥(torus (range ∘ a') ∩ torus (range ∘ b')))
        (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))),
        points x.1 = (points x'.1).map π → points y.1 = (points y'.1).map π →
      ∀ (φ' : WhitneyClass (torus (range ∘ a')) (torus (range ∘ b')) x'.1 y'.1)
        (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1)
        (u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' d')) (K : Set S'),
        IsCompact K → K ⊆ Ω → InjOn π K → (∀ z, ∀ p ∈ points (u' z), p ∈ K) →
      ∀ v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
        (∀ z, points (v z) = (points (u' z)).map π) →
        v ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) (complexPath d _) (torus (range ∘ a)) (torus (range ∘ b))
          x.1 y.1 φ →
      ∀ ε, o'.HasDiskSign (x := x') (y := y') (complexPath d' _) φ' {w | IsTranslate u' w} ε →
        o.HasDiskSign (x := x) (y := y) (complexPath d _) φ {w | IsTranslate v w} ε := by
  subst hd
  exact exists_systems_push ha' hb' ha hb hab has hbs hΩ hπ haΩ hbΩ hainj hbinj
    (fun k => hπa k) (fun k => hπb k) hT' hT hJ' hJ

end FarFloer.Sutured
