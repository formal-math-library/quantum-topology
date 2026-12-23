/-
Surfaces cut along several disjoint bands and capped by discs: the notion of the proofs and the
official one.
-/
import Canon.Lemmas.Links2.Proofs.Surface.CutAndCap
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.PlanarCapping
import Canon.Published2.Surgery.Family

/-!
# Surfaces cut along a family of bands and capped

`Canon.BandCapping S e` is the data of a closed oriented surface made from the closed oriented
surface `S` by cutting it along the cores of the disjoint annular bands `e i` and capping each side
of each core by a disc.  Officially this is simultaneous surgery along the framed circles that these
bands form.

## Main results

* `Published2.Links.BandCapping.exists_bandCapping_iff`: for disjoint bands the surfaces that are
  obtained in the two ways are the same.
-/

open Function Metric Module Set Filter Published2.Links.FramedCircle Canon
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace Published2.Links.BandCapping

/-! ### Sides of a band -/

/-- The side of a band on which the end `v` of the disc `D¹` lies, for a framed circle that runs
along the band, turned upside down if `ε` is `false`. -/
def side (ε : Bool) (v : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) : Bool :=
  if 0 < (v : EuclideanSpace ℝ (Fin 1)) 0 then ε else !ε

theorem coreSide_side (ε : Bool) (v : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) :
    coreSide (side ε v) = coreSide ε * (v : EuclideanSpace ℝ (Fin 1)) 0 := by
  rcases Manifold.coe_sphere_zero_apply_eq_one_or v with h | h <;> cases ε <;>
    norm_num [side, coreSide, h]

theorem injective_side (ε : Bool) : Injective (side ε) := fun v w h => by
  refine Manifold.sphere_zero_ext (mul_left_cancel₀ (coreSide_ne_zero ε) ?_)
  rw [← coreSide_side, ← coreSide_side, h]

theorem surjective_side (ε : Bool) : Surjective (side ε) := fun b => by
  by_cases h : ε = b
  · exact ⟨Manifold.sphereZeroPos, by simp [side, h]⟩
  · refine ⟨Manifold.sphereZeroNeg, ?_⟩
    cases ε <;> cases b <;> simp_all [side]

variable {S : ClosedOrientedManifold 2}

/-- The framed circle `T` runs along the band `e`, turned upside down if `ε` is `false`: its tube is
the part of the band of the heights between `-1` and `1`. -/
def RunsAlong (T : Manifold.FramedSphere.Embedding
    (Manifold.Orientation.otherEquiv.symm S.orientation) 1 1) (e : ℝ × ℝ → S.carrier) (ε : Bool) :
    Prop :=
  ∀ p q, annulusPoint q = (p.1, (p.2 : EuclideanSpace ℝ (Fin 1))) →
    T.toFun p = e (q.1, coreSide ε * q.2)

/-- Along every band runs a framed circle. -/
theorem exists_runsAlong {e : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e) :
    ∃ T ε, RunsAlong T e ε := by
  obtain ⟨T, hT | hT⟩ := exists_framedCircle he
    (Manifold.Orientation.otherEquiv.symm S.orientation)
  · exact ⟨T, true, fun p q h => by simpa [coreSide] using hT p q h⟩
  · exact ⟨T, false, fun p q h => by simpa [coreSide] using hT p q h⟩

/-! ### From the capped surface to surgery -/

section Family

variable {n : ℕ} {e : Fin n → ℝ × ℝ → S.carrier} {ε : Fin n → Bool}
  {T : Fin n → Manifold.FramedSphere.Embedding
    (Manifold.Orientation.otherEquiv.symm S.orientation) 1 1}

/-- The core of a framed circle that runs along a band is the core of the band. -/
theorem RunsAlong.core_eq {T : Manifold.FramedSphere.Embedding
    (Manifold.Orientation.otherEquiv.symm S.orientation) 1 1} {e : ℝ × ℝ → S.carrier} {ε : Bool}
    (hT : RunsAlong T e ε) : T.core = range fun t => e (t, 0) := by
  have h0 : ∀ t, annulusPoint (t, 0) = ((annulusPoint (t, 0)).1, 0) := fun t =>
    Prod.ext rfl (by simp [annulusPoint])
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨q, hq⟩ := surjective_annulusPoint (u, 0)
    have h2 : q.2 = 0 := by simpa [annulusPoint] using congrArg (fun x => x.2 0) hq
    exact ⟨q.1, ((hT _ q hq).trans (by rw [h2, mul_zero])).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, (hT (_, ⟨0, mem_closedBall_self zero_le_one⟩) (t, 0) (h0 t)).trans
      (by rw [mul_zero])⟩

/-- The tube of a framed circle that runs along a band lies in the band. -/
theorem RunsAlong.range_subset {T : Manifold.FramedSphere.Embedding
    (Manifold.Orientation.otherEquiv.symm S.orientation) 1 1} {e : ℝ × ℝ → S.carrier} {ε : Bool}
    (hT : RunsAlong T e ε) : range T.toFun ⊆ range e := by
  rintro _ ⟨p, rfl⟩
  obtain ⟨q, hq⟩ := surjective_annulusPoint (p.1, (p.2 : EuclideanSpace ℝ (Fin 1)))
  exact ⟨_, (hT p q hq).symm⟩

/-- The points off the cores of the bands are the points off the cores of the framed circles. -/
theorem coreCompl_eq (hT : ∀ a, RunsAlong (T a) (e a) (ε a)) :
    coreCompl e = (⋃ a, (T a).core)ᶜ := by
  ext x
  simp only [coreCompl, mem_ofPred_eq, mem_compl_iff, mem_iUnion, (hT _).core_eq, mem_range,
    not_exists]

/-- The centres of the discs of a capped surface are distinct. -/
theorem injective_centre (C : BandCapping S e) : Injective fun k => C.disc k 0 := fun _ _ h =>
  by_contra fun hne => disjoint_left.1 (C.disjoint_disc hne) ⟨0, rfl⟩ ⟨0, h.symm⟩

/-- No point of a disc but its centre is the centre of a disc. -/
theorem disc_ne_centre (C : BandCapping S e) {k : Fin n × Bool} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) : C.disc k x ∈ (range fun k => C.disc k 0)ᶜ := by
  rintro ⟨k', h⟩
  obtain rfl : k' = k := by_contra fun hne =>
    disjoint_left.1 (C.disjoint_disc hne) ⟨0, rfl⟩ ⟨x, h.symm⟩
  exact hx (C.injective_disc k' h).symm

attribute [local instance] CutAndCap.discreteTopology_sphere_zero

/-- The discs of the capped surface at the two sides of a band form a handle `D² × S⁰`. -/
theorem isLocalDiffeomorph_handle (C : BandCapping S e) (a : Fin n) (ε : Bool) :
    IsLocalDiffeomorph ((𝓡 2).prod (𝓡 0)) (𝓡 2) ∞
      fun p : EuclideanSpace ℝ (Fin (1 + 1)) ×
        sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 => C.disc (a, side ε p.2) p.1 := fun p => by
  have hev : ∀ᶠ p' in 𝓝 p, p'.2 = p.2 :=
    continuous_snd.continuousAt.eventually ((isOpen_discrete {p.2}).mem_nhds rfl)
  have hfst : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 0)) (𝓡 2) ∞ Prod.fst p :=
    FiniteGauge.isLocalDiffeomorph_fst_of_discreteTopology (𝓡 2) (𝓡 0) ∞ p
  exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
    (hfst.comp (𝓡 2) _ (C.isLocalDiffeomorph_disc (a, side ε p.2) p.1))
    (hev.mono fun p' hp' => by simp [hp'])

/-- The points of the tube of a framed circle, off its core, go to the points of the discs at the
two sides of the band. -/
theorem toFun_tube (he : ∀ a, IsAnnularBand (𝓡 2) (e a))
    (hd : Pairwise (Disjoint on fun a => range (e a))) (hT : ∀ a, RunsAlong (T a) (e a) (ε a))
    (C : BandCapping S e) (a : Fin n) (u : sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1)
    (v : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1)
    (w : closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) {θ : ℝ} (hθ : 0 < θ)
    (hw : (w : EuclideanSpace ℝ (Fin (0 + 1))) = θ • (v : EuclideanSpace ℝ (Fin (0 + 1)))) :
    (T a).toFun (u, w) ∈ coreCompl e ∧ C.toFun ((T a).toFun (u, w)) =
      C.disc (a, side (ε a) v) (θ • (u : EuclideanSpace ℝ (Fin (1 + 1)))) := by
  obtain ⟨q, hq⟩ := surjective_annulusPoint (u, (w : EuclideanSpace ℝ (Fin 1)))
  have hu : (annulusPoint q).1 = u := congrArg Prod.fst hq
  have hq2 : q.2 = θ * (v : EuclideanSpace ℝ (Fin 1)) 0 := by
    have h := congrArg (fun x => x.2 0) hq
    simpa [annulusPoint, hw] using h
  have hqθ : coreSide (ε a) * q.2 = coreSide (side (ε a) v) * θ := by
    rw [hq2, coreSide_side]
    ring
  have hθ' : coreSide (side (ε a) v) * (coreSide (side (ε a) v) * θ) = θ := by
    rw [← mul_assoc, coreSide_mul_self, one_mul]
  rw [hT a (u, w) q hq, hqθ]
  refine ⟨apply_mem_coreCompl he hd a (mul_ne_zero (coreSide_ne_zero _) hθ.ne'), ?_⟩
  rw [C.toFun_band a _ _ (hθ'.symm ▸ hθ), ← smul_annulusPoint_fst, hθ', ← hu]
  rfl

/-- **A capped surface is the result of surgery** along the framed circles that run along the
bands. -/
theorem isFamilySurgery_surface (he : ∀ a, IsAnnularBand (𝓡 2) (e a))
    (hd : Pairwise (Disjoint on fun a => range (e a))) (hT : ∀ a, RunsAlong (T a) (e a) (ε a))
    (C : BandCapping S e) :
    Surgery.IsFamilySurgery T (Manifold.Orientation.otherEquiv.symm C.surface.orientation) := by
  classical
  let V : Set C.surface.carrier := range fun k => C.disc k 0
  have hVo : IsOpen Vᶜ := (finite_range _).isClosed.isOpen_compl
  let i : C.surface.carrier → S.carrier := fun y =>
    if h : ∃ k, C.disc k 0 = y then e h.choose.1 (0, 0) else C.invFun y
  have hi : ∀ y ∈ Vᶜ, i y = C.invFun y := fun y hy => dif_neg hy
  have hi0 : ∀ k, i (C.disc k 0) = e k.1 (0, 0) := fun k => by
    have h : ∃ k', C.disc k' 0 = C.disc k 0 := ⟨k, rfl⟩
    rw [show i (C.disc k 0) = e h.choose.1 (0, 0) from dif_pos h, injective_centre C h.choose_spec]
  have hB : ⋃ a, (range fun b => C.disc (a, b) 0) = V := by
    ext y
    simp only [V, mem_iUnion, mem_range, Prod.exists]
  refine ⟨fun a b hab => (hd hab).mono (hT a).range_subset (hT b).range_subset, i,
    fun a => range fun b => C.disc (a, b) 0, fun a => ⟨⟨fun p => C.disc (a, side (ε a) p.2) p.1,
      ?_, (isLocalDiffeomorph_handle C a (ε a)).contMDiff.contMDiffOn, fun q _ =>
      ((isLocalDiffeomorph_handle C a (ε a) q).mfderivToContinuousLinearEquiv (by simp)).bijective,
      ?_, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨x, v⟩ - ⟨y, w⟩ - h
    have hvw : side (ε a) v = side (ε a) w := by_contra fun hne => disjoint_left.1
      (C.disjoint_disc fun h' => hne (congrArg Prod.snd h')) ⟨x, rfl⟩ ⟨y, h.symm⟩
    obtain rfl := injective_side _ hvw
    exact Prod.ext (C.injective_disc _ h) rfl
  · ext y
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨v, rfl⟩ := surjective_side (ε a) b
      exact ⟨(0, v), ⟨rfl, trivial⟩, rfl⟩
    · rintro ⟨⟨x, v⟩, ⟨rfl : x = 0, -⟩, rfl⟩
      exact ⟨_, rfl⟩
  · intro u v w θ hθ hw
    obtain ⟨hcore, h⟩ := toFun_tube he hd hT C a u v w hθ.1 hw
    exact (congrArg i h.symm).trans ((hi _ (C.mapsTo_toFun hcore)).trans (C.leftInvOn hcore))
  · rintro _ ⟨b, rfl⟩
    rw [hi0, (hT a).core_eq]
    exact ⟨0, rfl⟩
  · rw [hB, ← coreCompl_eq hT]
    have hio : ∀ y ∈ Vᶜ, i =ᶠ[𝓝 y] C.invFun := fun y hy => eventually_of_mem (hVo.mem_nhds hy) hi
    refine ⟨fun y => ?_, ?_, fun y hy => ?_, ?_⟩
    · exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ⟨{  toFun := C.invFun
            invFun := C.toFun
            source := Vᶜ
            target := coreCompl e
            map_source' := C.mapsTo_invFun
            map_target' := C.mapsTo_toFun
            left_inv' := C.rightInvOn
            right_inv' := C.leftInvOn
            open_source := hVo
            open_target := isOpen_coreCompl he
            contMDiffOn_toFun := C.contMDiffOn_invFun
            contMDiffOn_invFun := C.contMDiffOn_toFun }, y.2, fun _ _ => rfl⟩ (hio y y.2).symm
    · intro y hy z hz h
      rw [hi y hy, hi z hz] at h
      rw [← C.rightInvOn hy, ← C.rightInvOn hz, h]
    · rw [ManifoldOrientation.preservesAt_otherEquiv_symm_iff]
      refine PreservesOrientationAt.congr ?_ (hio y hy)
      obtain ⟨x, hx, rfl⟩ : ∃ x ∈ coreCompl e, C.toFun x = y :=
        ⟨_, C.mapsTo_invFun hy, C.rightInvOn hy⟩
      have hxo := (isOpen_coreCompl he).mem_nhds hx
      exact (C.preservesOrientationAt x hx).of_comp_right
        ((preservesOrientationAt_id x).congr (eventually_of_mem hxo fun z hz => C.leftInvOn hz))
        ((C.contMDiffOn_invFun.contMDiffAt (hVo.mem_nhds hy)).mdifferentiableAt (by simp))
        ((C.contMDiffOn_toFun.contMDiffAt hxo).mdifferentiableAt (by simp))
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hi y hy ▸ C.mapsTo_invFun hy
      · exact fun hx => ⟨C.toFun x, C.mapsTo_toFun hx, (hi _ (C.mapsTo_toFun hx)).trans
          (C.leftInvOn hx)⟩

/-- **The results of surgery are the capped surfaces.**  They are diffeomorphic, since both arise by
the same gluing, so that the discs of one capped surface give discs in every result of surgery. -/
theorem exists_bandCapping (he : ∀ a, IsAnnularBand (𝓡 2) (e a))
    (hd : Pairwise (Disjoint on fun a => range (e a))) (hT : ∀ a, RunsAlong (T a) (e a) (ε a))
    (N : ClosedOrientedManifold 2)
    (h : Surgery.IsFamilySurgery T (Manifold.Orientation.otherEquiv.symm N.orientation)) :
    ∃ C : BandCapping S e, C.surface = N := by
  classical
  obtain ⟨-, i, B, hB, hloc, hinj, hor, himg⟩ := h
  rw [← coreCompl_eq hT] at himg
  choose g hgi hgs hgd hgB hglue using fun a => (hB a).1
  beta_reduce at g hgi hgs hgd hgB hglue
  obtain ⟨C⟩ := nonempty_bandCapping e he hd
  -- the belt spheres
  have hfin : Finite (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) :=
    .of_injective _ (injective_side true)
  have hBo : IsOpen (⋃ a, B a)ᶜ := by
    refine (isClosed_iUnion_of_finite fun a => ?_).isOpen_compl
    rw [hgB a]
    exact (((finite_singleton _).prod finite_univ).image _).isClosed
  have htube : ∀ a (x : EuclideanSpace ℝ (Fin (1 + 1))) v, x ∈ ball 0 1 → x ≠ 0 →
      g a (x, v) ∈ (⋃ a, B a)ᶜ ∧ C.toFun (i (g a (x, v))) = C.disc (a, side (ε a) v) x := by
    intro a x v hx hx0
    have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    have hn1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.1 hx).le
    let u : sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 :=
      ⟨‖x‖⁻¹ • x, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hn.ne']⟩
    let w : closedBall (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 :=
      ⟨‖x‖ • (v : EuclideanSpace ℝ (Fin (0 + 1))), by
        rwa [mem_closedBall_zero_iff, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]⟩
    have hx' : ‖x‖ • (u : EuclideanSpace ℝ (Fin (1 + 1))) = x := smul_inv_smul₀ hn.ne' x
    have h1 := hglue a u v w ‖x‖ ⟨hn, hn1⟩ rfl
    obtain ⟨hcore, h2⟩ := toFun_tube he hd hT C a u v w hn rfl
    rw [hx'] at h1 h2
    rw [← h1] at hcore h2
    refine ⟨fun hmem => ?_, h2⟩
    obtain ⟨a', ha'⟩ := mem_iUnion.1 hmem
    obtain ⟨t, ht⟩ := (hT a').core_eq ▸ (hB a').2 ha'
    exact hcore a' t ht
  -- the diffeomorphism of the two surfaces
  have hg0 : ∀ a v, g a (0, v) ∈ B a := fun a v => hgB a ▸ ⟨(0, v), ⟨rfl, trivial⟩, rfl⟩
  have hginj : Injective fun p : Fin n × sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1 =>
      g p.1 (0, p.2) := by
    rintro ⟨a, v⟩ ⟨a', v'⟩ h
    obtain ⟨t, ht⟩ := (hT a).core_eq ▸ (hB a).2 (hg0 a v)
    obtain ⟨t', ht'⟩ := (hT a').core_eq ▸ (hB a').2 (hg0 a' v')
    obtain rfl : a = a' := by_contra fun hne =>
      disjoint_left.1 (hd hne) ⟨_, ht⟩ ⟨_, ht'.trans (congrArg i h).symm⟩
    have h0 := mem_closedBall_self (x := (0 : EuclideanSpace ℝ (Fin (1 + 1)))) zero_le_one
    have hv := hgi a (mk_mem_prod h0 (mem_univ v)) (mk_mem_prod h0 (mem_univ v')) h
    rw [(Prod.mk.inj hv).2]
  let Ψ : N.carrier → C.surface.carrier := fun y =>
    if h : ∃ p : Fin n × sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1, g p.1 (0, p.2) = y then
      C.disc (h.choose.1, side (ε h.choose.1) h.choose.2) 0 else C.toFun (i y)
  have hΨ0 : ∀ a v, Ψ (g a (0, v)) = C.disc (a, side (ε a) v) 0 := fun a v => by
    have h : ∃ p : Fin n × sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1,
      g p.1 (0, p.2) = g a (0, v) := ⟨(a, v), rfl⟩
    have h' : h.choose = (a, v) := hginj h.choose_spec
    refine (dif_pos h).trans ?_
    rw [h']
  have hΨ : ∀ y ∈ (⋃ a, B a)ᶜ, Ψ y = C.toFun (i y) := fun y hy =>
    dif_neg fun ⟨p, hp⟩ => hy (mem_iUnion.2 ⟨p.1, hp ▸ hg0 p.1 p.2⟩)
  have hex : ∀ y, y ∈ (⋃ a, B a)ᶜ ∨ ∃ a v, g a (0, v) = y := fun y => by
    by_cases hy : y ∈ ⋃ a, B a
    · obtain ⟨a, ha⟩ := mem_iUnion.1 hy
      obtain ⟨⟨x, v⟩, ⟨rfl : x = 0, -⟩, rfl⟩ := hgB a ▸ ha
      exact .inr ⟨a, v, rfl⟩
    · exact .inl hy
  have hiC : ∀ y ∈ (⋃ a, B a)ᶜ, i y ∈ coreCompl e := fun y hy => himg ▸ mem_image_of_mem i hy
  have hΨb : Bijective Ψ := by
    constructor
    · intro y z h
      rcases hex y with hy | ⟨a, v, rfl⟩ <;> rcases hex z with hz | ⟨a', v', rfl⟩
      · rw [hΨ y hy, hΨ z hz] at h
        exact hinj hy hz (C.leftInvOn.injOn (hiC y hy) (hiC z hz) h)
      · rw [hΨ y hy, hΨ0] at h
        exact absurd ⟨_, h.symm⟩ (C.mapsTo_toFun (hiC y hy))
      · rw [hΨ z hz, hΨ0] at h
        exact absurd ⟨_, h⟩ (C.mapsTo_toFun (hiC z hz))
      · rw [hΨ0, hΨ0] at h
        have h' := injective_centre C h
        obtain rfl : a = a' := congrArg Prod.fst h'
        rw [injective_side _ (congrArg Prod.snd h')]
    · intro z
      by_cases hz : z ∈ range fun k => C.disc k 0
      · obtain ⟨⟨a, b⟩, rfl⟩ := hz
        obtain ⟨v, rfl⟩ := surjective_side (ε a) b
        exact ⟨_, hΨ0 a v⟩
      · obtain ⟨y, hy, hyz⟩ := (himg.symm ▸ C.mapsTo_invFun hz : C.invFun z ∈ i '' (⋃ a, B a)ᶜ)
        exact ⟨y, (hΨ y hy).trans ((congrArg C.toFun hyz).trans (C.rightInvOn hz))⟩
  have hΨl : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ Ψ := by
    intro y
    rcases hex y with hy | ⟨a, v, rfl⟩
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((hloc ⟨y, hy⟩).comp (𝓡 2) _ (C.isLocalDiffeomorphAt_toFun he (hiC y hy)))
        (eventually_of_mem (hBo.mem_nhds hy) fun z hz => (hΨ z hz).symm)
    · have hU : IsOpen (ball (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1 ×ˢ
          (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1))) :=
        isOpen_ball.prod isOpen_univ
      have h0 := mk_mem_prod (mem_ball_self (x := (0 : EuclideanSpace ℝ (Fin (1 + 1)))) one_pos)
        (mem_univ v)
      have hg : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞
          (fun x : EuclideanSpace ℝ (Fin (1 + 1)) => g a (x, v)) 0 :=
        (CutAndCap.isLocalDiffeomorph_prodMk_sphere_zero v 0).comp (𝓡 2) N.carrier
          (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
            (BoundarylessManifold.isInteriorPoint' _)
            (eventually_of_mem (hU.mem_nhds h0) fun p hp => (hgs a).contMDiffAt (hU.mem_nhds hp))
            (hgd a _ h0))
      refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (w := 0) hg
        (C.isLocalDiffeomorph_disc (a, side (ε a) v) 0)
        (eventually_of_mem (ball_mem_nhds 0 one_pos) fun x hx => ?_)
      rcases eq_or_ne x 0 with rfl | hx0
      · exact hΨ0 a v
      · obtain ⟨h1, h2⟩ := htube a x v hx hx0
        exact (hΨ _ h1).trans h2
  let D : N.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ C.surface.carrier := hΨl.diffeomorphOfBijective hΨb
  have hD : ∀ y ∈ (⋃ a, B a)ᶜ, D y = C.toFun (i y) := hΨ
  have hcentre : ∀ y, y ∈ (range fun k => D.symm (C.disc k 0))ᶜ ↔
      D y ∈ (range fun k => C.disc k 0)ᶜ := fun y => not_congr (exists_congr fun k =>
    ⟨fun h => (D.apply_symm_apply _).symm.trans (congrArg D h),
      fun h => (congrArg D.symm h).trans (D.symm_apply_apply y)⟩)
  refine ⟨{
    surface := N
    toFun := fun x => D.symm (C.toFun x)
    invFun := fun y => C.invFun (D y)
    disc := fun k x => D.symm (C.disc k x)
    isLocalDiffeomorph_disc := fun k x =>
      (C.isLocalDiffeomorph_disc k x).comp (𝓡 2) _ (D.symm.isLocalDiffeomorph _)
    injective_disc := fun k => D.symm.injective.comp (C.injective_disc k)
    disjoint_disc := fun k k' hk => by
      have h := (disjoint_image_iff D.symm.injective).2 (C.disjoint_disc hk)
      rwa [← range_comp, ← range_comp] at h
    contMDiffOn_toFun := D.symm.contMDiff.comp_contMDiffOn C.contMDiffOn_toFun
    contMDiffOn_invFun := C.contMDiffOn_invFun.comp D.contMDiff.contMDiffOn
      fun y hy => (hcentre y).1 hy
    mapsTo_toFun := fun x hx => (hcentre _).2 (by simpa using C.mapsTo_toFun hx)
    mapsTo_invFun := fun y hy => C.mapsTo_invFun ((hcentre y).1 hy)
    leftInvOn := fun x hx => by simpa using C.leftInvOn hx
    rightInvOn := fun y hy => by simp [C.rightInvOn ((hcentre y).1 hy)]
    preservesOrientationAt := fun x hx => ?_
    toFun_band := fun a b q hq => congrArg D.symm (C.toFun_band a b q hq)
    hasEulerChar := fun χ hχ => (C.hasEulerChar χ hχ).of_homeomorph D.symm.toHomeomorph }, rfl⟩
  obtain ⟨y, hy, rfl⟩ := (himg.symm ▸ hx : x ∈ i '' (⋃ a, B a)ᶜ)
  exact PreservesOrientationAt.of_comp_right
    ((ManifoldOrientation.preservesAt_otherEquiv_symm_iff _ _ _ _).1 (hor y hy))
    ((preservesOrientationAt_id y).congr (eventually_of_mem (hBo.mem_nhds hy) fun z hz =>
      (congrArg D.symm (hD z hz)).symm.trans (D.symm_apply_apply z)))
    ((D.symm.contMDiff.contMDiffAt.comp _ (C.contMDiffOn_toFun.contMDiffAt
      ((isOpen_coreCompl he).mem_nhds hx))).mdifferentiableAt (by simp))
    ((hloc ⟨y, hy⟩).mdifferentiableAt (by simp))

/-- **Surfaces cut along bands and capped.**  Let `e a` be disjoint annular bands in the closed
oriented surface `S`, and let `T a` be framed circles that run along them.  The closed oriented
surfaces that the proofs obtain from `S` by cutting along the cores of the bands and capping are
exactly the results of simultaneous surgery along the framed circles, in the sense of
`Published2.Surgery.IsFamilySurgery`.  Along every band runs a framed circle, by
`exists_runsAlong`. -/
theorem exists_bandCapping_iff (he : ∀ a, IsAnnularBand (𝓡 2) (e a))
    (hd : Pairwise (Disjoint on fun a => range (e a))) (hT : ∀ a, RunsAlong (T a) (e a) (ε a))
    (N : ClosedOrientedManifold 2) :
    (∃ C : BandCapping S e, C.surface = N) ↔
      Surgery.IsFamilySurgery T (Manifold.Orientation.otherEquiv.symm N.orientation) :=
  ⟨fun ⟨C, hC⟩ => hC ▸ isFamilySurgery_surface he hd hT C, exists_bandCapping he hd hT N⟩

end Family

end Published2.Links.BandCapping
