/-
Disjoint framed push-ins of Seifert surfaces that avoid one another's boundary knots.
-/
import Canon.Lemmas.Knot.HalfSolvable.Slice.AvoidingSpan
import Canon.Lemmas.Knot.HalfSolvable.Slice.GraphSurface
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.TubeOpenEmbedding
import Canon.Lemmas.Topology.InvarianceOfDomainPlane

/-!
# Surfaces in the ball for a system of unlinked knots

Knots `K i` of `ℝ³` with disjoint tubes, unlinked parallels and linking number zero between any
two have surfaces in the 4-ball bounded by their copies on the sphere: Seifert surfaces avoiding
the later knots, pushed in at increasing depths.  They come with pairwise disjoint trivialised
tubes that are, on the sphere, the given tubes scaled down.

## Main results

* `Knot.mem_nhdsWithin_of_isSurfaceAt`: invariance of domain for nested surfaces.
* `Knot.exists_disjoint_pushes_of_unlinked`: the surfaces.
-/

open Set Topology Filter Metric
open scoped Manifold ContDiff

noncomputable section

namespace Knot

/-- A surface inside another one is a neighbourhood in it of each of its points. -/
theorem mem_nhdsWithin_of_isSurfaceAt {A B : Set (EuclideanSpace ℝ (Fin 3))} (hAB : A ⊆ B)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ A)
    (hA : IsSurfaceAt A p) (hB : IsSurfaceAt B p) : A ∈ 𝓝[B] p := by
  obtain ⟨φ, -, hpφ, hφ⟩ := hA
  obtain ⟨ψ, -, hpψ, hψ⟩ := hB
  let lift : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun u => !₂[0, u.1, u.2]
  let proj : (EuclideanSpace ℝ (Fin 3)) → ℝ × ℝ := fun y => (y 1, y 2)
  have hlift : Continuous lift := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)
  have hproj : Continuous proj := by fun_prop
  have hlp : ∀ y : (EuclideanSpace ℝ (Fin 3)), y 0 = 0 → lift (proj y) = y := fun y hy => by
    ext i
    fin_cases i <;> simp [lift, proj, hy]
  let O : Set (ℝ × ℝ) := lift ⁻¹' (φ.target ∩ φ.symm ⁻¹' ψ.source)
  have hO : IsOpen O := (φ.isOpen_inter_preimage_symm ψ.open_source).preimage hlift
  have hmem : ∀ u ∈ O, φ.symm (lift u) ∈ A := by
    intro u hu
    have h0 : lift u ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := ⟨hu.1, by simp [lift]⟩
    rw [← hφ] at h0
    obtain ⟨a, ⟨ha, haA⟩, hau⟩ := h0
    rwa [← hau, φ.left_inv ha]
  have hplane : ∀ x ∈ B, x ∈ ψ.source → (ψ x) 0 = 0 := fun x hx hxs =>
    ((hψ ▸ ⟨x, ⟨hxs, hx⟩, rfl⟩ : ψ x ∈ ψ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0})).2
  let g : ℝ × ℝ → ℝ × ℝ := fun u => proj (ψ (φ.symm (lift u)))
  have hg : ContinuousOn g O := by
    refine hproj.comp_continuousOn (ψ.continuousOn.comp ?_ fun u hu => hu.2)
    exact φ.continuousOn_symm.comp hlift.continuousOn fun u hu => hu.1
  have hginj : InjOn g O := by
    intro u hu u' hu' h
    have e1 : ψ (φ.symm (lift u)) = ψ (φ.symm (lift u')) := by
      rw [← hlp _ (hplane _ (hAB (hmem u hu)) hu.2), ← hlp _ (hplane _ (hAB (hmem u' hu')) hu'.2)]
      exact congrArg lift h
    have e2 : lift u = lift u' := by
      rw [← φ.right_inv hu.1, ← φ.right_inv hu'.1, ψ.injOn hu.2 hu'.2 e1]
    have := congrArg proj e2
    simpa [lift, proj] using this
  have hopen : IsOpen (g '' O) := isOpen_image_of_continuousOn_of_injOn_of_finrank_eq_two
    (by simp) (by simp) hO hg hginj
  have hpA : φ p 0 = 0 := ((hφ ▸ ⟨p, ⟨hpφ, hp⟩, rfl⟩ :
    φ p ∈ φ.target ∩ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0})).2
  have hu₀ : proj (φ p) ∈ O := by
    change lift (proj (φ p)) ∈ φ.target ∩ φ.symm ⁻¹' ψ.source
    rw [hlp _ hpA]
    exact ⟨φ.map_source hpφ, by rw [mem_preimage, φ.left_inv hpφ]; exact hpψ⟩
  have hg₀ : g (proj (φ p)) = proj (ψ p) := by
    simp only [g]
    rw [hlp _ hpA, φ.left_inv hpφ]
  have hV : IsOpen (ψ.source ∩ ψ ⁻¹' (proj ⁻¹' (g '' O))) :=
    ψ.continuousOn.isOpen_inter_preimage ψ.open_source (hopen.preimage hproj)
  refine mem_nhdsWithin.2 ⟨_, hV, ⟨hpψ, ⟨_, hu₀, hg₀⟩⟩, ?_⟩
  rintro b ⟨⟨hbψ, u, hu, hub⟩, hbB⟩
  have : ψ (φ.symm (lift u)) = ψ b := by
    rw [← hlp _ (hplane _ (hAB (hmem u hu)) hu.2), ← hlp _ (hplane _ hbB hbψ)]
    exact congrArg lift hub
  rw [← ψ.injOn hu.2 hbψ this]
  exact hmem u hu

/-- A Seifert surface inside an open surface that is, near the knot, a half of a ribbon, is
collared by the ribbon. -/
theorem exists_collared_of_ribbon {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (T : Tube K)
    {S S' : Set (EuclideanSpace ℝ (Fin 3))} {ρ r : ℝ}
    (hr : 0 < r) (hrρ : r ≤ ρ) (hS : IsCompact S) (hseif : IsSeifertSurface K S) (hsub : S ⊆ S')
    (hloc : ∀ (t : ℝ) (w : ℂ), ‖w‖ < ρ → (T 0 (t, w) ∈ S ↔ w.re = 0 ∧ 0 ≤ w.im) ∧
        (T 0 (t, w) ∈ S' ↔ w.re = 0))
    (hsurf : ∀ p ∈ S', IsSurfaceAt S' p) :
    ∃ C : BentPush.Collared ↥S', C.surface = Subtype.val ⁻¹' S ∧
      (∀ (t : ℝ) (y : Ioo (-1 : ℝ) 1),
        (C.collar (Circle.exp t, y) : EuclideanSpace ℝ (Fin 3)) =
          T 0 (t, ((r * y : ℝ) : ℂ) * Complex.I)) ∧
      ∀ p : S', p ∈ C.collar '' {q | (q.2 : ℝ) = 0} ↔
        (p : EuclideanSpace ℝ (Fin 3)) ∈ K.carrier := by
  have hnorm : ∀ y : Ioo (-1 : ℝ) 1, ‖((r * y : ℝ) : ℂ) * Complex.I‖ < ρ := fun y => by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos hr]
    exact (mul_lt_of_lt_one_right hr (abs_lt.2 y.2)).trans_le hrρ
  let f : Circle × Ioo (-1 : ℝ) 1 → (EuclideanSpace ℝ (Fin 3)) := fun q =>
    T 0 (Complex.arg (q.1 : ℂ), ((r * q.2 : ℝ) : ℂ) * Complex.I)
  have hmemS' : ∀ q, f q ∈ S' := fun q => ((hloc _ _ (hnorm q.2)).2).2 (by simp)
  have hinner : Continuous fun q : Circle × Ioo (-1 : ℝ) 1 =>
      (q.1, ((r * q.2 : ℝ) : ℂ) * Complex.I) := by fun_prop
  have hf : Continuous f := T.isOpenEmbedding_apply_arg.continuous.comp hinner
  let col : C(Circle × Ioo (-1 : ℝ) 1, ↥S') := ⟨fun q => ⟨f q, hmemS' q⟩, hf.subtype_mk _⟩
  have hinner' : IsEmbedding fun q : Circle × Ioo (-1 : ℝ) 1 =>
      (q.1, ((r * q.2 : ℝ) : ℂ) * Complex.I) := by
    refine IsEmbedding.of_comp hinner
      (g := fun p : Circle × ℂ => (p.1, p.2.im / r)) (by fun_prop) ?_
    convert IsEmbedding.id.prodMap (IsEmbedding.subtypeVal (p := fun y => y ∈ Ioo (-1 : ℝ) 1))
      using 1
    funext q
    exact Prod.ext rfl (by simp [hr.ne'])
  have hcol : IsOpenEmbedding col := by
    refine ⟨IsEmbedding.of_comp col.continuous continuous_subtype_val
      (T.isOpenEmbedding_apply_arg.isEmbedding.comp hinner'), ?_⟩
    have himg : range col = Subtype.val ⁻¹'
        ((fun p : Circle × ℂ => T 0 (Complex.arg (p.1 : ℂ), p.2)) '' (univ ×ˢ ball 0 r)) := by
      ext ⟨x, hx⟩
      constructor
      · rintro ⟨q, hq⟩
        refine ⟨(q.1, ((r * q.2 : ℝ) : ℂ) * Complex.I), ⟨mem_univ _, ?_⟩, congrArg Subtype.val hq⟩
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, abs_of_pos hr]
        exact mul_lt_of_lt_one_right hr (abs_lt.2 q.2.2)
      · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, h⟩
        rw [mem_ball_zero_iff] at hw
        replace h : T 0 (Complex.arg (z : ℂ), w) = x := h
        have hx' : T 0 (Complex.arg (z : ℂ), w) ∈ S' := h ▸ hx
        have hre : w.re = 0 := (hloc _ w (hw.trans_le hrρ)).2.1 hx'
        have him : |w.im / r| < 1 := by
          rw [abs_div, abs_of_pos hr, div_lt_one hr]
          exact (Complex.abs_im_le_norm w).trans_lt hw
        refine ⟨(z, ⟨w.im / r, abs_lt.1 him⟩), Subtype.ext ?_⟩
        change f _ = x
        rw [← h]
        refine congrArg (fun v => T 0 (Complex.arg (z : ℂ), v)) ?_
        apply Complex.ext <;> simp [hre, mul_div_cancel₀ _ hr.ne']
    rw [himg]
    exact ((T.isOpenEmbedding_apply_arg.isOpenMap _
      (isOpen_univ.prod isOpen_ball))).preimage continuous_subtype_val
  have hcore : ∀ p : S', p ∈ col '' {q | (q.2 : ℝ) = 0} ↔
      (p : EuclideanSpace ℝ (Fin 3)) ∈ K.carrier := by
    intro p
    rw [← T.image_apply_arg_core]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1, 0), rfl, (congrArg (fun v => T 0 (Complex.arg (q.1 : ℂ), v))
        (by simp [show (q.2 : ℝ) = 0 from hq])).symm⟩
    · rintro ⟨⟨z, w⟩, hw, hq⟩
      refine ⟨(z, ⟨0, by norm_num, by norm_num⟩), rfl, Subtype.ext ?_⟩
      rw [← hq]
      exact congrArg (fun v => T 0 (Complex.arg (z : ℂ), v)) (by simp [show w = 0 from hw])
  have hmemS : ∀ z y, f (z, y) ∈ S ↔ 0 ≤ (y : ℝ) := fun z y => by
    rw [(hloc _ _ (hnorm y)).1]
    simp [mul_nonneg_iff_of_pos_left hr]
  refine ⟨⟨Subtype.val ⁻¹' S, col, hcol, hmemS, fun p hp => ?_, ?_⟩, rfl, fun t y => ?_, hcore⟩
  · by_cases hK : (p : EuclideanSpace ℝ (Fin 3)) ∈ K.carrier
    · exact .inr ((hcore p).2 hK)
    · left
      rw [mem_interior_iff_mem_nhds, mem_nhds_subtype_iff_nhdsWithin]
      refine mem_of_superset (mem_nhdsWithin_of_isSurfaceAt hsub hp (hseif.2.1 _ ⟨hp, hK⟩)
        (hsurf _ p.2)) ?_
      exact fun x hx => ⟨⟨x, hsub hx⟩, hx, rfl⟩
  · rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hsub]
    exact hS
  · exact T.apply_arg_exp 0 t _

/-- **Surfaces in the ball for unlinked knots.**  Knots with pairwise disjoint tubes, parallels
that do not link them and linking number zero between any two bound, through Seifert surfaces
`S i`, pairwise disjoint surfaces in the 4-ball with trivialised tubes `Γ i`; only the points over
the knots go to the sphere, and over `K i (t)` the tube is
`(u, v) ↦ stereoInv (T i (t, c ρ u + c ρ v i))` with `ρ u = u / (1 + |u|)`. -/
theorem exists_disjoint_pushes_of_unlinked {g : ℕ}
    (K : Fin g → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (T : ∀ i, Tube (K i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (T i).closedTube (T j).closedTube)
    (hpar : ∀ i, linkingIntegral (K i 0) (fun t => T i 0 (t, 1)) = 0)
    (hlk : ∀ i j, i < j → linkingIntegral (K i 0) (K j 0) = 0) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ c : ℝ, 0 < c ∧ c ≤ c₀ ∧ c < 1 ∧ ∃ S : Fin g → Set (EuclideanSpace ℝ (Fin 3)),
      (∀ i, IsCompact (S i) ∧ IsSeifertSurface (K i) (S i) ∧ (K i).carrier ⊆ S i) ∧
      ∃ Γ : ∀ i, C(↥(S i) × (ℝ × ℝ), closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (∀ i, IsOpenEmbedding (Γ i)) ∧
        (∀ i q, ‖(Γ i q : EuclideanSpace ℝ (Fin 4))‖ = 1 ↔
          (q.1 : EuclideanSpace ℝ (Fin 3)) ∈ (K i).carrier) ∧
        (∀ i q t, (q.1 : EuclideanSpace ℝ (Fin 3)) = K i 0 t →
          (Γ i q : EuclideanSpace ℝ (Fin 4)) = stereoInv (T i 0 (t,
            ((c * (q.2.1 / (1 + |q.2.1|)) : ℝ) : ℂ) +
              ((c * (q.2.2 / (1 + |q.2.2|)) : ℝ) : ℂ) * Complex.I))) ∧
        ∀ i j, i ≠ j → Disjoint (range (Γ i)) (range (Γ j)) := by
  have hcarrier : ∀ i x, x ∈ (K i).carrier ↔ ∃ t, K i 0 t = x := fun i x => by
    simp [Link.carrier]
  have hclosed : ∀ i t, K i 0 t ∈ (T i).closedTube := fun i t =>
    mem_iUnion.2 ⟨0, (t, 0), ⟨mem_univ _, mem_closedBall_self zero_le_one⟩, (T i).core 0 t⟩
  -- the surfaces
  have hspan : ∀ i, ∃ (S S' : Set (EuclideanSpace ℝ (Fin 3))) (ρ : ℝ), 0 < ρ ∧ ρ ≤ 1 ∧
      IsCompact S ∧ IsSeifertSurface (K i) S ∧ (K i).carrier ⊆ S ∧ S ⊆ S' ∧
      (∀ j, i < j → ∀ t, K j 0 t ∉ S') ∧
      (∀ (t : ℝ) (w : ℂ), ‖w‖ < ρ → (T i 0 (t, w) ∈ S ↔ w.re = 0 ∧ 0 ≤ w.im) ∧
        (T i 0 (t, w) ∈ S' ↔ w.re = 0)) ∧
      (∀ p ∈ S', IsSurfaceAt S' p) ∧
      ∀ δ, 0 < δ → δ ≤ ρ → ∃ Ψ : ↥S' × ℝ → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding Ψ ∧
        (∀ p, Ψ (p, 0) = p) ∧
        ∀ (t : ℝ) (w : ℂ) (hw : T i 0 (t, w) ∈ S') (x : ℝ), ‖w‖ < ρ →
          Ψ (⟨_, hw⟩, x) = T i 0 (t, w + ((δ * (x / (1 + |x|)) : ℝ) : ℂ)) := by
    intro i
    let e := (Fintype.equivFin {j : Fin g // i < j}).symm
    obtain ⟨S, S', ρ, δ₀, hρ, hρ1, hδ₀, hS, -, -, hseif, hK, hSS', -, hoff, hloc, hsurf, hΨ⟩ :=
      (T i).exists_avoidingSpan (hpar i) (fun m => K (e m).1 0)
        (fun m => (contMDiff_iff_contDiff.1 ((K (e m).1).contMDiff 0)).of_le (by simp))
        (fun m => (K (e m).1).periodic 0)
        (fun m m' s t h => by
          rcases eq_or_ne (e m).1 (e m').1 with heq | hne
          · obtain rfl : m = m' := e.injective (Subtype.ext heq)
            exact ⟨rfl, ((K (e m).1).injective h).2⟩
          · exact absurd (h ▸ hclosed (e m').1 t)
              (Set.disjoint_left.1 (hdisj _ _ hne) (hclosed (e m).1 s)))
        (fun m t h => Set.disjoint_left.1 (hdisj _ _ (e m).2.ne')
          (hclosed (e m).1 t) (mem_iUnion.2 ⟨0, h⟩))
        fun m => hlk i _ (e m).2
    refine ⟨S, S', min ρ δ₀, lt_min hρ hδ₀, (min_le_left _ _).trans hρ1, hS, hseif, hK, hSS',
      fun j hj t => ?_, fun t w hw => hloc t w (hw.trans_le (min_le_left _ _)), hsurf,
      fun δ hδ hδ' => ?_⟩
    · have := hoff (e.symm ⟨j, hj⟩) t
      rwa [Equiv.apply_symm_apply] at this
    · obtain ⟨Ψ, hΨo, hΨ0, hΨloc, -⟩ := hΨ δ hδ (hδ'.trans (min_le_right _ _))
      exact ⟨Ψ, hΨo, hΨ0, fun t w hw x hwρ =>
        hΨloc t w hw x (hwρ.trans_le (min_le_left _ _))⟩
  choose S S' ρ hρ hρ1 hS hseif hK hSS' hoff hloc hsurf hΨ using hspan
  -- one scale for all of them
  obtain ⟨d, hd, hd1, hdρ⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∀ i, d ≤ ρ i := by
    refine ⟨Finset.fold min 1 ρ Finset.univ, ?_, ?_, fun i => ?_⟩
    · exact (Finset.lt_fold_min _).2 ⟨one_pos, fun i _ => hρ i⟩
    · exact ((Finset.le_fold_min _).1 le_rfl).1
    · exact ((Finset.le_fold_min _).1 le_rfl).2 i (Finset.mem_univ i)
  choose Ψ hΨo hΨ0 hΨloc using fun i => hΨ i d hd (hdρ i)
  choose C hCS hCcol hCcore using fun i =>
    exists_collared_of_ribbon (T i) hd (hdρ i) (hS i) (hseif i) (hSS' i) (hloc i) (hsurf i)
  let Φ : ∀ i, C(↥(S' i) × ℝ, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun i =>
    ⟨fun p => stereoInv (Ψ i p), continuous_stereoInv.comp (hΨo i).continuous⟩
  have hnear : ∀ i z, ∃ t, BentPush.nearPoint C Φ i z (BentPush.mid, 0) = stereoInv (K i 0 t) := by
    intro i z
    obtain ⟨t, ht⟩ := (hcarrier i _).1
      ((hCcore i _).1 ⟨(z, BentPush.mid), rfl, rfl⟩)
    exact ⟨t, by rw [ht]; exact congrArg stereoInv (hΨ0 i _)⟩
  have hCdisj : ∀ i j, i ≠ j → ∀ z z', BentPush.nearPoint C Φ i z (BentPush.mid, 0) ≠
      BentPush.nearPoint C Φ j z' (BentPush.mid, 0) := by
    intro i j hij z z' h
    obtain ⟨s, hs⟩ := hnear i z
    obtain ⟨t, ht⟩ := hnear j z'
    rw [hs, ht] at h
    exact Set.disjoint_left.1 (hdisj i j hij) (hclosed i s)
      (stereoInv_injective h ▸ hclosed j t)
  have hCavoid : ∀ i j, i < j → ∀ z, ∀ p ∈ (C i).surface,
      BentPush.nearPoint C Φ j z (BentPush.mid, 0) ≠ Φ i (p, 0) := by
    intro i j hij z p _ h
    obtain ⟨t, ht⟩ := hnear j z
    rw [ht] at h
    refine hoff i j hij t ?_
    rw [stereoInv_injective (h.trans (congrArg stereoInv (hΨ0 i p)))]
    exact p.2
  obtain ⟨e, he, hec, he2, Γ, hΓo, hΓ1, hΓb, hΓd⟩ := BentPush.exists_disjoint_pushes_ball C Φ
    (fun i => isOpenEmbedding_stereoInv.comp (hΨo i)) hCdisj hCavoid c₀ hc₀
  have hec' : d * e ≤ e := mul_le_of_le_one_left he.le hd1
  refine ⟨d * e, mul_pos hd he, hec'.trans hec, hec'.trans_lt (by linarith), S,
    fun i => ⟨hS i, hseif i, hK i⟩, ?_⟩
  let incl : ∀ i, ↥(S i) ≃ₜ ↥(C i).surface := fun i =>
    { toFun := fun p => ⟨⟨p.1, hSS' i p.2⟩, by rw [hCS i]; exact p.2⟩
      invFun := fun p => ⟨p.1.1, (Set.ext_iff.1 (hCS i) p.1).1 p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨fun i => (Γ i).comp ⟨fun q => (incl i q.1, q.2), by fun_prop⟩,
    fun i => (hΓo i).comp ((incl i).prodCongr (Homeomorph.refl _)).isOpenEmbedding,
    fun i q => (hΓ1 i _).trans (hCcore i _), fun i q t hq => ?_, fun i j hij => ?_⟩
  · have hz : ((incl i q.1 : (C i).surface) : ↥(S' i)) =
        (C i).collar (Circle.exp t, BentPush.mid) := by
      refine Subtype.ext ?_
      rw [hCcol i t BentPush.mid]
      change (q.1 : EuclideanSpace ℝ (Fin 3)) = _
      rw [hq, ← (T i).core 0 t]
      simp [BentPush.mid]
    have hw := BentPush.abs_squash_lt q.2.2
    have hu := BentPush.abs_squash_lt q.2.1
    have hwmem : e * (BentPush.squash q.2.2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by
      refine abs_lt.1 ?_
      rw [abs_mul, abs_of_pos he]
      nlinarith
    have humem : e * (BentPush.squash q.2.1 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by
      refine abs_lt.1 ?_
      rw [abs_mul, abs_of_pos he]
      nlinarith
    set w : Ioo (-1 : ℝ) 1 := ⟨_, hwmem⟩
    set x : ℝ := BentPush.squash.symm ⟨_, humem⟩ with hx
    have hxs : (BentPush.squash x : ℝ) = e * BentPush.squash q.2.1 := by
      rw [hx, Homeomorph.apply_symm_apply]
    refine (hΓb i _ _ hz w x rfl hxs).trans ?_
    change ((stereoInv (Ψ i ((C i).collar (Circle.exp t, w), x)) :
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) = _
    have hmem : T i 0 (t, ((d * w : ℝ) : ℂ) * Complex.I) ∈ S' i :=
      hCcol i t w ▸ ((C i).collar (Circle.exp t, w)).2
    have hwn : ‖((d * w : ℝ) : ℂ) * Complex.I‖ < ρ i := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos hd]
      exact (mul_lt_of_lt_one_right hd (abs_lt.2 w.2)).trans_le (hdρ i)
    rw [show ((C i).collar (Circle.exp t, w), x) =
        ((⟨_, hmem⟩ : ↥(S' i)), x) from Prod.ext (Subtype.ext (hCcol i t w)) rfl,
      hΨloc i t _ hmem x hwn]
    rw [← BentPush.coe_squash x, hxs, add_comm]
    simp only [w, BentPush.coe_squash, mul_assoc]
  · rw [Set.disjoint_left]
    rintro y ⟨a, rfl⟩ ⟨b, hb⟩
    exact Set.disjoint_left.1 (hΓd i j hij) (mem_range_self _) ⟨_, hb⟩

end Knot
