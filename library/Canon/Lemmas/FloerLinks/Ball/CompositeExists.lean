/-
Composites of cobordisms of linked balls exist.
-/
import Canon.FoamCategories.Ball.Cobordism
import Canon.Knot.Complement
import Canon.Lemmas.FloerLinks.Ball.CollarCoordinates
import Canon.Lemmas.FloerLinks.Ball.CompositeSurface
import Canon.Lemmas.FloerLinks.Ball.SeamParam
import Canon.Lemmas.FloerLinks.Ball.Straightening
import Canon.Lemmas.FoamCategories.Ball.ShellTwist
import Canon.Lemmas.FoamCategories.Ball.Unframed

/-!
# Composites of cobordisms of linked balls exist

Of two cobordisms in succession the inner one is moved by an isotopy of the middle ball, supported
near its sphere and fixed on it, until its collar continues that of the outer one; then the two
surfaces form a smooth oriented surface, collared at both ends, which is their composite.

## Main results

* `FloerLinks.LinkedBall.isCollaredAlong_image`: a collar carried by an open immersion.
* `FloerLinks.LinkedBall.exists_isComposite_of_collars`: composites straightened along given
  collars, with the smooth collar that two matched collars form.
* `FloerLinks.LinkedBall.exists_isComposite`: **composites exist.**
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module Manifold FoamCat

noncomputable section

namespace FloerLinks.LinkedBall

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A collar is carried by an injective immersion which is open at its sphere and carries the
surface to the part near by of another one. -/
theorem isCollaredAlong_image {V W : Type} [TopologicalSpace V]
    [ChartedSpace (EuclideanHalfSpace 4) V] [IsManifold (𝓡∂ 4) ∞ V] [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] {A bd : Set V} {A' : Set W}
    {n : ℕ} {γ : Fin n → ℝ → V} {s : ℝ} {S : OrientedSurface (𝓡∂ 4) V}
    {S' : OrientedSurface (𝓡∂ 4) W} {ψ : V → W} (h : IsCollaredAlong A bd γ s S)
    (hψ : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ ψ) (hi : Injective ψ)
    (hd : ∀ x, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) ψ x))
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ (γ i)) (hA : ψ '' A ⊆ A')
    (hopen : ∀ x ∈ bd, ∀ M ∈ 𝓝[A] x, ψ '' M ∈ 𝓝[A'] ψ x)
    (hcar : ψ '' S.carrier ⊆ S'.carrier) (hcar' : S'.carrier ∩ ψ '' A ⊆ ψ '' S.carrier)
    (hframes : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) ψ) (tangentMap (𝓡∂ 4) (𝓡∂ 4) ψ) '' S.frames ⊆
      S'.frames) :
    IsCollaredAlong A' (ψ '' bd) (fun i t => ψ (γ i t)) s S' := by
  obtain ⟨ε, c, hε, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  set D : Set (sphere (0 : E4) 1 × ℝ) := univ ×ˢ Ico 0 ε
  have hu : ∀ q ∈ D, UniqueMDiffWithinAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) D q := fun q hq =>
    (uniqueMDiffWithinAt_univ _).prod (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (uniqueDiffOn_Ico 0 ε q.2 hq.2))
  refine ⟨ε, ψ ∘ c, hε, hψ.comp_contMDiffOn h1, fun q hq q' hq' e => h2 hq hq' (hi e),
    fun q hq => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mfderiv_comp_mfderivWithin q ((hψ _).mdifferentiableAt (by simp))
      ((h1 q hq).mdifferentiableWithinAt (by simp)) (hu q hq)]
    exact (hd _).comp (h3 q hq)
  · rw [image_comp, h4]
  · rw [image_comp]
    exact (image_mono h5).trans hA
  · rintro _ ⟨x, hx, rfl⟩
    rw [image_comp]
    exact hopen x hx _ (h6 x hx)
  · rw [image_comp, image_comp]
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨hz, y, hy, rfl⟩
      obtain ⟨y', hy', e⟩ := hcar' ⟨hz, mem_image_of_mem _ (h5 hy)⟩
      obtain rfl := hi e
      obtain ⟨q, ⟨hq, i, t, hit⟩, hqy⟩ := h7.le ⟨hy', hy⟩
      exact ⟨y', ⟨q, ⟨hq, i, t, congrArg ψ hit⟩, hqy⟩, rfl⟩
    · rintro _ ⟨_, ⟨q, ⟨hq, i, t, hit⟩, rfl⟩, rfl⟩
      have hm := h7.ge ⟨q, ⟨hq, i, t, hi hit⟩, rfl⟩
      exact ⟨hcar (mem_image_of_mem _ hm.1), mem_image_of_mem _ hm.2⟩
  · intro p i t e
    have hq : (p, (0 : ℝ)) ∈ D := ⟨mem_univ _, le_rfl, hε⟩
    refine hframes ⟨_, h8 p i t (hi e), ?_⟩
    have e' : c (p, 0) = γ i t := hi e
    rw [Prod.map_apply, Prod.mk.injEq]
    constructor
    · rw [mfderiv_comp_mfderivWithin (p, 0) ((hψ _).mdifferentiableAt (by simp))
        ((h1 _ hq).mdifferentiableWithinAt (by simp)) (hu _ hq), ← e']
      simp only [tangentMap]
      erw [← e']
      exact congrArg (Bundle.TotalSpace.mk _) ((mfderiv (𝓡∂ 4) (𝓡∂ 4) ψ (c (p, 0))).map_smul s _)
    · show _ = (⟨ψ (γ i t), mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (ψ ∘ γ i) t (1 : ℝ)⟩ : TangentBundle (𝓡∂ 4) W)
      rw [mfderiv_comp t ((hψ _).mdifferentiableAt (by simp))
        ((hγ i).mdifferentiableAt (by simp))]
      rfl

variable {X Y Z : BallLink}

/-- The embedding of a cobordism has bijective differentials. -/
theorem bijective_mfderiv_embedding (f : BallCobordism X Y) (x : X.space) :
    Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) f.embedding x) := by
  obtain ⟨A, hA, -⟩ := f.preserves_embedding' x
  have h : ⇑(mfderiv (𝓡∂ 4) (𝓡∂ 4) f.embedding x) = ⇑A := funext fun v => (hA v).symm
  rw [h]
  exact A.bijective

/-- **Straightened composites.**  Whatever collars of the two surfaces at the middle sphere are
given, a diffeomorphism of the middle ball that fixes its sphere and the inner ball straightens
them, and then the union of the two surfaces is a composite.  If the given collars start from the
same points of the sphere, they form one smooth collar of it afterwards. -/
theorem exists_isComposite_of_collars (f : BallCobordism X Y) (g : BallCobordism Y Z) {εf εg : ℝ}
    {cf : sphere (0 : E4) 1 × ℝ → Y.space} {cg : sphere (0 : E4) 1 × ℝ → Z.space} (hεf : 0 < εf)
    (f1 : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ cf (univ ×ˢ Ico 0 εf))
    (f2 : InjOn cf (univ ×ˢ Ico 0 εf))
    (f3 : ∀ q ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Ico 0 εf,
      Bijective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) cf (univ ×ˢ Ico 0 εf) q))
    (f4 : cf '' (univ ×ˢ {0}) = (𝓡∂ 4).boundary Y.space)
    (f7 : f.surface.carrier ∩ cf '' (univ ×ˢ Ico 0 εf) =
      cf '' {q | q ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Ico 0 εf ∧
        ∃ i t, cf (q.1, 0) = Y.link i t})
    (f8 : ∀ p i t, cf (p, 0) = Y.link i t →
      ((⟨Y.link i t, (-1 : ℝ) • mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) cf
          (univ ×ˢ Ico 0 εf) (p, 0) (0, (1 : ℝ))⟩,
        ⟨Y.link i t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (Y.link i) t (1 : ℝ)⟩) :
          TangentBundle (𝓡∂ 4) Y.space × TangentBundle (𝓡∂ 4) Y.space) ∈ f.surface.frames)
    (hεg : 0 < εg)
    (g1 : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ cg (univ ×ˢ Ico 0 εg))
    (g2 : InjOn cg (univ ×ˢ Ico 0 εg))
    (g3 : ∀ q ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Ico 0 εg,
      Bijective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) cg (univ ×ˢ Ico 0 εg) q))
    (g4 : cg '' (univ ×ˢ {0}) = g.embedding '' (𝓡∂ 4).boundary Y.space)
    (g5 : cg '' (univ ×ˢ Ico 0 εg) ⊆ (g.embedding '' (𝓡∂ 4).interior Y.space)ᶜ)
    (g7 : g.surface.carrier ∩ cg '' (univ ×ˢ Ico 0 εg) =
      cg '' {q | q ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Ico 0 εg ∧
        ∃ i t, cg (q.1, 0) = g.embedding (Y.link i t)})
    (g8 : ∀ p i t, cg (p, 0) = g.embedding (Y.link i t) →
      ((⟨g.embedding (Y.link i t), (1 : ℝ) • mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) cg
          (univ ×ˢ Ico 0 εg) (p, 0) (0, (1 : ℝ))⟩,
        ⟨g.embedding (Y.link i t),
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (fun u => g.embedding (Y.link i u)) t (1 : ℝ)⟩) :
          TangentBundle (𝓡∂ 4) Z.space × TangentBundle (𝓡∂ 4) Z.space) ∈ g.surface.frames) :
    ∃ (h : BallCobordism X Z) (φ : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space),
      BallCobordism.IsComposite h f g ∧ (∀ x, h.embedding x = g.embedding (f.embedding x)) ∧
      h.surface.carrier =
        g.surface.carrier ∪ (fun y => g.embedding (φ y)) '' f.surface.carrier ∧
      h.surface.frames = g.surface.frames ∪
        Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) fun y => g.embedding (φ y))
          (tangentMap (𝓡∂ 4) (𝓡∂ 4) fun y => g.embedding (φ y)) '' f.surface.frames ∧
      (∀ y ∈ (𝓡∂ 4).boundary Y.space, φ y = y) ∧ (∀ x, φ (f.embedding x) = f.embedding x) ∧
      ((∀ p, g.embedding (cf (p, 0)) = cg (p, 0)) →
        ∃ δ > 0, ∃ H : sphere (0 : E4) 1 × ℝ → Z.space,
          ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ H (univ ×ˢ Ioo (-δ) δ) ∧
          ∀ p, ∀ τ ∈ Ico 0 δ,
            H (p, -τ) = g.embedding (φ (cf (p, τ))) ∧ H (p, τ) = cg (p, τ)) := by
  obtain ⟨cX⟩ := nonempty_unitCoordinates X
  obtain ⟨cY⟩ := nonempty_unitCoordinates Y
  obtain ⟨cZ⟩ := nonempty_unitCoordinates Z
  have : CompactSpace X.space := cX.compactSpace
  have : CompactSpace Y.space := cY.compactSpace
  -- the embedding of the middle ball in coordinates
  obtain ⟨G₀, hG₀, hG₀e⟩ := exists_contDiff_eqOn_closedBall
    (f := fun x => cZ.toFun (g.embedding (cY.inv x))) (contMDiffOn_iff_contDiffOn.1
      ((cZ.contMDiff.comp g.contMDiff_embedding').comp_contMDiffOn cY.contMDiffOn_inv))
  have hG₀Y : ∀ y, G₀ (cY.toFun y) = cZ.toFun (g.embedding y) := fun y => by
    rw [hG₀e (mem_closedBall_zero_iff.2 (cY.norm_le y))]
    exact congrArg (cZ.toFun ∘ g.embedding) (cY.inv_toFun y)
  have hcZg : ∀ y v, (mfderiv (𝓡∂ 4) (𝓡 4) (cZ.toFun ∘ g.embedding) y v : E4) =
      (mfderiv (𝓡∂ 4) (𝓡 4) cZ.toFun (g.embedding y)
        (mfderiv (𝓡∂ 4) (𝓡∂ 4) g.embedding y v) : E4) := fun y v =>
    DFunLike.congr_fun (mfderiv_comp y ((cZ.contMDiff _).mdifferentiableAt (by simp))
      ((g.contMDiff_embedding' y).mdifferentiableAt (by simp))) v
  obtain ⟨G, hGball, -, hGe, hGs, hGs', hGd⟩ := exists_openPartialHomeomorph_of_compact
    (isCompact_closedBall (0 : E4) 1) isOpen_univ (subset_univ _) hG₀.contDiffOn
    (fun x hx x' hx' h => by
      rw [mem_closedBall_zero_iff] at hx hx'
      rw [← cY.toFun_inv x hx, ← cY.toFun_inv x' hx', hG₀Y, hG₀Y] at h
      rw [← cY.toFun_inv x hx, ← cY.toFun_inv x' hx',
        g.injective_embedding' (cZ.injective h)])
    (fun x hx => by
      rw [← cY.toFun_inv x (mem_closedBall_zero_iff.1 hx)]
      set y := cY.inv x
      have h : mfderiv (𝓡∂ 4) (𝓡 4) (G₀ ∘ cY.toFun) y =
          mfderiv (𝓡∂ 4) (𝓡 4) (cZ.toFun ∘ g.embedding) y := by
        rw [show G₀ ∘ cY.toFun = cZ.toFun ∘ g.embedding from funext hG₀Y]
      rw [mfderiv_comp y ((hG₀.differentiable (by simp) _).mdifferentiableAt)
        ((cY.contMDiff y).mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at h
      have hs : Surjective (fderiv ℝ G₀ (cY.toFun y)) := fun w => by
        obtain ⟨v, hv⟩ :=
          ((cZ.bijective_mfderiv _).comp (bijective_mfderiv_embedding g y)).2 w
        exact ⟨_, (DFunLike.congr_fun h v).trans ((hcZg y v).trans hv)⟩
      exact ⟨LinearMap.injective_iff_surjective.2
        (show Surjective (fderiv ℝ G₀ (cY.toFun y)).toLinearMap from hs), hs⟩)
  have hGY : ∀ y, G (cY.toFun y) = cZ.toFun (g.embedding y) := fun y => by rw [hGe]; exact hG₀Y y
  have hGmem : ∀ y, cY.toFun y ∈ G.source := fun y =>
    hGball (mem_closedBall_zero_iff.2 (cY.norm_le y))
  -- the two collars in coordinates
  obtain ⟨Kf, δf, hδf, hδfε, hδf1, hKfs, hKfd, hKfd', hKfb, hKf, hKfr⟩ :=
    exists_collarCoordinates (σ := -1) (Or.inr rfl) cY.contMDiff cY.injective
      cY.bijective_mfderiv hεf f1 f2 f3
  obtain ⟨Kg, δg, hδg, hδgε, hδg1, hKgs, hKgd, hKgd', hKgb, hKg, hKgr⟩ :=
    exists_collarCoordinates (σ := 1) (Or.inl rfl) cZ.contMDiff cZ.injective
      cZ.bijective_mfderiv hεg g1 g2 g3
  have hKf0 : ∀ p : sphere (0 : E4) 1, Kf p = cY.toFun (cf (p, 0)) := fun p => by
    simpa using (hKf p 0 ⟨le_rfl, hδf⟩).2
  have hKg0 : ∀ p : sphere (0 : E4) 1, Kg p = cZ.toFun (cg (p, 0)) := fun p => by
    simpa using (hKg p 0 ⟨le_rfl, hδg⟩).2
  have hpolar : ∀ x : E4, x ≠ 0 → x = ‖x‖ • (radialDir x : E4) := fun x hx => by
    rw [coe_radialDir hx, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
  have hKfin : ∀ x : E4, x ≠ 0 → ‖x‖ ≤ 1 → 1 - ‖x‖ < δf →
      Kf x = cY.toFun (cf (radialDir x, 1 - ‖x‖)) := fun x hx h1 h2 => by
    have h := (hKf (radialDir x) (1 - ‖x‖) ⟨by linarith, h2⟩).2
    rwa [neg_one_mul, neg_sub, add_sub_cancel, ← hpolar x hx] at h
  have hKgout : ∀ x : E4, x ≠ 0 → 1 ≤ ‖x‖ → ‖x‖ - 1 < δg →
      Kg x = cZ.toFun (cg (radialDir x, ‖x‖ - 1)) := fun x hx h1 h2 => by
    have h := (hKg (radialDir x) (‖x‖ - 1) ⟨by linarith, h2⟩).2
    rwa [one_mul, add_sub_cancel, ← hpolar x hx] at h
  have hband : ∀ δ : ℝ, 0 < δ → ∀ᶠ x in 𝓝ˢ (sphere (0 : E4) 1), x ≠ 0 ∧ |‖x‖ - 1| < δ :=
    fun δ hδ => (isOpen_compl_singleton.inter (isOpen_lt (continuous_norm.sub continuous_const).abs
      continuous_const)).mem_nhdsSet.2 fun x hx =>
        ⟨ne_zero_of_mem_sphere one_ne_zero ⟨x, hx⟩, show |‖x‖ - 1| < δ by
          rw [mem_sphere_zero_iff_norm.1 hx]; simpa using hδ⟩
  have hfS : Kf '' sphere (0 : E4) 1 = sphere (0 : E4) 1 := by
    refine Subset.antisymm ?_ fun u hu => ?_
    · rintro _ ⟨p, hp, rfl⟩
      rw [show p = ((⟨p, hp⟩ : sphere (0 : E4) 1) : E4) from rfl, hKf0]
      exact mem_sphere_zero_iff_norm.2 ((cY.mem_boundary_iff _).1 (f4.le (mem_image_of_mem cf
        (show ((⟨p, hp⟩ : sphere (0 : E4) 1), (0 : ℝ)) ∈
          (univ : Set (sphere (0 : E4) 1)) ×ˢ ({0} : Set ℝ) from ⟨mem_univ _, rfl⟩))))
    · have hu1 := mem_sphere_zero_iff_norm.1 hu
      obtain ⟨q, ⟨-, hq⟩, hqe⟩ := f4.ge ((cY.mem_boundary_iff (cY.inv u)).2 (by
        rw [cY.toFun_inv u hu1.le, hu1]))
      obtain ⟨p, τ⟩ := q
      obtain rfl : τ = 0 := hq
      exact ⟨p, p.2, by rw [hKf0, hqe, cY.toFun_inv u hu1.le]⟩
  have hgS : Kg '' sphere (0 : E4) 1 = G '' sphere (0 : E4) 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨y, hy, hye⟩ :=
        g4.le ⟨((⟨p, hp⟩ : sphere (0 : E4) 1), (0 : ℝ)), ⟨mem_univ _, rfl⟩, rfl⟩
      refine ⟨cY.toFun y, mem_sphere_zero_iff_norm.2 ((cY.mem_boundary_iff y).1 hy), ?_⟩
      rw [hGY, hye]
      exact (hKg0 ⟨p, hp⟩).symm
    · rintro _ ⟨u, hu, rfl⟩
      have hu1 := mem_sphere_zero_iff_norm.1 hu
      obtain ⟨⟨p, τ⟩, ⟨-, hq⟩, hqe⟩ := g4.ge ⟨cY.inv u, (cY.mem_boundary_iff (cY.inv u)).2 (by
        rw [cY.toFun_inv u hu1.le, hu1]), rfl⟩
      obtain rfl : τ = 0 := hq
      exact ⟨p, p.2, by rw [hKg0, hqe, ← hGY, cY.toFun_inv u hu1.le]⟩
  have hfin : ∀ᶠ x in 𝓝ˢ (sphere (0 : E4) 1), ‖x‖ ≤ 1 → ‖Kf x‖ ≤ 1 := by
    filter_upwards [hband δf hδf] with x hx h1
    rw [hKfin x hx.1 h1 (by linarith [(abs_lt.1 hx.2).1])]
    exact cY.norm_le _
  have hgout : ∀ᶠ x in 𝓝ˢ (sphere (0 : E4) 1), 1 ≤ ‖x‖ → Kg x ∉ G '' ball (0 : E4) 1 := by
    filter_upwards [hband δg hδg] with x hx h1
    rw [hKgout x hx.1 h1 (abs_lt.1 hx.2).2]
    rintro ⟨u, hu, hue⟩
    have hu1 := mem_ball_zero_iff.1 hu
    rw [← cY.toFun_inv u hu1.le, hGY] at hue
    refine g5 ⟨_, ⟨mem_univ _, by linarith, by linarith [(abs_lt.1 hx.2).2]⟩, rfl⟩
      ⟨cY.inv u, cY.mem_interior_of_norm_lt ?_, cZ.injective hue⟩
    rwa [cY.toFun_inv u hu1.le]
  -- a radius beyond the inner ball, and the straightening
  obtain ⟨r, hr, hfr⟩ : ∃ r < (1 : ℝ), ∀ x, ‖cY.toFun (f.embedding x)‖ < r := by
    obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn (s := (univ : Set X.space))
      ⟨cX.inv 0, mem_univ _⟩
      ((cY.contMDiff.comp f.contMDiff_embedding').continuous.norm.continuousOn)
    have h := cY.norm_lt_of_mem_interior (f.range_subset_interior' (mem_range_self x₀))
    refine ⟨(‖cY.toFun (f.embedding x₀)‖ + 1) / 2, by linarith, fun x => ?_⟩
    linarith [show ‖cY.toFun (f.embedding x)‖ ≤ ‖cY.toFun (f.embedding x₀)‖ from
      hx₀ (mem_univ x)]
  obtain ⟨Θ, s, hΘ, hΘfix, hΘball, hsbij, hsval, hgerm⟩ := exists_straightening hGball hGs hGs'
    hKfs hKfd hKfd' hfS hfin hKgs hKgd hKgd' hgS hgout hr
  obtain ⟨Θ', hΘ', hΘinv⟩ := hΘ.exists_inverse
  have hΘ'ball : ∀ t x, ‖Θ' t x‖ ≤ 1 ↔ ‖x‖ ≤ 1 := fun t x => by
    rw [← hΘball t (Θ' t x), (hΘinv t x).2]
  -- the isotopy of the middle ball
  have hsm : ∀ {Θ : ℝ → E4 → E4}, ContDiff ℝ ∞ (uncurry Θ) → (∀ t x, ‖Θ t x‖ ≤ 1 ↔ ‖x‖ ≤ 1) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞
        fun q : ℝ × Y.space => cY.inv (Θ q.1 (cY.toFun q.2)) := fun {Θ} hΘs hΘb =>
    cY.contMDiffOn_inv.comp_contMDiff (hΘs.contMDiff.comp
      (contMDiff_fst.prodMk_space (cY.contMDiff.comp contMDiff_snd)))
      fun q => mem_closedBall_zero_iff.2 ((hΘb _ _).2 (cY.norm_le _))
  let φ : ℝ → Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space := fun t =>
    { toFun := fun y => cY.inv (Θ t (cY.toFun y))
      invFun := fun y => cY.inv (Θ' t (cY.toFun y))
      left_inv := fun y => by
        simp only [cY.toFun_inv _ ((hΘball t _).2 (cY.norm_le y)), (hΘinv t _).1, cY.inv_toFun]
      right_inv := fun y => by
        simp only [cY.toFun_inv _ ((hΘ'ball t _).2 (cY.norm_le y)), (hΘinv t _).2, cY.inv_toFun]
      contMDiff_toFun := (hsm hΘ.1 hΘball).comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := (hsm hΘ'.1 hΘ'ball).comp (contMDiff_const.prodMk contMDiff_id) }
  have hφY : ∀ t y, cY.toFun (φ t y) = Θ t (cY.toFun y) := fun t y =>
    cY.toFun_inv _ ((hΘball t _).2 (cY.norm_le y))
  have hφU : ∀ t y, ‖cY.toFun y‖ < r → φ t y = y := fun t y hy =>
    cY.injective (by rw [hφY, hΘ.eq_of_notMem t fun h => hy.not_gt h.1])
  have hφbd : ∀ t, ∀ y ∈ (𝓡∂ 4).boundary Y.space, φ t y = y := fun t y hy =>
    cY.injective (by
      rw [hφY, hΘfix t _ (mem_sphere_zero_iff_norm.2 ((cY.mem_boundary_iff y).1 hy))])
  have hφf : ∀ x, φ 1 (f.embedding x) = f.embedding x := fun x => hφU 1 _ (hfr x)
  set ψ : Y.space → Z.space := fun y => g.embedding (φ 1 y) with hψdef
  have hψs : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ ψ := g.contMDiff_embedding'.comp (φ 1).contMDiff
  have hψi : Injective ψ := g.injective_embedding'.comp (φ 1).injective
  have hψd : ∀ y, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) ψ y) := fun y => by
    rw [show ψ = g.embedding ∘ φ 1 from rfl, mfderiv_comp y
      ((g.contMDiff_embedding' _).mdifferentiableAt (by simp))
      (((φ 1).contMDiff y).mdifferentiableAt (by simp))]
    exact (bijective_mfderiv_embedding g _).comp
      ((φ 1).mfderivToContinuousLinearEquiv (by simp) y).bijective
  have hψf : ∀ x, ψ (f.embedding x) = g.embedding (f.embedding x) := fun x => by
    show g.embedding _ = _
    rw [hφf]
  have hψbd : ∀ y ∈ (𝓡∂ 4).boundary Y.space, ψ y = g.embedding y := fun y hy => by
    show g.embedding _ = _
    rw [hφbd 1 y hy]
  set Γ' : E4 → E4 := fun u => G (Θ 1 u) with hΓ'
  have hψc : ∀ y, cZ.toFun (ψ y) = Γ' (cY.toFun y) := fun y => by
    rw [hψdef, hΓ']
    simp only [← hGY, hφY]
  have hΘG : ∀ y, Θ 1 (cY.toFun y) ∈ G.source := fun y =>
    hGball (mem_closedBall_zero_iff.2 ((hΘball 1 _).2 (cY.norm_le y)))
  have hΓ's : ∀ u, Θ 1 u ∈ G.source → ContDiffAt ℝ ∞ Γ' u ∧ Bijective (fderiv ℝ Γ' u) := by
    intro u hu
    have h1 := hGs.contDiffAt (G.open_source.mem_nhds hu)
    have h2 := (hΘ.contDiff 1).contDiffAt (x := u)
    refine ⟨h1.comp u h2, ?_⟩
    rw [show Γ' = G ∘ Θ 1 from rfl, fderiv_comp u (h1.differentiableAt (by simp))
      (h2.differentiableAt (by simp))]
    exact (hGe ▸ hGd _ hu : Bijective (fderiv ℝ G (Θ 1 u))).comp (hΘ.bijective_fderiv 1 u)
  have hdψ : ∀ y v, (mfderiv (𝓡∂ 4) (𝓡 4) cZ.toFun (ψ y) (mfderiv (𝓡∂ 4) (𝓡∂ 4) ψ y v) : E4) =
      fderiv ℝ Γ' (cY.toFun y) (mfderiv (𝓡∂ 4) (𝓡 4) cY.toFun y v) := by
    intro y v
    have h : (mfderiv (𝓡∂ 4) (𝓡 4) (cZ.toFun ∘ ψ) y v : E4) =
        mfderiv (𝓡∂ 4) (𝓡 4) (Γ' ∘ cY.toFun) y v := by
      rw [show cZ.toFun ∘ ψ = Γ' ∘ cY.toFun from funext hψc]
    rw [mfderiv_comp y ((cZ.contMDiff _).mdifferentiableAt (by simp))
      ((hψs y).mdifferentiableAt (by simp)), mfderiv_comp y
      (((hΓ's _ (hΘG y)).1.differentiableAt (by simp)).mdifferentiableAt)
      ((cY.contMDiff y).mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at h
    exact h
  -- common points of the two surfaces
  have hregion : ∀ y, ψ y ∈ (g.embedding '' (𝓡∂ 4).interior Y.space)ᶜ →
      y ∈ (𝓡∂ 4).boundary Y.space := by
    intro y hy
    have hb : φ 1 y ∈ (𝓡∂ 4).boundary Y.space := by
      rw [← ModelWithCorners.compl_interior]
      exact fun h => hy (mem_image_of_mem _ h)
    exact (φ 1).injective (hφbd 1 _ hb) ▸ hb
  have hYlink : ∀ i t, Y.link i t ∈ (𝓡∂ 4).boundary Y.space := fun i t =>
    Y.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hYf : ∀ i t, Y.link i t ∈ f.surface.carrier := fun i t => by
    obtain ⟨T, _, _, _, _, _, o, ι, -, -, -, hc, hb, -⟩ := f.surface.exists_parametrization'
    have h : Y.link i t ∈ f.surface.boundary := by
      rw [f.boundary_eq']
      exact Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩)
    rw [hb] at h
    exact hc ▸ image_subset_range _ _ h
  have hbd_car : ∀ {W : BallLink} (S : OrientedSurface (𝓡∂ 4) W.space), S.boundary ⊆ S.carrier :=
    fun {W} S => by
      obtain ⟨T, _, _, _, _, _, o, ι, -, -, -, hc, hb, -⟩ := S.exists_parametrization'
      rw [hc, hb]
      exact image_subset_range _ _
  have hboth : ∀ y ∈ f.surface.carrier, ψ y ∈ g.surface.carrier → ∃ i t, y = Y.link i t := by
    intro y hy hyg
    obtain ⟨⟨p, τ⟩, ⟨-, hτ⟩, rfl⟩ := f4.ge (hregion y (g.surface_subset' hyg))
    obtain rfl : τ = 0 := hτ
    obtain ⟨q, ⟨hq, i, t, hit⟩, hqe⟩ := f7.le ⟨hy, _, ⟨mem_univ _, le_rfl, hεf⟩, rfl⟩
    obtain rfl := f2 hq ⟨mem_univ _, le_rfl, hεf⟩ hqe
    exact ⟨i, t, hit⟩
  -- the link seen from the inner collar
  have hℓ : ∀ i t, cY.toFun (Y.link i t) ∈ Kf '' sphere (0 : E4) 1 := fun i t => by
    rw [hfS, mem_sphere_zero_iff_norm]
    exact (cY.mem_boundary_iff _).1 (hYlink i t)
  have hpf : ∀ i t, Kf.symm (cY.toFun (Y.link i t)) ∈ sphere (0 : E4) 1 ∧
      Kf (Kf.symm (cY.toFun (Y.link i t))) = cY.toFun (Y.link i t) := fun i t => by
    obtain ⟨p, hp, e⟩ := hℓ i t
    rw [← e, Kf.left_inv (hKfs hp)]
    exact ⟨hp, rfl⟩
  have hpfs : ∀ i, ContDiff ℝ ∞ fun t => Kf.symm (cY.toFun (Y.link i t)) := fun i =>
    contMDiff_iff_contDiff.1 (hKfd'.contMDiffOn.comp_contMDiff
      (cY.contMDiff.comp (Y.link.contMDiff i)) fun t => by
        rw [← (hpf i t).2]
        exact Kf.map_source (hKfs (hpf i t).1))
  have hvel : ∀ i t, fderiv ℝ Kf (Kf.symm (cY.toFun (Y.link i t)))
      (deriv (fun t => Kf.symm (cY.toFun (Y.link i t))) t) =
        (mfderiv (𝓡∂ 4) (𝓡 4) cY.toFun (Y.link i t)
          (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (Y.link i) t (1 : ℝ)) : E4) := by
    intro i t
    have h1 := ((hKfd.contDiffAt (Kf.open_source.mem_nhds (hKfs (hpf i t).1))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t ((hpfs i).differentiable (by simp) t).hasDerivAt
    rw [show (Kf ∘ fun t => Kf.symm (cY.toFun (Y.link i t))) = cY.toFun ∘ Y.link i from
      funext fun u => (hpf i u).2] at h1
    have h2 := ((cY.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      (((Y.link.contMDiff i) t).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := DFunLike.congr_fun (h2.mfderiv.symm.trans h1.hasFDerivAt.hasMFDerivAt.mfderiv)
      (1 : ℝ)
    exact (h3.trans (one_smul ℝ _)).symm
  let L : Knot.Link 𝓘(ℝ, E4) E4 Y.numComponents :=
    { toFun := fun i t => Kf.symm (cY.toFun (Y.link i t))
      contMDiff' := fun i => contMDiff_iff_contDiff.2 (hpfs i)
      periodic' := fun i t => by
        show Kf.symm (cY.toFun (Y.link i (t + 2 * Real.pi))) = _
        rw [Y.link.periodic i t]
      mfderiv_ne_zero' := fun i t h => by
        refine Y.link.mfderiv_ne_zero i t ?_
        have h0 : deriv (fun t => Kf.symm (cY.toFun (Y.link i t))) t = 0 := by
          have h' := DFunLike.congr_fun h (1 : ℝ)
          rw [mfderiv_eq_fderiv] at h'
          exact h'
        have h1 := hvel i t
        rw [h0, map_zero] at h1
        refine ContinuousLinearMap.ext_ring ((cY.bijective_mfderiv _).1 ?_)
        exact h1.symm.trans (map_zero _).symm
      injective' := fun i j u v h => Y.link.injective (cY.injective (by
        rw [← (hpf i u).2, ← (hpf j v).2, h])) }
  have hLsph : ∀ i t, ‖L i t‖ = 1 := fun i t => mem_sphere_zero_iff_norm.1 (hpf i t).1
  have hLiff : ∀ p : sphere (0 : E4) 1,
      (p : E4) ∈ L.carrier ↔ ∃ i t, Kf p = cY.toFun (Y.link i t) := fun p => by
    refine ⟨fun h => ?_, fun ⟨i, t, h⟩ => mem_iUnion.2 ⟨i, t, ?_⟩⟩
    · obtain ⟨i, t, h⟩ := mem_iUnion.1 h
      exact ⟨i, t, by rw [← h]; exact (hpf i t).2⟩
    · show Kf.symm (cY.toFun (Y.link i t)) = p
      rw [← h, Kf.left_inv (hKfs p.2)]
  -- the seam coordinates
  set WΓ := Kf.source ∩ Kf ⁻¹' (Θ 1 ⁻¹' G.source) with hWΓ
  have hWΓo : IsOpen WΓ :=
    Kf.isOpen_inter_preimage (G.open_source.preimage (hΘ.contDiff 1).continuous)
  have hΓd : ∀ x ∈ WΓ, ContDiffAt ℝ ∞ (Γ' ∘ Kf) x ∧ Bijective (fderiv ℝ (Γ' ∘ Kf) x) ∧
      ∀ v, fderiv ℝ (Γ' ∘ Kf) x v = fderiv ℝ Γ' (Kf x) (fderiv ℝ Kf x v) := fun x hx => by
    have h1 := (hΓ's _ hx.2).1
    have h2 := hKfd.contDiffAt (Kf.open_source.mem_nhds hx.1)
    have h3 := fderiv_comp x (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp))
    refine ⟨h1.comp x h2, ?_, fun v => DFunLike.congr_fun h3 v⟩
    rw [h3]
    exact (hΓ's _ hx.2).2.comp (hKfb x hx.1)
  have hΓsph : ∀ p ∈ sphere (0 : E4) 1, p ∈ WΓ ∧ (Γ' ∘ Kf) p = G (Kf p) := fun p hp => by
    have hK : Kf p ∈ sphere (0 : E4) 1 := hfS ▸ mem_image_of_mem _ hp
    have he : Θ 1 (Kf p) = Kf p := hΘfix 1 _ hK
    exact ⟨⟨hKfs hp, show Θ 1 (Kf p) ∈ G.source by
      rw [he]; exact hGball (sphere_subset_closedBall hK)⟩, congrArg G he⟩
  obtain ⟨Γ₀, hΓ₀sph, hΓ₀W, hΓ₀e, hΓ₀s, -, hΓ₀d⟩ := exists_openPartialHomeomorph_of_compact
    (isCompact_sphere (0 : E4) 1) hWΓo (fun p hp => (hΓsph p hp).1)
    (fun x hx => (hΓd x hx).1.contDiffWithinAt)
    (fun p hp q hq h => by
      rw [(hΓsph p hp).2, (hΓsph q hq).2] at h
      have hK : ∀ p ∈ sphere (0 : E4) 1, Kf p ∈ G.source := fun p hp =>
        hGball (sphere_subset_closedBall (hfS ▸ mem_image_of_mem _ hp))
      exact Kf.injOn (hKfs hp) (hKfs hq) (G.injOn (hK p hp) (hK q hq) h))
    fun p hp => (hΓd p (hΓsph p hp).1).2.1
  obtain ⟨Ω, hΩo, hΩsph, hΩ⟩ := eventually_nhdsSet_iff_exists.1
    (hgerm.and (hband (min δf δg) (lt_min hδf hδg)))
  set Γ := Γ₀.restrOpen Ω hΩo with hΓdef
  have hΓcoe : ∀ x, Γ x = Γ' (Kf x) := fun x => congrFun hΓ₀e x
  have hΓsrc : ∀ {x}, x ∈ Γ.source → x ∈ Ω ∧ x ∈ WΓ ∧ x ≠ 0 ∧ |‖x‖ - 1| < min δf δg :=
    fun {x} hx => ⟨hx.2, hΓ₀W hx.1, (hΩ x hx.2).2⟩
  have hΓmem : ∀ p ∈ sphere (0 : E4) 1, p ∈ Γ.source := fun p hp => ⟨hΓ₀sph hp, hΩsph hp⟩
  -- a point of the coordinates on either side
  have hinside : ∀ x ∈ Γ.source, ‖x‖ ≤ 1 → 1 - ‖x‖ ∈ Ico 0 δf ∧
      Γ x = cZ.toFun (ψ (cf (radialDir x, 1 - ‖x‖))) := fun x hx h1 => by
    obtain ⟨-, -, hx0, hb⟩ := hΓsrc hx
    have h2 : 1 - ‖x‖ < δf := by linarith [(abs_lt.1 hb).1, min_le_left δf δg]
    exact ⟨⟨by linarith, h2⟩, by rw [hΓcoe, hψc, hKfin x hx0 h1 h2]⟩
  have hrad : ∀ x : E4, x ≠ 0 → radialExtension s x = ‖x‖ • s (radialDir x : E4) := fun x hx => by
    rw [radialExtension, coe_radialDir hx]
  have houtside : ∀ x ∈ Γ.source, 1 ≤ ‖x‖ → ∃ p : sphere (0 : E4) 1,
      (p : E4) = s (radialDir x : E4) ∧ ‖x‖ - 1 ∈ Ico 0 δg ∧
      Γ x = cZ.toFun (cg (p, ‖x‖ - 1)) := fun x hx h1 => by
    obtain ⟨hxΩ, -, hx0, hb⟩ := hΓsrc hx
    have h2 : ‖x‖ - 1 < δg := by linarith [(abs_lt.1 hb).2, min_le_right δf δg]
    refine ⟨⟨_, hsbij.mapsTo (radialDir x).2⟩, rfl, ⟨by linarith, h2⟩, ?_⟩
    rw [hΓcoe]
    show G (Θ 1 (Kf x)) = _
    rw [(hΩ x hxΩ).1.2.2.2.2.2, hrad x hx0]
    have h := (hKg ⟨_, hsbij.mapsTo (radialDir x).2⟩ (‖x‖ - 1) ⟨by linarith, h2⟩).2
    rwa [one_mul, add_sub_cancel] at h
  -- the two surfaces
  set B := f.surface.mapImmersion ψ hψs hψi fun y => (hψd y).1 with hB
  have hBc : B.carrier = ψ '' f.surface.carrier := rfl
  obtain ⟨Sf, _, _, _, _, _, of, ιf, hιf, hιfi, hιfd, hSfc, -, hSff⟩ := B.exists_parametrization'
  obtain ⟨Sg, _, _, _, _, _, og, ιg, hιg, hιgi, hιgd, hSgc, -, hSgf⟩ :=
    g.surface.exists_parametrization'
  have hcgmem : ∀ p τ, τ ∈ Ico 0 δg →
      cg (p, τ) ∈ (g.embedding '' (𝓡∂ 4).interior Y.space)ᶜ := fun p τ hτ =>
    g5 ⟨_, ⟨mem_univ _, hτ.1, hτ.2.trans_le hδgε⟩, rfl⟩
  have hf : ∀ x ∈ Γ.source, Γ x ∈ range (cZ.toFun ∘ ιf) ↔
      ‖x‖ ≤ 1 ∧ ‖x‖⁻¹ • x ∈ L.carrier := by
    intro x hx
    obtain ⟨-, -, hx0, -⟩ := hΓsrc hx
    rw [range_comp, ← hSfc, hBc, ← coe_radialDir hx0]
    rcases le_or_gt ‖x‖ 1 with h1 | h1
    · obtain ⟨hτ, he⟩ := hinside x hx h1
      have hqD : (radialDir x, 1 - ‖x‖) ∈
          (univ : Set (sphere (0 : E4) 1)) ×ˢ Ico 0 εf := ⟨mem_univ _, hτ.1, hτ.2.trans_le hδfε⟩
      rw [he, cZ.injective.mem_set_image, hψi.mem_set_image, hLiff, hKf0]
      refine ⟨fun h => ⟨h1, ?_⟩, fun ⟨_, i, t, h⟩ => ?_⟩
      · obtain ⟨q, ⟨hq, i, t, hit⟩, hqe⟩ := f7.le ⟨h, _, hqD, rfl⟩
        obtain rfl := f2 hq hqD hqe
        exact ⟨i, t, congrArg cY.toFun hit⟩
      · exact (f7.ge ⟨_, ⟨hqD, i, t, cY.injective h⟩, rfl⟩).1
    · refine iff_of_false ?_ fun h => h1.not_ge h.1
      rintro ⟨_, ⟨y, -, rfl⟩, hye⟩
      obtain ⟨p, -, hτ, he⟩ := houtside x hx h1.le
      have hy := cZ.injective (hye.trans he)
      have hb := hregion y (hy ▸ hcgmem p _ hτ)
      rw [hψbd y hb] at hy
      obtain ⟨⟨p', τ'⟩, ⟨-, hτ'⟩, hpe⟩ := g4.ge ⟨y, hb, rfl⟩
      obtain rfl : τ' = 0 := hτ'
      have h0 := congrArg Prod.snd (g2 ⟨mem_univ _, le_rfl, hεg⟩
        ⟨mem_univ _, hτ.1, hτ.2.trans_le hδgε⟩ (hpe.trans hy))
      simp only at h0
      linarith
  have hg : ∀ x ∈ Γ.source, Γ x ∈ range (cZ.toFun ∘ ιg) ↔
      1 ≤ ‖x‖ ∧ ‖x‖⁻¹ • x ∈ L.carrier := by
    intro x hx
    obtain ⟨-, -, hx0, -⟩ := hΓsrc hx
    rw [range_comp, ← hSgc, ← coe_radialDir hx0]
    rcases le_or_gt 1 ‖x‖ with h1 | h1
    · obtain ⟨p, hp, hτ, he⟩ := houtside x hx h1
      have hqD : (p, ‖x‖ - 1) ∈
          (univ : Set (sphere (0 : E4) 1)) ×ˢ Ico 0 εg := ⟨mem_univ _, hτ.1, hτ.2.trans_le hδgε⟩
      have hkey : ∀ i t, cg (p, 0) = g.embedding (Y.link i t) ↔
          Kf (radialDir x : E4) = cY.toFun (Y.link i t) := fun i t => by
        have hK : Kf (radialDir x : E4) ∈ G.source :=
          hGball (sphere_subset_closedBall (hfS.le (mem_image_of_mem _ (radialDir x).2)))
        rw [← cZ.injective.eq_iff, ← hGY, ← hKg0, hp, hsval _ (radialDir x).2]
        exact G.injOn.eq_iff hK (hGmem _)
      rw [he, cZ.injective.mem_set_image, hLiff]
      refine ⟨fun h => ⟨h1, ?_⟩, fun ⟨_, i, t, h⟩ => ?_⟩
      · obtain ⟨q, ⟨hq, i, t, hit⟩, hqe⟩ := g7.le ⟨h, _, hqD, rfl⟩
        obtain rfl := g2 hq hqD hqe
        exact ⟨i, t, (hkey i t).1 hit⟩
      · exact (g7.ge ⟨_, ⟨hqD, i, t, (hkey i t).2 h⟩, rfl⟩).1
    · refine iff_of_false ?_ fun h => h1.not_ge h.1
      rintro ⟨z, hz, hze⟩
      obtain ⟨hτ, he⟩ := hinside x hx h1.le
      obtain rfl := cZ.injective (hze.trans he)
      obtain ⟨⟨p', τ'⟩, ⟨-, hτ'⟩, hpe⟩ := f4.ge (hregion _ (g.surface_subset' hz))
      obtain rfl : τ' = 0 := hτ'
      have h0 := congrArg Prod.snd (f2 ⟨mem_univ _, le_rfl, hεf⟩
        ⟨mem_univ _, hτ.1, hτ.2.trans_le hδfε⟩ hpe)
      simp only at h0
      linarith
  -- the union
  set C : Set Z.space :=
    Z.link.carrier ∪ (fun x => g.embedding (f.embedding x)) '' X.link.carrier with hCdef
  have hgf : (fun x => g.embedding (f.embedding x)) '' X.link.carrier ⊆ ψ '' f.surface.carrier := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨f.embedding x, hbd_car f.surface ?_, hψf x⟩
    rw [f.boundary_eq']
    exact Or.inr (mem_image_of_mem _ hx)
  have hZg : Z.link.carrier ⊆ g.surface.carrier := fun z hz =>
    hbd_car g.surface (by rw [g.boundary_eq']; exact Or.inl hz)
  have hCsub : C ⊆ g.surface.carrier ∪ B.carrier := union_subset_union hZg hgf
  obtain ⟨S, hSc, hSb, hSf⟩ := cZ.exists_union g.surface B (C := C) hCsub
    (fun z hz hzB => by
      rw [g.boundary_eq']
      refine ⟨fun h => h.elim Or.inl fun h' => absurd (hgf h') hzB, fun h => h.elim Or.inl ?_⟩
      rintro ⟨y, hy, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      exact absurd ⟨_, hYf i t, hψbd _ (hYlink i t)⟩ hzB)
    (fun z hz hzg => by
      show z ∈ C ↔ z ∈ ψ '' f.surface.boundary
      rw [f.boundary_eq', image_union, image_image]
      refine ⟨fun h => h.elim (fun h' => absurd (hZg h') hzg) fun h' => Or.inr ?_,
        fun h => h.elim ?_ fun h' => Or.inr ?_⟩
      · rwa [image_congr fun x _ => hψf x]
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
        refine absurd (hbd_car g.surface ?_) hzg
        rw [g.boundary_eq', hψbd _ (hYlink i t)]
        exact Or.inr (mem_image_of_mem _ hy)
      · rwa [image_congr fun x _ => hψf x] at h')
    (fun z hzg hzB => by
      obtain ⟨y, hy, rfl⟩ := hzB
      obtain ⟨i, t, rfl⟩ := hboth y hy hzg
      set p : sphere (0 : E4) 1 := ⟨_, (hpf i t).1⟩ with hp
      have hpK : Kf (p : E4) = cY.toFun (Y.link i t) := (hpf i t).2
      have hpW := (hΓsph p p.2).1
      have hΓp : Γ (p : E4) = cZ.toFun (ψ (Y.link i t)) := by rw [hΓcoe, hpK, hψc]
      have hDΓ : ∀ v, fderiv ℝ Γ p v = fderiv ℝ Γ' (Kf p) (fderiv ℝ Kf p v) := fun v => by
        rw [show (Γ : E4 → E4) = Γ' ∘ Kf from funext hΓcoe]
        exact (hΓd p hpW).2.2 v
      have hcf : cf (p, 0) = Y.link i t := cY.injective ((hKf0 p).symm.trans hpK)
      have hvel' : fderiv ℝ Γ p (deriv (L i) t) =
          (mfderiv (𝓡∂ 4) (𝓡 4) cZ.toFun (ψ (Y.link i t))
            (mfderiv (𝓡∂ 4) (𝓡∂ 4) ψ (Y.link i t)
              (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (Y.link i) t (1 : ℝ))) : E4) := by
        rw [hdψ, hDΓ, hpK]
        exact congrArg _ (hvel i t)
      have hfp : (Γ (L i t), fderiv ℝ Γ (L i t) (L i t),
          fderiv ℝ Γ (L i t) (deriv (L i) t)) ∈ positivePairs of (cZ.toFun ∘ ιf) := by
        rw [← cZ.image_coordPair of hιf, ← hSff]
        refine ⟨_, ⟨_, f8 p i t hcf, rfl⟩, Prod.ext hΓp.symm (Prod.ext ?_ ?_)⟩
        · show (mfderiv (𝓡∂ 4) (𝓡 4) cZ.toFun (ψ (Y.link i t))
            (mfderiv (𝓡∂ 4) (𝓡∂ 4) ψ (Y.link i t) ((-1 : ℝ) • mfderivWithin
              ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) cf (univ ×ˢ Ico 0 εf) (p, 0) (0, (1 : ℝ)))) : E4) =
              fderiv ℝ Γ p p
          have h := congrArg Neg.neg (hKfr p)
          rw [neg_one_smul, map_neg, neg_neg, hcf] at h
          refine ((hdψ (Y.link i t) _).trans ?_).trans (hDΓ p).symm
          rw [hpK]
          refine congrArg _ ?_
          rw [h]
          erw [map_smul]
          exact neg_one_smul ℝ _
        · exact hvel'.symm
      have hgp : (Γ (L i t), fderiv ℝ Γ (L i t) (L i t),
          fderiv ℝ Γ (L i t) (deriv (L i) t)) ∈ positivePairs og (cZ.toFun ∘ ιg) := by
        rw [← cZ.image_coordPair og hιg, ← hSgf]
        set q : sphere (0 : E4) 1 := ⟨s p, hsbij.mapsTo p.2⟩ with hq
        have hzg' : ψ (Y.link i t) = g.embedding (Y.link i t) := hψbd _ (hYlink i t)
        have hcg : cg (q, 0) = g.embedding (Y.link i t) := cZ.injective (by
          rw [← hKg0, hq, ← hzg', hψc, ← hpK]
          exact (hsval p p.2).trans (hΓsph p p.2).2.symm)
        refine ⟨_, g8 q i t hcg, Prod.ext (hΓp.trans (congrArg cZ.toFun hzg')).symm
          (Prod.ext ?_ ?_)⟩
        · show (mfderiv (𝓡∂ 4) (𝓡 4) cZ.toFun (g.embedding (Y.link i t)) ((1 : ℝ) • mfderivWithin
            ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) cg (univ ×ˢ Ico 0 εg) (q, 0) (0, (1 : ℝ))) : E4) =
              fderiv ℝ Γ p p
          have hN : DifferentiableAt ℝ (radialExtension s) p :=
            (hΩ p (hΓmem p p.2).2).1.2.2.2.1.differentiableAt (by simp)
          have hsp : radialExtension s p = q := by
            rw [radialExtension_of_norm_eq_one s (mem_sphere_zero_iff_norm.1 p.2)]
          have hKgd1 : DifferentiableAt ℝ Kg (radialExtension s p) := by
            rw [hsp]
            exact (hKgd.contDiffAt (Kg.open_source.mem_nhds (hKgs q.2))).differentiableAt (by simp)
          have hev : (Γ : E4 → E4) =ᶠ[𝓝 (p : E4)] Kg ∘ radialExtension s := by
            filter_upwards [Γ.open_source.mem_nhds (hΓmem p p.2)] with x hx
            rw [hΓcoe]
            exact (hΩ x hx.2).1.2.2.2.2.2
          have h := hKgr q
          rw [one_smul, hcg] at h
          rw [hev.fderiv_eq, fderiv_comp _ hKgd1 hN, ContinuousLinearMap.comp_apply,
            fderiv_radialExtension_self hN, hsp, h, one_smul]
          rfl
        · refine Eq.trans ?_ hvel'.symm
          show (mfderiv (𝓡∂ 4) (𝓡 4) cZ.toFun (g.embedding (Y.link i t))
            (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 4) (fun u => g.embedding (Y.link i u)) t (1 : ℝ)) : E4) = _
          rw [show (fun u => g.embedding (Y.link i u)) = ψ ∘ Y.link i from
            funext fun u => (hψbd _ (hYlink i u)).symm, mfderiv_comp t
            ((hψs _).mdifferentiableAt (by simp))
            ((Y.link.contMDiff i t).mdifferentiableAt (by simp)), hzg']
          rfl
      have hclosed : IsClosed (cZ.toFun '' C) := by
        refine (IsCompact.image ?_ cZ.contMDiff.continuous).isClosed
        exact (Knot.Link.isCompact_carrier _).union ((Knot.Link.isCompact_carrier _).image
          (g.contMDiff_embedding'.continuous.comp f.contMDiff_embedding'.continuous))
      have hnC : Γ (L i t) ∉ cZ.toFun '' C := by
        rw [show L i t = (p : E4) from rfl, hΓp, cZ.injective.mem_set_image, hψbd _ (hYlink i t)]
        rintro (h | ⟨x, -, hx⟩)
        · have h1 := Z.link_subset_boundary' h
          rw [← ModelWithCorners.compl_interior] at h1
          exact h1 (g.range_subset_interior' (mem_range_self _))
        · have h1 := hYlink i t
          rw [← g.injective_embedding' hx, ← ModelWithCorners.compl_interior] at h1
          exact h1 (f.range_subset_interior' (mem_range_self _))
      obtain ⟨D, e, q₀, hq₀, hq₀0, he, hpar⟩ := exists_param_seam hLsph
        (hΓ₀s.mono inter_subset_left : ContDiffOn ℝ ∞ Γ Γ.source)
        (fun x hx => by
          rw [show (Γ : E4 → E4) = Γ' ∘ Kf from funext hΓcoe]
          exact (hΓd x (hΓsrc hx).2.1).2.1.1)
        (fun h => (hΓsrc h).2.2.1 rfl) of (cZ.contMDiff.comp hιf) (cZ.injective.comp hιfi)
        (cZ.injective_mfderiv_comp hιf hιfd) og (cZ.contMDiff.comp hιg)
        (cZ.injective.comp hιgi) (cZ.injective_mfderiv_comp hιg hιgd) hf hg hclosed i t
        (hΓmem p p.2) hnC hfp hgp
      refine ⟨D, e, q₀, hq₀, hq₀0, he.trans hΓp, ?_⟩
      rw [range_comp, range_comp, ← hSfc, ← hSgc, ← cZ.image_coordPair of hιf,
        ← cZ.image_coordPair og hιg, ← hSff, ← hSgf] at hpar
      rw [union_comm, union_comm (cZ.pairs g.surface)]
      exact hpar)
  -- the composite
  have hAsub : (g.embedding '' (𝓡∂ 4).interior Y.space)ᶜ ⊆
      ((fun x => g.embedding (f.embedding x)) '' (𝓡∂ 4).interior X.space)ᶜ := by
    refine compl_subset_compl.2 ?_
    rintro _ ⟨x, -, rfl⟩
    exact mem_image_of_mem _ (f.range_subset_interior' (mem_range_self x))
  have hψA : ψ '' (f.embedding '' (𝓡∂ 4).interior X.space)ᶜ ⊆
      ((fun x => g.embedding (f.embedding x)) '' (𝓡∂ 4).interior X.space)ᶜ := by
    rintro _ ⟨y, hy, rfl⟩ ⟨x, hx, hxe⟩
    exact hy ⟨x, hx, hψi ((hψf x).trans hxe)⟩
  let h : BallCobordism X Z :=
    { embedding := fun x => g.embedding (f.embedding x)
      contMDiff_embedding' := g.contMDiff_embedding'.comp f.contMDiff_embedding'
      injective_embedding' := g.injective_embedding'.comp f.injective_embedding'
      preserves_embedding' := fun x =>
        Orientation.PreservesAt.comp (g.preserves_embedding' _) (f.preserves_embedding' x)
          ((g.contMDiff_embedding' _).mdifferentiableAt (by simp))
          ((f.contMDiff_embedding' x).mdifferentiableAt (by simp))
      range_subset_interior' := by
        rintro _ ⟨x, rfl⟩
        exact g.range_subset_interior' (mem_range_self _)
      surface := S
      surface_subset' := by
        rw [hSc]
        exact union_subset (g.surface_subset'.trans hAsub)
          ((image_mono f.surface_subset').trans hψA)
      boundary_eq' := hSb
      collar_outer' := by
        obtain ⟨ε, c, hε, o1, o2, o3, o4, o5, o6, o7, o8⟩ := g.collar_outer'
        refine ⟨ε, c, hε, o1, o2, o3, o4, o5.trans hAsub, fun x hx => ?_, ?_, fun p i t e => ?_⟩
        · have hxr : x ∈ (range g.embedding)ᶜ := fun h => by
            rw [← ModelWithCorners.compl_interior] at hx
            exact hx (g.range_subset_interior' h)
          obtain ⟨O, hO, hxO, hOs⟩ := mem_nhdsWithin.1 (o6 x hx)
          exact mem_nhdsWithin.2 ⟨O ∩ (range g.embedding)ᶜ, hO.inter
            (isCompact_range g.contMDiff_embedding'.continuous).isClosed.isOpen_compl,
            ⟨hxO, hxr⟩, fun z hz => hOs ⟨hz.1.1, fun h => hz.1.2 (image_subset_range _ _ h)⟩⟩
        · refine Eq.trans (Subset.antisymm ?_ ?_) o7
          · rintro z ⟨hz, hzc⟩
            refine ⟨(hSc.le hz).elim id ?_, hzc⟩
            rintro ⟨y, hy, rfl⟩
            have hb := hregion y (o5 hzc)
            obtain ⟨⟨p, τ⟩, ⟨-, hτ⟩, rfl⟩ := f4.ge hb
            obtain rfl : τ = 0 := hτ
            obtain ⟨q, ⟨hq, i, t, hit⟩, hqe⟩ := f7.le ⟨hy, _, ⟨mem_univ _, le_rfl, hεf⟩, rfl⟩
            obtain rfl := f2 hq ⟨mem_univ _, le_rfl, hεf⟩ hqe
            refine hbd_car g.surface ?_
            rw [g.boundary_eq', hit, hψbd _ (hYlink i t)]
            exact Or.inr (mem_image_of_mem _ (mem_iUnion.2 ⟨i, t, rfl⟩))
          · exact inter_subset_inter_left _ (subset_union_left.trans hSc.ge)
        · rw [hSf]
          exact Or.inl (o8 p i t e)
      collar_inner' := by
        have hop : ∀ y ∈ f.embedding '' (𝓡∂ 4).boundary X.space,
            ∀ M ∈ 𝓝[(f.embedding '' (𝓡∂ 4).interior X.space)ᶜ] y, ψ '' M ∈
              𝓝[((fun x => g.embedding (f.embedding x)) '' (𝓡∂ 4).interior X.space)ᶜ] ψ y := by
          intro y hy M hM
          obtain ⟨O, hO, hyO, hOs⟩ := mem_nhdsWithin.1 hM
          obtain ⟨x, -, rfl⟩ := hy
          set V : Set E4 := ball (0 : E4) 1 ∩ cY.inv ⁻¹' O with hV
          have hVo : IsOpen V :=
            (cY.contMDiffOn_inv.continuousOn.mono ball_subset_closedBall).isOpen_inter_preimage
              isOpen_ball hO
          have himg : IsOpen (G '' (Θ 1 '' V)) := by
            refine G.isOpen_image_of_subset_source ?_ ?_
            · rw [image_eq_preimage_of_inverse (fun u => (hΘinv 1 u).1) fun u => (hΘinv 1 u).2]
              exact hVo.preimage (hΘ'.contDiff 1).continuous
            · rintro _ ⟨u, hu, rfl⟩
              exact hGball (mem_closedBall_zero_iff.2 ((hΘball 1 u).2
                (mem_ball_zero_iff.1 hu.1).le))
          refine mem_nhdsWithin.2 ⟨cZ.toFun ⁻¹' (G '' (Θ 1 '' V)),
            himg.preimage cZ.contMDiff.continuous, ?_, ?_⟩
          · refine ⟨Θ 1 (cY.toFun (f.embedding x)), ⟨_, ⟨mem_ball_zero_iff.2
              ((hfr x).trans hr), ?_⟩, rfl⟩, (hψc _).symm⟩
            rw [mem_preimage, cY.inv_toFun]
            exact hyO
          · rintro z ⟨⟨_, ⟨u, ⟨hu, huO⟩, rfl⟩, hze⟩, hzA⟩
            have he : z = ψ (cY.inv u) := cZ.injective (by
              rw [hψc, cY.toFun_inv u (mem_ball_zero_iff.1 hu).le]
              exact hze.symm)
            refine ⟨cY.inv u, hOs ⟨huO, ?_⟩, he.symm⟩
            rintro ⟨w, hw, hwe⟩
            exact hzA ⟨w, hw, by rw [he, ← hwe]; exact (hψf w).symm⟩
        have hcol := isCollaredAlong_image (S' := S)
          (A' := ((fun x => g.embedding (f.embedding x)) '' (𝓡∂ 4).interior X.space)ᶜ)
          f.collar_inner' hψs hψi hψd
          (fun i => f.contMDiff_embedding'.comp (X.link.contMDiff i)) hψA hop
          (hBc.symm.subset.trans (subset_union_right.trans hSc.ge))
          (by
            rintro z ⟨hz, y, hy, rfl⟩
            rcases hSc.le hz with hzg | hzB
            · have hb := hregion y (g.surface_subset' hzg)
              obtain ⟨⟨p, τ⟩, ⟨-, hτ⟩, hpe⟩ := g4.ge ⟨y, hb, rfl⟩
              obtain rfl : τ = 0 := hτ
              rw [← hψbd y hb] at hpe
              obtain ⟨q, ⟨hq, i, t, hit⟩, hqe⟩ :=
                g7.le ⟨hzg, _, ⟨mem_univ _, le_rfl, hεg⟩, hpe⟩
              obtain rfl := g2 hq ⟨mem_univ _, le_rfl, hεg⟩ (hqe.trans hpe.symm)
              rw [hit, hψbd y hb] at hpe
              exact ⟨y, g.injective_embedding' hpe ▸ hYf i t, rfl⟩
            · exact hzB)
          (by rw [hSf]; exact subset_union_right)
        rw [image_image, image_congr fun x _ => hψf x] at hcol
        simp only [hψf] at hcol
        exact hcol }
  refine ⟨h, φ 1, ⟨{y | ‖cY.toFun y‖ < r}, (range g.embedding)ᶜ, φ,
    fun _ => Diffeomorph.refl _ _ _,
    isOpen_lt cY.contMDiff.continuous.norm continuous_const, ?_, ⟨hsm hΘ.1 hΘball, fun y => ?_,
      fun t y hy => hy.elim (hφU t y) (hφbd t y)⟩,
    (isCompact_range g.contMDiff_embedding'.continuous).isClosed.isOpen_compl, fun z hz hzr => ?_,
    ⟨contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl⟩, fun _ => rfl, ?_, ?_, by simp⟩, fun _ => rfl,
    hSc.trans (by rw [hBc]), hSf, hφbd 1, hφf, fun hmatch => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hfr x
  · exact cY.injective (by rw [hφY, hΘ.2.1])
  · rw [← ModelWithCorners.compl_interior] at hz
    exact hz (g.range_subset_interior' hzr)
  · show S.carrier = _
    rw [hSc, hBc]
    simp
    rfl
  · show S.frames = _
    rw [hSf]
    simp only [Diffeomorph.coe_refl, tangentMap_id, Prod.map_id, image_id]
    rfl
  -- collars from the same points form one collar
  have hs : ∀ p : sphere (0 : E4) 1, s (p : E4) = p := fun p =>
    Kg.injOn (hKgs (hsbij.mapsTo p.2)) (hKgs p.2)
      (by rw [hsval _ p.2, hKf0, hGY, hmatch, hKg0])
  obtain ⟨δ, hδ, hδΓ⟩ := (isCompact_sphere (0 : E4) 1).exists_thickening_subset_open
    Γ.open_source hΓmem
  set δ₁ := min δ 1 with hδ₁
  set ray : sphere (0 : E4) 1 × ℝ → E4 := fun q => (1 + q.2) • (q.1 : E4) with hray
  have hmem : ∀ p : sphere (0 : E4) 1, ∀ u ∈ Ioo (-δ₁) δ₁,
      ray (p, u) ∈ Γ.source ∧ ‖ray (p, u)‖ = 1 + u ∧ radialDir (ray (p, u)) = p := fun p u hu => by
    have h1 : 0 < 1 + u := by linarith [hu.1, min_le_right δ 1]
    refine ⟨hδΓ (mem_thickening_iff.2 ⟨p, p.2, ?_⟩), ?_, radialDir_smul p h1⟩
    · rw [dist_eq_norm]
      show ‖(1 + u) • (p : E4) - p‖ < δ
      rw [add_smul, one_smul, add_sub_cancel_left, norm_smul,
        mem_sphere_zero_iff_norm.1 p.2, mul_one, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [hu.1, min_le_left δ 1], by linarith [hu.2, min_le_left δ 1]⟩
    · show ‖(1 + u) • (p : E4)‖ = 1 + u
      rw [norm_smul, mem_sphere_zero_iff_norm.1 p.2, mul_one, Real.norm_of_nonneg h1.le]
  have hval : ∀ x ∈ Γ.source, ∃ z, Γ x = cZ.toFun z := fun x hx => by
    rcases le_or_gt 1 ‖x‖ with h1 | h1
    · obtain ⟨p, -, -, he⟩ := houtside x hx h1
      exact ⟨_, he⟩
    · exact ⟨_, (hinside x hx h1.le).2⟩
  refine ⟨δ₁, lt_min hδ one_pos, fun q => cZ.inv (Γ (ray q)), ?_, fun p τ hτ => ⟨?_, ?_⟩⟩
  · refine cZ.contMDiffOn_inv.comp ?_ fun q hq => ?_
    · refine (hΓ₀s.mono inter_subset_left : ContDiffOn ℝ ∞ Γ Γ.source).contMDiffOn.comp ?_
        fun q hq => (hmem q.1 q.2 hq.2).1
      have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
      exact ((contMDiff_const.add contMDiff_snd).smul
        ((contMDiff_coe_sphere (E := E4) (n := 3)).comp contMDiff_fst)).contMDiffOn
    · obtain ⟨z, hz⟩ := hval _ (hmem q.1 q.2 hq.2).1
      rw [mem_preimage, hz]
      exact mem_closedBall_zero_iff.2 (cZ.norm_le z)
  · obtain ⟨hx, hn, hdir⟩ := hmem p (-τ) ⟨by linarith [hτ.2], by linarith [hτ.1, hτ.2]⟩
    show cZ.inv (Γ _) = _
    rw [(hinside _ hx (by rw [hn]; linarith [hτ.1])).2, cZ.inv_toFun, hn, hdir,
      show 1 - (1 + -τ) = τ by ring]
  · obtain ⟨hx, hn, hdir⟩ := hmem p τ ⟨by linarith [hτ.1, hτ.2], hτ.2⟩
    obtain ⟨p', hp', -, he⟩ := houtside _ hx (by rw [hn]; linarith [hτ.1])
    rw [hdir, hs p] at hp'
    obtain rfl : p = p' := Subtype.ext hp'.symm
    show cZ.inv (Γ _) = _
    rw [he, cZ.inv_toFun, hn, add_sub_cancel_left]

/-- **Composites of cobordisms of linked balls exist.** -/
theorem exists_isComposite (f : BallCobordism X Y) (g : BallCobordism Y Z) :
    ∃ h : BallCobordism X Z, BallCobordism.IsComposite h f g := by
  obtain ⟨εf, cf, hεf, f1, f2, f3, f4, -, -, f7, f8⟩ := f.collar_outer'
  obtain ⟨εg, cg, hεg, g1, g2, g3, g4, g5, -, g7, g8⟩ := g.collar_inner'
  obtain ⟨h, -, hh, -⟩ :=
    exists_isComposite_of_collars f g hεf f1 f2 f3 f4 f7 f8 hεg g1 g2 g3 g4 g5 g7 g8
  exact ⟨h, hh⟩

end FloerLinks.LinkedBall

end
