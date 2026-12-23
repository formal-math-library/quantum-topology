/-
Germs of diffeomorphisms at a fixed point, extended by families fixing the point.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Position.SideGerm
import Canon.Lemmas.Lasagna.SphereSquare.Position.Implant
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Surface.MappingClassGroup

/-!
# Mapping classes with prescribed germs at the marked points

A diffeomorphism of a closed oriented surface which preserves a finite set of marked points is
isotopic, through such diffeomorphisms, to one with prescribed germs at the marked points: any
positive charts at the marked points are carried to each other near their centres.

## Main results

* `FurtherNotions.PointAction.exists_supportedFamily_pointGerm`: a germ fixing the origin of a vector
  space is the end of a compactly supported family fixing the origin.
* `FurtherNotions.PointAction.exists_mk_eq_forall_germ`: the mapping classes.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.PointAction

/-- **Extension of a germ fixing a point.**  A smooth map defined near `0`, which fixes `0` and has
positive determinant there, agrees near `0` with the end of a compactly supported family of
diffeomorphisms all of which fix `0`. -/
theorem exists_supportedFamily_pointGerm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {U : Set V} (hU : IsOpen U) (h0U : 0 ∈ U) {G : V → V}
    (hG : ContDiffOn ℝ ∞ G U) (hG0 : G 0 = 0) (hdet : 0 < (fderiv ℝ G 0).det) :
    ∃ Θ : ℝ → V → V, IsSupportedFamily univ Θ ∧ (∀ t, Θ t 0 = 0) ∧ ∀ᶠ y in 𝓝 0, Θ 1 y = G y := by
  set D := fderiv ℝ G 0
  obtain ⟨γ, hγ, hγ0, hγ1, hγi⟩ := FurtherTheory.FloerNaturality.exists_path_of_det_pos hdet
  have hGd : HasFDerivAt G D 0 :=
    ((hG.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)).hasFDerivAt
  let f : ℝ → V → V := fun s y => γ s y + s • (G y - D y)
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ U) :=
    ((hγ.comp contDiff_fst).clm_apply contDiff_snd).contDiffOn.add
      (contDiff_fst.contDiffOn.smul ((hG.sub D.contDiff.contDiffOn).comp
        contDiff_snd.contDiffOn fun p hp => hp.2))
  have hf0 : ∀ s, f s 0 = 0 := fun s => by simp [f, hG0]
  have hder : ∀ s, Bijective (fderiv ℝ (f s) 0) := fun s => by
    have h := (γ s).hasFDerivAt.add ((hGd.sub D.hasFDerivAt).const_smul s)
    rw [sub_self, smul_zero, add_zero] at h
    rw [show fderiv ℝ (f s) 0 = γ s from HasFDerivAt.fderiv h]
    exact ⟨hγi s, (LinearMap.injective_iff_surjective (f := (γ s : V →ₗ[ℝ] V))).1 (hγi s)⟩
  obtain ⟨Θ, τ, hΘ, -, -, hfix, -, -, hτ1, -, hev⟩ :=
    exists_supportedFamily_extending_fixing (K := {0}) (V := ∅) (O := univ) (A₀ := {0})
      isCompact_singleton hU (singleton_subset_iff.2 h0U) hf (fun y _ => by simp [f, hγ0])
      isOpen_univ isOpen_empty (fun s y hy => hy.1.elim) (fun s _ => injOn_singleton _ _)
      (fun s _ y hy => by rw [mem_singleton_iff.1 hy]; exact hder s)
      (fun _ _ _ _ => Or.inl trivial) isClosed_singleton
      (fun s _ y hy => by rw [mem_singleton_iff.1 hy.1, hf0]) fun _ _ _ hy _ => hy
  refine ⟨Θ, hΘ, fun t => hfix t 0 rfl, ?_⟩
  rw [nhdsSet_singleton] at hev
  filter_upwards [hev] with y hy
  rw [hy 1, hτ1]
  simp [f, hγ1]

variable {n : ℕ} {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) S] [IsManifold (𝓡 n) ∞ S] {o : Orientation (𝓡 n) S}

/-- **A prescribed germ at one point.**  Let `e` be an embedded positive copy of the vector space in
`S`, and `e'` a map of the vector space with the same centre `e' 0 = e 0`, positive there.  An
isotopy of `S` which fixes the centre and all points outside the copy carries `e'` to `e` near the
centre. -/
theorem exists_isFixingIsotopy_germ {e : EuclideanSpace ℝ (Fin n) → S}
    (he : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ e) (hinj : Injective e)
    (ho : (Orientation.euclidean n).Preserves o e) {e' : EuclideanSpace ℝ (Fin n) → S}
    (he' : ContMDiff (𝓡 n) (𝓡 n) ∞ e') (ho' : (Orientation.euclidean n).PreservesAt o e' 0)
    (h0 : e' 0 = e 0) :
    ∃ ψ : ℝ → S ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ S, Lasagna.IsFixingIsotopy ψ ∧ (∀ t, ψ t (e 0) = e 0) ∧
      (∀ t, ∀ y ∉ range e, ψ t y = y) ∧ ∀ᶠ z in 𝓝 0, ψ 1 (e' z) = e z := by
  -- the germ read in the copy of the vector space
  have hopen : IsOpen (range e) := he.isOpen_range
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := invFunOn e univ ∘ e'
  have hleft : ∀ z, invFunOn e univ (e z) = z := fun z =>
    hinj.injOn.leftInvOn_invFunOn (mem_univ z)
  have hU : IsOpen (e' ⁻¹' range e) := hopen.preimage he'.continuous
  have h0U : (0 : EuclideanSpace ℝ (Fin n)) ∈ e' ⁻¹' range e := ⟨0, h0.symm⟩
  have hG0 : G 0 = 0 := by
    show invFunOn e univ (e' 0) = 0
    rw [h0, hleft]
  have heG : ∀ z ∈ e' ⁻¹' range e, e (G z) = e' z := by
    rintro z ⟨w, hw⟩
    show e (invFunOn e univ (e' z)) = e' z
    rw [← hw, hleft]
  have hinv : ∀ y ∈ range e, ContMDiffAt (𝓡 n) (𝓡 n) ∞ (invFunOn e univ) y := by
    rintro _ ⟨w, rfl⟩
    exact (isLocalDiffeomorphAt_invFunOn isOpen_univ hinj.injOn (mem_univ w) (he w)).contMDiffAt
  have hG : ContDiffOn ℝ ∞ G (e' ⁻¹' range e) := fun z hz =>
    ((hinv _ hz).comp z (he' z)).contDiffAt.contDiffWithinAt
  have hdet : 0 < (fderiv ℝ G 0).det := by
    have h : (Orientation.euclidean n).PreservesAt o (e ∘ G) 0 :=
      ho'.congr_of_eventuallyEq (by
        filter_upwards [hU.mem_nhds h0U] with z hz using (heG z hz).symm)
    exact Orientation.det_pos_of_preservesAt_euclidean ((ho (G 0)).of_comp_left h
      ((he _).mdifferentiableAt (by simp))
      ((hG.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)).mdifferentiableAt)
  obtain ⟨Θ, hΘ, hΘ0, hΘG⟩ := exists_supportedFamily_pointGerm hU h0U hG hG0 hdet
  obtain ⟨Θ', hΘ', hinv'⟩ := hΘ.exists_inverse
  obtain ⟨ψ, hψ, hoff, hon⟩ := hΘ'.exists_isFixingIsotopy isOpen_univ (fun z _ => he z) hinj.injOn
    fun _ _ => BoundarylessManifold.isInteriorPoint
  refine ⟨ψ, hψ, fun t => ?_, fun t y hy => hoff t y (by rwa [image_univ]), ?_⟩
  · rw [hon t 0 trivial]
    congr 1
    conv_lhs => rw [← hΘ0 t]
    exact (hinv' t 0).1
  · filter_upwards [hΘG, hU.mem_nhds h0U] with z hz hzU
    rw [← heG z hzU, hon 1 _ trivial, ← hz, (hinv' 1 z).1]

omit [T2Space S] in
/-- A family of diffeomorphisms which starts at the identity, preserves the orientation and fixes
the marked points and the boundary does not change mapping classes. -/
theorem mk_eq_mk_of_isFixingIsotopy {M : Set S} {ψ : ℝ → S ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ S}
    (hψ : Lasagna.IsFixingIsotopy ψ) (hM : ∀ t, ∀ x ∈ M, ψ t x = x) (f : Surface.diffeoGroup o M) :
    ∃ g : Surface.diffeoGroup o M, (∀ x, (g : S ≃ₜ S) x = ψ 1 ((f : S ≃ₜ S) x)) ∧
      (QuotientGroup.mk f : Surface.Mod o M) = QuotientGroup.mk g := by
  have hmem : ∀ t, (ψ t).toHomeomorph ∈ Surface.diffeoGroup o M := fun t =>
    ⟨⟨⟨(ψ t).contMDiff, (ψ t).symm.contMDiff, hψ.preserves o t⟩, fun x hx =>
      hψ.apply_boundary t x hx⟩, by
        show ψ t '' M = M
        exact (image_congr (hM t)).trans (image_id' M)⟩
  refine ⟨⟨(ψ 1).toHomeomorph, hmem 1⟩ * f, fun _ => rfl, Surface.Mod.mk_eq_mk_iff.2
    ⟨fun t => (ψ t).toHomeomorph * f, fun t => mul_mem (hmem t) f.2, ?_, ?_, rfl⟩⟩
  · exact hψ.contMDiff.comp (contMDiff_fst.prodMk
      ((Surface.contMDiff_of_mem_diffeoGroup f.2).comp contMDiff_snd))
  · exact Homeomorph.ext fun x => hψ.apply_zero _

/-- **Mapping classes with prescribed germs at the marked points.**  Let disjoint embedded positive
copies `e i` of the vector space be given, with the marked points as centres.  Every mapping class
of the manifold with these marked points has a representative which near each marked point carries
the copy there to the copy at its image. -/
theorem exists_mk_eq_forall_germ {ι : Type*} [Finite ι] {e : ι → EuclideanSpace ℝ (Fin n) → S}
    (he : ∀ i, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (e i)) (hinj : ∀ i, Injective (e i))
    (hdisj : Pairwise fun i j => Disjoint (range (e i)) (range (e j)))
    (ho : ∀ i, (Orientation.euclidean n).Preserves o (e i))
    (f : Surface.diffeoGroup o (range fun i => e i 0)) :
    ∃ (g : Surface.diffeoGroup o (range fun i => e i 0)) (σ : Equiv.Perm ι),
      (QuotientGroup.mk f : Surface.Mod o (range fun i => e i 0)) = QuotientGroup.mk g ∧
      (∀ i, (f : S ≃ₜ S) (e i 0) = e (σ i) 0) ∧
      ∀ i, ∀ᶠ z in 𝓝 0, (g : S ≃ₜ S) (e i z) = e (σ i) z := by
  classical
  cases nonempty_fintype ι
  have hcentre : ∀ i j, e i 0 = e j 0 → i = j := fun i j h => by
    by_contra hij
    exact disjoint_left.1 (hdisj hij) (mem_range_self 0) (h ▸ mem_range_self 0)
  have himage : (f : S ≃ₜ S) '' (range fun i => e i 0) = range fun i => e i 0 := f.2.2
  choose σ hσ using fun i => himage.subset (mem_image_of_mem _ (mem_range_self i))
  have hσi : Injective σ := fun i j h => hcentre i j ((f : S ≃ₜ S).injective
    ((hσ i).symm.trans ((congrArg (fun k => e k 0) h).trans (hσ j))))
  suffices key : ∀ s : Finset ι, ∃ g : Surface.diffeoGroup o (range fun i => e i 0),
      (QuotientGroup.mk f : Surface.Mod o (range fun i => e i 0)) = QuotientGroup.mk g ∧
      (∀ i, (g : S ≃ₜ S) (e i 0) = e (σ i) 0) ∧
      ∀ i ∈ s, ∀ᶠ z in 𝓝 0, (g : S ≃ₜ S) (e i z) = e (σ i) z by
    obtain ⟨g, hg, -, hgs⟩ := key Finset.univ
    exact ⟨g, Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσi), hg,
      fun i => (hσ i).symm, fun i => hgs i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨f, rfl, fun i => (hσ i).symm, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨g, hg, hg0, hgs⟩ := ih
    have hgm := Surface.contMDiff_of_mem_diffeoGroup g.2
    obtain ⟨ψ, hψ, hψ0, hoff, hgerm⟩ := exists_isFixingIsotopy_germ (he (σ j)) (hinj (σ j))
      (ho (σ j)) (e' := fun z => (g : S ≃ₜ S) (e j z)) (hgm.comp (he j).contMDiff)
      ((g.2.1.1.2.2 _).comp (ho j 0) (hgm.mdifferentiableAt (by simp))
        ((he j).contMDiff.mdifferentiableAt (by simp))) (hg0 j)
    have hfix : ∀ t i, ψ t (e i 0) = e i 0 := fun t i => by
      rcases eq_or_ne i (σ j) with rfl | hi
      · exact hψ0 t
      · exact hoff t _ fun h => disjoint_left.1 (hdisj hi) (mem_range_self 0) h
    obtain ⟨g', hg', hmk⟩ := mk_eq_mk_of_isFixingIsotopy (o := o) hψ
      (M := range fun i => e i 0) (fun t x ⟨i, hi⟩ => hi ▸ hfix t i) g
    refine ⟨g', hg.trans hmk, fun i => by rw [hg', hg0, hfix], fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · filter_upwards [hgerm] with z hz
      rw [hg', hz]
    · filter_upwards [hgs i hi] with z hz
      rw [hg', hz]
      have hne : σ i ≠ σ j := fun h => hj (hσi h ▸ hi)
      exact hoff 1 _ fun h => disjoint_left.1 (hdisj hne) (mem_range_self z) h

end FurtherNotions.PointAction
