/-
The invariant of closed 3-manifolds kills one colour.
-/
import Canon.Bridge.Proofs.Sutured.BandNormalForm
import Canon.Lemmas.Bordism.SphereLagrangian
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Proofs.PuncturedSurface
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ThreadRadical
import Canon.Lemmas.Skein.CoreTwistChebyshev
import Canon.Lemmas.Skein.HeightMirror

/-!
# The colour killed by the invariant of closed 3-manifolds

Let `A` be a root of unity of order `2p` and `r` the order of `A ^ 4`.  A framed link with the
Chebyshev polynomial `S_(r-1)` on one of its components has the value zero in every closed extended
3-manifold.  For a thin band around the component lies in a solid torus off the other components,
and the open solid torus is the thickened sphere with two punctures.  There the skein of the band
lies in the radical, which vanishes in every closed 3-manifold.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_diffeomorph_annulus`: the thickened annulus.
* `FurtherTheorems.GraphLikeBasis.map_threadFamily_append_eq_zero`: other components do not matter.
* `FurtherTheorems.GraphLikeBasis.value_threadFamily_eq_zero`: the colour `S_(r-1)` is killed.
-/

open BordismB Function Polynomial Set Skein
open FurtherNotions.ColouredCylinder (puncturedOrientation value_punctured_eq_zero)
open FurtherNotions.PointAction (threadFamily_mem_radical)
open QuantumRep (punctured)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

section Annulus

/-- The sphere with two punctures is an annulus. -/
theorem exists_diffeomorph_circle_line :
    ∃ (P : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1))
      (_ : punctured P ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod 𝓘(ℝ, ℝ)⟯ Circle × ℝ), P.Finite ∧ P.Nonempty := by
  let P : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1) :=
    {u | Sutured.equatorPlane u = 0}
  have hcoord : ∀ u ∈ P, u.1 0 = 0 ∧ u.1 1 = 0 := fun u hu =>
    ⟨by simpa [Sutured.equatorPlane] using congrArg Complex.re hu,
      by simpa [Sutured.equatorPlane] using congrArg Complex.im hu⟩
  have hP : P.Finite := by
    refine ((finite_singleton (-1 : ℝ)).insert 1).of_injOn (f := fun u => u.1 2)
      (fun u hu => sq_eq_sq_iff_eq_or_eq_neg.1 ?_) fun u hu v hv h => Subtype.ext (PiLp.ext ?_)
    · have h := EuclideanSpace.norm_sq_eq (u : EuclideanSpace ℝ (Fin (2 + 1)))
      rw [norm_eq_of_mem_sphere, Fin.sum_univ_three, (hcoord u hu).1, (hcoord u hu).2] at h
      simpa using h.symm
    · intro i
      fin_cases i
      · exact (hcoord u hu).1.trans (hcoord v hv).1.symm
      · exact (hcoord u hu).2.trans (hcoord v hv).2.symm
      · exact h
  have hmem : ∀ u, u ∈ punctured P ↔ Sutured.equatorPlane u ≠ 0 := fun u => by
    rw [QuantumRep.mem_punctured, hP.isClosed.closure_eq]
    rfl
  refine ⟨P,
    { toFun := fun u => Sutured.bandCoord (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      invFun := fun q => ⟨Sutured.sphereBand q,
        (hmem _).2 (Sutured.equatorPlane_sphereBand_ne_zero q)⟩
      left_inv := fun u => Subtype.ext (Sutured.sphereBand_bandCoord ((hmem _).1 u.2))
      right_inv := fun q => Sutured.bandCoord_bandPoint q
      contMDiff_toFun := Sutured.contMDiffOn_bandCoord.comp_contMDiff contMDiff_subtype_val
        fun u => (hmem _).1 u.2
      contMDiff_invFun := Manifold.contMDiff_opens_iff.2 Sutured.contMDiff_sphereBand }, hP,
    ⟨EuclideanSpace.single 2 1, by simp⟩, ?_⟩
  apply Complex.ext <;> simp [Sutured.equatorPlane]

/-- **The thickened annulus** is the thickened sphere with two punctures. -/
theorem exists_diffeomorph_annulus :
    ∃ (P : Set (ClosedOrientedManifold.sphere 2).carrier)
      (g : (punctured P × ℝ) ≃ₘ^∞⟮(𝓡 2).prod 𝓘(ℝ, ℝ), ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)⟯
        (Circle × ℝ) × ℝ), P.Finite ∧ P.Nonempty ∧
      (puncturedOrientation (ClosedOrientedManifold.sphere 2) P).Preserves
        (thickenedOrientation annulusOrientation) g := by
  obtain ⟨P, e, hP, hP'⟩ : ∃ (P : Set (ClosedOrientedManifold.sphere 2).carrier)
    (_ : punctured P ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod 𝓘(ℝ, ℝ)⟯ Circle × ℝ), P.Finite ∧ P.Nonempty :=
    exists_diffeomorph_circle_line
  let g : (punctured P × ℝ) ≃ₘ^∞⟮(𝓡 2).prod 𝓘(ℝ, ℝ), ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)⟯
    (Circle × ℝ) × ℝ := e.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  have : ConnectedSpace (punctured P × ℝ) := g.symm.surjective.connectedSpace g.symm.continuous
  refine (Manifold.Orientation.preserves_or_neg_of_diffeomorph
    (puncturedOrientation (ClosedOrientedManifold.sphere 2) P)
    (thickenedOrientation annulusOrientation) g).elim (fun h => ⟨P, g, hP, hP', h⟩) fun h => ?_
  let r : ((Circle × ℝ) × ℝ) ≃ₘ^∞⟮((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ),
      ((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)⟯ (Circle × ℝ) × ℝ :=
    { toFun := heightMirror
      invFun := heightMirror
      left_inv := heightMirror_heightMirror
      right_inv := heightMirror_heightMirror
      contMDiff_toFun := contMDiff_heightMirror
      contMDiff_invFun := contMDiff_heightMirror }
  exact ⟨P, g.trans r, hP, hP', fun x => (Manifold.Orientation.neg_preserves_iff.2
    (preserves_heightMirror annulusOrientation) _).comp (h x)
    (contMDiff_heightMirror.mdifferentiable (by simp) _) (g.mdifferentiable (by simp) x)⟩

end Annulus

section OtherComponents

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' N} {R : Type*} [CommRing R] {A : Rˣ}
  {V : Type*} [AddCommGroup V] [Module R V]

/-- A linear map that kills the image of a skein together with every framed link off the embedding
also kills it together with bands off the embedding that thread polynomials. -/
theorem map_threadFamily_append_eq_zero {j : M → N} (hj : ContMDiff I I' ∞ j) (hji : Injective j)
    (ho : o.Preserves o' j) {k m : ℕ} {a : Fin k → ℝ × ℝ → M} (ha : IsBandFamily I a)
    {P : Fin k → R[X]} {f : SkeinModule o' R A →ₗ[R] V}
    (hf : ∀ L : FramedLink I' N, Disjoint (range j) (L : Set N) →
      f (SkeinModule.unionRight o o' R A j L (threadFamily o A P a)) = 0)
    {c : Fin m → ℝ × ℝ → N} (hc : IsBandFamily I' c) (hd : Disjoint (range j) (bandSet c))
    (T : Fin m → R[X]) :
    f (threadFamily o' A (Fin.append P T) (Fin.append (fun i p => j (a i p)) c)) = 0 := by
  have h : threadFamily o' A (Fin.append P T) (Fin.append (fun i p => j (a i p)) c) =
      threadSum P fun κ => threadSum T fun μ => SkeinModule.unionRight o o' R A j (cable I' c μ)
        (SkeinModule.mk o R A (cable I a κ)) := by
    simp only [KCF.unionRight_mk_cable hj hji ho hc hd ha]
    rw [← threadSum_append P T fun κ μ => SkeinModule.mk o' R A
      (cable I' (Fin.append (fun i p => j (a i p)) c) (Fin.append κ μ)), thread_eq_threadSum]
    simp only [Fin.append_castAdd_natAdd]
  have hs : ∀ μ, threadSum P (fun κ => f (SkeinModule.unionRight o o' R A j (cable I' c μ)
      (SkeinModule.mk o R A (cable I a κ)))) = 0 := fun μ => by
    rw [← hf _ (hd.mono_right (coe_cable_subset c μ)), thread_eq_threadSum, map_threadSum,
      map_threadSum]
  rw [h]
  simp only [map_threadSum]
  simp only [threadSum, Finset.smul_sum] at hs ⊢
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun μ _ => ?_
  simp only [smul_comm _ (∏ i, (T i).coeff (μ i))]
  rw [← Finset.smul_sum, hs, smul_zero]

end OtherComponents

section Closed

variable {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p) {r : ℕ} (hr : 2 ≤ r)
  (hAr : orderOf (A ^ 4) = r) {E₀ E' : ExtendedSurface} [IsEmpty E₀.surface.carrier]
  [IsEmpty E'.surface.carrier] {X : ExtendedBordismB E₀ E'}
  {φ : SkeinModule X.toBordismB.orientation ℂ A →ₗ[ℂ] ℂ}
  (hφ : ∀ L, WRT.IsExtendedValue p A X L (φ (SkeinModule.mk X.toBordismB.orientation ℂ A L)))
include hp hA hr hAr hφ

/-- The invariant of a closed 3-manifold kills `S_(r-1)` on the first component. -/
theorem value_threadFamily_castAdd_eq_zero {m : ℕ}
    {b : Fin (1 + m) → ℝ × ℝ → X.toBordismB.carrier} (hb : IsBandFamily (𝓡∂ (2 + 1)) b)
    {P : Fin (1 + m) → ℂ[X]} (hP : P (Fin.castAdd m 0) = Chebyshev.S ℂ ((r : ℤ) - 1)) :
    φ (threadFamily X.toBordismB.orientation A P b) = 0 := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have hc : IsBandFamily (𝓡∂ (2 + 1)) fun k => b (Fin.natAdd 1 k) :=
    hb.reindex (Fin.natAdd_injective m 1)
  -- a tube around the first band, off the other bands
  obtain ⟨π, hπ, ho, hπa, hπc⟩ := CoreTube.exists_isLatticeCover_tube X.toBordismB.orientation
    finrank_euclideanSpace_fin (hb.1 (Fin.castAdd m 0)) (hb.2.1 _) (fun s => hb.2.2.1 _ s 0 h0)
    (fun s s' h => (hb.2.2.2.1 _ _ s 0 s' 0 h0 h0 h).2.2) (fun s => hb.2.2.2.2 _ s 0 h0)
    (FramedLink.isClosed_coe (⟨_, m, _, hc, rfl⟩ : FramedLink _ X.toBordismB.carrier)).isOpen_compl
    fun s ⟨j, s', t', ht', h⟩ => by
      have := (hb.2.2.2.1 _ _ s' t' s 0 ht' h0 h).1
      simp [Fin.ext_iff] at this
  obtain ⟨ε, hε, hlift⟩ := CoreTube.exists_lift hπ ho (hb.1 (Fin.castAdd m 0)) (hb.2.1 _)
    fun s => (hπa s).symm
  have hw : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨F, hF, hFper, -, hFπ⟩ := hlift (min ε 1) ((abs_of_pos hw).trans_le (min_le_left _ _))
  have hbw := hb.thinBand hw (min_le_right _ _)
  -- the thin band lifts to the thickened sphere with two punctures
  obtain ⟨T, hT, hTi, hTo, rfl⟩ := Lens.exists_tubeCover_eq hπ ho
  obtain ⟨Q, g, hQ, hQ', hg⟩ := exists_diffeomorph_annulus
  have hF' : IsBandFamilyMod KCF.axisLattice fun _ : Fin 1 => F :=
    hπ.isBandFamilyMod_of_isBandFamily (fun _ => hF) (IsBandFamily.of_eqOn_strip
      (hbw.reindex (σ := fun _ : Fin 1 => Fin.castAdd m 0) fun i j _ => Subsingleton.elim i j)
      (fun _ => hπ.1.comp hF.contMDiff) (fun _ s t => (hπ.2.2.2 _ _).2
        (AddSubgroup.mem_zmultiples_iff.2 ⟨1, by rw [hFper, one_smul]; abel⟩))
      fun _ s t ht => by rw [hFπ s t ht, thinBand_apply])
  have hβ := (Lens.isLatticeCover_tubeCover g.symm.contMDiff g.symm.injective
    hg.diffeomorph_symm).isBandFamily hF'
  have hTg : (puncturedOrientation (ClosedOrientedManifold.sphere 2) Q).Preserves
      X.toBordismB.orientation (T ∘ g) := fun x =>
    (hTo _).comp (hg x) (hT.mdifferentiable (by simp) _) (g.mdifferentiable (by simp) x)
  have hd : Disjoint (range (T ∘ g))
      (bandSet fun k => thinBand (min ε 1) b (Fin.natAdd 1 k)) := by
    rw [disjoint_left]
    rintro _ ⟨y, rfl⟩ ⟨i, s, t, ht, h⟩
    obtain ⟨q, hq⟩ := (Lens.hasSmoothSections_solidCover Real.two_pi_pos.ne').surjective (g y)
    refine hπc ⟨q, congrArg T hq⟩ ⟨i, s, min ε 1 * t, ?_, (thinBand_apply ..).symm.trans h⟩
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_one₀ (min_le_right _ _) (abs_nonneg t) ht
  have h := map_threadFamily_append_eq_zero (hT.comp g.contMDiff) (hTi.comp g.injective) hTg hβ
    (P := fun i => P (Fin.castAdd m i)) (f := φ) (fun L hL => value_punctured_eq_zero
      (ClosedOrientedManifold.sphere 2) hQ hQ' hp hA (threadFamily_mem_radical hβ hr hAr
        (P := fun i => P (Fin.castAdd m i)) (i := 0) hP) hφ
      (hT.comp g.contMDiff) (hTi.comp g.injective) hTg hL)
    (hbw.reindex (Fin.natAdd_injective m 1)) hd fun k => P (Fin.natAdd 1 k)
  rw [Fin.append_castAdd_natAdd] at h
  rw [← thread_thinBand _ A hb hw (min_le_right _ _)]
  refine (congrArg φ (KCF.thread_congr_of_eqOn (fun i s t ht => ?_) P)).trans h
  induction i using Fin.addCases with
  | left i =>
    obtain rfl := Subsingleton.elim i 0
    rw [Fin.append_left, thinBand_apply, ← hFπ s t ht]
    exact congrArg T (g.apply_symm_apply _).symm
  | right i => rw [Fin.append_right]

/-- **The killed colour.**  In a closed 3-manifold the value of a framed link with `S_(r-1)` on one
of its components is zero. -/
theorem value_threadFamily_eq_zero {n : ℕ} {b : Fin n → ℝ × ℝ → X.toBordismB.carrier}
    (hb : IsBandFamily (𝓡∂ (2 + 1)) b) {P : Fin n → ℂ[X]} {i : Fin n}
    (hi : P i = Chebyshev.S ℂ ((r : ℤ) - 1)) :
    φ (threadFamily X.toBordismB.orientation A P b) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le i.pos
  rw [← KCF.thread_comp_equiv (Equiv.swap (Fin.castAdd m 0) i) P b]
  exact value_threadFamily_castAdd_eq_zero hp hA hr hAr hφ (hb.reindex (Equiv.injective _))
    (by rw [Equiv.swap_apply_left, hi])

end Closed

end FurtherTheorems.GraphLikeBasis
