/-
Parallel coordinate two-tori of the flat four-torus and tubes around them.
-/
import Canon.Lemmas.InstantonFloer.TorusTube
import Canon.Lemmas.Manifold.FlatTorusPiCircle
import Canon.Lemmas.Manifold.HalfSpaceImmersion
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Manifold.ModelChangeEuclidean

/-!
# Tubes around two-tori in the four-torus

The points of `ℝ⁴ / ℤ⁴` with given first two coordinates form a smoothly embedded two-torus.  It has
the tubular neighbourhood of the points whose first two coordinates differ from the given ones by a
vector of length less than `1/4`.

## Main results

* `InstantonFloer.FourTorus.isSmoothEmbedding_surface`: the torus is smoothly embedded.
* `InstantonFloer.FourTorus.isSmoothEmbedding_halfSpaceSurface`: so it is when it is charted over
  the half-plane, as a surface with empty boundary.
* `InstantonFloer.FourTorus.isOpenEmbedding_tube`: the tube is an open embedding.
* `InstantonFloer.FourTorus.tube_ne_tube`: the tubes of radius `1/4` around the tori at `(0, 0)` and
  `(1/2, 1/2)` are disjoint.
-/

open Set Function Topology
open scoped Manifold ContDiff
open Manifold (FlatTorus)

noncomputable section

namespace InstantonFloer.FourTorus

/-- The four-torus is the product of two two-tori. -/
def join : FlatTorus 2 × FlatTorus 2 ≃ₜ FlatTorus 4 where
  toFun p := ![p.1 0, p.1 1, p.2 0, p.2 1]
  invFun q := (![q 0, q 1], ![q 2, q 3])
  left_inv p := Prod.ext (funext fun i => by fin_cases i <;> rfl)
    (funext fun i => by fin_cases i <;> rfl)
  right_inv q := funext fun i => by fin_cases i <;> rfl
  continuous_toFun := by
    have h : ∀ i, Continuous fun q : FlatTorus 2 => q i := fun i =>
      continuous_apply (A := fun _ : Fin 2 => AddCircle (1 : ℝ)) i
    refine continuous_pi (A := fun _ : Fin 4 => AddCircle (1 : ℝ)) fun i => ?_
    fin_cases i
    exacts [(h 0).comp continuous_fst, (h 1).comp continuous_fst, (h 0).comp continuous_snd,
      (h 1).comp continuous_snd]
  continuous_invFun := by
    have h : ∀ i, Continuous fun q : FlatTorus 4 => q i := fun i =>
      continuous_apply (A := fun _ : Fin 4 => AddCircle (1 : ℝ)) i
    refine Continuous.prodMk ?_ ?_ <;>
      refine continuous_pi (A := fun _ : Fin 2 => AddCircle (1 : ℝ)) fun i => ?_ <;> fin_cases i
    exacts [h 0, h 1, h 2, h 3]

/-! ### The tori -/

/-- The two-torus of the points with the first two coordinates `c`. -/
def surface (c t : FlatTorus 2) : FlatTorus 4 :=
  join (c, t)

/-- The last two coordinates of a point of the four-torus. -/
def lastTwo (q : FlatTorus 4) : FlatTorus 2 :=
  (join.symm q).2

/-- The torus is determined by the last two coordinates. -/
theorem lastTwo_surface (c t : FlatTorus 2) : lastTwo (surface c t) = t :=
  congrArg Prod.snd (join.symm_apply_apply (c, t))

/-- The torus is parametrised by a smooth map. -/
theorem contMDiff_surface (c : FlatTorus 2) : ContMDiff (𝓡 2) (𝓡 4) ∞ (surface c) := by
  obtain ⟨a, rfl⟩ := Manifold.FlatTorus.proj_surjective c
  have h : surface (FlatTorus.proj a) ∘ FlatTorus.proj =
      FlatTorus.proj ∘ fun x => !₂[a 0, a 1, x 0, x 1] := by
    funext x i
    fin_cases i <;> rfl
  refine Manifold.FlatTorus.contMDiff_of_comp_proj
    (h ▸ (Manifold.FlatTorus.contMDiff_proj ∞).comp (ContDiff.contMDiff ?_))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-- The last two coordinates depend smoothly on the point. -/
theorem contMDiff_lastTwo : ContMDiff (𝓡 4) (𝓡 2) ∞ lastTwo := by
  have h : lastTwo ∘ FlatTorus.proj = FlatTorus.proj ∘ fun x => !₂[x 2, x 3] := by
    funext x i
    fin_cases i <;> rfl
  refine Manifold.FlatTorus.contMDiff_of_comp_proj
    (h ▸ (Manifold.FlatTorus.contMDiff_proj ∞).comp (ContDiff.contMDiff ?_))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp <;> fun_prop

/-- A map of manifolds with a smooth left inverse has injective differentials. -/
theorem injective_mfderiv_of_leftInverse {E E' H H' M M' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M'] {f : M → M'}
    {g : M' → M} (hf : ContMDiff I I' ∞ f) (hg : ContMDiff I' I ∞ g) (hgf : LeftInverse g f)
    (x : M) : Injective (mfderiv I I' f x) := by
  have h := mfderiv_comp x ((hg (f x)).mdifferentiableAt (by simp))
    ((hf x).mdifferentiableAt (by simp))
  rw [show g ∘ f = id from funext hgf, mfderiv_id] at h
  exact LeftInverse.injective (g := mfderiv I' I g (f x)) fun v => (DFunLike.congr_fun h v).symm

/-- The torus is smoothly embedded. -/
theorem isSmoothEmbedding_surface (c : FlatTorus 2) :
    Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ (surface c) :=
  Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) (contMDiff_surface c)
    (LeftInverse.injective (lastTwo_surface c))
    (injective_mfderiv_of_leftInverse (contMDiff_surface c) contMDiff_lastTwo (lastTwo_surface c))

/-- The torus, charted over the half-plane. -/
def halfSpaceSurface (c : FlatTorus 2) : Manifold.OverHalfSpace 2 (FlatTorus 2) → FlatTorus 4 :=
  surface c ∘ (Manifold.OverHalfSpace.diffeomorph 2 (FlatTorus 2) ∞).symm

/-- The torus charted over the half-plane is smoothly embedded. -/
theorem isSmoothEmbedding_halfSpaceSurface (c : FlatTorus 2) :
    Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 4) ∞ (halfSpaceSurface c) := by
  let φ := Manifold.OverHalfSpace.diffeomorph 2 (FlatTorus 2) ∞
  have hf : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (halfSpaceSurface c) :=
    (contMDiff_surface c).comp φ.symm.contMDiff
  have h : LeftInverse (φ ∘ lastTwo) (halfSpaceSurface c) := fun t =>
    (congrArg φ (lastTwo_surface c _)).trans (φ.apply_symm_apply t)
  exact Manifold.HalfSpace.isSmoothEmbedding_of_injective_mfderiv (by simp) hf h.injective
    (injective_mfderiv_of_leftInverse hf (φ.contMDiff.comp contMDiff_lastTwo) h)

/-! ### The tubes -/

/-- The disc normal to the torus at the origin. -/
def disc (z : ℂ) : FlatTorus 2 :=
  FlatTorus.proj (Complex.orthonormalBasisOneI.repr (TorusTube.squash z))

/-- The coordinates of a point of the disc are less than `1/4`. -/
theorem abs_disc_lt (z : ℂ) (i : Fin 2) :
    |Complex.orthonormalBasisOneI.repr (TorusTube.squash z) i| < 1 / 4 := by
  refine (PiLp.norm_apply_le
    (Complex.orthonormalBasisOneI.repr (TorusTube.squash z)) i).trans_lt ?_
  rw [LinearIsometryEquiv.norm_map]
  exact TorusTube.norm_squash_lt z

/-- The disc is injective. -/
theorem injective_disc : Injective disc := fun z w h => by
  refine TorusTube.squash_injective (Complex.orthonormalBasisOneI.repr.injective ?_)
  ext i
  obtain ⟨n, hn⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 h i
  have h1 := abs_lt.1 (abs_disc_lt z i)
  have h2 := abs_lt.1 (abs_disc_lt w i)
  have h3 : n = 0 := by
    have h4 : (-1 : ℤ) < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
    have h5 : n < (1 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    omega
  rw [h3, Int.cast_zero, sub_eq_zero] at hn
  exact hn.symm

/-- The disc is an open embedding of the plane. -/
theorem isOpenEmbedding_disc : IsOpenEmbedding disc :=
  .of_continuous_injective_isOpenMap
    (Manifold.FlatTorus.continuous_proj.comp (Complex.orthonormalBasisOneI.repr.continuous.comp
      TorusTube.contDiff_squash.continuous)) injective_disc
    (Manifold.FlatTorus.isOpenMap_proj.comp
      (Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenMap.comp TorusTube.isOpenMap_squash))

/-- The centre of the disc is the origin. -/
theorem disc_zero : disc 0 = 0 := by
  simp [disc, TorusTube.squash, Manifold.FlatTorus.proj_zero]

/-- The tube around the torus. -/
def tube (c : FlatTorus 2) (p : FlatTorus 2 × ℂ) : FlatTorus 4 :=
  join (c + disc p.2, p.1)

/-- The tube is an open embedding. -/
theorem isOpenEmbedding_tube (c : FlatTorus 2) : IsOpenEmbedding (tube c) := by
  have h1 : IsOpenEmbedding fun z => c + disc z :=
    (Homeomorph.addLeft c).isOpenEmbedding.comp isOpenEmbedding_disc
  have h := (h1.prodMap (IsOpenEmbedding.id (X := FlatTorus 2))).comp
    (Homeomorph.prodComm (FlatTorus 2) ℂ).isOpenEmbedding
  exact join.isOpenEmbedding.comp h

/-- The tube meets the torus in its core. -/
theorem tube_mem_range_surface (c : FlatTorus 2) (p : FlatTorus 2 × ℂ) :
    tube c p ∈ range (surface c) ↔ p.2 = 0 := by
  refine ⟨?_, fun h => ⟨p.1, ?_⟩⟩
  · rintro ⟨t, ht⟩
    have h := congrArg Prod.fst (join.injective ht)
    exact injective_disc ((left_eq_add.1 h).trans disc_zero.symm)
  · rw [surface, tube, h, disc_zero, add_zero]

/-- The torus is the core of the tube. -/
theorem range_surface_subset (c : FlatTorus 2) : range (surface c) ⊆ range (tube c) := by
  rintro _ ⟨t, rfl⟩
  exact ⟨(t, 0), by rw [surface, tube, disc_zero, add_zero]⟩

/-- The tubes around the tori at `(0, 0)` and `(1/2, 1/2)` are disjoint. -/
theorem tube_ne_tube (p q : FlatTorus 2 × ℂ) :
    tube 0 p ≠ tube (FlatTorus.proj !₂[1 / 2, 1 / 2]) q := by
  intro h
  have h1 := congrArg Prod.fst (join.injective h)
  simp only [zero_add, disc, ← Manifold.FlatTorus.proj_add] at h1
  obtain ⟨n, hn⟩ := Manifold.FlatTorus.proj_eq_proj_iff.1 h1 0
  have h2 := abs_lt.1 (abs_disc_lt p.2 0)
  have h3 := abs_lt.1 (abs_disc_lt q.2 0)
  simp only [PiLp.add_apply, Matrix.cons_val_zero] at hn
  have h4 : (0 : ℤ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
  have h5 : n < (1 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < 1)
  omega

end InstantonFloer.FourTorus
