/-
The twists of the torus of two angles on its Heegaard diagrams and on its first symmetric product.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.FloerTheory.TorusTwist.Twist
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.HeegaardFloer.NearlySymmetricTransport
import Canon.Lemmas.HeegaardFloer.TorusShear

/-!
# Twists on the genus one diagram

The twists of the torus turn a complex structure on a Heegaard surface into another one, and act
on the first symmetric product of the torus.  The complex structure carried by them is nearly
symmetric for every open set of tuples whose first angle has positive cosine and every Hermitian
metric.

## Main results

* `FloerTheory.TorusTwist.isSurfaceComplexStructure_twist`: a twisted complex structure.
* `FloerTheory.TorusTwist.symTwist`: the twists on the first symmetric product.
* `FloerTheory.TorusTwist.isNearlySymmetricPathFor_moved`: the carried structures.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.TorusShear

noncomputable section

namespace FloerTheory.TorusTwist

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The inclusion after a twist is again a complex structure on the Heegaard surface. -/
theorem isSurfaceComplexStructure_twist {o : Manifold.Orientation (𝓡 3) M} {g : ℕ}
    {H₁ H₂ : Set M} {ι : AngleTorus → M} (h : IsSurfaceComplexStructure o g H₁ H₂ ι) (a : ℝ) :
    IsSurfaceComplexStructure o g H₁ H₂ (ι ∘ twist a) where
  isHeegaardSplitting := h.isHeegaardSplitting
  isEmbedding := h.isEmbedding.comp (twistDiffeo a).toHomeomorph.isEmbedding
  contMDiff := h.contMDiff.comp (contMDiff_twist_apply a)
  injective_mfderiv p := by
    rw [mfderiv_comp p (h.contMDiff.mdifferentiable (by simp) _)
      ((contMDiff_twist_apply a).mdifferentiable (by simp) _)]
    exact (h.injective_mfderiv _).comp (injective_twistDeriv a p)
  range_eq := ((twistDiffeo a).toEquiv.surjective.range_comp ι).trans h.range_eq
  frame c c' s t ε hc hc' hx := by
    have hne : ∀ (b : Circle → AngleTorus) (r : Circle), velocity b r ≠ 0 →
        velocity (twist a ∘ b) r ≠ 0 := fun b r hb h' =>
      hb (injective_twistDeriv a (b r)
        (((velocity_comp (contMDiff_twist_apply a) b r hb).symm.trans h').trans (map_zero _).symm))
    have hpos := h.frame (twist a ∘ c) (twist a ∘ c') s t ε (hne c s hc) (hne c' t hc') hx
    have hpt : c s = c' t := by
      obtain ⟨-, -, -, -, -, _, -, -, -, h₁, h₂, -⟩ := hx
      exact (h.isEmbedding.injective.comp (twistDiffeo a).toEquiv.injective) (h₁.symm.trans h₂)
    rw [velocity_comp (contMDiff_twist_apply a) c s hc,
      velocity_comp (contMDiff_twist_apply a) c' t hc', ← hpt] at hpos
    change 0 < ((ε : ℤ) : ℝ) *
      (starRingEnd ℂ (twistDeriv a (c s) (velocity c s)) *
        twistDeriv a (c s) (velocity c' t)).im at hpos
    rw [im_conj_mul_map, mul_left_comm] at hpos
    exact (mul_pos_iff.1 hpos).elim (·.2) fun h' => absurd (twist_det_pos a (c s)) h'.1.not_gt

/-- The point of the torus of a one-point tuple, as a diffeomorphism of smooth surfaces. -/
def tupleDiffeo : (Fin 1 → AngleTorus) ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus where
  toEquiv := Equiv.funUnique (Fin 1) AngleTorus
  contMDiff_toFun p := by
    rw [contMDiffAt_iff]
    refine ⟨(continuous_apply 0).continuousAt, ?_⟩
    refine (contDiff_apply ℝ ℂ (0 : Fin 1)).contDiffAt.contDiffWithinAt.congr_of_eventuallyEq_of_mem
      ?_ (by simp)
    filter_upwards [nhdsWithin_le_nhds ((chartAt (Fin 1 → ℂ) p).open_target.mem_nhds
      (mem_chart_target (Fin 1 → ℂ) p))] with w hw
    exact (chartAt ℂ (p 0)).right_inv (hw 0 (mem_univ _))
  contMDiff_invFun q := by
    rw [contMDiffAt_iff]
    refine ⟨(continuous_pi fun _ => continuous_id).continuousAt, ?_⟩
    refine ((contDiff_pi.2 fun _ : Fin 1 => contDiff_id).contDiffAt.contDiffWithinAt
      ).congr_of_eventuallyEq_of_mem ?_ (by simp)
    filter_upwards [nhdsWithin_le_nhds ((chartAt ℂ q).open_target.mem_nhds
      (mem_chart_target ℂ q))] with w hw
    funext k
    exact (chartAt ℂ q).right_inv hw

/-- The point of a class of the first symmetric product, as a diffeomorphism. -/
def pointDiffeo :
    SymmetricProductSpace AngleTorus 1 ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus :=
  realMk.symm.trans tupleDiffeo

/-- The point map reads the entry of a tuple. -/
theorem pointDiffeo_mk (p : Fin 1 → AngleTorus) :
    pointDiffeo (SymmetricProductSpace.mk p) = p 0 :=
  congrFun (realMk.symm_apply_apply p) 0

/-- The map of the first symmetric product of the inverse of a twist. -/
def symTwist (a : ℝ) : SymmetricProductSpace AngleTorus 1 ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ),
    𝓘(ℝ, Fin 1 → ℂ)⟯ SymmetricProductSpace AngleTorus 1 :=
  pointDiffeo.trans ((twistDiffeo a).symm.trans pointDiffeo.symm)

/-- In the point coordinate the map of the symmetric product is the inverse twist. -/
theorem pointDiffeo_symTwist (a : ℝ) (x : SymmetricProductSpace AngleTorus 1) :
    pointDiffeo (symTwist a x) = twist (-a) (pointDiffeo x) :=
  pointDiffeo.apply_symm_apply _

/-- The parameter zero gives the identity of the symmetric product. -/
theorem symTwist_zero : ⇑(symTwist 0) = id := funext fun x =>
  pointDiffeo.injective ((pointDiffeo_symTwist 0 x).trans (by rw [neg_zero, twist_zero]; rfl))

/-- The map of the symmetric product is carried by the inverse twist. -/
theorem carries_symTwist (a : ℝ) (x : SymmetricProductSpace AngleTorus 1) :
    ∃ (p : Fin 1 → AngleTorus) (σ : Fin 1 ≃ Fin 1), SymmetricProductSpace.mk p = x ∧
      SymmetricProductSpace.mk (twist (-a) ∘ p ∘ σ) = symTwist a x := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  refine ⟨p, Equiv.refl _, rfl, pointDiffeo.toEquiv.injective ?_⟩
  change pointDiffeo _ = pointDiffeo _
  rw [pointDiffeo_symTwist, pointDiffeo_mk, pointDiffeo_mk]
  rfl

/-- The derivative of the point map, in the preferred charts. -/
abbrev dPoint (x : SymmetricProductSpace AngleTorus 1) : (Fin 1 → ℂ) →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) pointDiffeo x

/-- The derivative of the point map after that of the quotient map reads the one entry. -/
theorem mfderiv_pointDiffeo_dMk (p : Fin 1 → AngleTorus) (v : Fin 1 → ℂ) :
    dPoint (realMk p) (dMk p v) = v 0 := by
  have h : HasMFDerivAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) tupleDiffeo p
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0) := by
    refine ⟨tupleDiffeo.continuous.continuousAt, ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 1 => ℂ) 0).hasFDerivAt.congr_of_eventuallyEq ?_).hasFDerivWithinAt⟩
    filter_upwards [(chartAt (Fin 1 → ℂ) p).open_target.mem_nhds
      (mem_chart_target (Fin 1 → ℂ) p)] with w hw
    exact (chartAt ℂ (p 0)).right_inv (hw 0 (mem_univ _))
  have hc := mfderiv_comp p (pointDiffeo.mdifferentiable (by simp) (realMk p))
    (realMk.mdifferentiable (by simp) p)
  have he : ⇑pointDiffeo ∘ ⇑realMk = ⇑tupleDiffeo :=
    funext fun q => congrArg tupleDiffeo (realMk.symm_apply_apply q)
  rw [he, h.mfderiv] at hc
  exact (DFunLike.congr_fun hc v).symm

/-- The derivative of the point map commutes with `i`. -/
theorem mfderiv_pointDiffeo_smul (x : SymmetricProductSpace AngleTorus 1) (ξ : Fin 1 → ℂ) :
    dPoint x (Complex.I • ξ) =
      Complex.I * dPoint x ξ := by
  obtain ⟨p, rfl⟩ := realMk.toEquiv.surjective x
  change dPoint (realMk p) _ = Complex.I * dPoint (realMk p) ξ
  obtain ⟨u, rfl⟩ : ∃ u, dMk p u = ξ := ModuliTransport.mfderiv_surjective realMk p ξ
  have hI : dMk p (Complex.I • u) = Complex.I • dMk p u :=
    ModuliTransport.intertwines_smul_I TorusModel.symmDiffeomorph (0 : ℝ) p u
  rw [← hI, mfderiv_pointDiffeo_dMk, mfderiv_pointDiffeo_dMk]
  rfl

/-- The derivative of the point map is injective. -/
theorem injective_dPoint (x : SymmetricProductSpace AngleTorus 1) :
    Function.Injective (dPoint x) := by
  obtain ⟨p, rfl⟩ := realMk.toEquiv.surjective x
  intro ξ η h
  obtain ⟨u, rfl⟩ := ModuliTransport.mfderiv_surjective realMk p ξ
  obtain ⟨v, rfl⟩ := ModuliTransport.mfderiv_surjective realMk p η
  replace h : (show Fin 1 → ℂ from u) 0 = (show Fin 1 → ℂ from v) 0 :=
    (mfderiv_pointDiffeo_dMk p u).symm.trans (h.trans (mfderiv_pointDiffeo_dMk p v))
  exact congrArg _ (funext fun k => by rw [Subsingleton.elim k 0]; exact h)

/-- The derivative of a twist on the symmetric product is that of the inverse twist. -/
theorem mfderiv_symTwist (a : ℝ) (x : SymmetricProductSpace AngleTorus 1) (ξ : Fin 1 → ℂ) :
    dPoint (symTwist a x)
        (mfderiv 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (symTwist a) x ξ) =
      twistDeriv (-a) (pointDiffeo x) (dPoint x ξ) := by
  have h₁ := mfderiv_comp x (pointDiffeo.mdifferentiable (by simp) (symTwist a x))
    ((symTwist a).mdifferentiable (by simp) x)
  have h₂ := mfderiv_comp x ((contMDiff_twist_apply (-a)).mdifferentiable (by simp) (pointDiffeo x))
    (pointDiffeo.mdifferentiable (by simp) x)
  rw [show ⇑pointDiffeo ∘ ⇑(symTwist a) = twist (-a) ∘ ⇑pointDiffeo from
    funext (pointDiffeo_symTwist a), h₂] at h₁
  exact (DFunLike.congr_fun h₁ ξ).symm

/-- The structure that a twist makes of the complex structure on the symmetric product. -/
abbrev movedI (a : ℝ) :
    ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
      TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
  NearlySymmetricTransport.transport (symTwist a)
    (complexStructurePath (SymmetricProductSpace AngleTorus 1))

/-- The carried structure is a path of nearly symmetric structures for every open set of classes
of points with first angle of positive cosine and every Hermitian metric. -/
theorem isNearlySymmetricPathFor_moved (a : ℝ) {V : Set (SymmetricProductSpace AngleTorus 1)}
    (hV : ∀ x ∈ V, 0 < ((pointDiffeo x).1 : ℂ).re)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : AngleTorus => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : ∀ (p : AngleTorus) (v w : ℂ),
      g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (movedI a) := by
  have hint := NearlySymmetricTransport.intertwines_transport (symTwist a)
    (complexStructurePath (SymmetricProductSpace AngleTorus 1))
  -- in the coordinate of the torus the field is `H ∘ i ∘ H⁻¹` for the derivative `H` of the twist
  have key : ∀ (s : ℝ) (y : SymmetricProductSpace AngleTorus 1) (η : Fin 1 → ℂ),
      ∃ ζ : ℂ, twistDeriv (-a) (twist a (pointDiffeo y)) ζ =
          dPoint y η ∧
        dPoint y (movedI a s y η) =
          twistDeriv (-a) (twist a (pointDiffeo y)) (Complex.I * ζ) := by
    intro s y η
    obtain ⟨x, rfl⟩ : ∃ x, symTwist a x = y :=
      ⟨(symTwist a).symm y, (symTwist a).apply_symm_apply y⟩
    obtain ⟨ξ, rfl⟩ := ModuliTransport.mfderiv_surjective (symTwist a) x η
    have hp : twist a (pointDiffeo (symTwist a x)) = pointDiffeo x := by
      rw [pointDiffeo_symTwist]
      simpa only [neg_neg] using twist_neg_apply (-a) (pointDiffeo x)
    rw [hp]
    refine ⟨dPoint x ξ, (mfderiv_symTwist a x ξ).symm, ?_⟩
    exact (congrArg (dPoint _) (hint s x ξ).symm).trans ((mfderiv_symTwist a x _).trans
      (congrArg _ (mfderiv_pointDiffeo_smul x ξ)))
  refine ⟨ModuliTransport.isAlmostComplexPath_of_intertwines hint
    ComplexStructurePath.isAlmostComplexPath_smul_I, fun s _ y hy η => ?_,
    fun s _ p hp v w hv hw => ?_⟩
  · obtain ⟨ζ, hζ, he⟩ := key s y η
    have hfix : twist a (pointDiffeo y) = pointDiffeo y :=
      twist_eq_self_of_nonneg a (hV y hy).le
    rw [hfix, twistDeriv_eq_id _ (hV y hy)] at hζ he
    change ζ = _ at hζ
    change _ = Complex.I * ζ at he
    rw [hζ, ← mfderiv_pointDiffeo_smul] at he
    exact injective_dPoint y he
  · obtain ⟨ζ, hζ, he⟩ := key s (realMk p) (dMk p v)
    rw [mfderiv_pointDiffeo_dMk] at hζ
    rw [mfderiv_mk_eq, mfderiv_mk_eq] at hw
    change dMk p w = movedI a s (realMk p) (dMk p v) at hw
    rw [← hw, mfderiv_pointDiffeo_dMk] at he
    have hζ0 : ζ ≠ 0 := fun h => hv <| funext fun k => by
      rw [h] at hζ
      rw [Subsingleton.elim k 0]
      exact hζ.symm.trans (map_zero _)
    rw [Fin.sum_univ_one]
    set H := twistDeriv (-a) (twist a (pointDiffeo (realMk p)))
    have hgI : g.inner (p 0) (Complex.I * v 0) (w 0) =
        g.inner (p 0) (1 : ℂ) (1 : ℂ) * (starRingEnd ℂ (v 0) * w 0).im :=
      inner_I_mul_eq (L := g.inner (p 0)) (g.symm (p 0)) (hg (p 0)) (v 0) (w 0)
    rw [hgI, ← hζ, he, im_conj_mul_map]
    refine mul_pos (g.pos (p 0) (1 : ℂ) (show (1 : ℂ) ≠ 0 from one_ne_zero))
      (mul_pos (twist_det_pos _ _) ?_)
    have hre : (starRingEnd ℂ ζ * (Complex.I * ζ)).im = Complex.normSq ζ := by
      simp [Complex.normSq_apply]
    rw [hre]
    exact Complex.normSq_pos.2 hζ0

end FloerTheory.TorusTwist
