import Canon.Lemmas.Bordism.Higher.UnitSphereTangent
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.ExactPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.LeftInverse
import Canon.SymplecticKhovanov.Invariant.SpherePower
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Paths of sphere bundles over exact Lagrangians

The product of a path of exact Lagrangian submanifolds with the real unit sphere of a complex space
is such a path.  So are the images of these products under exact maps, as they arise for families of
relative vanishing cycles.

## Main results

* `FurtherTheory.SymplecticKhovanov.IsExactPath.prod`
* `FurtherTheory.SymplecticKhovanov.IsExactPath.exists_sphereBundle`
* `FurtherTheory.SymplecticKhovanov.isSpherePower_sphereBundle`
-/

open Set Function EmbeddedKahler Module Metric
open scoped ContDiff InnerProductSpace

noncomputable section

namespace FurtherTheory.SymplecticKhovanov

section Product

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] {d e : ℕ} {A : Set E} {S : Set V}

/-- The points of the product of two Hermitian spaces with components in the sets `A` and `S`. -/
def hermitianProd (A : Set E) (S : Set V) : Set (WithLp 2 (E × V)) := {z | z.fst ∈ A ∧ z.snd ∈ S}

/-- The first component is smooth. -/
theorem contDiff_withLp_fst : ContDiff ℝ ∞ fun z : WithLp 2 (E × V) => z.fst :=
  (WithLp.fstL 2 ℝ E V).contDiff

/-- The second component is smooth. -/
theorem contDiff_withLp_snd : ContDiff ℝ ∞ fun z : WithLp 2 (E × V) => z.snd :=
  (WithLp.sndL 2 ℝ E V).contDiff

/-- The point with given components depends smoothly on them. -/
theorem contDiff_toLp_prod : ContDiff ℝ ∞ fun z : E × V => WithLp.toLp 2 z :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ E V).symm.contDiff

/-- Products of compact sets are compact. -/
theorem isCompact_hermitianProd (hA : IsCompact A) (hS : IsCompact S) :
    IsCompact (hermitianProd A S) := by
  have h : hermitianProd A S = WithLp.toLp 2 '' A ×ˢ S := by
    ext z
    exact ⟨fun hz => ⟨(z.fst, z.snd), hz, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact hx⟩
  rw [h]
  exact (hA.prod hS).image contDiff_toLp_prod.continuous

/-- Products of submanifolds are submanifolds. -/
theorem isSubmanifold_hermitianProd [FiniteDimensional ℂ E] [FiniteDimensional ℂ V]
    (hA : HigherBord.IsSubmanifold d A) (hS : HigherBord.IsSubmanifold e S) :
    HigherBord.IsSubmanifold (d + e) (hermitianProd A S) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : FiniteDimensional ℝ V := FiniteDimensional.complexToReal V
  rintro z ⟨hz, hz'⟩
  obtain ⟨c, F, hc, hF, hFz, U, hU, hzU, hAU⟩ := hA _ hz
  obtain ⟨c', F', hc', hF', hFz', U', hU', hzU', hSU'⟩ := hS _ hz'
  let L := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := (Fin c → ℝ) × (Fin c' → ℝ))
    (F := Fin (c + c') → ℝ) (by simp)
  have h1 : HasFDerivAt (fun z : WithLp 2 (E × V) => L (F z.fst, F' z.snd))
      (L.toContinuousLinearMap.comp (((fderiv ℝ F z.fst).comp (WithLp.fstL 2 ℝ E V)).prod
        ((fderiv ℝ F' z.snd).comp (WithLp.sndL 2 ℝ E V)))) z :=
    L.toContinuousLinearMap.hasFDerivAt.comp z
      (((hF.differentiable (by simp) _).hasFDerivAt.comp z
        (WithLp.fstL 2 ℝ E V).hasFDerivAt).prodMk
          ((hF'.differentiable (by simp) _).hasFDerivAt.comp z (WithLp.sndL 2 ℝ E V).hasFDerivAt))
  refine ⟨c + c', fun z => L (F z.fst, F' z.snd), ?_,
    L.contDiff.comp ((hF.comp contDiff_withLp_fst).prodMk (hF'.comp contDiff_withLp_snd)), ?_,
    {z | z.fst ∈ U ∧ z.snd ∈ U'}, (hU.preimage (WithLp.fstL 2 ℝ E V).continuous).inter
      (hU'.preimage (WithLp.sndL 2 ℝ E V).continuous), ⟨hzU, hzU'⟩, ?_⟩
  · rw [(WithLp.linearEquiv 2 ℝ (E × V)).finrank_eq, finrank_prod]
    omega
  · rw [h1.fderiv]
    refine L.surjective.comp fun y => ?_
    obtain ⟨v, hv⟩ := hFz y.1
    obtain ⟨w, hw⟩ := hFz' y.2
    exact ⟨WithLp.toLp 2 (v, w), Prod.ext hv hw⟩
  · ext z
    have h2 := Set.ext_iff.1 hAU z.fst
    have h3 := Set.ext_iff.1 hSU' z.snd
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, map_eq_zero_iff _ L.injective,
      Prod.mk_eq_zero, hermitianProd, mem_ofPred_eq] at h2 h3 ⊢
    tauto

/-- Both components of a tangent vector of a product are tangent. -/
theorem tangent_hermitianProd {z v : WithLp 2 (E × V)}
    (hv : v ∈ tangent (hermitianProd A S) z) :
    v.fst ∈ tangent A z.fst ∧ v.snd ∈ tangent S z.snd := by
  have h1 := fderiv_mem_tangent (f := WithLp.fstL 2 ℝ E V) (B := A)
    (WithLp.fstL 2 ℝ E V).differentiableAt (fun z hz => hz.1) hv
  have h2 := fderiv_mem_tangent (f := WithLp.sndL 2 ℝ E V) (B := S)
    (WithLp.sndL 2 ℝ E V).differentiableAt (fun z hz => hz.2) hv
  rw [ContinuousLinearMap.fderiv] at h1 h2
  exact ⟨h1, h2⟩

/-- The Liouville form of a product. -/
theorem liouvilleForm_withLp (z v : WithLp 2 (E × V)) :
    liouvilleForm z v = liouvilleForm z.fst v.fst + liouvilleForm z.snd v.snd := by
  simp only [liouvilleForm, symplecticForm, WithLp.prod_inner_apply, Complex.add_im, add_div]
  rfl

/-- **The product of a path of exact Lagrangians with a compact submanifold on which the Liouville
form vanishes.** -/
theorem IsExactPath.prod [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] {F : ℝ → Set E}
    {f : ℝ → E → E} (h : IsExactPath d F A f) (hc : IsCompact S) (hS : HigherBord.IsSubmanifold e S)
    (h0 : ∀ v ∈ S, ∀ w ∈ tangent S v, liouvilleForm v w = 0) :
    IsExactPath (d + e) (fun r => hermitianProd (F r) S) (hermitianProd A S)
      fun r z => WithLp.toLp 2 (f r z.fst, z.snd) := by
  have hd : ∀ r (z v : WithLp 2 (E × V)), fderiv ℝ (fun z : WithLp 2 (E × V) =>
      WithLp.toLp 2 (f r z.fst, z.snd)) z v = WithLp.toLp 2 (fderiv ℝ (f r) z.fst v.fst, v.snd) :=
      fun r z v => by
    have h1 := (WithLp.prodContinuousLinearEquiv 2 ℝ E V).symm.toContinuousLinearMap.hasFDerivAt
      |>.comp z (((differentiable_of_uncurry h.contDiff r z.fst).hasFDerivAt.comp z
        (WithLp.fstL 2 ℝ E V).hasFDerivAt).prodMk (WithLp.sndL 2 ℝ E V).hasFDerivAt)
    exact DFunLike.congr_fun h1.fderiv v
  obtain ⟨k, hk, hk'⟩ := h.exact
  refine ⟨isCompact_hermitianProd h.isCompact hc, isSubmanifold_hermitianProd h.isSubmanifold hS,
    ?_, ?_, ?_, ?_, ?_, fun r z => k r z.fst, ?_, ?_⟩
  · exact contDiff_toLp_prod.comp ((h.contDiff.comp (contDiff_fst.prodMk
      (contDiff_withLp_fst.comp contDiff_snd))).prodMk (contDiff_withLp_snd.comp contDiff_snd))
  · intro z hz
    simp only [h.zero _ hz.1]
    rfl
  · exact fun r hr z hz => ⟨h.mapsTo r hr hz.1, hz.2⟩
  · intro r hr z hz w hw hzw
    have h1 := congrArg WithLp.fst hzw
    have h2 := congrArg WithLp.snd hzw
    exact WithLp.ofLp_injective 2 (Prod.ext (h.injOn r hr hz.1 hw.1 h1) h2)
  · intro r hr z hz v hv hv0
    rw [hd] at hv0
    have h1 := congrArg WithLp.fst hv0
    have h2 := congrArg WithLp.snd hv0
    exact WithLp.ofLp_injective 2 (Prod.ext
      (h.injective_fderiv r hr _ hz.1 _ (tangent_hermitianProd hv).1 h1) h2)
  · exact hk.comp (contDiff_fst.prodMk (contDiff_withLp_fst.comp contDiff_snd))
  · intro r hr z hz v hv
    obtain ⟨h1, h2⟩ := tangent_hermitianProd hv
    have h3 : fderiv ℝ (fun z : WithLp 2 (E × V) => k r z.fst) z v =
        fderiv ℝ (k r) z.fst v.fst :=
      DFunLike.congr_fun ((differentiable_of_uncurry hk r z.fst).hasFDerivAt.comp z
        (WithLp.fstL 2 ℝ E V).hasFDerivAt).fderiv v
    rw [hd, h3, ← hk' r hr _ hz.1 _ h1, liouvilleForm_withLp]
    exact add_eq_left.2 (h0 _ hz.2 _ h2)

end Product

section Sphere

/-- The complex vector with given real coordinates. -/
def complexify : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℂ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i => (v i : ℂ)
      map_add' := fun v w => by ext i; simp
      map_smul' := fun c v => by ext i; simp }

/-- The real parts of the coordinates. -/
def realPart : EuclideanSpace ℂ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 fun i => (v i).re
      map_add' := fun v w => by ext i; simp
      map_smul' := fun c v => by ext i; simp }

/-- The imaginary parts of the coordinates. -/
def imagPart : EuclideanSpace ℂ (Fin 3) →L[ℝ] Fin 3 → ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i => (v i).im
      map_add' := fun v w => by ext i; simp
      map_smul' := fun c v => by ext i; simp }

/-- The real unit sphere of the complex three-space. -/
def realSphere : Set (EuclideanSpace ℂ (Fin 3)) :=
  {v | realPart v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧ imagPart v = 0}

theorem realPart_complexify (v : EuclideanSpace ℝ (Fin 3)) : realPart (complexify v) = v := by
  ext i
  simp [realPart, complexify]

theorem complexify_realPart {v : EuclideanSpace ℂ (Fin 3)} (hv : imagPart v = 0) :
    complexify (realPart v) = v := by
  ext i
  exact Complex.ext (by simp [realPart, complexify])
    (by simpa [complexify, imagPart] using (congrFun hv i).symm)

theorem complexify_mem_realSphere {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ sphere 0 1) :
    complexify v ∈ realSphere :=
  ⟨by rwa [realPart_complexify], by ext i; simp [imagPart, complexify]⟩

theorem isCompact_realSphere : IsCompact realSphere := by
  have h : realSphere = complexify '' sphere 0 1 :=
    Subset.antisymm (fun v hv => ⟨_, hv.1, complexify_realPart hv.2⟩)
      (image_subset_iff.2 fun _ hv => complexify_mem_realSphere hv)
  rw [h]
  exact (isCompact_sphere _ _).image complexify.continuous

/-- The real sphere is a surface. -/
theorem isSubmanifold_realSphere : HigherBord.IsSubmanifold 2 realSphere := fun v hv => by
  let L := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := (Fin 1 → ℝ) × (Fin 3 → ℝ))
    (F := Fin 4 → ℝ) (by simp)
  obtain ⟨hF, hs, U, hU, hvU, h⟩ := HigherBord.isLocalEquation_unitSphere hv.1
  have h1 : HasFDerivAt (fun v => L (HigherBord.unitSphereEquation (realPart v), imagPart v))
      (L.toContinuousLinearMap.comp (((fderiv ℝ HigherBord.unitSphereEquation (realPart v)).comp
        realPart).prod imagPart)) v :=
    L.toContinuousLinearMap.hasFDerivAt.comp v
      (((hF.differentiable (by simp) _).hasFDerivAt.comp v realPart.hasFDerivAt).prodMk
        imagPart.hasFDerivAt)
  refine ⟨4, fun v => L (HigherBord.unitSphereEquation (realPart v), imagPart v), ?_,
    L.contDiff.comp ((hF.comp realPart.contDiff).prodMk imagPart.contDiff), ?_,
    realPart ⁻¹' U, hU.preimage realPart.continuous, hvU, ?_⟩
  · rw [finrank_real_of_complex]
    simp
  · rw [h1.fderiv]
    refine L.surjective.comp fun y => ?_
    obtain ⟨w, hw⟩ := hs y.1
    exact ⟨WithLp.toLp 2 fun i => ⟨w i, y.2 i⟩, Prod.ext hw rfl⟩
  · ext w
    have h2 := Set.ext_iff.1 h (realPart w)
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, map_eq_zero_iff _ L.injective,
      Prod.mk_eq_zero, realSphere, mem_ofPred_eq] at h2 ⊢
    tauto

/-- Tangent vectors of the real sphere are real and orthogonal to the radius. -/
theorem tangent_realSphere {v w : EuclideanSpace ℂ (Fin 3)} (hv : v ∈ realSphere)
    (hw : w ∈ tangent realSphere v) : inner ℝ (realPart v) (realPart w) = 0 ∧ imagPart w = 0 := by
  have h1 := fderiv_apply_eq_of_eqOn (f := fun v => ‖realPart v‖ ^ 2) (g := fun _ => 1)
    (((contDiff_norm_sq ℝ).comp realPart.contDiff).differentiable (by simp : (∞ : ℕ∞ω) ≠ 0) v)
    (differentiableAt_const _) (fun v hv => by simp [mem_sphere_zero_iff_norm.1 hv.1]) hv hw
  have h2 := fderiv_apply_eq_of_eqOn (f := imagPart) (g := fun _ => 0) imagPart.differentiableAt
    (differentiableAt_const _) (fun v hv => hv.2) hv hw
  have h3 := (hasStrictFDerivAt_norm_sq (realPart v)).hasFDerivAt.comp v realPart.hasFDerivAt
  have h4 : fderiv ℝ (fun v => ‖realPart v‖ ^ 2) v = _ := h3.fderiv
  exact ⟨by simpa [h4] using h1, by simpa using h2⟩

/-- The Liouville form vanishes on the real sphere. -/
theorem liouvilleForm_realSphere {v w : EuclideanSpace ℂ (Fin 3)} (hv : v ∈ realSphere)
    (hw : w ∈ tangent realSphere v) : liouvilleForm v w = 0 := by
  have h1 := fun i => congrFun hv.2 i
  have h2 := fun i => congrFun (tangent_realSphere hv hw).2 i
  simp only [imagPart, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    Pi.zero_apply] at h1 h2
  simp [liouvilleForm, symplecticForm, PiLp.inner_apply, h1, h2]

variable {E E' : Type*} {A : Set E}

/-- The real coordinates of a point of the product with the complex three-space. -/
def realCoord (z : WithLp 2 (E × EuclideanSpace ℂ (Fin 3))) : E × EuclideanSpace ℝ (Fin 3) :=
  (z.fst, realPart z.snd)

/-- The point with given real coordinates. -/
def ofRealCoord (z : E × EuclideanSpace ℝ (Fin 3)) : WithLp 2 (E × EuclideanSpace ℂ (Fin 3)) :=
  WithLp.toLp 2 (z.1, complexify z.2)

theorem realCoord_ofRealCoord (z : E × EuclideanSpace ℝ (Fin 3)) : realCoord (ofRealCoord z) = z :=
  Prod.ext rfl (realPart_complexify z.2)

theorem ofRealCoord_realCoord {z : WithLp 2 (E × EuclideanSpace ℂ (Fin 3))}
    (hz : z ∈ hermitianProd A realSphere) : ofRealCoord (realCoord z) = z :=
  WithLp.ofLp_injective 2 (Prod.ext rfl (complexify_realPart hz.2.2))

variable [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem contDiff_realCoord : ContDiff ℝ ∞ (realCoord (E := E)) :=
  contDiff_withLp_fst.prodMk (realPart.contDiff.comp contDiff_withLp_snd)

theorem contDiff_ofRealCoord : ContDiff ℝ ∞ (ofRealCoord (E := E)) :=
  contDiff_toLp_prod.comp (contDiff_fst.prodMk (complexify.contDiff.comp contDiff_snd))

/-- The real coordinates are linear. -/
theorem hasFDerivAt_realCoord (z : WithLp 2 (E × EuclideanSpace ℂ (Fin 3))) :
    HasFDerivAt realCoord ((WithLp.fstL 2 ℝ E (EuclideanSpace ℂ (Fin 3))).prod
      (realPart.comp (WithLp.sndL 2 ℝ E (EuclideanSpace ℂ (Fin 3))))) z :=
  (WithLp.fstL 2 ℝ E (EuclideanSpace ℂ (Fin 3))).hasFDerivAt.prodMk
    (realPart.comp (WithLp.sndL 2 ℝ E (EuclideanSpace ℂ (Fin 3)))).hasFDerivAt

/-- The derivative of a function of the real coordinates. -/
theorem fderiv_comp_realCoord {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : E × EuclideanSpace ℝ (Fin 3) → V} {z : WithLp 2 (E × EuclideanSpace ℂ (Fin 3))}
    (hg : DifferentiableAt ℝ g (realCoord z)) (v : WithLp 2 (E × EuclideanSpace ℂ (Fin 3))) :
    fderiv ℝ (fun z => g (realCoord z)) z v = fderiv ℝ g (realCoord z) (realCoord v) := by
  have h := hg.hasFDerivAt.comp z (hasFDerivAt_realCoord z)
  exact DFunLike.congr_fun h.fderiv v

variable [FiniteDimensional ℂ E] [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
  [FiniteDimensional ℂ E'] {d : ℕ}

omit [FiniteDimensional ℂ E] in
/-- A vector tangent to the product with the real sphere vanishes if its real coordinates do. -/
theorem eq_zero_of_realCoord {z v : WithLp 2 (E × EuclideanSpace ℂ (Fin 3))}
    (hz : z ∈ hermitianProd A realSphere) (hv : v ∈ tangent (hermitianProd A realSphere) z)
    (h : (realCoord v).1 = 0 ∧ (realCoord v).2 = 0) : v = 0 := by
  have h1 := complexify_realPart (tangent_realSphere hz.2 (tangent_hermitianProd hv).2).2
  rw [show realPart v.snd = 0 from h.2, map_zero] at h1
  exact WithLp.ofLp_injective 2 (Prod.ext h.1 h1.symm)

/-- An embedding of a sphere bundle has a smooth left inverse. -/
theorem exists_leftInverse_sphereBundle (hA : IsCompact A) (hAd : HigherBord.IsSubmanifold d A)
    {Ξ : E × EuclideanSpace ℝ (Fin 3) → E'} (hΞ : ContDiff ℝ ∞ Ξ) (hi : InjOn Ξ (A ×ˢ sphere 0 1))
    (him : ∀ k ∈ A, ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ k' ∈ tangent A k, ∀ v',
      inner ℝ v v' = 0 → fderiv ℝ Ξ (k, v) (k', v') = 0 → k' = 0 ∧ v' = 0) :
    ∃ Λ : E' → E × EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ Λ ∧
      ∀ z ∈ A ×ˢ sphere 0 1, Λ (Ξ z) = z := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : FiniteDimensional ℝ E' := FiniteDimensional.complexToReal E'
  have hz : ∀ z ∈ hermitianProd A realSphere, realCoord z ∈ A ×ˢ sphere 0 1 := fun z hz =>
    ⟨hz.1, hz.2.1⟩
  obtain ⟨ρ, hρ, hρ'⟩ := SeidelSmith.exists_leftInverse (P := ℝ) (A := univ)
    (isCompact_hermitianProd hA isCompact_realSphere)
    (isSubmanifold_hermitianProd hAd isSubmanifold_realSphere) isClosed_univ
    (f := fun z => Ξ (realCoord z.2)) (hΞ.comp (contDiff_realCoord.comp contDiff_snd))
    (fun _ _ z hz' w hw h => by
      rw [← ofRealCoord_realCoord hz', ← ofRealCoord_realCoord hw, hi (hz z hz') (hz w hw) h])
    fun r _ z hz' v hv h => by
      have hv' : v ∈ tangent (hermitianProd A realSphere) z := Submodule.subset_span hv
      have h1 : ContDiff ℝ ∞ fun z : ℝ × WithLp 2 (E × EuclideanSpace ℂ (Fin 3)) =>
          Ξ (realCoord z.2) := hΞ.comp (contDiff_realCoord.comp contDiff_snd)
      rw [← SeidelSmith.fderiv_section (h1.differentiable (by simp) _),
        fderiv_comp_realCoord (hΞ.differentiable (by simp) _)] at h
      exact eq_zero_of_realCoord hz' hv' (him _ hz'.1 _ hz'.2.1 _ (tangent_hermitianProd hv').1 _
        (tangent_realSphere hz'.2 (tangent_hermitianProd hv').2).1 h)
  refine ⟨fun y => realCoord (ρ (0, y)), contDiff_realCoord.comp (hρ.comp
    (contDiff_const.prodMk contDiff_id)), fun z hz => ?_⟩
  have h1 := hρ' 0 trivial (ofRealCoord z) ⟨hz.1, complexify_mem_realSphere hz.2⟩
  simp only [realCoord_ofRealCoord] at h1
  simp only [h1, realCoord_ofRealCoord]

/-- Exact maps carry sphere bundles over paths of exact Lagrangians to paths of such. -/
theorem IsExactPath.sphereBundle {F : ℝ → Set E} {f : ℝ → E → E} (hf : IsExactPath d F A f)
    {F' : ℝ → Set E'} {Ξ : ℝ × E × EuclideanSpace ℝ (Fin 3) → E'}
    {Λ : E' → E × EuclideanSpace ℝ (Fin 3)} {m : ℝ × E × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hΞ : ContDiff ℝ ∞ Ξ) (hΛ : ContDiff ℝ ∞ Λ) (hm : ContDiff ℝ ∞ m)
    (hinv : ∀ z ∈ A ×ˢ sphere 0 1, Λ (Ξ (0, z)) = z)
    (hmaps : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (fun z => Ξ (r, z)) (F r ×ˢ sphere 0 1) (F' r))
    (hinj : ∀ r ∈ Icc (0 : ℝ) 1, InjOn (fun z => Ξ (r, z)) (F r ×ˢ sphere 0 1))
    (hexact : ∀ r ∈ Icc (0 : ℝ) 1, ∀ k ∈ F r, ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ k' ∈ tangent (F r) k, ∀ v', inner ℝ v v' = 0 →
        (fderiv ℝ Ξ (r, k, v) (0, k', v') = 0 → k' = 0 ∧ v' = 0) ∧
          liouvilleForm (Ξ (r, k, v)) (fderiv ℝ Ξ (r, k, v) (0, k', v')) =
            liouvilleForm k k' + fderiv ℝ m (r, k, v) (0, k', v')) :
    IsExactPath (d + 2) F' ((fun z => Ξ (0, z)) '' A ×ˢ sphere 0 1) fun r y =>
      Ξ (r, f r (Λ y).1, (Λ y).2) := by
  have hcoord : ∀ r, ∀ z ∈ hermitianProd (F r) realSphere, realCoord z ∈ F r ×ˢ sphere 0 1 :=
    fun r z hz => ⟨hz.1, hz.2.1⟩
  have hΦ : ContDiff ℝ ∞ (uncurry fun r z => Ξ (r, realCoord z)) :=
    hΞ.comp (contDiff_fst.prodMk (contDiff_realCoord.comp contDiff_snd))
  have hκ : ContDiff ℝ ∞ (uncurry fun r z => m (r, realCoord z)) :=
    hm.comp (contDiff_fst.prodMk (contDiff_realCoord.comp contDiff_snd))
  have hd : ∀ r z v, fderiv ℝ (fun z => Ξ (r, realCoord z)) z v =
      fderiv ℝ Ξ (r, realCoord z) (0, realCoord v) := fun r z v => by
    rw [fderiv_comp_realCoord (g := fun z => Ξ (r, z))
      (differentiable_of_uncurry (g := fun r z => Ξ (r, z)) hΞ r _),
      SeidelSmith.fderiv_section (hΞ.differentiable (by simp) _)]
  have hd' : ∀ r z v, fderiv ℝ (fun z => m (r, realCoord z)) z v =
      fderiv ℝ m (r, realCoord z) (0, realCoord v) := fun r z v => by
    rw [fderiv_comp_realCoord (g := fun z => m (r, z))
      (differentiable_of_uncurry (g := fun r z => m (r, z)) hm r _),
      SeidelSmith.fderiv_section (hm.differentiable (by simp) _)]
  have key := (hf.prod isCompact_realSphere isSubmanifold_realSphere
    fun v hv w hw => liouvilleForm_realSphere hv hw).comp (F' := F')
      (Φ := fun r z => Ξ (r, realCoord z)) (Ψ := fun y => ofRealCoord (Λ y)) hΦ
      (contDiff_ofRealCoord.comp hΛ)
      (fun z hz => (congrArg ofRealCoord (hinv (realCoord z) ⟨hz.1, hz.2.1⟩)).trans
        (ofRealCoord_realCoord hz))
      (fun r hr z hz => hmaps r hr (hcoord r z hz))
      (fun r hr z hz w hw hzw => by
        rw [← ofRealCoord_realCoord hz, ← ofRealCoord_realCoord hw,
          hinj r hr (hcoord r z hz) (hcoord r w hw) hzw])
      (fun r hr z hz v hv hv0 => by
        have h1 := tangent_hermitianProd hv
        rw [hd] at hv0
        exact eq_zero_of_realCoord hz hv ((hexact r hr _ hz.1 _ hz.2.1 _ h1.1 _
          (tangent_realSphere hz.2 h1.2).1).1 hv0))
      (c := fun _ => 1) contDiff_const hκ
      fun r hr z hz v hv => by
        have h1 := tangent_hermitianProd hv
        rw [hd, hd', liouvilleForm_withLp, liouvilleForm_realSphere hz.2 h1.2, add_zero, one_mul]
        exact (hexact r hr _ hz.1 _ hz.2.1 _ h1.1 _ (tangent_realSphere hz.2 h1.2).1).2
  have himage : (fun z => Ξ (0, z)) '' A ×ˢ sphere 0 1 =
      (fun z => Ξ (0, realCoord z)) '' hermitianProd A realSphere := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, ⟨hk, hv⟩, rfl⟩
      exact ⟨ofRealCoord z, ⟨hk, complexify_mem_realSphere hv⟩,
        congrArg (fun z => Ξ (0, z)) (realCoord_ofRealCoord z)⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨realCoord z, ⟨hz.1, hz.2.1⟩, rfl⟩
  have hfun : (fun r y => Ξ (r, realCoord (WithLp.toLp 2 (f r (ofRealCoord (Λ y)).fst,
      (ofRealCoord (Λ y)).snd)))) = fun r y => Ξ (r, f r (Λ y).1, (Λ y).2) := by
    funext r y
    have h1 := realCoord_ofRealCoord (f r (Λ y).1, (Λ y).2)
    rw [← h1]
    rfl
  rw [himage, ← hfun]
  exact key

omit [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] in
/-- The derivative of a map with the parameter fixed. -/
theorem fderiv_parameter {P V W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {g : (P × E) × V → W} {p : P} {x : E} {y : V}
    (hg : DifferentiableAt ℝ g ((p, x), y)) (x' : E) (y' : V) :
    fderiv ℝ (fun z : E × V => g ((p, z.1), z.2)) (x, y) (x', y') =
      fderiv ℝ g ((p, x), y) ((0, x'), y') := by
  have h : HasFDerivAt (fun z : E × V => ((p, z.1), z.2))
      (((0 : E × V →L[ℝ] P).prod (.fst ℝ E V)).prod (.snd ℝ E V)) (x, y) :=
    ((hasFDerivAt_const p _).prodMk hasFDerivAt_fst).prodMk hasFDerivAt_snd
  exact DFunLike.congr_fun (hg.hasFDerivAt.comp (x, y) h).fderiv (x', y')

/-- **Families of embeddings of sphere bundles** over the members of a path of exact Lagrangians
give a path of exact Lagrangians, if they respect the Liouville forms up to differentials. -/
theorem IsExactPath.exists_sphereBundle {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : ℝ → Set E} {f : ℝ → E → E} (hf : IsExactPath d F A f) {p : ℝ → P} (hp : ContDiff ℝ ∞ p)
    {F' : ℝ → Set E'} {Ξ : (P × E) × EuclideanSpace ℝ (Fin 3) → E'}
    {m : (P × E) × EuclideanSpace ℝ (Fin 3) → ℝ} (hΞ : ContDiff ℝ ∞ Ξ) (hm : ContDiff ℝ ∞ m)
    (hmaps : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (fun z : E × EuclideanSpace ℝ (Fin 3) =>
      Ξ ((p r, z.1), z.2)) (F r ×ˢ sphere 0 1) (F' r))
    (hinj : ∀ r ∈ Icc (0 : ℝ) 1, InjOn (fun z : E × EuclideanSpace ℝ (Fin 3) =>
      Ξ ((p r, z.1), z.2)) (F r ×ˢ sphere 0 1))
    (hexact : ∀ r ∈ Icc (0 : ℝ) 1, ∀ k ∈ F r, ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ k' ∈ tangent (F r) k, ∀ v', inner ℝ v v' = 0 →
        (fderiv ℝ Ξ ((p r, k), v) ((0, k'), v') = 0 → k' = 0 ∧ v' = 0) ∧
          liouvilleForm (Ξ ((p r, k), v)) (fderiv ℝ Ξ ((p r, k), v) ((0, k'), v')) =
            liouvilleForm k k' + fderiv ℝ m ((p r, k), v) ((0, k'), v')) :
    ∃ g, IsExactPath (d + 2) F' ((fun z => Ξ ((p 0, z.1), z.2)) '' A ×ˢ sphere 0 1) g ∧
      ∀ r, g r '' ((fun z => Ξ ((p 0, z.1), z.2)) '' A ×ˢ sphere 0 1) =
        (fun z => Ξ ((p r, z.1), z.2)) '' (f r '' A) ×ˢ sphere 0 1 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hA : A ⊆ F 0 := fun y hy => hf.zero y hy ▸ hf.mapsTo 0 h0 hy
  let q : ℝ × E × EuclideanSpace ℝ (Fin 3) → (P × E) × EuclideanSpace ℝ (Fin 3) := fun z =>
    ((p z.1, z.2.1), z.2.2)
  have hq : ContDiff ℝ ∞ q := ((hp.comp contDiff_fst).prodMk (contDiff_fst.comp
    contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd)
  obtain ⟨Λ, hΛ, hΛ'⟩ := exists_leftInverse_sphereBundle hf.isCompact hf.isSubmanifold
    (Ξ := fun z => Ξ (q (0, z))) (hΞ.comp (hq.comp (contDiff_const.prodMk contDiff_id)))
    ((hinj 0 h0).mono (prod_mono hA Subset.rfl)) fun k hk v hv k' hk' v' hv' h =>
      (hexact 0 h0 k (hA hk) v hv k' (Submodule.span_mono (tangentConeAt_mono hA) hk') v' hv').1
        ((fderiv_parameter (hΞ.differentiable (by simp) _) k' v').symm.trans h)
  refine ⟨_, hf.sphereBundle (Ξ := fun z => Ξ (q z)) (m := fun z => m (q z)) (hΞ.comp hq) hΛ
    (hm.comp hq) hΛ' hmaps hinj fun r hr k hk v hv k' hk' v' hv' => ?_, fun r => ?_⟩
  · have h1 := (SeidelSmith.fderiv_section (F := fun z => Ξ (q z)) (x := (k, v))
      ((hΞ.comp hq).differentiable (by simp) (r, k, v)) (k', v')).symm.trans
        (fderiv_parameter (p := p r) (hΞ.differentiable (by simp) _) k' v')
    have h2 := (SeidelSmith.fderiv_section (F := fun z => m (q z)) (x := (k, v))
      ((hm.comp hq).differentiable (by simp) (r, k, v)) (k', v')).symm.trans
        (fderiv_parameter (p := p r) (hm.differentiable (by simp) _) k' v')
    rw [h1, h2]
    exact hexact r hr k hk v hv k' hk' v' hv'
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨(f r z.1, z.2), ⟨mem_image_of_mem _ hz.1, hz.2⟩, ?_⟩
    exact congrArg (fun z => Ξ ((p r, f r z.1), z.2)) (hΛ' z hz).symm
  · rintro _ ⟨⟨_, v⟩, ⟨⟨k, hk, rfl⟩, hv⟩, rfl⟩
    refine ⟨Ξ (q (0, k, v)), ⟨(k, v), ⟨hk, hv⟩, rfl⟩, ?_⟩
    exact congrArg (fun z => Ξ ((p r, f r z.1), z.2)) (hΛ' (k, v) ⟨hk, hv⟩)

end Sphere

/-- The sphere bundle over a product of spheres is such a product. -/
theorem isSpherePower_sphereBundle {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {A : Set E} {n : ℕ}
    (hA : SymplecticKhovanov.IsSpherePower n A)
    {Ξ : E × EuclideanSpace ℝ (Fin 3) → E'} {Λ : E' → E × EuclideanSpace ℝ (Fin 3)}
    (hΞ : ContDiff ℝ ∞ Ξ) (hΛ : ContDiff ℝ ∞ Λ)
    (hinv : ∀ k ∈ A, ∀ v ∈ sphere 0 1, Λ (Ξ (k, v)) = (k, v)) :
    SymplecticKhovanov.IsSpherePower (n + 1) (Ξ '' A ×ˢ sphere 0 1) := by
  obtain ⟨f, g, hf, hg, hfb, hfg⟩ := hA
  have hmem : ∀ x : Fin (n + 1) → EuclideanSpace ℝ (Fin 3), x ∈ univ.pi (fun _ => sphere 0 1) →
      f (Fin.tail x) ∈ A ∧ x 0 ∈ sphere 0 1 ∧ g (f (Fin.tail x)) = Fin.tail x := fun x hx => by
    have h1 : Fin.tail x ∈ univ.pi fun _ : Fin n => sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      fun i _ => hx i.succ trivial
    exact ⟨hfb.mapsTo h1, hx 0 trivial, hfg.1 h1⟩
  have hleft : LeftInvOn (fun y => (Fin.cons (Λ y).2 (g (Λ y).1) :
      Fin (n + 1) → EuclideanSpace ℝ (Fin 3))) (fun x => Ξ (f (Fin.tail x), x 0))
        (univ.pi fun _ => sphere 0 1) := fun x hx => by
    obtain ⟨h1, h2, h3⟩ := hmem x hx
    simp only [hinv _ h1 _ h2, h3, Fin.cons_self_tail]
  have h1 : ContDiff ℝ ∞ fun x : Fin (n + 1) → EuclideanSpace ℝ (Fin 3) => (f (Fin.tail x), x 0) :=
    (hf.comp (contDiff_pi.2 fun i => contDiff_apply ℝ (EuclideanSpace ℝ (Fin 3)) i.succ)).prodMk
      (contDiff_apply ℝ (EuclideanSpace ℝ (Fin 3)) 0)
  have h2 : ContDiff ℝ ∞ fun y => (Fin.cons (Λ y).2 (g (Λ y).1) :
      Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) :=
    contDiff_pi.2 fun i => Fin.cases (contDiff_snd.comp hΛ)
      (fun i => contDiff_pi.1 (hg.comp (contDiff_fst.comp hΛ)) i) i
  have hright : ∀ k ∈ A, ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (Fin.cons v (g k) : Fin (n + 1) → EuclideanSpace ℝ (Fin 3)) ∈ univ.pi (fun _ => sphere 0 1) ∧
        f (g k) = k := fun k hk v hv => by
    obtain ⟨w, hw, rfl⟩ := hfb.surjOn hk
    rw [hfg.1 hw]
    exact ⟨fun i _ => Fin.cases hv (fun i => hw i trivial) i, rfl⟩
  refine ⟨fun x => Ξ (f (Fin.tail x), x 0), fun y => Fin.cons (Λ y).2 (g (Λ y).1), hΞ.comp h1, h2,
    ⟨fun x hx => ⟨(f (Fin.tail x), x 0), ⟨(hmem x hx).1, (hmem x hx).2.1⟩, rfl⟩,
      hleft.injOn, ?_⟩, hleft, ?_⟩
  · rintro _ ⟨⟨k, v⟩, ⟨hk, hv⟩, rfl⟩
    obtain ⟨h3, h4⟩ := hright k hk v hv
    exact ⟨Fin.cons v (g k), h3, congrArg (fun k => Ξ (k, v)) h4⟩
  · rintro _ ⟨⟨k, v⟩, ⟨hk, hv⟩, rfl⟩
    have h3 := hinv k hk v hv
    show Ξ (f (g (Λ (Ξ (k, v))).1), (Λ (Ξ (k, v))).2) = Ξ (k, v)
    rw [h3, (hright k hk v hv).2]

end FurtherTheory.SymplecticKhovanov
