/-
Systems of orientations on the product of a framed pair of subsets with a complex vector space.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Nonempty
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.EndBasis
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CommonFrames
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.FlatProduct
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.JoinedComplex
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.SuspendedFrames

/-!
# Orientations on the product with `ℂ^2`

Two subsets of a Kähler submanifold, whose tangent spaces have frames after two real directions are
added, are multiplied with the imaginary and the real vectors of `ℂ^2`.  The products have frames.
So the product has a system of orientations.

## Main results

* `SeidelSmith.isStraightPair_vectors`: the imaginary and the real vectors.
* `SeidelSmith.isTamedPath_flatProduct`: the product of a tamed path with `i` is tamed.
* `SeidelSmith.nonempty_coherentOrientation_prod`: the system of orientations.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Orientation EmbeddedKahler
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

section Vectors

variable {n : ℕ}

/-- The velocities of curves in the set of real multiples of a number. -/
theorem tangentVectors_multiples {S : Set (Fin n → ℂ)} {c : ℂ}
    (hS : ∀ z, z ∈ S ↔ ∃ x : Fin n → ℝ, (fun j => (x j : ℂ) * c) = z) {z : Fin n → ℂ}
    (hz : z ∈ S) : tangentVectors (d := n) S z = S := by
  let L : Submodule ℝ (Fin n → ℂ) := LinearMap.range (LinearMap.pi fun j =>
    ((LinearMap.proj j : (Fin n → ℝ) →ₗ[ℝ] ℝ).smulRight c))
  have hL : S = L := by
    ext z
    simp [hS, L, LinearMap.mem_range, funext_iff]
  have h := tangentVectors_eq_of_isFlatIn (X := Fin n → ℂ) (χ := OpenPartialHomeomorph.refl _)
    (IsManifold.chart_mem_maximalAtlas z) (T := S) (L := L) (fun z _ => by rw [hL]; rfl)
    (mem_univ z) hz
  have h1 : invDeriv (OpenPartialHomeomorph.refl (Fin n → ℂ)) z =
      ContinuousLinearMap.id ℝ (Fin n → ℂ) := mfderiv_id
  exact h.trans ((congrArg (fun A : (Fin n → ℂ) →L[ℝ] Fin n → ℂ => A '' (L : Set (Fin n → ℂ))) h1
    ).trans ((image_id _).trans hL.symm))

/-- The real vectors. -/
theorem mem_realVectors_iff_multiple (z : Fin n → ℂ) :
    z ∈ realVectors n ↔ ∃ x : Fin n → ℝ, (fun j => (x j : ℂ) * 1) = z :=
  ⟨fun h => ⟨fun j => (z j).re, funext fun j => Complex.ext (by simp) (by simp [h j])⟩, by
    rintro ⟨x, rfl⟩ j
    simp⟩

/-- The imaginary vectors. -/
theorem mem_imaginaryVectors_iff_multiple (z : Fin n → ℂ) :
    z ∈ imaginaryVectors n ↔ ∃ x : Fin n → ℝ, (fun j => (x j : ℂ) * Complex.I) = z := by
  refine ⟨fun h => ⟨fun j => (z j).im, funext fun j => Complex.ext ?_ (by simp)⟩, ?_⟩
  · simpa using (h j).symm
  · rintro ⟨x, rfl⟩ j
    simp

/-- The imaginary and the real vectors are a straight pair. -/
theorem isStraightPair_vectors :
    IsStraightPair (d := n) (imaginaryVectors n) (realVectors n) := by
  let A : (Fin n → ℂ) ≃ₜ (Fin n → ℂ) := Homeomorph.smulOfNeZero Complex.I Complex.I_ne_zero
  have hA : A.toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℂ) (∞ : ℕ∞ω) (Fin n → ℂ) := by
    have h : ∀ c : ℂ, ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ fun z : Fin n → ℂ => c • z :=
      fun c => (contDiff_const_smul c).contMDiff
    exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ (h _).contMDiffOn
      (h _).contMDiffOn
  refine ⟨fun z _ => ⟨_, hA, mem_univ z, fun _ _ => Iff.rfl⟩,
    fun z _ => ⟨_, IsManifold.chart_mem_maximalAtlas z, mem_univ z, fun _ _ => Iff.rfl⟩,
    fun z hz => ⟨_, hA, mem_univ z, ?_, fun w _ => ⟨Iff.rfl, ?_⟩⟩⟩
  · have h0 : z = 0 := funext fun j => Complex.ext (by simpa using hz.1 j) (hz.2 j)
    exact (congrArg (Complex.I • ·) h0).trans (smul_zero Complex.I)
  · show _ ↔ Complex.I • Complex.I • w ∈ realVectors n
    simp [realVectors, smul_smul]

end Vectors

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The sum of an isotropic form and the standard form is isotropic on a product with multiples of a
number. -/
theorem shearForm_eq_zero_of_multiples {n : ℕ} {L : Set X} {S : Set (Fin n → ℂ)} {c : ℂ}
    (hS : ∀ z, z ∈ S ↔ ∃ x : Fin n → ℝ, (fun j => (x j : ℂ) * c) = z)
    {p : X × (Fin n → ℂ)} (hp : p ∈ L ×ˢ S) {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ}
    (hβ : ∀ v ∈ tangentVectors L p.1, ∀ w ∈ tangentVectors L p.1, β v w = 0)
    {V W : Fin (d + n) → ℂ} (hV : V ∈ tangentVectors (L ×ˢ S) p)
    (hW : W ∈ tangentVectors (L ×ˢ S) p) : shearForm β 0 1 V W = 0 := by
  rw [tangentVectors_prod, tangentVectors_multiples hS hp.2] at hV hW
  obtain ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩ := hV
  obtain ⟨⟨w, t'⟩, ⟨hw, ht'⟩, rfl⟩ := hW
  obtain ⟨x, rfl⟩ := (hS t).1 ht
  obtain ⟨y, rfl⟩ := (hS t').1 ht'
  rw [shearForm_apply, standardForm_eq_zero x y fun _ => c]
  simpa using hβ v hv w hw

/-- **The product of a tamed path with `i` is tamed** for the products with the imaginary and the
real vectors. -/
theorem isTamedPath_flatProduct (hJ : IsTamedPath Tα Tβ J) (n : ℕ) :
    IsTamedPath (d := d + n) (Tα ×ˢ imaginaryVectors n) (Tβ ×ˢ realVectors n)
      (flatProduct n J) := by
  refine ⟨isAlmostComplexPath_prodPath hJ.1 ComplexStructurePath.isAlmostComplexPath_smul_I,
    fun p => ?_⟩
  obtain ⟨β, hβ, hpos, hα, hβ'⟩ := hJ.2 p.1
  refine ⟨shearForm β 0 1, isTamingForm_shearForm hβ 0 one_pos, fun s hs V hV => ?_,
    fun hp V hV W hW => shearForm_eq_zero_of_multiples mem_imaginaryVectors_iff_multiple hp
      (hα hp.1) hV hW,
    fun hp V hV W hW => shearForm_eq_zero_of_multiples mem_realVectors_iff_multiple hp
      (hβ' hp.1) hV hW⟩
  obtain ⟨⟨v, t⟩, rfl⟩ := (joinEquiv d n).surjective V
  have h1 : GLUB.flatPath (flatProduct n J) s p (joinEquiv d n (v, t)) =
      joinEquiv d n (GLUB.flatPath J s p.1 v, Complex.I • t) :=
    congrArg (fun w : (Fin d → ℂ) × (Fin n → ℂ) =>
      joinEquiv d n (GLUB.flatPath J s p.1 w.1, Complex.I • w.2))
        ((joinEquiv d n).symm_apply_apply (v, t))
  have h2 : ∀ u, 0 ≤ β u (GLUB.flatPath J s p.1 u) := fun u => by
    rcases eq_or_ne u 0 with rfl | h
    · simp
    · exact (hpos s hs u h).le
  rw [h1, shearForm_apply]
  simp only [zero_apply, add_zero, one_mul]
  rcases eq_or_ne t 0 with rfl | ht
  · have hv : v ≠ 0 := fun h => hV (by rw [h]; exact map_zero (joinEquiv d n))
    simpa using hpos s hs v hv
  · exact add_pos_of_nonneg_of_pos (h2 v) ((isTamingForm_standardForm n).pos t ht)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : X → E}

/-- **Frames of a product with the multiples of a number.** -/
theorem exists_isTangentFrame_prod (hι : IsKahlerEmbedding (d := d) ι) {L : Set X}
    (hL : GLUB.IsFlattened (d := d) L) (hf : IsStablyFramed d (ι '' L)) {S : Set (Fin 2 → ℂ)}
    {c : ℂ} (hc : c ≠ 0) (hS : ∀ z, z ∈ S ↔ ∃ x : Fin 2 → ℝ, (fun j => (x j : ℂ) * c) = z)
    (hreal : ∀ p ∈ L ×ˢ S, ∀ v ∈ tangentVectors (d := d + 2) (L ×ˢ S) p,
      Complex.I • v ∈ tangentVectors (d := d + 2) (L ×ˢ S) p → v = 0) :
    ∃ a, IsTangentFrame (d := d + 2) (L ×ˢ S) a := by
  obtain ⟨f, hfs, hfb⟩ := hf.exists_frame_planes (c := fun _ => c) contDiff_const
  let A : (Fin 2 → ℂ) →L[ℝ] ℂ × ℂ :=
    (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)
  let e : X × (Fin 2 → ℂ) → E × (ℂ × ℂ) := fun p => (ι p.1, A p.2)
  have hes : ContMDiff 𝓘(ℝ, Fin (d + 2) → ℂ) 𝓘(ℝ, E × (ℂ × ℂ)) ∞ e := by
    have h1 := contMDiff_ofJoined (M := X) (B := Fin 2 → ℂ) (d := d) (n := 2)
    exact (hι.1.contMDiff.comp (contMDiff_fst.comp h1)).prodMk_space
      (A.contDiff.contMDiff.comp (contMDiff_snd.comp h1))
  have hed : ∀ p (v : Fin d → ℂ) (t : Fin 2 → ℂ), derivAt e p (joinEquiv d 2 (v, t)) =
      (derivAt ι p.1 v, A t) := fun p v t => by
    have h1 := ((hι.1.contMDiff p.1).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      (hasMFDerivAt_joinFst (d := d) (n := 2) p)
    have h2 := A.hasFDerivAt.hasMFDerivAt.comp p (hasMFDerivAt_joinSnd (d := d) (n := 2) p)
    have h3 : HasMFDerivAt 𝓘(ℝ, Fin (d + 2) → ℂ) 𝓘(ℝ, E × (ℂ × ℂ)) e p
        (((derivAt ι p.1).comp (joinSplitting d 2).fst).prod (A.comp (joinSplitting d 2).snd)) :=
      ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
    refine (congrArg (fun D : (Fin (d + 2) → ℂ) →L[ℝ] E × (ℂ × ℂ) => D (joinEquiv d 2 (v, t)))
      h3.mfderiv).trans ?_
    exact congrArg (fun w : (Fin d → ℂ) × (Fin 2 → ℂ) => (derivAt ι p.1 w.1, A w.2))
      ((joinEquiv d 2).symm_apply_apply (v, t))
  have hA : Injective A := fun t t' h => funext fun j => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    fin_cases j
    exacts [h1, h2]
  have hI : IsAlmostComplexPath 𝓘(ℝ, Fin (d + 2) → ℂ)
      (complexStructurePath (d := d + 2) (X × (Fin 2 → ℂ))) := by
    rw [complexStructurePath_prod]
    exact isAlmostComplexPath_prodPath (isAlmostComplexPath_complexStructurePath hι)
      ComplexStructurePath.isAlmostComplexPath_smul_I
  refine exists_isTangentFrame_of_immersion (f := fun p => f (e p)) hI hes
    (hfs.contMDiff.comp hes) (fun p _ V V' h => ?_) (fun p hp => ?_) hreal
  · obtain ⟨⟨v, t⟩, rfl⟩ := (joinEquiv d 2).surjective V
    obtain ⟨⟨v', t'⟩, rfl⟩ := (joinEquiv d 2).surjective V'
    obtain ⟨h1, h2⟩ := Prod.mk.inj ((hed p v t).symm.trans (h.trans (hed p v' t')))
    rw [show v = v' from injective_mfderiv_of_isKahlerEmbedding hι p.1 h1, hA h2]
  · have h1 : derivAt (E := Fin (d + 2) → ℂ) e p '' tangentVectors (d := d + 2) (L ×ˢ S) p =
        {v | v.1 ∈ tangent (ι '' L) (ι p.1) ∧ (∃ x : ℝ, (x : ℂ) * c = v.2.1) ∧
          ∃ x : ℝ, (x : ℂ) * c = v.2.2} := by
      rw [tangentVectors_prod, tangentVectors_multiples hS hp.2]
      ext u
      constructor
      · rintro ⟨_, ⟨⟨v, t⟩, ⟨hv, ht⟩, rfl⟩, rfl⟩
        obtain ⟨x, rfl⟩ := (hS t).1 ht
        rw [hed]
        exact ⟨(tangent_image_eq hι hL hp.1).symm.subset (mem_image_of_mem _ hv), ⟨x 0, rfl⟩,
          ⟨x 1, rfl⟩⟩
      · rintro ⟨hu, ⟨x, hx⟩, x', hx'⟩
        obtain ⟨v, hv, hvu⟩ := (tangent_image_eq hι hL hp.1).subset hu
        exact ⟨_, mem_image_of_mem _ ⟨hv, (hS _).2 ⟨![x, x'], rfl⟩⟩,
          (hed p v fun j => (![x, x'] j : ℂ) * c).trans (Prod.ext hvu (Prod.ext hx hx'))⟩
    rw [h1]
    exact hfb (ι p.1) (mem_image_of_mem ι hp.1) _ _ hc hc

/-- **The product of a framed pair with `ℂ^2` has a system of orientations.** -/
theorem nonempty_coherentOrientation_prod [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X]
    (hι : IsKahlerEmbedding (d := d) ι) (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hfin : (Tα ∩ Tβ).Finite) (hf₀ : IsStablyFramed d (ι '' Tα))
    (hf₁ : IsStablyFramed d (ι '' Tβ)) : Nonempty (CoherentOrientation
      ({flatProduct 2 J} : Set (EndomorphismPath 𝓘(ℝ, Fin (d + 2) → ℂ) (X × (Fin 2 → ℂ))))
      (Tα ×ˢ imaginaryVectors 2) (Tβ ×ˢ realVectors 2)) := by
  have hJ' := isTamedPath_flatProduct hJ 2
  have hreal : ∀ {T : Set (X × (Fin 2 → ℂ))}, (∀ p, ∃ β : (Fin (d + 2) → ℂ) →L[ℝ]
      (Fin (d + 2) → ℂ) →L[ℝ] ℝ, IsTamingForm β ∧ (p ∈ T → ∀ v ∈ tangentVectors (d := d + 2) T p,
        ∀ w ∈ tangentVectors (d := d + 2) T p, β v w = 0)) → ∀ p ∈ T,
      ∀ v ∈ tangentVectors (d := d + 2) T p, Complex.I • v ∈ tangentVectors (d := d + 2) T p →
        v = 0 := fun h p hp v hv hIv => by
    obtain ⟨β, hβ, h0⟩ := h p
    by_contra hne
    exact (hβ.pos v hne).ne' (h0 hp v hv _ hIv)
  obtain ⟨a, ha⟩ := exists_isTangentFrame_prod hι hT.flattened_fst hf₀ Complex.I_ne_zero
    mem_imaginaryVectors_iff_multiple (hreal fun p => by
      obtain ⟨β, hβ, -, h, -⟩ := hJ'.2 p
      exact ⟨β, hβ, h⟩)
  obtain ⟨b, hb⟩ := exists_isTangentFrame_prod hι hT.flattened_snd hf₁ one_ne_zero
    mem_realVectors_iff_multiple (hreal fun p => by
      obtain ⟨β, hβ, -, -, h⟩ := hJ'.2 p
      exact ⟨β, hβ, h⟩)
  have h0 : (imaginaryVectors 2 ∩ realVectors 2).Finite := by
    refine (finite_singleton (0 : Fin 2 → ℂ)).subset fun z hz => ?_
    exact funext fun j => Complex.ext (by simpa using hz.1 j) (hz.2 j)
  obtain ⟨F, hF⟩ := exists_framedTori_of_isTangentFrame (d := d + 2) (Nat.succ_pos _) ha hb
    (by rw [prod_inter_prod]; exact hfin.prod h0) fun x hx =>
      (hT.prod isStraightPair_vectors).exists_isEndBasis hJ' hx
  exact nonempty_coherentOrientation hF fun _ h => h ▸ hJ'

end SeidelSmith
