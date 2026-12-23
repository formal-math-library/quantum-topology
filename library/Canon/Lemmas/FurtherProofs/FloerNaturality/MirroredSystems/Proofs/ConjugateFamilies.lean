/-
Continuous curves of paths on conjugate surfaces.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.SphereFree.Precomposition
import Canon.Lemmas.FloerAnalysis.CONT.FamilyPullback
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.LowPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.SurfaceMirrors

/-!
# Families of surfaces and conjugation

Let a diffeomorphism that reverses the orientation mark the surfaces of a smooth curve with the
opposite complex structures.  These are a smooth curve again.  Paths on the symmetric products that
are continuous along the first curve have conjugates that are continuous along the second one.

## Main results

* `FurtherProofs.FloerNaturality.exists_isTrivialisedFamily_ofConj`: trivialised families.
* `FurtherProofs.FloerNaturality.IsSurfaceFamily.mirror`: the curve of surfaces.
* `FurtherProofs.FloerNaturality.IsContinuousCurve.mirror`: the paths.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.Conjugation
  HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport
  HeegaardFloer.NearlySymmetricTransport FloerAnalysis FloerAnalysis.SymFamily
  FurtherTheory.FloerNaturality
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.FloerNaturality

section Surfaces

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The differential of the identity from the conjugate surface is complex conjugation. -/
theorem hasMFDerivAt_ofConj (p : ConjSurface S) :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (conjDiffeo S).symm p (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
  refine ⟨(conjDiffeo S).symm.continuous.continuousAt, HasFDerivAt.hasFDerivWithinAt ?_⟩
  refine (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ p).open_target.mem_nhds
    ((chartAt ℂ p).map_source (mem_chart_source ℂ p))] with z hz
  exact (chartAt ℂ (M := S) p).right_inv hz.2

/-- A metric on the conjugate surface, read on the surface. -/
theorem exists_metric_ofConj (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ConjSurface S => TangentSpace 𝓘(ℝ, ℂ) p) :
    ∃ g₀ : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p,
      ∀ (x : S) (v w : ℂ), g₀.inner x v w = g.inner (toConj S x) (show ℂ from conj v)
        (show ℂ from conj w) := by
  obtain ⟨g₀, h⟩ := Transport.exists_metric_map (conjDiffeo S).symm g
  refine ⟨g₀, fun x v w => (Eq.symm ?_).trans (h (toConj S x) (conj v :) (conj w :))⟩
  have e : ∀ v : ℂ, (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (conjDiffeo S).symm
      (toConj S x)) (conj v) = v := fun v =>
    (ContinuousLinearMap.ext_iff.1 (hasMFDerivAt_ofConj (toConj S x)).mfderiv _).trans
      (Complex.conj_conj v)
  exact congrArg₂ (fun a b : ℂ => g₀.inner x a b) (e v) (e w)

/-- A diffeomorphism between conjugate surfaces. -/
abbrev conjBetween {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [RiemannSurface R]
    (h : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R) :
    ConjSurface S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ConjSurface R :=
  ((conjDiffeo S).symm.trans h).trans (conjDiffeo R)

/-- Its differential. -/
theorem mfderiv_conjBetween {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [RiemannSurface R]
    (h : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R) (x : S) (v : ℂ) :
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (conjBetween h) (toConj S x) (show ℂ from conj v)) =
      conj (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x v) := by
  have h0 := HasMFDerivAt.comp (g := h) (f := (conjDiffeo S).symm) (toConj S x)
    ((h.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt (hasMFDerivAt_ofConj (toConj S x))
  have h1 := HasMFDerivAt.comp (g := toConj R) (f := h ∘ (conjDiffeo S).symm) (toConj S x)
    (hasMFDerivAt_toConj (h x)) h0
  refine (ContinuousLinearMap.ext_iff.1 h1.mfderiv (conj v :)).trans ?_
  exact congrArg (fun u : ℂ => conj (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h x u))
    (Complex.conj_conj v)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {R : P → Type}
  [∀ b, TopologicalSpace (R b)] [∀ b, ChartedSpace ℂ (R b)] [∀ b, RiemannSurface (R b)] {B : Set P}
  {h : ∀ b, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R b}

/-- The conjugates of a smooth family of surfaces. -/
theorem IsSurfaceFamily.conj (hh : IsSurfaceFamily B h) :
    IsSurfaceFamily (R := fun b => ConjSurface (R b)) B fun b => conjBetween (h b) where
  det_pos b hb p := by
    have h₀ : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (conjDiffeo S).symm p : ℂ →L[ℝ] ℂ).det < 0 := by
      exact (congrArg ContinuousLinearMap.det ((hasMFDerivAt_ofConj p).mfderiv.trans
        (hasMFDerivAt_toConj (S := S) p).mfderiv.symm)).trans_lt (det_mfderiv_toConj _)
    have h₁ := det_mfderiv_comp (g := h b) (f := (conjDiffeo S).symm) (x := p)
      (((h b).contMDiff _).mdifferentiableAt (by simp))
      (((conjDiffeo S).symm.contMDiff _).mdifferentiableAt (by simp))
    have h₂ := det_mfderiv_comp (g := conjDiffeo (R b)) (f := (conjDiffeo S).symm.trans (h b))
      (x := p) (((conjDiffeo (R b)).contMDiff _).mdifferentiableAt (by simp))
      ((((conjDiffeo S).symm.trans (h b)).contMDiff _).mdifferentiableAt (by simp))
    exact (mul_pos_of_neg_of_neg (det_mfderiv_toConj _)
      (h₁.trans_lt (mul_neg_of_pos_of_neg (hh.det_pos b hb _) h₀))).trans_eq h₂.symm
  exists_structure p₀ := by
    obtain ⟨α, hα, hj⟩ := hh.exists_structure p₀
    have ht : ∀ z ∈ (chartAt ℂ p₀).target, conj z ∈ (chartAt ℂ (M := S) p₀).target :=
      fun z hz => hz.2
    refine ⟨fun x => -conj (α (x.1, conj x.2)), ?_, fun b hb z hz => ?_⟩
    · exact (Complex.conjCLE.contDiff.comp_contDiffOn (hα.comp (contDiff_fst.prodMk
        (Complex.conjCLE.contDiff.comp contDiff_snd)).contDiffOn fun x hx => ⟨hx.1, ht _ hx.2⟩)).neg
    · have hG := (IsSurfaceFamily.det_mfderiv_comp_symm_pos (hh.det_pos b hb) p₀ (ht z hz)).1
      have hF := (hasMFDerivAt_toConj (h b ((chartAt ℂ (M := S) p₀).symm (conj z)))).comp z
        (hG.hasMFDerivAt.comp z (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasMFDerivAt)
      have e : ∀ v : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
          (conjBetween (h b) ∘ (chartAt ℂ p₀).symm) z v) = conj ((show ℂ →L[ℝ] ℂ from
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (h b ∘ (chartAt ℂ (M := S) p₀).symm) (conj z)) (conj v)) :=
        fun v => ContinuousLinearMap.ext_iff.1 hF.mfderiv v
      have h₁ := hj b hb (conj z) (ht z hz)
      refine (e _).trans (Eq.trans ?_ (congrArg (Complex.I * ·) (e 1)).symm)
      rw [map_neg, Complex.conj_conj, map_neg, map_neg, map_one]
      refine (congrArg (fun u : ℂ => -conj u) h₁).trans ?_
      rw [map_mul, Complex.conj_I, neg_mul, neg_neg]
      rfl

end Surfaces

section Products

variable {S R : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace R] [ChartedSpace ℂ R] [RiemannSurface R] [Nonempty R] {d : ℕ}

/-- A diffeomorphism of the symmetric products of conjugate surfaces, on those of the surfaces. -/
abbrev betweenProducts (Φ : SymmetricProductSpace (ConjSurface S) d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ),
      𝓘(ℝ, Fin d → ℂ)⟯ SymmetricProductSpace (ConjSurface R) d) :
    SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ SymmetricProductSpace R d :=
  ((symDiffeomorph isAntiBiholomorphic_toConj d).trans Φ).trans
    (symDiffeomorph isAntiBiholomorphic_toConj d).symm

/-- The conjugate of a path, carried back, is the conjugate of the path that is carried back. -/
theorem pullbackPath_conjStructures (Φ : SymmetricProductSpace (ConjSurface S) d
      ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ SymmetricProductSpace (ConjSurface R) d)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace R d)) :
    pullbackPath Φ (conjStructures J) = conjStructures (pullbackPath (betweenProducts Φ) J) := by
  refine (eq_pullbackPath fun s x v => ?_).symm
  obtain ⟨x, rfl⟩ := (symHomeomorph (toConj S) d).surjective x
  obtain ⟨v, rfl⟩ := surjective_symDeriv isAntiBiholomorphic_toConj x v
  have hc : ∀ v : Fin d → ℂ, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ
      (symHomeomorph (toConj S) d x) (symDeriv (toConj S) x v) =
        symDeriv (toConj R) (betweenProducts Φ x)
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (betweenProducts Φ) x v) := fun v => by
    have h1 := mfderiv_comp (g := Φ) (f := symDiffeomorph isAntiBiholomorphic_toConj d) x
      ((Φ.contMDiff _).mdifferentiableAt (by simp))
      (((symDiffeomorph isAntiBiholomorphic_toConj d).contMDiff _).mdifferentiableAt (by simp))
    have h2 := mfderiv_comp (g := symDiffeomorph (h := toConj R) isAntiBiholomorphic_toConj d)
      (f := betweenProducts Φ) x
      (((symDiffeomorph isAntiBiholomorphic_toConj d).contMDiff _).mdifferentiableAt (by simp))
      (((betweenProducts Φ).contMDiff _).mdifferentiableAt (by simp))
    have he : (symDiffeomorph (h := toConj R) isAntiBiholomorphic_toConj d) ∘ betweenProducts Φ =
        Φ ∘ symDiffeomorph isAntiBiholomorphic_toConj d :=
      funext fun y =>
        (symDiffeomorph (h := toConj R) isAntiBiholomorphic_toConj d).apply_symm_apply _
    rw [he] at h2
    exact ContinuousLinearMap.ext_iff.1 (h1.symm.trans h2) v
  have hx : symHomeomorph (toConj R) d (betweenProducts Φ x) = Φ (symHomeomorph (toConj S) d x) :=
    (symDiffeomorph (h := toConj R) isAntiBiholomorphic_toConj d).apply_symm_apply _
  refine (congrArg _ (conjPath_symDeriv _ _ s x v)).trans ((map_neg _ _).trans
    ((congrArg Neg.neg ((hc _).trans (congrArg _ (intertwines_pullbackPath (betweenProducts Φ) J
      (1 - s) x v)))).trans ((conjPath_symDeriv isAntiBiholomorphic_toConj J s _ _).symm.trans ?_)))
  rw [hx]
  exact congrArg _ (hc v).symm

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)] {h : ∀ a, S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace (ConjSurface S) d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
    SymmetricProductSpace (ConjSurface (T a)) d}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : ConjSurface S => TangentSpace 𝓘(ℝ, ℂ) x}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : ConjSurface (T a) => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ : P} {W : Set (SymmetricProductSpace (ConjSurface S) d)}

/-- **A family of symmetric products of conjugate surfaces that is trivialised** gives such a family
of those of the surfaces. -/
theorem exists_isTrivialisedFamily_ofConj (hΦ : IsTrivialisedFamily
      (T := fun a => ConjSurface (T a)) (fun a => conjBetween (h a)) Φ g g' U a₀ W) :
    ∃ g₀ g₁, IsTrivialisedFamily h (fun a => betweenProducts (Φ a)) g₀ g₁ U a₀
      (symHomeomorph (toConj S) d ⁻¹' W) := by
  obtain ⟨g₀, hg₀⟩ := exists_metric_ofConj g
  choose g₁ hg₁ using fun a => exists_metric_ofConj (g' a)
  have hmk : ∀ a (p : Fin d → S),
      Φ a (SymmetricProductSpace.mk fun k => toConj S (p k)) =
        SymmetricProductSpace.mk (fun k => conjBetween (h a) (toConj S (p k))) →
      betweenProducts (Φ a) (SymmetricProductSpace.mk p) =
        SymmetricProductSpace.mk fun k => h a (p k) := fun a p hp => by
    refine (Homeomorph.symm_apply_eq (symHomeomorph (toConj (T a)) d)).2 ?_
    exact (congrArg (Φ a) (symHomeomorph_mk (toConj S) p)).trans
      (hp.trans (symHomeomorph_mk (toConj (T a)) _).symm)
  have hI : ∀ v : ℂ, conj (Complex.I * v) = -(Complex.I * conj v) := fun v => by simp
  have hneg : ∀ {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [RiemannSurface R]
      (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun x : R => TangentSpace 𝓘(ℝ, ℂ) x)
      (x : R) (v w : ℂ), g.inner x (show ℂ from conj (Complex.I * v)) w =
        -g.inner x (show ℂ from Complex.I * conj v) w :=
    fun g x v w => (congrArg (fun u : ℂ => g.inner x u w) (hI v)).trans
      (ContinuousLinearMap.ext_iff.1 (map_neg (g.inner x) (Complex.I * conj v)) w)
  refine ⟨g₀, g₁, hΦ.isOpen_params, hΦ.base_mem, hΦ.isClosed_support.preimage
    (symHomeomorph (toConj S) d).continuous, fun a ha p hp => hmk a p
      (hΦ.apply_of_notMem a ha _ fun h => hp <|
        mem_preimage.2 (mem_of_eq_of_mem (symHomeomorph_mk (toConj S) p) h)),
    fun p => hmk a₀ p (hΦ.apply_base _), fun a ha => ?_, fun a ha x v w => ?_, ?_, fun x₀ => ?_⟩
  · intro x v w
    refine (hg₁ a x _ _).trans ((hneg _ _ _ _).trans ?_)
    refine (congrArg (fun u : ℂ => -(g' a).inner _ (Complex.I * conj v) u) (hI w)).trans ?_
    refine (congrArg Neg.neg (map_neg ((g' a).inner _ (Complex.I * conj v :)) _)).trans ?_
    exact (neg_neg _).trans ((hΦ.invariant a ha _ _ _).trans (hg₁ a x v w).symm)
  · refine (hg₁ a _ _ _).trans ((hneg _ _ _ _).trans (.trans ?_ ((hg₀ x _ _).trans
      (hneg _ _ _ _)).symm))
    refine congrArg Neg.neg (.trans ?_ (hΦ.area_eq a ha (toConj S x) (conj v) (conj w)))
    exact congrArg₂ (fun u u' : ℂ => (g' a).inner (toConj (T a) (h a x)) (Complex.I * u) u')
      (mfderiv_conjBetween (h a) x v).symm (mfderiv_conjBetween (h a) x w).symm
  · have ht := hΦ.contMDiffOn_tupleMap.comp (f := fun q : P × (Fin d → S) =>
      (q.1, fun k => toConj S (q.2 k))) (s := U ×ˢ univ) (contMDiff_fst.prodMk
        (((contMDiff_comp_tuple (fun _ : P => conjDiffeo S) a₀).of_le (by simp)).comp
          contMDiff_snd)).contMDiffOn fun q hq => ⟨hq.1, mem_univ _⟩
    refine (((symDiffeomorph (h := toConj S) isAntiBiholomorphic_toConj d).symm.contMDiff.of_le
      (by simp)).comp_contMDiffOn ht).congr fun q _ => ?_
    exact congrArg (fun y => (symHomeomorph (toConj S) d).symm ((Φ q.1).symm y))
      (symHomeomorph_mk (toConj (T q.1)) fun k => h q.1 (q.2 k))
  · have hJ := FamilyPullback.contDiffOn_coeff (r := id) (c := -1) (D := U)
      (Φ := symDiffeomorph (h := toConj S) isAntiBiholomorphic_toConj d)
      (J := fun a => pullbackPath (betweenProducts (Φ a)) (complexStructurePath _) 0)
      (J' := fun a => pullbackPath (Φ a) (complexStructurePath _) 0) contDiff_id (mapsTo_id _)
      (fun a _ _ x v => ?_) (fun x₁ => (hΦ.contDiffOn_pullback x₁).comp
        (f := fun q : P × (Fin d → ℂ) => (q.1, ((0 : ℝ), q.2))) (by fun_prop)
        fun q hq => ⟨hq.1, ⟨le_rfl, zero_le_one⟩, hq.2⟩) x₀
    · exact hJ.comp (f := fun q : P × (ℝ × (Fin d → ℂ)) => (q.1, q.2.2)) (by fun_prop)
        fun q hq => ⟨hq.1, hq.2.2⟩
    · have h1 := conjPath_symDeriv isAntiBiholomorphic_toConj (pullbackPath (betweenProducts (Φ a))
        (complexStructurePath (SymmetricProductSpace (T a) d))) 0 x v
      have h2 : (conjStructures (complexStructurePath (SymmetricProductSpace (T a) d)) :) =
          complexStructurePath (SymmetricProductSpace (ConjSurface (T a)) d) :=
        funext fun _ => conjField_complexStructure isAntiBiholomorphic_toConj
      have h3 := (pullbackPath_conjStructures (Φ a) _).symm.trans (congrArg (pullbackPath (Φ a)) h2)
      have h4 := (congrArg (fun K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace
        (ConjSurface S) d) => K 0 (symHomeomorph (toConj S) d x) (symDeriv (toConj S) x v))
          h3).symm.trans h1
      refine (neg_eq_iff_eq_neg.1 h4.symm).trans ?_
      exact (neg_one_smul ℝ _).symm

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Paths that converge when they are carried back have conjugates that do so. -/
theorem tendsto_conjStructures {J : ∀ a, EndomorphismPath 𝓘(ℝ, Fin d → ℂ)
      (SymmetricProductSpace (T a) d)} (hJ : ∀ a, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J a))
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ₀ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J₀) {l : Filter P}
    (h : Tendsto (fun a => pullbackPath (betweenProducts (Φ a)) (J a)) l (𝓝 J₀)) :
    Tendsto (fun a => pullbackPath (Φ a) (conjStructures (J a))) l (𝓝 (conjStructures J₀)) := by
  have h₂ : ∀ a, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ)
      (pullbackPath (betweenProducts (Φ a)) (J a)) := fun a =>
    (isAlmostComplexPath_iff (intertwines_pullbackPath (betweenProducts (Φ a)) _)).1 (hJ a)
  have h₃ : Tendsto (fun a => (⟨pullbackPath (betweenProducts (Φ a)) (J a), h₂ a⟩ :
      {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
        IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K})) l (𝓝 ⟨J₀, hJ₀⟩) :=
    tendsto_subtype_rng.2 h
  exact (((continuous_conjPath isAntiBiholomorphic_toConj).tendsto _).comp h₃).congr fun a =>
    (pullbackPath_conjStructures (Φ a) (J a)).symm

end Products

section Mirror

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {ρ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S'}
  {hρ : ∀ p, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ p : ℂ →L[ℝ] ℂ).det < 0} {c : ℝ → MarkedSurface S'}

omit [Nonempty S] [Nonempty S'] in
/-- **A smooth curve of marked surfaces** with the opposite complex structures, marked through a
diffeomorphism that reverses the orientation, is smooth. -/
theorem IsSurfaceFamily.mirror (h : IsSurfaceFamily univ fun t => (c t).map) :
    IsSurfaceFamily univ fun t => (mirrorMarked ρ hρ (c t)).map :=
  (IsSurfaceFamily.conj h).precomp (ψ := fun _ => ρ.trans (conjDiffeo S'))
    ((ρ.trans (conjDiffeo S')).contMDiff.comp contMDiff_snd).contMDiffOn fun _ _ p _ => by
      have h2 := det_mfderiv_comp (g := conjDiffeo S') (f := ρ) (x := p)
        (((conjDiffeo S').contMDiff _).mdifferentiableAt (by simp))
        ((ρ.contMDiff _).mdifferentiableAt (by simp))
      exact (mul_pos_of_neg_of_neg (det_mfderiv_toConj _) (hρ p)).trans_eq h2.symm

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- The tuples of points are carried one after the other. -/
theorem map_mirror (Y : MarkedSurface S') (x : SymmetricProductSpace S d) :
    symmetricHomeomorph (mirrorMarked ρ hρ Y).map x =
      symHomeomorph (toConj Y.Carrier) d (symmetricHomeomorph Y.map (symmetricHomeomorph ρ x)) := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  refine (symmetricMap_mk _ p).trans (Eq.symm ((congrArg (fun y => symHomeomorph _ d
    (symmetricMap Y.map y)) (symmetricMap_mk ρ p)).trans ?_))
  exact (congrArg (symHomeomorph _ d) (symmetricMap_mk Y.map _)).trans (symHomeomorph_mk _ _)

/-- **Continuous curves of paths** have continuous curves of conjugates. -/
theorem IsContinuousCurve.mirror {V : Set (SymmetricProductSpace S' d)}
    {J : ∀ t, EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace (c t).Carrier d)}
    (h : IsContinuousCurve V c J) (hJ : ∀ t, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (J t))
    {V' : Set (SymmetricProductSpace S d)} (hV : symmetricHomeomorph ρ '' V' = V) :
    IsContinuousCurve V' (fun t => mirrorMarked ρ hρ (c t)) fun t => (conjStructures (J t) :) where
  isSurfaceFamily := IsSurfaceFamily.mirror h.isSurfaceFamily
  tendsto τ W Φ g g' hτ hτ0 hW hΦ := by
    have he : (fun a => (mirrorMarked ρ hρ (c 0)).map.symm.trans
        (mirrorMarked ρ hρ (c (τ a))).map) =
          fun a => conjBetween ((c 0).map.symm.trans (c (τ a)).map) :=
      funext fun a => Diffeomorph.ext fun q => congrArg (fun y => toConj _ ((c (τ a)).map y))
        (ρ.apply_symm_apply _)
    obtain ⟨g₀, g₁, h₀⟩ := exists_isTrivialisedFamily_ofConj (T := fun a => (c (τ a)).Carrier)
      (he ▸ hΦ)
    have h₁ := h.tendsto τ _ _ g₀ g₁ hτ hτ0 (fun y hy => ?_) h₀
    · exact tendsto_conjStructures (T := fun a => (c (τ a)).Carrier) (fun a => hJ (τ a)) (hJ 0) h₁
    · obtain ⟨x, hx, hxy⟩ := hW hy
      exact ⟨_, hV ▸ mem_image_of_mem _ hx, (symHomeomorph (toConj (c 0).Carrier) d).injective
        ((map_mirror (c 0) x).symm.trans hxy)⟩

end Mirror

end FurtherProofs.FloerNaturality
