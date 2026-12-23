/-
The conjugates of paths of almost complex structures on symmetric products.
-/
import Canon.Lemmas.FloerAnalysis.CONT.StructureFamily
import Canon.Lemmas.FloerAnalysis.ISO.DualPath
import Canon.Lemmas.HeegaardFloer.Conjugation.SymmetricProduct

/-!
# Conjugate paths of almost complex structures

An antiholomorphic homeomorphism `h` of surfaces, with the diffeomorphism `F` that it induces of
symmetric products, carries a path `J_s` to the conjugate path `-dF ∘ J_{1-s} ∘ dF⁻¹`.  For the
images of the data of nearly symmetric structures this is a homeomorphism between the spaces of
nearly symmetric paths, so properties of generic paths correspond.

## Main definitions

* `HeegaardFloer.Conjugation.conjPath hh J`, `HeegaardFloer.Conjugation.conjField hh F`: the
  conjugate path and the conjugate field.
* `HeegaardFloer.Conjugation.IsConjugateTriple`: data that are the images of one another.

## Main results

* `HeegaardFloer.Conjugation.intertwinesPaths_conjPath`: the two paths are conjugate.
* `HeegaardFloer.Conjugation.IsConjugateTriple.isNearlySymmetricPathFor_conjPath`,
  `HeegaardFloer.Conjugation.IsConjugateTriple.isNearlySymmetric_conjField`: nearly symmetric
  paths and structures correspond.
* `HeegaardFloer.Conjugation.IsConjugateTriple.exists_model_conjPath`: generic properties
  correspond.
-/

open Set Filter Topology
open scoped Manifold ContDiff

namespace HeegaardFloer
namespace Conjugation

open ModuliTransport NearlySymmetricTransport

section Negative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- The negative of a smooth path of almost complex structures is one. -/
theorem isAlmostComplexPath_neg [IsManifold I ∞ X]
    {J : ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p} (hJ : IsAlmostComplexPath I J) :
    IsAlmostComplexPath I fun s p => -J s p := by
  refine ⟨fun s hs p v => ?_, ?_⟩
  · simp only [_root_.neg_apply, map_neg, neg_neg]
    exact hJ.1 s hs p v
  · set G : ℝ × TangentBundle I X → TangentBundle I X :=
      fun a => ⟨a.2.1, J a.1 a.2.1 a.2.2⟩ with hG
    have hpair : ∀ {f : ℝ × TangentBundle I X → TangentBundle I X},
        ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) I.tangent ∞ f (Icc (0 : ℝ) 1 ×ˢ univ) →
          ContMDiffOn (𝓘(ℝ, ℝ).prod I.tangent) I.tangent ∞ (fun a => G (a.1, f a))
            (Icc (0 : ℝ) 1 ×ˢ univ) := fun {f} hf =>
      hJ.2.comp (contMDiff_fst.contMDiffOn.prodMk hf) fun a ha => ⟨ha.1, mem_univ _⟩
    refine (hpair (hpair hJ.2)).congr fun a ha => ?_
    show (⟨a.2.1, -J a.1 a.2.1 a.2.2⟩ : TangentBundle I X) =
      ⟨a.2.1, J a.1 a.2.1 (J a.1 a.2.1 (J a.1 a.2.1 a.2.2))⟩
    rw [hJ.1 a.1 ha.1, ← map_neg]

/-- The negative of a path depends continuously on the path. -/
theorem continuous_neg_path [I.Boundaryless] :
    @Continuous (EndomorphismPath I X) (EndomorphismPath I X) (smoothPathTopology I)
      (smoothPathTopology I) fun J s p => -J s p := by
  refine continuous_iInf_rng.2 fun x₀ => continuous_iInf_rng.2 fun k => continuous_induced_rng.2 ?_
  set T : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ (extChartAt I x₀).target with hT
  have hu : UniqueDiffOn ℝ T :=
    (uniqueDiffOn_Icc (by norm_num)).prod (isOpen_extChartAt_target x₀).uniqueDiffOn
  have hcont : Continuous fun J : EndomorphismPath I X => UniformOnFun.ofFun
      {K | IsCompact K ∧ K ⊆ T} (iteratedFDerivWithin ℝ k (pathInChart I J x₀) T) :=
    continuous_iff_le_induced.2 (iInf_le_of_le x₀ (iInf_le _ k))
  refine UniformOnFun.continuous_rng_iff.2 fun K hK => ?_
  refine ((UniformOnFun.continuous_rng_iff.1 hcont.neg) K hK).congr fun J => ?_
  funext ⟨p, hp⟩
  show -iteratedFDerivWithin ℝ k (pathInChart I J x₀) T p =
    iteratedFDerivWithin ℝ k (pathInChart I (fun s q => -J s q) x₀) T p
  rw [show pathInChart I (fun s q => -J s q) x₀ = -pathInChart I J x₀ from
    funext fun q => (show ∀ A B C : E →L[ℝ] E, A.comp ((-B).comp C) = -(A.comp (B.comp C)) from
      fun A B C => by rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg]) _ _ _,
    iteratedFDerivWithin_neg_apply hu (hK.2 hp)]

end Negative

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {h : S ≃ₜ S'}

/-- An antiholomorphic homeomorphism of surfaces as a diffeomorphism over the reals. -/
noncomputable def surfaceDiffeomorph (hh : IsAntiBiholomorphic h) :
    S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S' where
  toEquiv := h.toEquiv
  contMDiff_toFun := hh.apply.1
  contMDiff_invFun := hh.contMDiff_symm

omit [Nonempty S] [Nonempty S'] in
/-- The diffeomorphism of surfaces is the homeomorphism. -/
@[simp] theorem surfaceDiffeomorph_apply (hh : IsAntiBiholomorphic h) (x : S) :
    surfaceDiffeomorph hh x = h x := rfl

omit [Nonempty S] [Nonempty S'] in
/-- The differentials of an antiholomorphic homeomorphism are bijective. -/
theorem surjective_surfaceDeriv (hh : IsAntiBiholomorphic h) (x : S) :
    Function.Surjective (surfaceDeriv h x) :=
  ModuliTransport.mfderiv_surjective (surfaceDiffeomorph hh) x

/-- The conjugate of a path: `-dF ∘ J_{1-s} ∘ dF⁻¹`. -/
noncomputable def conjPath (hh : IsAntiBiholomorphic h)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    ℝ → ∀ x : SymmetricProductSpace S' d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x :=
  fun s x => -transport (symDiffeomorph hh d) J (1 - s) x

/-- The conjugate of a field: `-dF ∘ G ∘ dF⁻¹`. -/
noncomputable def conjField (hh : IsAntiBiholomorphic h)
    (G : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)) :
    EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d) :=
  fun x => -transport (symDiffeomorph hh d) (fun _ => G) 0 x

/-- The conjugate path consists of the conjugates of the fields. -/
theorem conjPath_eq_conjField (hh : IsAntiBiholomorphic h)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) (s : ℝ) :
    conjPath hh J s = conjField hh (J (1 - s)) := rfl

/-- The conjugate path at the image of a point and of a vector. -/
theorem conjPath_symDeriv (hh : IsAntiBiholomorphic h)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) (s : ℝ)
    (x : SymmetricProductSpace S d) (v : Fin d → ℂ) :
    conjPath hh J s (symHomeomorph h d x) (symDeriv h x v) = -symDeriv h x (J (1 - s) x v) :=
  congrArg Neg.neg (intertwines_transport (symDiffeomorph hh d) J (1 - s) x v).symm

/-- The differentials of the map of symmetric products are injective. -/
theorem injective_symDeriv (hh : IsAntiBiholomorphic h) (x : SymmetricProductSpace S d) :
    Function.Injective (symDeriv h x) :=
  ModuliTransport.mfderiv_injective (symDiffeomorph hh d) x

/-- The differentials of the map of symmetric products are surjective. -/
theorem surjective_symDeriv (hh : IsAntiBiholomorphic h) (x : SymmetricProductSpace S d) :
    Function.Surjective (symDeriv h x) :=
  ModuliTransport.mfderiv_surjective (symDiffeomorph hh d) x

/-- Two paths on the image space that agree at all images of vectors are equal. -/
theorem path_ext (hh : IsAntiBiholomorphic h)
    {J J' : ℝ → ∀ x : SymmetricProductSpace S' d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (heq : ∀ s x v, J s (symHomeomorph h d x) (symDeriv h x v) =
      J' s (symHomeomorph h d x) (symDeriv h x v)) : J = J' := by
  funext s y
  obtain ⟨x, rfl⟩ := (symHomeomorph h d).surjective y
  refine ContinuousLinearMap.ext fun u => ?_
  obtain ⟨v, rfl⟩ := surjective_symDeriv hh x u
  exact heq s x v

/-- **The conjugate of the conjugate path is the path.** -/
theorem conjPath_symm_conjPath (hh : IsAntiBiholomorphic h)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    conjPath hh.symm (conjPath hh J) = J := by
  refine path_ext hh.symm fun s y u => ?_
  refine (conjPath_symDeriv hh.symm _ s y u).trans ?_
  obtain ⟨x, rfl⟩ := (symHomeomorph h d).surjective y
  obtain ⟨v, rfl⟩ := surjective_symDeriv hh x u
  have e : ∀ w : Fin d → ℂ, -symDeriv h.symm (symHomeomorph h d x) (-symDeriv h x w) = w :=
    fun w => by rw [map_neg, neg_neg, symDeriv_symm_symDeriv hh]
  have key : ∀ (y : SymmetricProductSpace S d) (_ : y = x) (w : Fin d → ℂ),
      J s x v = J s y w ↔ J s x v = J s x w := by
    rintro y rfl w
    rfl
  refine ((congrArg (fun w => -symDeriv h.symm (symHomeomorph h d x) w)
    (conjPath_symDeriv hh J (1 - s) x v)).trans ((e _).trans ?_))
  rw [sub_sub_cancel]
  exact (key _ ((symHomeomorph h d).symm_apply_apply x) _).2
    (congrArg (J s x) (symDeriv_symm_symDeriv hh x v).symm)

/-- The complex structure is its own conjugate. -/
theorem conjField_complexStructure (hh : IsAntiBiholomorphic h) :
    conjField hh (complexStructure (SymmetricProductSpace S d)) =
      complexStructure (SymmetricProductSpace S' d) := by
  funext y
  obtain ⟨x, rfl⟩ := (symHomeomorph h d).surjective y
  refine ContinuousLinearMap.ext fun u => ?_
  obtain ⟨v, rfl⟩ := surjective_symDeriv hh x u
  refine (conjPath_symDeriv hh (complexStructurePath (SymmetricProductSpace S d)) 0 x v).trans ?_
  exact (congrArg Neg.neg (symDeriv_smul_I hh x v)).trans (neg_neg _)

/-- **A path and its conjugate are conjugate** along the identification of the surfaces. -/
theorem intertwinesPaths_conjPath (hh : IsAntiBiholomorphic h)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    FloerAnalysis.IntertwinesPaths h J fun r x => -conjPath hh J (1 - r) x := by
  refine ⟨symHomeomorph h d, fun x => (carries_iff_eq h x _).2 rfl, fun r _ x v => ?_⟩
  show symDeriv h x (J r x v) = -(conjPath hh J (1 - r) (symHomeomorph h d x) (symDeriv h x v))
  refine ((congrArg Neg.neg (conjPath_symDeriv hh J (1 - r) x v)).trans ?_).symm
  rw [sub_sub_cancel]
  exact neg_neg _

/-- The conjugate of a smooth path of almost complex structures is one. -/
theorem isAlmostComplexPath_conjPath (hh : IsAntiBiholomorphic h)
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) :
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (conjPath hh J) :=
  isAlmostComplexPath_neg (FloerAnalysis.Duality.isAlmostComplexPath_reversePath _
    (isAlmostComplexPath_of_intertwines (intertwines_transport (symDiffeomorph hh d) J) hJ))

/-- Conjugation is continuous on the smooth paths of almost complex structures. -/
theorem continuous_conjPath (hh : IsAntiBiholomorphic h) :
    @Continuous {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
        IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J}
      (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)) inferInstance
      (smoothPathTopology _) fun J => conjPath hh J.1 := by
  have h1 : @Continuous {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) //
        IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J}
      (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)) inferInstance
      (smoothPathTopology _) fun J => transport (symDiffeomorph hh d) J.1 :=
    continuous_iff_continuousAt.2 fun J =>
      (FloerAnalysis.tendsto_pullbackPath (symDiffeomorph hh d).symm J.2).comp
        (tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt,
          Eventually.of_forall fun A => A.2⟩)
  exact continuous_neg_path.comp ((FloerAnalysis.Duality.continuous_reversePath _).comp h1)

/-- The data `(a', b', B', V', g')` are the images of the data `(a, b, B, V, g)` under `h`, the
curves as sets only, in any order. -/
structure IsConjugateTriple (h : S ≃ₜ S') (a b : Fin d → Set S) (B : Set S)
    (V : Set (SymmetricProductSpace S d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (a' b' : Fin d → Set S') (B' : Set S') (V' : Set (SymmetricProductSpace S' d))
    (g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p) :
    Prop where
  /-- The identification is antiholomorphic. -/
  anti : IsAntiBiholomorphic h
  /-- The curves correspond. -/
  union_eq : (⋃ k, a' k ∪ b' k) = h '' ⋃ k, a k ∪ b k
  /-- The tori correspond. -/
  torus_eq : torus a' ∪ torus b' = symHomeomorph h d '' (torus a ∪ torus b)
  /-- The marked points correspond. -/
  marked_eq : B' = h '' B
  /-- The open sets correspond. -/
  nearDiagonal_eq : V' = symHomeomorph h d '' V
  /-- The metrics correspond. -/
  metric_eq : ∀ (x : S) (v w : ℂ),
    g'.inner (h x) (surfaceDeriv h x v) (surfaceDeriv h x w) = g.inner x v w

namespace IsConjugateTriple

variable {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {a' b' : Fin d → Set S'} {B' : Set S'} {V' : Set (SymmetricProductSpace S' d)}
  {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S' => TangentSpace 𝓘(ℝ, ℂ) p}
  (H : IsConjugateTriple h a b B V g a' b' B' V' g')
include H

omit [Nonempty S] [Nonempty S'] in
/-- Data are the images of their images. -/
theorem symm : IsConjugateTriple h.symm a' b' B' V' g' a b B V g where
  anti := H.anti.symm
  union_eq := by rw [H.union_eq, ← image_comp, h.symm_comp_self, image_id]
  torus_eq := by rw [H.torus_eq, ← symHomeomorph_symm, ← image_comp,
    Homeomorph.symm_comp_self, image_id]
  marked_eq := by rw [H.marked_eq, ← image_comp, h.symm_comp_self, image_id]
  nearDiagonal_eq := by
    rw [H.nearDiagonal_eq, ← symHomeomorph_symm, ← image_comp,
    Homeomorph.symm_comp_self, image_id]
  metric_eq y v w := by
    obtain ⟨x, rfl⟩ := h.surjective y
    obtain ⟨v, rfl⟩ := surjective_surfaceDeriv H.anti x v
    obtain ⟨w, rfl⟩ := surjective_surfaceDeriv H.anti x w
    have e : ∀ u : ℂ, surfaceDeriv h.symm (h x) (surfaceDeriv h x u) = u := fun u => by
      have h1 := H.anti.symm.mfderiv_mfderiv_symm x u
      exact h1
    rw [e, e, h.symm_apply_apply]
    exact (H.metric_eq x v w).symm

/-- **The conjugate of a nearly symmetric path is nearly symmetric** for the image data. -/
theorem isNearlySymmetricPathFor_conjPath
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' (conjPath H.anti J) := by
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 :=
    fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨isAlmostComplexPath_conjPath H.anti hJ.1, fun s hs y hy u => ?_,
    fun s hs p hp v w hv hw => ?_⟩
  · rw [H.nearDiagonal_eq] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨v, rfl⟩ := surjective_symDeriv H.anti x u
    refine (conjPath_symDeriv H.anti J s x v).trans ?_
    rw [hJ.2.1 _ (hmem s hs) x hx v]
    exact (congrArg Neg.neg (symDeriv_smul_I H.anti x v)).trans (neg_neg _)
  · obtain ⟨q, rfl⟩ : ∃ q : Fin d → S, h ∘ q = p :=
      ⟨h.symm ∘ p, funext fun k => h.apply_symm_apply (p k)⟩
    choose v₀ hv₀ using fun k => surjective_surfaceDeriv H.anti (q k) (v k)
    choose w₀ hw₀ using fun k => surjective_surfaceDeriv H.anti (q k) (w k)
    obtain rfl : (fun k => surfaceDeriv h (q k) (v₀ k)) = v := funext hv₀
    obtain rfl : (fun k => surfaceDeriv h (q k) (w₀ k)) = w := funext hw₀
    have hq : SymmetricProductSpace.mk q ∉ V := fun hqV => hp (by
      rw [H.nearDiagonal_eq]
      exact ⟨_, hqV, symHomeomorph_mk h q⟩)
    have hv₀' : v₀ ≠ 0 := fun h0 => hv (funext fun k => by simp [h0])
    have hmk : ∀ u : Fin d → ℂ, mkDeriv (h ∘ q) (fun k => surfaceDeriv h (q k) (u k)) =
        symDeriv h (SymmetricProductSpace.mk q) (mkDeriv q u) := fun u => by
      simpa using mfderiv_mk_comp H.anti q (Equiv.refl _) u
    rw [ComplexStructurePath.mfderiv_mk_real, ComplexStructurePath.mfderiv_mk_real] at hw
    have key : ∀ (y : SymmetricProductSpace S' d)
        (_ : y = symHomeomorph h d (SymmetricProductSpace.mk q)) (u : Fin d → ℂ),
        conjPath H.anti J s y u =
          conjPath H.anti J s (symHomeomorph h d (SymmetricProductSpace.mk q)) u := by
      rintro y rfl u
      rfl
    have hw' : symDeriv h (SymmetricProductSpace.mk q) (mkDeriv q w₀) =
        -symDeriv h (SymmetricProductSpace.mk q)
          (J (1 - s) (SymmetricProductSpace.mk q) (mkDeriv q v₀)) :=
      ((hmk w₀).symm.trans hw).trans ((key _ (symHomeomorph_mk h q).symm _).trans
        ((congrArg _ (hmk v₀)).trans (conjPath_symDeriv H.anti J s _ _)))
    have hJw : mkDeriv q (-w₀) = J (1 - s) (SymmetricProductSpace.mk q) (mkDeriv q v₀) := by
      refine injective_symDeriv H.anti (SymmetricProductSpace.mk q) ?_
      rw [map_neg, map_neg, hw', neg_neg]
    have ht := hJ.2.2 (1 - s) (hmem s hs) q hq v₀ (-w₀) hv₀'
      ((ComplexStructurePath.mfderiv_mk_real q _).trans (hJw.trans
        (congrArg _ (ComplexStructurePath.mfderiv_mk_real q v₀).symm)))
    refine lt_of_lt_of_eq ht (Finset.sum_congr rfl fun k _ => ?_)
    have hI : Complex.I * surfaceDeriv h (q k) (v₀ k) =
        surfaceDeriv h (q k) (-(Complex.I * v₀ k)) := by
      have h1 : surfaceDeriv h (q k) (Complex.I * v₀ k) =
          -(Complex.I * surfaceDeriv h (q k) (v₀ k)) := H.anti.apply.2 (q k) (v₀ k)
      rw [map_neg, h1, neg_neg]
    show g.inner (q k) (Complex.I * v₀ k) (-w₀ k) =
      g'.inner (h (q k)) (Complex.I * surfaceDeriv h (q k) (v₀ k))
        (surfaceDeriv h (q k) (w₀ k))
    rw [hI, H.metric_eq]
    exact (show ∀ (L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (a b : ℂ), L a (-b) = L (-a) b from
      fun L a b => by rw [map_neg, map_neg, neg_apply]) (g.inner (q k)) _ _

/-- **The conjugate of a nearly symmetric structure is nearly symmetric** for the image data. -/
theorem isNearlySymmetric_conjField
    {G : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hG : IsNearlySymmetric a b B V g G) :
    IsNearlySymmetric a' b' B' V' g' (conjField H.anti G) := by
  obtain ⟨⟨hfin, hdisj, hVo, hdiag, hBV, hT, hI⟩, hJ⟩ := hG
  refine ⟨⟨H.marked_eq ▸ hfin.image h, ?_, H.nearDiagonal_eq ▸ (symHomeomorph h d).isOpenMap V hVo,
    ?_, ?_, ?_, fun y v w => ?_⟩, H.isNearlySymmetricPathFor_conjPath hJ⟩
  · rw [H.union_eq, H.marked_eq]
    exact disjoint_image_of_injective h.injective hdisj
  · rintro _ ⟨p, hp, rfl⟩
    rw [H.nearDiagonal_eq]
    refine ⟨_, hdiag ⟨h.symm ∘ p, fun hi => hp fun i j hij => hi
      (congrArg h.symm hij), rfl⟩, (symHomeomorph_mk h _).trans ?_⟩
    exact congrArg SymmetricProductSpace.mk (funext fun k => h.apply_symm_apply (p k))
  · rintro _ ⟨p, ⟨k, hk⟩, rfl⟩
    rw [H.marked_eq] at hk
    obtain ⟨q, hq, hqp⟩ := hk
    rw [H.nearDiagonal_eq]
    refine ⟨_, hBV ⟨h.symm ∘ p, ⟨k, ?_⟩, rfl⟩, (symHomeomorph_mk h _).trans ?_⟩
    · show h.symm (p k) ∈ B
      rwa [← hqp, h.symm_apply_apply]
    · exact congrArg SymmetricProductSpace.mk (funext fun k => h.apply_symm_apply (p k))
  · show Disjoint V' (torus a' ∪ torus b')
    rw [H.nearDiagonal_eq, H.torus_eq]
    exact disjoint_image_of_injective (symHomeomorph h d).injective hT
  · obtain ⟨x, rfl⟩ := h.surjective y
    obtain ⟨v, rfl⟩ := surjective_surfaceDeriv H.anti x v
    obtain ⟨w, rfl⟩ := surjective_surfaceDeriv H.anti x w
    have hIu : ∀ u : ℂ, Complex.I * surfaceDeriv h x u =
        surfaceDeriv h x (-(Complex.I * u)) := fun u => by
      have h1 : surfaceDeriv h x (Complex.I * u) = -(Complex.I * surfaceDeriv h x u) :=
        H.anti.apply.2 x u
      rw [map_neg, h1, neg_neg]
    rw [hIu, hIu, H.metric_eq, H.metric_eq]
    exact ((show ∀ (L : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (a b : ℂ), L (-a) (-b) = L a b from
      fun L a b => by rw [map_neg, map_neg, neg_apply, neg_neg]) (g.inner x) _ _).trans (hI x v w)

/-- The conjugate of a path in a space of nearly symmetric paths lies in the space of the
images. -/
theorem conjPath_mem {U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {U' : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d))}
    (hUU' : ∀ G, IsNearlySymmetric a b B V g G → G ∈ U → conjField H.anti G ∈ U')
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hJ : J ∈ nearlySymmetricPaths SymmetricProductSpace.mk V g
      ({G | IsNearlySymmetric a b B V g G} ∩ U)) :
    conjPath H.anti J ∈ nearlySymmetricPaths SymmetricProductSpace.mk V' g'
      ({G | IsNearlySymmetric a' b' B' V' g' G} ∩ U') := by
  refine ⟨H.isNearlySymmetricPathFor_conjPath hJ.1, fun s hs => ?_⟩
  obtain ⟨hn, hu⟩ := hJ.2 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  exact ⟨H.isNearlySymmetric_conjField hn, hUU' _ hn hu⟩

/-- **Generic properties correspond.**  A property that holds for the conjugates of the paths
with the property `P` holds for a generic path of the image data near the complex structure when
`P` does for the data. -/
theorem exists_model_conjPath
    {U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))} (hU : IsOpen U)
    (hi : complexStructure (SymmetricProductSpace S d) ∈ U)
    {P : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) → Prop}
    {P' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d) → Prop}
    (hP : ∀ J, P J → P' (conjPath H.anti J))
    (hgen : HoldsForGenericPath.model SymmetricProductSpace.mk V g
      ({G | IsNearlySymmetric a b B V g G} ∩ U) P) :
    ∃ U' : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)), IsOpen U' ∧
      complexStructure (SymmetricProductSpace S' d) ∈ U' ∧
        HoldsForGenericPath.model SymmetricProductSpace.mk V' g'
          ({G | IsNearlySymmetric a' b' B' V' g' G} ∩ U') P' := by
  set A : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)) :=
    {G | IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) fun _ => G} with hA
  have hcont : ContinuousOn (conjField H.anti.symm) A := by
    refine continuousOn_iff_continuous_domRestrict.2 (continuous_induced_rng.2 ?_)
    have h0 : @Continuous A (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d))
        inferInstance (smoothPathTopology _) fun G _ => G.1 :=
      (@continuous_induced_dom
        (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d))
        (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)) (fun G _ => G)
        (smoothPathTopology _)).comp continuous_subtype_val
    exact (continuous_conjPath H.anti.symm).comp
      (Continuous.subtype_mk h0 (p := fun J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ)
        (SymmetricProductSpace S' d) => IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) fun G => G.2)
  obtain ⟨O, hO, hOA⟩ := continuousOn_iff'.1 hcont U hU
  have hmemA : ∀ G, IsNearlySymmetric a' b' B' V' g' G → G ∈ A := fun G hG => hG.2.1
  have hiA : complexStructure (SymmetricProductSpace S' d) ∈ A :=
    ComplexStructurePath.isAlmostComplexPath_smul_I
  have hiff : ∀ G ∈ A, G ∈ O ↔ conjField H.anti.symm G ∈ U := fun G hG =>
    ⟨fun hGO => ((Set.ext_iff.1 hOA G).2 ⟨hGO, hG⟩).1,
      fun hGU => ((Set.ext_iff.1 hOA G).1 ⟨hGU, hG⟩).1⟩
  refine ⟨O, hO, (hiff _ hiA).2 (by rwa [conjField_complexStructure]), ?_⟩
  have hback : ∀ G, IsNearlySymmetric a' b' B' V' g' G → G ∈ O →
      conjField H.symm.anti G ∈ U := fun G hG hGO => (hiff G (hmemA G hG)).1 hGO
  have hfwd : ∀ G, IsNearlySymmetric a b B V g G → G ∈ U → conjField H.anti G ∈ O := by
    intro G hG hGU
    refine (hiff _ (hmemA _ (H.isNearlySymmetric_conjField hG))).2 ?_
    have h1 : conjField H.anti.symm (conjField H.anti G) = G :=
      congrFun (conjPath_symm_conjPath H.anti fun _ => G) 0
    rwa [h1]
  obtain ⟨G₀, hGδ, hGd, hG⟩ := hgen
  let e : nearlySymmetricPaths SymmetricProductSpace.mk V' g'
      ({G | IsNearlySymmetric a' b' B' V' g' G} ∩ O) ≃ₜ
      nearlySymmetricPaths SymmetricProductSpace.mk V g
        ({G | IsNearlySymmetric a b B V g G} ∩ U) :=
    { toFun := fun J => ⟨conjPath H.symm.anti J.1, H.symm.conjPath_mem hback J.2⟩
      invFun := fun J => ⟨conjPath H.anti J.1, H.conjPath_mem hfwd J.2⟩
      left_inv := fun J => Subtype.ext (conjPath_symm_conjPath H.symm.anti J.1)
      right_inv := fun J => Subtype.ext (conjPath_symm_conjPath H.anti J.1)
      continuous_toFun := ((continuous_conjPath H.symm.anti).comp
        (continuous_subtype_val.subtype_mk fun J => J.2.1.1)).subtype_mk _
      continuous_invFun := ((continuous_conjPath H.anti).comp
        (continuous_subtype_val.subtype_mk fun J => J.2.1.1)).subtype_mk _ }
  refine ⟨e ⁻¹' G₀, hGδ.preimage e.continuous, hGd.preimage e.isOpenMap, fun J hJ => ?_⟩
  have h1 := hP _ (hG _ hJ)
  have e1 : conjPath H.anti (e J).1 = J.1 := conjPath_symm_conjPath H.symm.anti J.1
  exact e1 ▸ h1

end IsConjugateTriple

end Conjugation
end HeegaardFloer
