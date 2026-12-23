/-
Objects whose stalks vanish on a knot have micro-support in its conormal bundle.
-/
import Canon.KnotContact.Conormal
import Canon.Lemmas.Knot.TubeExistence
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.MicrolocalSheaf.Manifold.LineEquivalence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Micro-support along a knot

Let the stalks of an object on three-space vanish on a knot, and its micro-support off the knot lie
in the zero section. Where the knot is a line, propagation along the line makes the object off the
knot an inverse image along the projection of the line, hence so is the object, and its
micro-support vanishes on the tangents of the knot.

## Main results

* `MicrolocalSheaf.apply_line_eq_zero_of_hasStalksIn`.
* `KnotContact.mem_conormal_of_hasStalksIn`.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Opposite Set Topology
open TopCat.Sheaf.Microlocal
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {k : Type u} [Ring k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} k)]

/-- An object with stalks in an open subspace is bounded when its restriction is. -/
theorem hasBoundedStalks_of_hasStalksIn {X Y : TopCat.{u}} {j : X ⟶ Y} {F : SheafDerived k Y}
    (hF : HasStalksIn (range j) F) (h : HasBoundedStalks ((derivedPullback k j).obj F)) :
    HasBoundedStalks F := by
  obtain ⟨a, b, h⟩ := h
  refine ⟨a, b, fun y i hi => ?_⟩
  by_cases hy : y ∈ range j
  · obtain ⟨x, rfl⟩ := hy
    exact (h x i hi).of_iso (derivedPullbackHomologyStalkIso j x i F).symm
  · exact (Functor.map_isZero (DerivedCategory.homologyFunctor (ModuleCat.{u} k) i)
      (hF y hy)).of_iso (((moduleStalk k y).mapDerivedHomologyIso i).app F).symm

/-- Objects with stalks in an open subspace are isomorphic when their restrictions are. -/
theorem nonempty_iso_of_hasStalksIn {X Y : TopCat.{u}} {j : X ⟶ Y} (hj : IsOpenEmbedding j)
    {F G : SheafDerived k Y} (hF : HasStalksIn (range j) F) (hG : HasStalksIn (range j) G)
    (e : (derivedPullback k j).obj F ≅ (derivedPullback k j).obj G) : Nonempty (F ≅ G) := by
  obtain ⟨f, hf⟩ := (derivedPullback_map_bijective (G := G) hj hF).2 e.hom
  obtain ⟨g, hg⟩ := (derivedPullback_map_bijective (G := F) hj hG).2 e.inv
  exact ⟨⟨f, g, (derivedPullback_map_bijective hj hF).1 (by simp [hf, hg]),
    (derivedPullback_map_bijective hj hG).1 (by simp [hf, hg])⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type u} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [IsManifold I 1 N]
  [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]

/-- Let the stalks of an object on `N × ℝ` vanish outside `U × ℝ`, where its micro-support is in
the zero section. Then the micro-support vanishes along the line everywhere. -/
theorem apply_line_eq_zero_of_hasStalksIn (U : Opens N) {G : SheafDerived k (TopCat.of (N × ℝ))}
    (hb : HasBoundedStalks G) (hG : HasStalksIn {z : N × ℝ | z.1 ∈ U} G)
    (h : ∀ q ∈ microSupport (I.prod 𝓘(ℝ, ℝ)) G, q.proj.1 ∈ U → q.2 = 0) :
    ∀ q ∈ microSupport (I.prod 𝓘(ℝ, ℝ)) G, (q.2 : E × ℝ →L[ℝ] ℝ) (0, 1) = 0 := by
  let j : TopCat.of U ⟶ TopCat.of N := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let j' : TopCat.of (U × ℝ) ⟶ TopCat.of (N × ℝ) :=
    TopCat.ofHom ⟨Prod.map Subtype.val id, continuous_subtype_val.prodMap continuous_id⟩
  have hj : IsSmoothOpenEmbedding I I j := .subtypeVal U
  have hj' : IsSmoothOpenEmbedding (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) j' := hj.prodMap .refl
  have hr : range j' = {z : N × ℝ | z.1 ∈ U} :=
    Set.ext fun z => ⟨fun ⟨y, hy⟩ => hy ▸ y.1.2, fun hz => ⟨(⟨z.1, hz⟩, z.2), rfl⟩⟩
  have : LocallyCompactSpace U := U.2.locallyCompactSpace
  have hG' : microClass (I.prod 𝓘(ℝ, ℝ)) (lineLift ∅) ((derivedPullback k j').obj G) := by
    refine ⟨hb.derivedPullback j', fun p hp => Or.inr ?_⟩
    rw [hj'.microSupport_derivedPullback] at hp
    obtain ⟨q, hq, h₁, h₂⟩ := hp
    have h₃ : p ∈ restrictCovectors (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) j' {q | q.2 = 0} :=
      ⟨q, h q hq (h₁ ▸ p.proj.1.2), h₁, h₂⟩
    rwa [restrictCovectors_zero] at h₃
  obtain ⟨P, hP, ⟨φ⟩⟩ := (isEquivalenceOn_projMap (k := k) (I := I) (N := U) ∅).exists_obj _ hG'
  obtain ⟨Q, hQ, ⟨ψ⟩⟩ := exists_hasStalksIn_extension (j := j) hj.isOpenEmbedding P
  obtain ⟨a, b, hab⟩ := hasBoundedStalks_of_hasStalksIn hQ
    ((HasBoundedStalks (k := k)).prop_of_iso ψ.symm hP.1)
  have hQ' : HasStalksIn (range j') ((derivedPullback k (projMap N)).obj Q) := by
    rw [hr]
    exact (hQ.derivedPullback (projMap N)).mono fun z ⟨y, hy⟩ =>
      show z.1 ∈ (U : Set N) from mem_of_eq_of_mem hy.symm y.2
  obtain ⟨e⟩ := nonempty_iso_of_hasStalksIn hj'.isOpenEmbedding (hr.symm ▸ hG) hQ'
    (φ.symm ≪≫ (derivedPullback k (projMap U)).mapIso ψ.symm ≪≫
      (derivedPullbackSquareIso (f := projMap U) (g := j) (f' := j') (g' := projMap N) rfl).app Q)
  intro q hq
  rw [microSupport_congr e] at hq
  exact ((mem_microSupport_derivedInverseImage_projMap_iff (isGE_of_forall_isZero_stalk Q
    fun x i hi => hab x i (Or.inl hi)) q).1 hq).1

/-- An injective smooth map with bijective differentials is a smooth open embedding. -/
theorem isSmoothOpenEmbedding_of_bijective_fderiv {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] {f : V → W} (hf : ContDiff ℝ ∞ f) (hi : Function.Injective f)
    (hd : ∀ x, Function.Bijective (fderiv ℝ f x)) :
    IsSmoothOpenEmbedding 𝓘(ℝ, V) 𝓘(ℝ, W) f := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  let A (x : V) : V ≃L[ℝ] W :=
    (LinearEquiv.ofBijective (fderiv ℝ f x : V →ₗ[ℝ] W) (hd x)).toContinuousLinearEquiv
  have hA (x : V) : HasStrictFDerivAt f (A x : V →L[ℝ] W) x :=
    (hf.hasStrictFDerivAt (by simp) : HasStrictFDerivAt f (fderiv ℝ f x) x)
  let L := (A 0).symm
  have hLf : ContDiff ℝ ∞ (L ∘ f) := L.contDiff.comp hf
  obtain ⟨-, hr⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ hLf.contDiffOn
    (L.injective.comp hi).injOn fun x _ => by
      rw [L.comp_fderiv]
      exact L.bijective.comp (hd x)
  refine ⟨.of_continuous_injective_isOpenMap hf.continuous hi
    (isOpenMap_of_hasStrictFDerivAt_equiv hA), (hf.of_le (by simp)).contMDiff, fun _ =>
      ⟨Function.invFunOn (L ∘ f) univ ∘ L, ?_, fun x => ?_⟩⟩
  · refine ((hr.comp L.contDiff.contDiffOn ?_).of_le (by simp)).contMDiffOn
    rintro _ ⟨x, rfl⟩
    exact ⟨x, mem_univ x, rfl⟩
  · exact (L.injective.comp hi).injOn.leftInvOn_invFunOn (mem_univ x)

end MicrolocalSheaf

namespace KnotContact

open MicrolocalSheaf

/-- Near each of its points a knot is straight: a smooth embedding of `ℂ × ℝ` meets it in the
line `0 × ℝ`, and the line is tangent to the knot at the point. -/
theorem exists_straightening (K : SpaceKnot) (s : ℝ) : ∃ g : ℂ × ℝ → Space,
    IsSmoothOpenEmbedding (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Space) g ∧
      (∀ z, g z ∈ K.carrier ↔ z.1 = 0) ∧ g 0 = K 0 s ∧ fderiv ℝ g 0 (0, 1) = deriv (K 0) s := by
  obtain ⟨T⟩ := Knot.Tube.nonempty K
  have hT : ContDiff ℝ ∞ (T 0) := by
    have h := T.contMDiff 0
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact h.contDiff
  have hTd (p : ℝ × ℂ) : Function.Injective (fderiv ℝ (T 0) p) := by
    have h := T.mfderiv_injective 0 p
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv] at h
    exact h
  let u : ℂ × ℝ → ℝ × ℂ := fun p => (s + Real.arctan p.2, p.1)
  have hu : ContDiff ℝ ∞ u :=
    (contDiff_const.add (Real.contDiff_arctan.comp contDiff_snd)).prodMk contDiff_fst
  have hud (p : ℂ × ℝ) : HasFDerivAt u (((1 / (1 + p.2 ^ 2)) •
      ContinuousLinearMap.snd ℝ ℂ ℝ).prod (ContinuousLinearMap.fst ℝ ℂ ℝ)) p :=
    ((hasFDerivAt_snd.arctan).const_add s).prodMk hasFDerivAt_fst
  have hgd (p : ℂ × ℝ) : HasFDerivAt (T 0 ∘ u) ((fderiv ℝ (T 0) (u p)).comp
      (((1 / (1 + p.2 ^ 2)) • ContinuousLinearMap.snd ℝ ℂ ℝ).prod
        (ContinuousLinearMap.fst ℝ ℂ ℝ))) p :=
    (hT.differentiable (by simp) _).hasFDerivAt.comp p (hud p)
  have hinj (p : ℂ × ℝ) : Function.Injective (fderiv ℝ (T 0 ∘ u) p) := by
    rw [(hgd p).fderiv]
    refine (hTd _).comp fun a b hab => ?_
    have h₁ := congrArg Prod.fst hab
    have h₂ := congrArg Prod.snd hab
    have h₀ : 1 / (1 + p.2 ^ 2) ≠ 0 := by positivity
    exact Prod.ext h₂ (mul_left_cancel₀ h₀ h₁)
  have hu0 : u 0 = (s, 0) := by simp [u]
  refine ⟨T 0 ∘ u, ?_, fun z => ?_, ?_, ?_⟩
  · have h : IsSmoothOpenEmbedding 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, Space) (T 0 ∘ u) := by
      refine isSmoothOpenEmbedding_of_bijective_fderiv (hT.comp hu) (fun p q h => ?_)
        fun p => ⟨hinj p, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1
          (hinj p)⟩
      obtain ⟨-, hz, n, hn⟩ := T.injective h
      have hn0 : n = 0 := by
        have h₁ := Real.arctan_lt_pi_div_two p.2
        have h₂ := Real.neg_pi_div_two_lt_arctan p.2
        have h₃ := Real.arctan_lt_pi_div_two q.2
        have h₄ := Real.neg_pi_div_two_lt_arctan q.2
        have h₅ : (n : ℝ) < 1 := by
          by_contra! h'
          nlinarith [Real.pi_pos]
        have h₆ : (-1 : ℝ) < n := by
          by_contra! h'
          nlinarith [Real.pi_pos]
        have h₇ : n < 1 := by exact_mod_cast h₅
        have h₈ : -1 < n := by exact_mod_cast h₆
        omega
      refine Prod.ext hz (Real.arctan_injective ?_)
      rw [hn0] at hn
      simp only [Int.cast_zero, zero_mul] at hn
      linarith
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  · simp only [Knot.Link.carrier, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, t, ht⟩
      exact (T.injective ((T.core i t).trans ht)).2.1.symm
    · intro hz
      exact ⟨0, s + Real.arctan z.2, by rw [← T.core, ← hz]; rfl⟩
  · rw [Function.comp_apply, hu0, T.core]
  · have h : HasDerivAt (fun t => T 0 (t, 0)) (fderiv ℝ (T 0) (s, 0) (1, 0)) s :=
      ((hT.differentiable (by simp) (s, 0)).hasFDerivAt).comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s 0))
    rw [(hgd 0).fderiv, hu0, ← (funext (T.core 0) : (fun t => T 0 (t, 0)) = K 0), h.deriv]
    simp

variable {k : Type} [Ring k]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{0} k)]

/-- If the stalks of an object vanish on a knot and its micro-support off the knot is in the zero
section, the micro-support lies in the zero section and the conormal bundle of the knot. -/
theorem mem_conormal_of_hasStalksIn (K : SpaceKnot) {F : SheafDerived k (TopCat.of Space)}
    (hF : HasStalksIn K.carrierᶜ F) (hb : HasBoundedStalks F)
    (h : ∀ q ∈ microSupport 𝓘(ℝ, Space) F, q.proj ∉ K.carrier → q.2 = 0) :
    ∀ q ∈ microSupport 𝓘(ℝ, Space) F, q.2 = 0 ∨
      ∃ s, K 0 s = q.proj ∧ (q.2 : Space →L[ℝ] ℝ) (deriv (K 0) s) = 0 := by
  intro q hq
  by_cases hqK : q.proj ∈ K.carrier
  swap
  · exact Or.inl (h q hq hqK)
  obtain ⟨i, s, hs⟩ := mem_iUnion.1 hqK
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain ⟨g, hg, hgK, hg0, hgs⟩ := exists_straightening K s
  let f : TopCat.of (ℂ × ℝ) ⟶ TopCat.of Space := TopCat.ofHom ⟨g, hg.isOpenEmbedding.continuous⟩
  have hf : IsSmoothOpenEmbedding (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Space) f := hg
  let U : Opens ℂ := ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have key := apply_line_eq_zero_of_hasStalksIn (I := 𝓘(ℝ, ℂ)) U (hb.derivedPullback f)
    ((hF.derivedPullback f).mono fun z hz hz0 => hz ((hgK z).2 hz0)) fun p hp hpU => by
      rw [hf.microSupport_derivedPullback] at hp
      obtain ⟨q', hq', h₁, h₂⟩ := hp
      have h₃ : p ∈ restrictCovectors (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Space) f {q | q.2 = 0} :=
        ⟨q', h q' hq' (h₁ ▸ fun h' => hpU ((hgK _).1 h')), h₁, h₂⟩
      rwa [restrictCovectors_zero] at h₃
  have hm : (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Space) g 0 : ℂ × ℝ →L[ℝ] Space) =
      fderiv ℝ g 0 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact mfderiv_eq_fderiv
  have h₀ := key ⟨0, (q.2 : Space →L[ℝ] ℝ).comp (fderiv ℝ g 0)⟩ (by
    rw [hf.microSupport_derivedPullback]
    exact ⟨q, hq, hs.symm.trans hg0.symm, congrArg (q.2 : Space →L[ℝ] ℝ).comp hm.symm⟩)
  exact Or.inr ⟨s, hs, hgs ▸ h₀⟩

end KnotContact
