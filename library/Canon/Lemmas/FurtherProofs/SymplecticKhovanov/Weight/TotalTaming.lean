/-
An exact form tames the structures of a suspension on compact sets.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Confined
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Injection
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Density.Regular
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExactTaming
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.ExtendedShear

/-!
# Taming on compact parts of a suspension

On every compact part of a suspension an exact form tames the structures, and it has primitives on
the two submanifolds.  If the manifold is an open part of a larger one, in which the submanifolds
are closed, then the form extends.

## Main results

* `SeidelSmith.IsSheared.exists_isExactTaming`: the form on a suspension.
* `SeidelSmith.IsExactTaming.extend`: its extension.
-/

open EmbeddedKahler FloerAnalysis Function HeegaardFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Manifold.IsChartExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M X : Type*}
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X] [SecondCountableTopology X] {j : M → X}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A smooth map is one of the extension near a subset which is closed there. -/
theorem exists_contMDiff_eventuallyEq (hj : IsChartExtension E j) {e : M → W}
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) {A : Set M} (hA : IsClosed (j '' A)) :
    ∃ e' : X → W, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e' ∧ ∀ x ∈ A, e' ∘ j =ᶠ[𝓝 x] e := by
  have : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  have hjo := hj.isOpenEmbedding
  have he' : ∀ x, extend j e 0 (j x) = e x := hjo.injective.extend_apply e 0
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E) (n := ⊤)
    hjo.isOpen_range.isClosed_compl hA (disjoint_left.2 fun x hx hxA =>
      hx (image_subset_range j A hxA))
  refine ⟨fun x => χ x • extend j e 0 x, fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x ∈ range j
    · obtain ⟨x, rfl⟩ := hx
      exact (χ.contMDiff _).smul (hj.contMDiffAt_of_comp ((he x).congr_of_eventuallyEq
        (.of_forall he')))
    · refine (contMDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
      filter_upwards [h0.filter_mono (nhds_le_nhdsSet hx)] with y hy
      rw [hy, zero_smul]
  · filter_upwards [(hjo.continuous.tendsto x).eventually
      (h1.filter_mono (nhds_le_nhdsSet (mem_image_of_mem j hx)))] with y hy
    rw [comp_apply, hy, one_smul, he']

end Manifold.IsChartExtension

namespace SeidelSmith

section Extension

open Manifold.IsChartExtension (restrictPath)

variable {d : ℕ} {M X : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] [SecondCountableTopology X] {j : M → X}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {T₀ T₁ K : Set M}
  {A : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {e : M → W} {θ : W → W →L[ℝ] ℝ} {g₀ g₁ : W → ℝ}

/-- **An exact form that tames on a compact set extends** with the manifold. -/
theorem IsExactTaming.extend
    (h : IsExactTaming (E := Fin d → ℂ) T₀ T₁ (restrictPath j A) e θ g₀ g₁ K)
    (hj : Manifold.IsChartExtension (Fin d → ℂ) j) (h₀ : IsClosed (j '' T₀))
    (h₁ : IsClosed (j '' T₁)) :
    ∃ e' : X → W, IsExactTaming (j '' T₀) (j '' T₁) A e' θ g₀ g₁ (j '' K) := by
  have hK := h.isCompact.image hj.isOpenEmbedding.continuous
  obtain ⟨e', he', hee'⟩ := hj.exists_contMDiff_eventuallyEq h.contMDiff (A := T₀ ∪ T₁ ∪ K) (by
    rw [image_union, image_union]
    exact (h₀.union h₁).union hK.isClosed)
  have himage {T : Set M} (hT : T ⊆ T₀ ∪ T₁ ∪ K) : e' '' (j '' T) = e '' T := by
    rw [image_image]
    exact image_congr fun x hx => (hee' x (hT hx)).self_of_nhds
  refine ⟨e', he', h.contDiff_form, h.contDiff_zero, h.contDiff_one, ?_, ?_, hK, ?_⟩
  · rw [himage (subset_union_left.trans subset_union_left)]
    exact h.isPrimitiveOn_zero
  · rw [himage (subset_union_right.trans subset_union_left)]
    exact h.isPrimitiveOn_one
  · rintro s hs _ ⟨x, hx, rfl⟩ a ha
    have h2 := hee' x (.inr hx)
    have h3 : (derivAt e' (j x) : (Fin d → ℂ) →L[ℝ] W) = derivAt (E := Fin d → ℂ) e x :=
      (hj.mfderiv_comp ((he' _).mdifferentiableAt (by simp))).symm.trans h2.mfderiv_eq
    refine (h.taming_pos s hs x hx a ha).trans_eq ?_
    exact congrArg₂ (fun (y : W) (D : (Fin d → ℂ) →L[ℝ] W) =>
      curl θ y (D a) (D ((A s (j x) : (Fin d → ℂ) →L[ℝ] Fin d → ℂ) a))) h2.self_of_nhds.symm h3.symm

end Extension

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

section Primitives

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {e : X → W} {f : X → V} {θ : W → W →L[ℝ] ℝ} {T : Set X}

/-- A primitive of the form on the subset is one in the vector space after it is added to the
coordinates. -/
theorem isPrimitiveOn_of_derivAt (hT : GLUB.IsFlattened (d := d) T)
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e) (hemb : Topology.IsClosedEmbedding e)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) e x))
    (hf : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) ∞ f) (g : V →L[ℝ] ℝ)
    (h : ∀ x ∈ T, ∀ v ∈ tangentVectors (d := d) T x, θ (e x) (derivAt e x v) = g (derivAt f x v)) :
    IsPrimitiveOn (formOnFst θ V) (g ∘ Prod.snd) ((fun x => (e x, f x)) '' T) := by
  have hder := fun x (v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x) =>
    derivAt_prodMk ((he x).mdifferentiableAt (by simp)) ((hf x).mdifferentiableAt (by simp)) v
  rintro _ ⟨x, hx, rfl⟩ w hw
  obtain ⟨v, hv, hvw⟩ := exists_mem_tangentVectors hT (he.prodMk_space hf)
    (isClosedEmbedding_prodMk hemb hf.continuous).isEmbedding hx (fun v w hvw => hinj x
      (congrArg Prod.fst ((hder x v).symm.trans (hvw.trans (hder x w))))) hw
  have h1 : w = (derivAt e x v, derivAt f x v) := hvw.symm.trans (hder x v)
  have h2 : fderiv ℝ (g ∘ Prod.snd : W × V → ℝ) (e x, f x) =
      g.comp (ContinuousLinearMap.snd ℝ W V) :=
    (g.comp (ContinuousLinearMap.snd ℝ W V)).fderiv
  rw [h2, h1]
  exact h x hx v hv

/-- **Taming from primitives on the manifold.** -/
theorem exists_isExactTaming_of_primitives {θ' : W → W →L[ℝ] ℝ} {Tα Tβ K : Set X}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (he : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) ∞ e) (hemb : Topology.IsClosedEmbedding e)
    (hinj : ∀ x, Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) e x))
    (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ') {kα kβ lα lβ : X → ℝ}
    (hkα : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ kα) (hlα : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ lα)
    (hkβ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ kβ) (hlβ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ lβ)
    (h₁ : ∀ x ∈ Tα, ∀ v ∈ tangentVectors (d := d) Tα x,
      θ (e x) (derivAt e x v) = derivAt kα x v ∧ θ' (e x) (derivAt e x v) = derivAt lα x v)
    (h₂ : ∀ x ∈ Tβ, ∀ v ∈ tangentVectors (d := d) Tβ x,
      θ (e x) (derivAt e x v) = derivAt kβ x v ∧ θ' (e x) (derivAt e x v) = derivAt lβ x v)
    (hK : IsCompact K)
    (htame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x (a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x),
      0 ≤ taming e θ' (J s x) a ∧
        (a ≠ 0 → taming e θ' (J s x) a = 0 → 0 < taming e θ (J s x) a)) :
    ∃ (e' : X → W × (ℝ × ℝ) × ℝ × ℝ)
      (θ₀ : W × (ℝ × ℝ) × ℝ × ℝ → W × (ℝ × ℝ) × ℝ × ℝ →L[ℝ] ℝ)
      (g₀ g₁ : W × (ℝ × ℝ) × ℝ × ℝ → ℝ), IsExactTaming Tβ Tα J e' θ₀ g₀ g₁ K := by
  have h1 : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨C, hC⟩ := exists_taming_add_pos he (hθ.of_le h1) (hθ'.of_le h1) hJ hK
    (fun s hs x _ a => (htame s hs x a).1) fun s hs x _ a => (htame s hs x a).2
  have hα := hkα.prodMk_space hlα
  have hβ := hkβ.prodMk_space hlβ
  have hd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : X → V},
      ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) ∞ g → ∀ x, MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, V) g x :=
    fun hg x => (hg x).mdifferentiableAt (by simp)
  have hf := hα.prodMk_space hβ
  have hθC : ContDiff ℝ ∞ fun y => θ y + C • θ' y := hθ.add (hθ'.const_smul C)
  let g : (ℝ × ℝ →L[ℝ] ℝ) := ContinuousLinearMap.fst ℝ ℝ ℝ + C • ContinuousLinearMap.snd ℝ ℝ ℝ
  let gα := g.comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
  let gβ := g.comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  have hg {k l : X → ℝ} (hk : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ k)
      (hl : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ l) {x : X} {v : TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
      (h : θ (e x) (derivAt e x v) = derivAt k x v ∧ θ' (e x) (derivAt e x v) = derivAt l x v) :
      (θ (e x) + C • θ' (e x)) (derivAt e x v) = g (derivAt (fun x => (k x, l x)) x v) := by
    rw [derivAt_prodMk (hd hk x) (hd hl x), add_apply, smul_apply, h.1, h.2]
    rfl
  refine ⟨_, formOnFst (fun y => θ y + C • θ' y) _, gβ ∘ Prod.snd, gα ∘ Prod.snd,
    he.prodMk_space hf, (hθC.comp contDiff_fst).clm_comp contDiff_const,
    gβ.contDiff.comp contDiff_snd, gα.contDiff.comp contDiff_snd,
    isPrimitiveOn_of_derivAt hT.flattened_snd he hemb hinj hf gβ fun x hx v hv => ?_,
    isPrimitiveOn_of_derivAt hT.flattened_fst he hemb hinj hf gα fun x hx v hv => ?_, hK,
    fun s hs x hx a ha => ?_⟩
  · exact (hg hkβ hlβ (h₂ x hx v hv)).trans
      (congrArg gβ (derivAt_prodMk (hd hα x) (hd hβ x) v)).symm
  · exact (hg hkα hlα (h₁ x hx v hv)).trans
      (congrArg gα (derivAt_prodMk (hd hα x) (hd hβ x) v)).symm
  · have hder := fun a : TangentSpace 𝓘(ℝ, Fin d → ℂ) x =>
      derivAt_prodMk ((he x).mdifferentiableAt (by simp)) (hd hf x) a
    rw [taming, curl_formOnFst (hθC.of_le h1), hder, hder]
    exact hC s hs x hx a ha

end Primitives

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ} {M : Type}
  [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E}
  {F F' : ℝ → M → M} {L₀ L₁ : Set M} {J : PlanePair → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {O K : Set (M × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)}

/-- The form of the planes is non-negative on complex lines, and that of the fibre is positive where
it vanishes. -/
theorem IsSheared.taming_forms {a : M × PlanePair → ℝ}
    {θ θ' : SuspensionSpace E →L[ℝ] SuspensionSpace E →L[ℝ] ℝ} (hA : IsSheared J O A)
    (hJ : ∀ ζ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x (v : Fin d → ℂ), v ≠ 0 → 0 < inducedForm ι x v (J ζ s x v))
    (hθ : ∀ v w, θ v w = liouvilleForm v.1.1 w.1.1 + v.2.1 * w.2.2)
    (hθ' : ∀ v w, θ' v w = planeForm v.1.2.1 w.1.2.1 + planeForm v.1.2.2 w.1.2.2)
    (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι)
    (ha : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℝ) ∞ a) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (p : M × PlanePair) (V : TangentSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) p) :
    0 ≤ taming (suspensionMap ι a) θ' (A s p) V ∧
      (V ≠ 0 → taming (suspensionMap ι a) θ' (A s p) V = 0 →
        0 < taming (suspensionMap ι a) θ (A s p) V) := by
  obtain ⟨b, hb⟩ := hA.exists_shear s hs p
  obtain ⟨v, t, t', rfl⟩ := exists_eq_joinEquiv V
  have h1 : taming (suspensionMap ι a) θ' (A s p)
      (joinEquiv d (1 + 1) (v, joinEquiv 1 1 (t, t'))) = ‖t 0‖ ^ 2 + ‖t' 0‖ ^ 2 := by
    rw [hb]
    exact taming_planesForm hθ' hι ha p _ b v t t'
  rw [h1]
  refine ⟨by positivity, fun hV h0 => ?_⟩
  obtain ⟨ht, ht'⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h0
  obtain rfl : t = 0 := funext fun i => by
    rw [Subsingleton.elim i 0]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ht)
  obtain rfl : t' = 0 := funext fun i => by
    rw [Subsingleton.elim i 0]
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ht')
  have h2 : taming (suspensionMap ι a) θ (A s p) (joinEquiv d (1 + 1) (v, joinEquiv 1 1 (0, 0))) =
      inducedForm ι p.1 v (J p.2 s p.1 v) := by
    rw [hb]
    exact taming_fibreForm hθ hι ha p _ b v
  rw [h2]
  refine hJ _ s hs _ v ?_
  rintro rfl
  exact hV ((congrArg (fun w => joinEquiv d (1 + 1) (0, w)) (map_zero (joinEquiv 1 1))).trans
    (map_zero (joinEquiv d (1 + 1))))

/-- **Taming on compact sets.** -/
theorem IsSheared.exists_isExactTaming (hA : IsSheared J O A)
    (hJ : ∀ ζ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x (v : Fin d → ℂ), v ≠ 0 →
      0 < inducedForm ι x v (J ζ s x v))
    (hι : IsKahlerEmbedding (d := d) ι) (hF : IsExactMotion (d := d) ι F F' L₁)
    (h₀ : IsStraightPair (d := d) L₀ (F 0 '' L₁)) (h₁ : IsStraightPair (d := d) L₀ (F 1 '' L₁))
    (hL : IsExactSubset (d := d) ι L₀) (hK : IsCompact K) :
    ∃ (e : M × PlanePair → SuspensionSpace E × (ℝ × ℝ) × ℝ × ℝ)
      (θ : SuspensionSpace E × (ℝ × ℝ) × ℝ × ℝ → SuspensionSpace E × (ℝ × ℝ) × ℝ × ℝ →L[ℝ] ℝ)
      (g₀ g₁ : SuspensionSpace E × (ℝ × ℝ) × ℝ × ℝ → ℝ),
      IsExactTaming (movingSet F L₁) (restingSet L₀) A e θ g₀ g₁ K := by
  obtain ⟨k₀, hk₀, hk₀L⟩ := hL
  have hιs := hι.1.contMDiff
  have hιc : Topology.IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  obtain ⟨k, h, hk, hh, hkh⟩ := hF.exists_isTwist hιs
  obtain ⟨g, hg, hgp⟩ := exists_isPrimitiveOn_unitCircle
  obtain ⟨θ, hθ⟩ := exists_fibreForm (E := E)
  obtain ⟨θ', hθ'⟩ := exists_planesForm (E := E)
  obtain ⟨-, h2, h3, hbs⟩ := contMDiff_components (d := d) hιs
  have hF's := hF.contMDiff_inv.comp (hbs.prodMk (contMDiff_fst.comp contMDiff_ofJoined))
  let a : M × PlanePair → ℝ := fun p => h (bend p.2, F' (bend p.2) p.1) * planeCutoff p.2
  have ha : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℝ) ∞ a := (hh.comp (hbs.prodMk hF's)).mul
    (contMDiff_planeCutoff.comp (contMDiff_snd.comp contMDiff_ofJoined))
  have ha0 : ∀ p ∈ restingSet L₀, a p = 0 := fun p hp => by
    have h1 : (p.2.1.1 0).im = 0 := hp.2.1
    have h2 : (p.2.2.1 0).im = 0 := hp.2.2
    simp [a, planeCutoff, h1, h2]
  exact exists_isExactTaming_of_primitives (isStraightPair_suspension hF h₀ h₁)
    hA.isAlmostComplexPath (contMDiff_suspensionMap hιs ha)
    (isClosedEmbedding_suspensionMap hιc ha.continuous)
    (injective_mfderiv_suspensionMap hιs (injective_mfderiv_of_isKahlerEmbedding hι) ha)
    θ.contDiff θ'.contDiff (hk₀.comp (contMDiff_fst.comp contMDiff_ofJoined))
    (contMDiff_const (c := (0 : ℝ))) (hk.comp (hbs.prodMk hF's))
    ((hg.contMDiff.comp h2).add (hg.contMDiff.comp h3))
    (fun x hx V hV => (forms_restingSet hθ hθ' hιs ha hk₀ hk₀L hx (ha0 x hx) hV).imp_right
      fun h => h.trans (by rw [derivAt, mfderiv_const]; rfl))
    (fun x hx V hV => forms_movingSet hθ hθ' hιs hF ha hk hkh hg hgp hx rfl hV) hK
    fun s hs p V => hA.taming_forms hJ hθ hθ' hιs ha hs p V

/-- **Taming on compact parts of an extension**, over which nothing moves. -/
theorem IsSheared.exists_isExactTaming_image [Nonempty M] {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X]
    [SecondCountableTopology X] {j : M → X} (hj : Manifold.IsChartExtension (Fin d → ℂ) j)
    {O K : Set (X × PlanePair)} {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}
    (hA : IsSheared (fun ζ => hj.extendPath (J ζ)) O A)
    (hJ : ∀ ζ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ x (v : Fin d → ℂ), v ≠ 0 →
      0 < inducedForm ι x v (J ζ s x v))
    (hι : IsKahlerEmbedding (d := d) ι) (hT : IsStraightPair (d := d) L₀ L₁)
    (h₀ : IsExactSubset (d := d) ι L₀) (h₁ : IsExactSubset (d := d) ι L₁)
    (hc₀ : IsClosed (j '' L₀)) (hc₁ : IsClosed (j '' L₁)) (hK : IsCompact K)
    (hKj : ∀ p ∈ K, p.1 ∈ range j) :
    ∃ (e : X × PlanePair → SuspensionSpace E × (ℝ × ℝ) × ℝ × ℝ)
      (θ : SuspensionSpace E × (ℝ × ℝ) × ℝ × ℝ → SuspensionSpace E × (ℝ × ℝ) × ℝ × ℝ →L[ℝ] ℝ)
      (g₀ g₁ : SuspensionSpace E × (ℝ × ℝ) × ℝ × ℝ → ℝ), IsExactTaming
        (movingSet (fun _ => id) (j '' L₁)) (restingSet (j '' L₀)) A e θ g₀ g₁ K := by
  obtain ⟨k, hk, hkL⟩ := h₁
  have hF : IsExactMotion (d := d) ι (fun _ => id) (fun _ => id) L₁ :=
    ⟨contMDiff_snd, contMDiff_snd, fun _ _ => rfl, fun _ _ => rfl, fun _ => k,
      hk.comp contMDiff_snd, fun _ _ => hkL⟩
  have hj' := isChartExtension_prodMap (n := 1 + 1) (B := PlanePair) hj
  have hKr : K ⊆ range (Prod.map j (id : PlanePair → PlanePair)) := fun p hp =>
    let ⟨x, hx⟩ := hKj p hp; ⟨(x, p.2), Prod.ext hx rfl⟩
  obtain ⟨e, θ, g₀, g₁, h⟩ := hA.restrict.exists_isExactTaming hJ hι hF ((image_id L₁).symm ▸ hT)
    ((image_id L₁).symm ▸ hT) h₀ (K := Prod.map j id ⁻¹' K)
      ((hj'.isOpenEmbedding.isInducing.isCompact_preimage_iff hKr).2 hK)
  have h1 (T : Set M) (S : Set PlanePair) : Prod.map j id '' (T ×ˢ S) = (j '' T) ×ˢ S := by
    rw [prodMap_image_prod, image_id]
  have h2 : Prod.map j id '' restingSet L₀ = restingSet (j '' L₀) := h1 _ _
  have h3 : Prod.map j id '' movingSet (fun _ => id) L₁ = movingSet (fun _ => id) (j '' L₁) := by
    rw [SymplecticKhovanov.movingSet_id, SymplecticKhovanov.movingSet_id]
    exact h1 _ _
  obtain ⟨e', h⟩ := h.extend hj' (by
    rw [h3, SymplecticKhovanov.movingSet_id]
    exact hc₁.prod (isClosed_unitCircle.prod isClosed_unitCircle)) (by
      rw [h2]
      exact isClosed_restingSet hc₀)
  rw [h2, h3, image_preimage_eq_of_subset hKr] at h
  exact ⟨e', θ, g₀, g₁, h⟩

end SeidelSmith
