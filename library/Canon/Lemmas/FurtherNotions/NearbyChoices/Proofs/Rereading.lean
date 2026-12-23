/-
The pairs of choices, read on another choice for the diagram.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.FurtherNotions.NearbyChoices.RelativeCurve
import Canon.Lemmas.FurtherNotions.NearbyChoices.Proofs.RecordChoice

/-!
# Choices read on another choice

Choices of a complex structure and a path for one embedded diagram are read as pairs of fields on
any of them.  The topology that this gives to the choices does not depend on the one taken.

## Main results

* `FurtherNotions.tendsto_of_agree`: convergence.
* `FurtherNotions.eventually_mem_of_agree`: neighbourhoods.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
  FloerAnalysis.PathSpace FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality

noncomputable section

namespace FurtherNotions

/-- If a composition and its second map carry fields to the same field, the first map carries the
one to the other. -/
theorem mfderiv_apply_of_comp {E E' E'' M M' M'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace M'] [ChartedSpace E' M']
    [TopologicalSpace M''] [ChartedSpace E'' M''] {f : M → M'} {g : M' → M''} {x : M}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') f x)
    (hg : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E'') g (f x))
    (hinj : Injective (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E'') g (f x))) {a : E →L[ℝ] E} {b : E' →L[ℝ] E'}
    {c : E'' →L[ℝ] E''} (ha : ∀ v : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E'') (g ∘ f) x (a v) =
      c (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E'') (g ∘ f) x v))
    (hb : ∀ v : E', mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E'') g (f x) (b v) =
      c (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E'') g (f x) v)) (v : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (a v) = b (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) := by
  have h : ∀ w : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E'') (g ∘ f) x w =
      mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E'') g (f x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x w) := fun w =>
    DFunLike.congr_fun (mfderiv_comp x hg hf) w
  exact hinj ((h _).symm.trans ((ha v).trans ((congrArg c (h v)).trans (hb _).symm)))

variable {X : BasedThreeManifold} {D C E : AnalyticDiagram X.orientation}

/-- The pair of a choice is smooth. -/
theorem IsChoice.contDiffOn {p : StructurePair D} {K : E.StructurePath} (h : IsChoice D p E K) :
    (∀ x₀, ContDiffOn ℝ ∞ (coefficients (fun _ => p.1) x₀) (chartDomain ℂ x₀)) ∧
      ∀ x₀, ContDiffOn ℝ ∞ (coefficients p.2 x₀) (chartDomain (Fin (D.genus + 1 - 1) → ℂ) x₀) := by
  obtain ⟨hK, i, F, hA, -⟩ := id h
  have hr := (isChoice_iff_reads hA hK p).1 h
  refine ⟨hr.1.contDiffOn_coefficients, hr.contDiffOn ?_⟩
  obtain ⟨g, lb, ub, S', inc, lo, up, bp, isD, sph, ma, nd, me, ex, mr, bm, dc⟩ := E
  obtain rfl : g = D.genus := hA.1.1
  exact hK.1

/-- The derivative of a map on an open subset. -/
theorem mfderiv_comp_coe {E E' M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace M'] [ChartedSpace E' M'] [IsManifold 𝓘(ℝ, E) ∞ M]
    {U : TopologicalSpace.Opens M} {f : M → M'} {x : U}
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') f x) (v : E) :
    (show E' from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') (fun y : U => f y) x v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v := by
  have h := mfderiv_comp x (g := f) (f := (Subtype.val : U → M)) hf
    ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) U x).mdifferentiableAt (by simp))
  rw [Manifold.mfderiv_opens_subtype_val] at h
  exact DFunLike.congr_fun h v

/-- A diagram agrees with itself. -/
theorem agreeUpToStructure_refl (D : AnalyticDiagram X.orientation) :
    AgreeUpToStructure D D (.refl _) id := by
  refine ⟨⟨rfl, image_id _, image_id _, rfl, congrArg range (funext fun i => image_id _),
    congrArg range (funext fun i => image_id _), rfl⟩, fun x => ?_, image_id _, rfl,
    fun p v w => ?_⟩
  · obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x
    exact ⟨p, Equiv.refl _, hp, hp⟩
  · have h : ∀ u : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : D.Surface → D.Surface) p u) = u :=
      fun u => by rw [mfderiv_id]; rfl
    exact congrArg₂ (fun a b : ℂ => D.metric.inner p (Complex.I * a) b) (h v) (h w)

/-- **Choices read on another choice.**  The pairs that describe choices on one diagram converge
when those on another one do, if the two agree up to the complex structure. -/
theorem tendsto_of_agree {i₀ : D.Surface ≃ₜ C.Surface} {F₀ : D.SymProduct → C.SymProduct}
    (hA₀ : AgreeUpToStructure D C i₀ F₀) {ι : Type*} {l : Filter ι}
    {B : ι → AnalyticDiagram X.orientation} {L : ∀ n, (B n).StructurePath} {K : E.StructurePath}
    {p : ι → StructurePair D} {q : ι → StructurePair C} {p₀ : StructurePair D}
    {q₀ : StructurePair C} (hp : ∀ n, IsChoice D (p n) (B n) (L n))
    (hq : ∀ n, IsChoice C (q n) (B n) (L n)) (hp₀ : IsChoice D p₀ E K) (hq₀ : IsChoice C q₀ E K)
    (hlim : Tendsto p l (𝓝 p₀)) : Tendsto q l (𝓝 q₀) := by
  have hF₀ : ∀ x : distinctTuples D, F₀ x ∈ distinctTuples C := fun x =>
    (coe_distinctTuples C).ge (isLocalDiffeomorphAt_of_agree hA₀ ((coe_distinctTuples D).le x.2)).1
  let Ψ : distinctTuples D → distinctTuples C := fun x => ⟨F₀ x, hF₀ x⟩
  have hΨ : IsLocalDiffeomorph 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (C.genus + 1 - 1) → ℂ) ∞
      Ψ := Manifold.isLocalDiffeomorph_codRestrict_opens (fun x =>
    (Manifold.isLocalDiffeomorph_subtype_val (distinctTuples D) x).comp
      (hg := (isLocalDiffeomorphAt_of_agree hA₀ ((coe_distinctTuples D).le x.2)).2)) _ hF₀
  have hsurj : Surjective Ψ := fun y => by
    obtain ⟨F', hA'⟩ := agreeUpToStructure_symm hA₀
    have h := agreeUpToStructure_trans hA' hA₀
    refine ⟨⟨F' y, (coe_distinctTuples D).ge
      (isLocalDiffeomorphAt_of_agree hA' ((coe_distinctTuples C).le y.2)).1⟩, Subtype.ext ?_⟩
    have h1 := h.2.1 y
    rw [eq_of_isImageDiagram h.1 (agreeUpToStructure_refl C).1] at h1
    exact h1.unique ((agreeUpToStructure_refl C).2.1 y)
  have key : ∀ {B : AnalyticDiagram X.orientation} {L : B.StructurePath} {p : StructurePair D}
      {q : StructurePair C}, IsChoice D p B L → IsChoice C q B L →
      (∀ (x : D.Surface) (v : ℂ), (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) i₀ x (p.1 x v)) =
        q.1 (i₀ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) i₀ x v)) ∧
      ∀ (r : ℝ) (x : distinctTuples D) (v : Fin (D.genus + 1 - 1) → ℂ),
        (show Fin (C.genus + 1 - 1) → ℂ from mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
          𝓘(ℝ, Fin (C.genus + 1 - 1) → ℂ) Ψ x (p.2 r x v)) =
        q.2 r (Ψ x) (mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (C.genus + 1 - 1) → ℂ)
          Ψ x v) := by
    rintro B L p q ⟨-, i, F, hA, hp1, hp2⟩ ⟨-, k, G, hB, hq1, hq2⟩
    have hAB := agreeUpToStructure_trans hA₀ hB
    obtain rfl := eq_of_isImageDiagram hAB.1 hA.1
    obtain rfl : G ∘ F₀ = F := funext fun x => (hAB.2.1 x).unique (hA.2.1 x)
    refine ⟨fun x v => ?_, fun r x v => ?_⟩
    · exact mfderiv_apply_of_comp (f := i₀) (g := k) (c := Complex.I • ContinuousLinearMap.id ℝ ℂ)
        ((identityDiffeo hA₀.1).mdifferentiable (by simp) x)
        ((identityDiffeo hB.1).mdifferentiable (by simp) (i₀ x))
        ((identityDiffeo hB.1).mfderivToContinuousLinearEquiv (by simp) (i₀ x)).injective
        (hp1 x) (hq1 (i₀ x)) v
    · have hG := (Manifold.isLocalDiffeomorph_subtype_val (distinctTuples C) (Ψ x)).comp
        (hg := (isLocalDiffeomorphAt_of_agree hB ((coe_distinctTuples C).le (Ψ x).2)).2)
      have hd := (isLocalDiffeomorphAt_of_agree hB
        ((coe_distinctTuples C).le (Ψ x).2)).2.mdifferentiableAt (by simp)
      have hd' := (isLocalDiffeomorphAt_of_agree hAB
        ((coe_distinctTuples D).le x.2)).2.mdifferentiableAt (by simp)
      refine mfderiv_apply_of_comp (f := Ψ) (g := fun y : distinctTuples C => G y)
        (c := L r (G (F₀ x))) ((hΨ x).mdifferentiableAt (by simp))
        (hG.mdifferentiableAt (by simp))
        (hG.mfderivToContinuousLinearEquiv (by simp)).injective (fun v => ?_) (fun v => ?_) v
      · exact (mfderiv_comp_coe hd' _).trans ((hp2 r x v).trans
          (congrArg (L r (G (F₀ x))) (mfderiv_comp_coe hd' v).symm))
      · exact (mfderiv_comp_coe hd _).trans ((hq2 r (Ψ x) v).trans
          (congrArg (L r (G (F₀ x))) (mfderiv_comp_coe hd v).symm))
  obtain ⟨g, lb, ub, S', inc, lo, up, bp, isD, sph, ma, nd, me, ex, mr, bm, dc⟩ := C
  obtain rfl : g = D.genus := hA₀.1.1
  refine Tendsto.prodMk_nhds (tendsto_field_iff.2 <| tendsto_of_forall_tendstoOver
    (fun n => (hq n).contDiffOn.1) hq₀.contDiffOn.1 fun y => ?_) (tendsto_of_forall_tendstoOver
      (fun n => (hq n).contDiffOn.2) hq₀.contDiffOn.2 fun y => ?_)
  · obtain ⟨x, rfl⟩ := i₀.surjective y
    exact exists_tendstoOver (Ψ := i₀) (x := x) univ_mem
      ((identityDiffeo hA₀.1).isLocalDiffeomorph x) (J' := fun n _ => (p n).1)
      (J'₀ := fun _ => p₀.1) (fun n r _ x _ v => (key (hp n) (hq n)).1 x v)
      (fun r _ x _ v => (key hp₀ hq₀).1 x v) (fun n => (hp n).contDiffOn.1) hp₀.contDiffOn.1
      (tendsto_field_iff.1 ((continuous_fst.tendsto p₀).comp hlim))
  · obtain ⟨x, rfl⟩ := hsurj y
    exact exists_tendstoOver (x := x) univ_mem (hΨ x)
      (fun n r _ x _ v => (key (hp n) (hq n)).2 r x v) (fun r _ x _ v => (key hp₀ hq₀).2 r x v)
      (fun n => (hp n).contDiffOn.2) hp₀.contDiffOn.2 ((continuous_snd.tendsto p₀).comp hlim)

/-- **Neighbourhoods of a choice** do not depend on the diagram on which the choices are read. -/
theorem eventually_mem_of_agree {i₀ : D.Surface ≃ₜ C.Surface} {F₀ : D.SymProduct → C.SymProduct}
    (hA₀ : AgreeUpToStructure D C i₀ F₀) {K : E.StructurePath} {p₀ : StructurePair D}
    {q₀ : StructurePair C} (hp₀ : IsChoice D p₀ E K) (hq₀ : IsChoice C q₀ E K)
    {O : Set (StructurePair C)} (hO : O ∈ 𝓝 q₀) :
    ∀ᶠ p in 𝓝 p₀, ∀ (B : AnalyticDiagram X.orientation) (L : B.StructurePath),
      IsChoice D p B L → ∀ q, IsChoice C q B L → q ∈ O := by
  let ι := {a : ((B : AnalyticDiagram X.orientation) × B.StructurePath) × StructurePair D ×
    StructurePair C // IsChoice D a.2.1 a.1.1 a.1.2 ∧ IsChoice C a.2.2 a.1.1 a.1.2}
  have H := tendsto_of_agree (l := comap (fun a : ι => a.1.2.1) (𝓝 p₀)) hA₀ (B := fun a => a.1.1.1)
    (L := fun a => a.1.1.2) (q := fun a => a.1.2.2) (fun a => a.2.1) (fun a => a.2.2) hp₀ hq₀
    tendsto_comap
  exact (eventually_comap.1 (H.eventually hO)).mono fun p hp B L h q h' =>
    hp ⟨(⟨B, L⟩, p, q), h, h'⟩ rfl

/-- A choice for a diagram is described by a pair. -/
theorem exists_isChoice {i : D.Surface ≃ₜ E.Surface} {F : D.SymProduct → E.SymProduct}
    (hA : AgreeUpToStructure D E i F) {K : E.StructurePath}
    (hK : IsNearlySymmetricPathFor SymmetricProductSpace.mk E.nearDiagonal E.metric K) :
    ∃ p, IsChoice D p E K :=
  (exists_reads (markedSurface hA) (markedPath hA K)).imp fun p => (isChoice_iff_reads hA hK p).2

end FurtherNotions
