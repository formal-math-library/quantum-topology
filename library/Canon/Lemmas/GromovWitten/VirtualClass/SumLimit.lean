/-
Limits of disjoint unions of polar maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GluedNear
import Canon.Lemmas.GromovWitten.VirtualClass.PolarSumGenus
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Summands

/-!
# Limits of disjoint unions of polar maps

Finitely many polar maps that tend to polar maps do so as one polar map on the disjoint union.

## Main results

* `GromovWitten.PolarMap.IsNearBy.sum`: disjoint unions of near polar maps.
* `GromovWitten.PolarMap.IsLimit.sum`: limits of disjoint unions.
-/

open Function Set Filter Topology Metric StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface
  sigmaChartedSpace riemannSurface_sigma

noncomputable section

namespace GromovWitten.PolarMap

variable {a N : ℕ} {n : Fin a → ℕ} {μ : ∀ v, Fin (n v) → ℕ} {ν : Fin N → ℕ}
  (σ : (Σ v, Fin (n v)) ≃ Fin N)

/-- The special points of a disjoint union without marks are those of its parts. -/
theorem inSum_mem_specialSet_iff (P : ∀ v, PolarMap (μ v)) {v : Fin a} {x : (P v).curve.carrier} :
    inSum P σ v x ∈ (sumCurve P σ).unmarked.specialSet ↔ x ∈ (P v).curve.unmarked.specialSet := by
  simp only [NodalCurve.specialSet, range_eq_empty, union_empty]
  exact inSum_mem_branchSet P σ

/-- The coordinates at the branches of a disjoint union. -/
def sumCoordinate (P : ∀ v, PolarMap (μ v))
    (z : ∀ v, Fin (P v).curve.nodes × Bool → OpenPartialHomeomorph (P v).curve.carrier ℂ)
    (p : Fin (sumCurve P σ).nodes × Bool) : OpenPartialHomeomorph (sumCurve P σ).carrier ℂ :=
  (z _ ((finSigmaFinEquiv.symm p.1).2, p.2)).lift_openEmbedding (isOpenEmbedding_inSum P σ _)

/-- The discs of these coordinates. -/
theorem image_sumCoordinate (P : ∀ v, PolarMap (μ v))
    (z : ∀ v, Fin (P v).curve.nodes × Bool → OpenPartialHomeomorph (P v).curve.carrier ℂ)
    (q : Σ v, Fin (P v).curve.nodes) (b : Bool) (T : Set ℂ) :
    (sumCoordinate σ P z (finSigmaFinEquiv q, b)).symm '' T =
      inSum P σ q.1 '' ((z q.1 (q.2, b)).symm '' T) := by
  have h : ∀ p : Σ v, Fin (P v).curve.nodes, finSigmaFinEquiv.symm (finSigmaFinEquiv q) = p →
      (sumCoordinate σ P z (finSigmaFinEquiv q, b)).symm '' T =
        inSum P σ p.1 '' ((z p.1 (p.2, b)).symm '' T) := by
    rintro _ rfl
    rw [sumCoordinate, OpenPartialHomeomorph.lift_openEmbedding_symm, image_comp]
  exact h q (Equiv.symm_apply_apply _ _)

variable {σ}

/-- The coordinates of the parts form a coordinate system of a disjoint union. -/
theorem isCoordinateSystem_sumCoordinate {P : ∀ v, PolarMap (μ v)}
    {z : ∀ v, Fin (P v).curve.nodes × Bool → OpenPartialHomeomorph (P v).curve.carrier ℂ}
    (hz : ∀ v, IsCoordinateSystem (P v).curve.branch (z v)) :
    IsCoordinateSystem (sumCurve P σ).branch (sumCoordinate σ P z) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k, b⟩
    have h := (hz _).1 ((finSigmaFinEquiv.symm k).2, b)
    have hb : (sumCurve P σ).branch (k, b) = inSum P σ _ ((P _).curve.branch
        ((finSigmaFinEquiv.symm k).2, b)) := by cases b <;> rfl
    refine ⟨lift_sigmaMk_mem_maximalAtlas (X := fun v => (P v).curve.carrier) h.1, ?_, ?_, ?_⟩
    · rw [hb, sumCoordinate, OpenPartialHomeomorph.lift_openEmbedding_source]
      exact mem_image_of_mem _ h.2.1
    · rw [hb, sumCoordinate, OpenPartialHomeomorph.lift_openEmbedding_apply, h.2.2.1]
    · rw [sumCoordinate, OpenPartialHomeomorph.lift_openEmbedding_target]
      exact h.2.2.2
  · rintro ⟨k, b⟩ ⟨k', b'⟩ hne
    obtain ⟨⟨v, k⟩, rfl⟩ := finSigmaFinEquiv.surjective k
    obtain ⟨⟨w, k'⟩, rfl⟩ := finSigmaFinEquiv.surjective k'
    simp only [onFun, image_sumCoordinate]
    refine disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    obtain rfl : w = v := congrArg Sigma.fst hyx
    obtain rfl := injective_inSum P σ w hyx
    refine disjoint_left.1 ((hz w).2 fun h => hne ?_) hx hy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl

variable {R r ε : ℝ} {P₀ P : ∀ v, PolarMap (μ v)} {D₀ : ∀ v, Fin (n v) → ℂ → (P₀ v).curve.carrier}
  {D : ∀ v, Fin (n v) → ℂ → (P v).curve.carrier}
  {z : ∀ v, Fin (P₀ v).curve.nodes × Bool → OpenPartialHomeomorph (P₀ v).curve.carrier ℂ}

/-- **Disjoint unions of near polar maps** are near. -/
theorem IsNearBy.sum (hσ : ∀ v i, ν (σ ⟨v, i⟩) = μ v i)
    {h : ∀ v, (P₀ v).curve.carrier → (P v).curve.carrier}
    (hh : ∀ v, (P₀ v).IsNearBy (P v) R (D₀ v) (D v) (z v) r ε (h v)) :
    (sum P₀ σ hσ).IsNearBy (sum P σ hσ) R (sumRoots P₀ σ D₀) (sumRoots P σ D)
      (sumCoordinate σ P₀ z) r ε (fun p => inSum P σ p.1 (h p.1 p.2)) := by
  choose U neck cap hU hKU hs hi hd hfree hneck hcap hdisj hcov using fun v => (hh v).1
  simp only [core_sumElim_elim0, Sum.elim_inl, iUnion_of_empty, union_empty]
    at hKU hd hfree hneck hcov
  set H : (sumCurve P₀ σ).carrier → (sumCurve P σ).carrier := fun p => inSum P σ p.1 (h p.1 p.2)
  have hH : ∀ v (T : Set (P₀ v).curve.carrier),
      H '' (inSum P₀ σ v '' T) = inSum P σ v '' (h v '' T) := fun v T => by
    rw [image_image, image_image]
    rfl
  have hcore : core (sumCoordinate σ P₀ z) r = ⋃ v, inSum P₀ σ v '' core (z v) r := by
    refine Subset.antisymm (fun p hp => mem_iUnion.2 ⟨p.1, p.2, fun s hs => ?_, rfl⟩)
      (iUnion_subset fun v => ?_)
    · refine hp (finSigmaFinEquiv ⟨p.1, s.1⟩, s.2) ?_
      rw [image_sumCoordinate]
      exact ⟨p.2, hs, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩ ⟨k, b⟩ hs
      obtain ⟨⟨w, k⟩, rfl⟩ := finSigmaFinEquiv.surjective k
      rw [image_sumCoordinate] at hs
      obtain ⟨y, hy, hyx⟩ := hs
      obtain rfl : w = v := congrArg Sigma.fst hyx
      exact hx _ (injective_inSum P₀ σ w hyx ▸ hy)
  have hat : ∀ v, ∀ x ∈ U v, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 H (inSum P₀ σ v x) ∧
      (HasDilatationLE (h v) {x} ε → HasDilatationLE H {inSum P₀ σ v x} ε) := fun v x hx =>
    contMDiffAt_and_hasDilatationLE_of_comp (isLocalDiffeomorphAt_inSum P₀ σ v x)
      (isLocalDiffeomorphAt_inSum P σ v (h v x)) ((hs v).contMDiffAt ((hU v).mem_nhds hx))
      (.of_forall fun y => rfl)
  let M : (Σ v, Fin (P₀ v).curve.nodes) → Set (sumCurve P σ).carrier := fun q =>
    inSum P σ q.1 '' neck q.1 q.2
  have hM : ∀ q, M (finSigmaFinEquiv.symm (finSigmaFinEquiv q)) = inSum P σ q.1 '' neck q.1 q.2 :=
    fun q => congrArg M (Equiv.symm_apply_apply _ q)
  refine ⟨⟨⋃ v, inSum P₀ σ v '' U v, fun k => M (finSigmaFinEquiv.symm k), Fin.elim0,
    isOpen_iUnion fun v => (isOpenEmbedding_inSum P₀ σ v).isOpenMap _ (hU v), ?_, ?_, ?_, ?_, ?_,
    ?_, fun i => i.elim0, ?_, ?_⟩, fun k u hu => ?_⟩
  · rw [core_sumElim_elim0, hcore]
    exact iUnion_mono fun v => image_mono (hKU v)
  · intro p hp
    obtain ⟨v, x, hx, rfl⟩ := mem_iUnion.1 hp
    exact (hat v x hx).1.contMDiffWithinAt
  · intro p hp q hq hpq
    obtain ⟨v, x, hx, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨w, y, hy, rfl⟩ := mem_iUnion.1 hq
    obtain rfl : v = w := congrArg Sigma.fst hpq
    rw [hi v hx hy (injective_inSum P σ v hpq)]
  · rw [core_sumElim_elim0, hcore]
    intro p hp
    obtain ⟨v, x, hx, rfl⟩ := mem_iUnion.1 hp
    exact (hat v x (hKU v hx)).2 (fun y hy => by rw [hy]; exact hd v x hx) _ rfl
  · rw [core_sumElim_elim0, hcore]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ hs
    obtain ⟨v, x, hx, rfl⟩ := mem_iUnion.1 hp
    exact disjoint_left.1 (hfree v) ⟨x, hx, rfl⟩ ((inSum_mem_specialSet_iff σ P).1 hs)
  · intro k
    obtain ⟨⟨v, k⟩, rfl⟩ := finSigmaFinEquiv.surjective k
    have hrim : ∀ b, H '' rim (sumCoordinate σ P₀ z (finSigmaFinEquiv ⟨v, k⟩, b)) r =
        inSum P σ v '' (h v '' rim (z v (k, b)) r) := fun b =>
      (congrArg (H '' ·) (image_sumCoordinate σ P₀ z ⟨v, k⟩ b _)).trans (hH v _)
    simp only [Sum.elim_inl, core_sumElim_elim0, hM, hrim, hcore, ← image_union]
    refine ⟨(hneck v k).1.image (subset_univ _)
      (isOpenEmbedding_inSum P σ v).continuous.continuousOn (injective_inSum P σ v).injOn
      (fun x _ => inSum_mem_specialSet_iff σ P) fun w hw => ?_, ?_⟩
    · exact (nodePairs_sumCurve P σ).superset (mem_iUnion.2 ⟨v, w, hw, rfl⟩)
    · rw [image_union, ← (hneck v k).2]
      ext p
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, q, hq, hqx⟩
        obtain ⟨w, y, hy, rfl⟩ := mem_iUnion.1 hq
        obtain rfl : w = v := congrArg Sigma.fst hqx
        exact ⟨x, ⟨hx, y, hy, injective_inSum P σ w hqx⟩, rfl⟩
      · rintro ⟨x, ⟨hx, y, hy, rfl⟩, rfl⟩
        exact ⟨⟨_, hx, rfl⟩, _, mem_iUnion.2 ⟨v, y, hy, rfl⟩, rfl⟩
  · rintro (k | i) (k' | i') hne
    · obtain ⟨⟨v, k⟩, rfl⟩ := finSigmaFinEquiv.surjective k
      obtain ⟨⟨w, k'⟩, rfl⟩ := finSigmaFinEquiv.surjective k'
      change Disjoint (M _) (M _)
      rw [hM, hM]
      refine disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      obtain rfl : w = v := congrArg Sigma.fst hyx
      obtain rfl := injective_inSum P σ w hyx
      exact disjoint_left.1 (hdisj w fun h => hne (congrArg
        (fun k => Sum.inl (finSigmaFinEquiv ⟨w, k⟩)) (Sum.inl_injective h))) hx hy
    · exact i'.elim0
    all_goals exact i.elim0
  · rw [core_sumElim_elim0, hcore]
    refine eq_univ_of_forall fun p => .inl ?_
    obtain ⟨x, hx, hxp⟩ | hp := (hcov p.1).superset (mem_univ p.2)
    · exact .inl ⟨_, mem_iUnion.2 ⟨p.1, x, hx, rfl⟩, congrArg (inSum P σ p.1) hxp⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hp
      refine .inr (mem_iUnion.2 ⟨finSigmaFinEquiv ⟨p.1, k⟩, ?_⟩)
      rw [hM]
      exact ⟨p.2, hk, rfl⟩
  · obtain ⟨⟨v, i⟩, rfl⟩ := σ.surjective k
    rw [hσ] at hu
    rw [sumRoots_apply, sumRoots_apply]
    exact congrArg (inSum P σ v) ((hh v).2 i u hu)

/-- **Disjoint unions of polar maps that tend to polar maps** tend to their disjoint union. -/
theorem IsLimit.sum {α : Type*} {l : Filter α} {P : ∀ v, α → PolarMap (μ v)}
    {D : ∀ v b, Fin (n v) → ℂ → (P v b).curve.carrier} (hσ : ∀ v i, ν (σ ⟨v, i⟩) = μ v i)
    (h : ∀ v, (P₀ v).IsLimit l R (D₀ v) (P v) (D v)) :
    (PolarMap.sum P₀ σ hσ).IsLimit l R (sumRoots P₀ σ D₀)
      (fun b => PolarMap.sum (fun v => P v b) σ hσ) fun b => sumRoots _ σ fun v => D v b := by
  choose z hz hr using h
  refine ⟨sumCoordinate σ P₀ z, isCoordinateSystem_sumCoordinate hz, ?_⟩
  filter_upwards [eventually_all.2 hr] with r hr ε hε
  filter_upwards [eventually_all.2 fun v => hr v ε hε] with b hb
  choose g hg using hb
  exact ⟨_, IsNearBy.sum hσ hg⟩

end GromovWitten.PolarMap
