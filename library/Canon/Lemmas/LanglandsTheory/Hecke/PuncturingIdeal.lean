import Canon.Lemmas.LanglandsTheory.PointsDescend.PartialFunctions

/-!
# An ideal for the punctures of a disc over all parameters

For some points on a disc without punctures there is a finitely generated ideal of functions that,
over all parameters, generates the unit ideal on the disc punctured at them and has powers of its
elements carry every function there into those on the disc.  With it, agreement of torsors off
the points is a condition on their lattices.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main results

* `LanglandsTheory.Hecke.exists_puncturingIdeal`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
open LanglandsTheory.PointsDescend

namespace LanglandsTheory.Hecke

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **An ideal for some punctures, over all parameters**: for every change of parameters that
carries the points onto points punctured there, its image generates the unit ideal on the partly
punctured disc, and powers of the elements of the image carry functions there into the disc. -/
theorem exists_puncturingIdeal {D : PuncturedDiscData X}
    {p : Finset (testScheme D.algebra ⟶ X)} {hp : p ⊆ D.points}
    (v : D ⟶ puncture D p hp) (hv : v.map = 𝟙 D.algebra) :
    ∃ J : Ideal (discFunctions D), J.FG ∧
      ∀ (D' : PuncturedDiscData X) (f : D ⟶ D') (p' : Finset (testScheme D'.algebra ⟶ X))
        (hp' : p' ⊆ D'.points), D'.punctured = ∅ →
        (∀ q' ∈ p', ∃ q ∈ p, testHom f.map ≫ q = q') →
        ∀ (fp : puncture D p hp ⟶ puncture D' p' hp'), fp.map = f.map →
        ∀ (v' : D' ⟶ puncture D' p' hp'), v'.map = 𝟙 D'.algebra →
          (J.map (discFunctionsMap f)).map (discFunctionsMap v') = ⊤ ∧
          ∀ t ∈ J.map (discFunctionsMap f), ∀ b : discFunctions (puncture D' p' hp'),
            ∃ (N : ℕ) (a : discFunctions D'),
              discFunctionsMap v' t ^ N * b = discFunctionsMap v' a := by
  classical
  let τ := (toPuncturedAt D.tuple D.puncturedLabels).hom
  let V : Ideal (discRing D.tuple) :=
    ⨅ i ∈ (puncture D p hp).puncturedLabels, pointDiscIdeal D.tuple i
  -- finitely many functions vanishing at the points generate the unit ideal off them
  have htop : V.map (toPuncturedAt D.tuple (puncture D p hp).puncturedLabels).hom = ⊤ :=
    top_unique ((map_prod_pointDiscIdeal_eq_top D.tuple _).ge.trans (Ideal.map_mono
      (le_iInf₂ fun i hi => prod_pointDiscIdeal_le_of_mem D.tuple _ hi)))
  obtain ⟨J₀, hJ₀, hle, hJ₀top⟩ : ∃ J₀ : Ideal (discRing D.tuple), J₀.FG ∧ J₀ ≤ V ∧
      J₀.map (toPuncturedAt D.tuple (puncture D p hp).puncturedLabels).hom = ⊤ := by
    have h1 : (1 : puncturedAtFunctions D.tuple (puncture D p hp).puncturedLabels) ∈
        V.map (toPuncturedAt D.tuple (puncture D p hp).puncturedLabels).hom := by
      rw [htop]; trivial
    obtain ⟨s, hs, h1'⟩ := Submodule.mem_span_finite_of_mem_span h1
    obtain ⟨t, ht, rfl⟩ := Finset.subset_set_image_iff.1 hs
    refine ⟨Ideal.span t, ⟨t, rfl⟩, Ideal.span_le.2 ht, ?_⟩
    rw [Ideal.map_span, Ideal.eq_top_iff_one]
    rwa [Finset.coe_image] at h1'
  refine ⟨J₀.map τ, hJ₀.map τ, fun D' f p' hp' hD' hpp fp hfp v' hv' => ?_⟩
  have hsq : ∀ a, discFunctionsMap v' (discFunctionsMap f a) =
      discFunctionsMap fp (discFunctionsMap v a) := fun a =>
    (discFunctionsMap_comp f v' (v ≫ fp) (by
      show f.map ≫ v'.map = v.map ≫ fp.map
      rw [hv, hv', hfp]
      exact (Category.comp_id _).trans (Category.id_comp _).symm) a).trans
      (discFunctionsMap_comp v fp (v ≫ fp) rfl a).symm
  refine ⟨?_, ?_⟩
  · have h1 : (J₀.map τ).map (discFunctionsMap v) = ⊤ := by
      rw [← Ideal.map_coe (discFunctionsMap v), Ideal.map_map, ← hJ₀top]
      exact congrArg (fun φ => Ideal.map φ J₀)
        (RingHom.ext fun s => discFunctionsMap_toPuncturedAt v hv s)
    refine top_unique ?_
    rw [← Ideal.map_top (discFunctionsMap fp), ← h1, Ideal.map_le_iff_le_comap,
      Ideal.map_le_iff_le_comap]
    intro a ha
    refine Ideal.mem_comap.2 (Ideal.mem_comap.2 ?_)
    exact Set.mem_of_eq_of_mem (hsq a).symm (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha))
  · intro t ht b
    obtain ⟨t, rfl⟩ := (bijective_toPuncturedAt hD').2 t
    let d := (PuncturedDiscData.isSubtuple f).discMap.hom
    have hVd : ∀ i ∈ (puncture D' p' hp').puncturedLabels, t ∈ pointDiscIdeal D'.tuple i := by
      intro i hi
      let τ' := (toPuncturedAt D'.tuple D'.puncturedLabels).hom
      have hτ' : Function.Bijective τ' := bijective_toPuncturedAt hD'
      suffices (J₀.map τ).map (discFunctionsMap f) ≤ (pointDiscIdeal D'.tuple i).map τ' by
        obtain ⟨t', ht', he⟩ := (Ideal.mem_map_iff_of_surjective τ' hτ'.2).1 (this ht)
        exact hτ'.1 he ▸ ht'
      rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro a ha
      show discFunctionsMap f (τ a) ∈ (pointDiscIdeal D'.tuple i).map τ'
      obtain ⟨q, hq, e⟩ := hpp i.1 hi
      have hf : discFunctionsMap f (τ a) = τ' (d a) := DFunLike.congr_fun
        (congrArg CommRingCat.Hom.hom (ΓSpecIso_inv_appLE (PuncturedDiscData.isSubtuple f).discMap
          (PuncturedDiscData.puncturedAt_le f))) a
      rw [hf, ← (PuncturedDiscData.isSubtuple f).map_pointDiscIdeal (i := ⟨q, hp hq⟩) e]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _
        ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (hle ha) ⟨q, hp hq⟩) hq))
    obtain ⟨N, a, ha⟩ := exists_pow_mul_mem_range_toPuncturedAt D'.tuple _ hVd b
    refine ⟨N, (toPuncturedAt D'.tuple D'.puncturedLabels).hom a, ?_⟩
    exact (congrArg (· ^ N * b) (discFunctionsMap_toPuncturedAt v' hv' t)).trans
      (ha.trans (discFunctionsMap_toPuncturedAt v' hv' a).symm)

end LanglandsTheory.Hecke
