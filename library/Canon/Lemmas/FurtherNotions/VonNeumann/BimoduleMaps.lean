import Canon.Lemmas.VonNeumann.ConnesFusion.Functoriality
import Canon.Lemmas.VonNeumann.PolarPart

/-!
# Morphisms of bimodules of von Neumann algebras

Isomorphic bimodules are related by a unitary. The endomorphisms of the standard bimodule are the
elements of the centre. Morphisms of bimodules can be fused.

## Main results

* `FurtherNotions.BimoduleMaps.nonempty_iso_iff`: isomorphic bimodules.
* `FurtherNotions.BimoduleMaps.exists_hom_toCLM_eq_iff`: endomorphisms of the standard bimodule.
* `FurtherNotions.BimoduleMaps.existsUnique_fusion`: the fusion of two morphisms.
-/

universe u

open CategoryTheory VonNeumannAlgebra

noncomputable section

namespace FurtherNotions.BimoduleMaps

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}

/-- **Isomorphic bimodules are unitarily equivalent**, and conversely. -/
theorem nonempty_iso_iff {X Y : Bimodule M N} :
    Nonempty (X ≅ Y) ↔ ∃ U : X.space ≃ₗᵢ[ℂ] Y.space,
      (∀ x v, U (X.left x v) = Y.left x (U v)) ∧
        ∀ y v, U ((X.right y).unop v) = (Y.right y).unop (U v) := by
  constructor
  · rintro ⟨i⟩
    have hst : ∀ x, i.inv.toCLM (i.hom.toCLM x) = x := fun x =>
      congrArg (fun f : X ⟶ X => f.toCLM x) i.hom_inv_id
    have hts : ∀ x, i.hom.toCLM (i.inv.toCLM x) = x := fun x =>
      congrArg (fun f : Y ⟶ Y => f.toCLM x) i.inv_hom_id
    obtain ⟨v, h1, h2, -, -, h3, h4⟩ := exists_polarPart i.hom.toCLM
    have hv : ContinuousLinearMap.adjoint v ∘L v = 1 := ContinuousLinearMap.ext fun x => by
      have h5 : v ((ContinuousLinearMap.adjoint v ∘L v) x - x) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.2 (congrArg (fun f : X.space →L[ℂ] Y.space => f x) h1)
      have h6 := congrArg i.inv.toCLM ((h2 _).1 h5)
      rw [hst, map_zero] at h6
      exact sub_eq_zero.1 h6
    have hv' := h3 (Function.Surjective.denseRange fun x => ⟨_, hts x⟩)
    refine ⟨⟨LinearEquiv.ofLinearMap v.toLinearMap (ContinuousLinearMap.adjoint v).toLinearMap
      (congrArg ContinuousLinearMap.toLinearMap hv')
      (congrArg ContinuousLinearMap.toLinearMap hv),
      (ContinuousLinearMap.norm_map_iff_adjoint_comp_self v).2 hv⟩, fun x w => ?_, fun y w => ?_⟩
    · exact congrArg (fun f : X.space →L[ℂ] Y.space => f w) (h4 _ _ (i.hom.comp_left x) (by
        rw [← map_star, ← map_star]
        exact i.hom.comp_left (star x)))
    · exact congrArg (fun f : X.space →L[ℂ] Y.space => f w) (h4 _ _ (i.hom.comp_right y) (by
        have h := i.hom.comp_right (star y)
        rwa [map_star, map_star, MulOpposite.unop_star, MulOpposite.unop_star] at h))
  · rintro ⟨U, hl, hr⟩
    exact ⟨Bimodule.isoOfUnitary U hl hr⟩

/-- **The endomorphisms of the standard bimodule** are the elements of the centre. -/
theorem exists_hom_toCLM_eq_iff (S : StandardForm M) (T : S.space →L[ℂ] S.space) :
    (∃ f : S.toBimodule ⟶ S.toBimodule, f.toCLM = T) ↔
      ∃ c : M.toStarSubalgebra, (c : H →L[ℂ] H) ∈ M.commutant ∧ S.rep c = T := by
  constructor
  · rintro ⟨f, rfl⟩
    obtain ⟨c, hc⟩ := S.mem_range_rep f.toCLM (Set.mem_centralizer_iff.2 fun z hz => by
      obtain ⟨y, rfl⟩ := (S.mem_commutant z).1 hz
      exact (f.comp_right y).symm)
    refine ⟨c, mem_commutant_iff.2 fun g hg => ?_, hc⟩
    have h := f.comp_left ⟨g, hg⟩
    rw [← hc] at h
    exact congrArg Subtype.val (S.rep_injective
      ((map_mul S.rep ⟨g, hg⟩ c).trans (h.symm.trans (map_mul S.rep c ⟨g, hg⟩).symm)))
  · rintro ⟨c, hc, rfl⟩
    refine ⟨⟨S.rep c, fun x => ?_, fun y => ?_⟩, rfl⟩
    · exact (map_mul S.rep c x).symm.trans ((congrArg S.rep (Subtype.ext
        (mem_commutant_iff.1 hc x x.2).symm)).trans (map_mul S.rep x c))
    · exact Set.mem_centralizer_iff.1 ((S.mem_commutant _).2 ⟨y, rfl⟩) _ ⟨c, rfl⟩

/-- **Morphisms of bimodules can be fused.** -/
theorem existsUnique_fusion {S : StandardForm N} {X X' : Bimodule M N} {Y Y' : Bimodule N P}
    (F : RelativeTensorProduct S X Y) (F' : RelativeTensorProduct S X' Y') (f : X ⟶ X')
    (g : Y ⟶ Y') : ∃! h : F.toBimodule ⟶ F'.toBimodule,
      ∀ (ξ : S.boundedVectors X) (ξ' : S.boundedVectors X') η,
        (∀ v, ξ'.1 v = f.toCLM (ξ.1 v)) → h.toCLM (F.tmul ξ η) = F'.tmul ξ' (g.toCLM η) := by
  obtain ⟨G⟩ := S.nonempty_relativeTensorProduct X' Y
  obtain ⟨h, hh, -⟩ := F.exists_whiskerRight G f
  obtain ⟨k, hk, -⟩ := G.exists_whiskerLeft F' g
  refine ⟨h ≫ k, fun ξ ξ' η hξ => ?_, fun l hl => Bimodule.Hom.ext (F.ext_tmul fun ξ η => ?_)⟩
  · obtain rfl : S.boundedVectorsComp f.toCLM f.comp_right ξ = ξ' :=
      Subtype.ext (ContinuousLinearMap.ext fun v => (hξ v).symm)
    exact (congrArg k.toCLM (hh ξ η)).trans (hk _ η)
  · exact (hl ξ (S.boundedVectorsComp f.toCLM f.comp_right ξ) η fun _ => rfl).trans
      ((congrArg k.toCLM (hh ξ η)).trans (hk _ η)).symm

end FurtherNotions.BimoduleMaps
