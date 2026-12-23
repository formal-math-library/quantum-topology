import Canon.Lemmas.FurtherTheory.PDGTriangle.Maps
import Canon.Lemmas.FurtherTheory.PDGTriangle.TwoStepModules
import Canon.Lemmas.PDG.Derived.GroundField

/-!
# The exact triangle of the string of length two

For odd `p` the short exact sequence `V₀ → V₁{-δ} → V₀{-δ}` over the field gives an exact triangle
with the connecting map `y ↦ -∂^(p-2) ⊗ x`
(`FurtherTheory.PDGTriangle.TwoStep.isExactTriple`), and the sextuple with the opposite connecting
map is not exact (`FurtherTheory.PDGTriangle.TwoStep.not_isExactTriple_neg`).
-/

noncomputable section

open CategoryTheory PDG

namespace FurtherTheory.PDGTriangle.TwoStep

universe u

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (δ : ℤ) (hp : p ≠ 2)

/-- Up to homotopy the cycle inverts the coefficient of `y`. -/
theorem q_comp_s :
    (toHomotopy _).map (q k p δ) ≫ (toHomotopy _).map (s k p δ) =
      (toHomotopy _).map (Mod.coneIncl (ι k p δ)) := by
  rw [← Functor.map_comp, functor_map_eq_iff]
  exact (isNullHomotopic_q_comp_s k p δ).congr fun _ => rfl

/-- The connecting map is the projection of the cycle to the suspension. -/
theorem s_comp_coneProj : s k p δ ≫ Mod.coneProj (ι k p δ) = w k p δ :=
  Mod.hom_ext fun _ => Prod.ext (Subsingleton.elim (α := (Mod.zero (K k p δ)).carrier) _ _) rfl

include hp in
/-- For odd `p` the sequence gives an exact triangle with the connecting map
`y ↦ -∂^(p-2) ⊗ x`. -/
theorem isExactTriple :
    IsExactTriple (toDerivedMap (ι k p δ)) (toDerivedMap (q k p δ))
      (toDerivedMap (w k p δ) ≫ (DerivedCategory.suspensionIso (point k p δ)).inv) := by
  obtain ⟨φ, hφ, hi⟩ := Mod.exists_isIso_of_split (ι := ι k p δ) (v := q k p δ)
    (r := LinearMap.snd (K k p δ).carrier (low k p δ).carrier (point k p δ).carrier)
    (σ := LinearMap.inl (K k p δ).carrier (low k p δ).carrier (point k p δ).carrier)
    (fun _ _ hy => hy.2) (fun _ _ hw => ⟨hw, zero_mem _⟩) (fun _ => rfl) (fun _ => rfl)
    (fun y => Prod.ext (zero_add y.1) (add_zero y.2))
  have h1 : (toHomotopy _).map (s k p δ) ≫ (toHomotopy _).map φ = 𝟙 _ := by
    rw [← Functor.map_comp, eq_id k p δ hp (θ := s k p δ ≫ φ) ?_]
    · exact (toHomotopy _).map_id _
    rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, q_comp_s, ← Functor.map_comp, hφ]
  have : IsIso ((toHomotopy _).map (s k p δ)) := by
    rw [← IsIso.eq_comp_inv, Category.id_comp] at h1
    rw [h1]
    infer_instance
  let c : toDerived (low k p δ) ≅ toDerived (Mod.cone (ι k p δ)) :=
    (derivedQ _).mapIso (asIso ((toHomotopy _).map (s k p δ)))
  refine ⟨point k p δ, pair k p δ, ι k p δ, Iso.refl _, Iso.refl _, c, by simp, ?_, ?_⟩
  · rw [Iso.refl_hom, Category.id_comp]
    exact ((derivedQ _).map_comp _ _).symm.trans (congrArg (derivedQ _).map (q_comp_s k p δ))
  · rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, ← s_comp_coneProj]
    exact toDerivedMap_comp _ _

include hp in
/-- For odd `p` the sextuple with the opposite connecting map is not exact. -/
theorem not_isExactTriple_neg :
    ¬ IsExactTriple (toDerivedMap (ι k p δ)) (toDerivedMap (q k p δ))
      (toDerivedMap (-w k p δ) ≫ (DerivedCategory.suspensionIso (point k p δ)).inv) := fun ht => by
  have := PDG.Ground.isEquivalence_derivedQ
    (PDG.Ground.bijective_algebraMap k p δ : Function.Bijective (algebraMap k (K k p δ).carrier))
  obtain ⟨M, N, u, a, b, c, hf, hg, hh⟩ := ht
  let a₀ : (toHomotopy _).obj (point k p δ) ≅ (toHomotopy _).obj M := (derivedQ _).preimageIso a
  let b₀ : (toHomotopy _).obj (pair k p δ) ≅ (toHomotopy _).obj N := (derivedQ _).preimageIso b
  let c₀ : (toHomotopy _).obj (low k p δ) ≅ (toHomotopy _).obj (Mod.cone u) :=
    (derivedQ _).preimageIso c
  obtain ⟨a', ha'⟩ := (toHomotopy _).map_surjective a₀.hom
  obtain ⟨b', hb'⟩ := (toHomotopy _).map_surjective b₀.hom
  obtain ⟨c', hc'⟩ := (toHomotopy _).map_surjective c₀.hom
  have ha : toDerivedMap a' = a.hom :=
    (congrArg (derivedQ _).map ha').trans ((derivedQ _).map_preimage a.hom)
  have hb : toDerivedMap b' = b.hom :=
    (congrArg (derivedQ _).map hb').trans ((derivedQ _).map_preimage b.hom)
  have hc : toDerivedMap c' = c.hom :=
    (congrArg (derivedQ _).map hc').trans ((derivedQ _).map_preimage c.hom)
  rw [← ha, ← hb, ← toDerivedMap_comp, ← toDerivedMap_comp] at hf
  rw [← hb, ← hc, ← toDerivedMap_comp, ← toDerivedMap_comp] at hg
  rw [← ha, suspension_map_toDerivedMap, ← hc, ← toDerivedMap_comp] at hh
  have hh' : toDerivedMap ((-w k p δ) ≫ Mod.suspensionMap a') =
      toDerivedMap (c' ≫ Mod.coneProj u) := by
    refine Eq.trans ?_ hh
    refine (toDerivedMap_comp _ _).trans ?_
    rw [Category.assoc]
    refine congrArg (toDerivedMap (-w k p δ) ≫ ·) ?_
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  replace hh' := (derivedQ _).map_injective hh'
  obtain ⟨cm, hcm1, hcm2⟩ := exists_lift k p δ hp a' b' c' (hc'.symm ▸ inferInstance)
    ((derivedQ _).map_injective hf)
    (((functor_map_eq_iff _ _).1 ((derivedQ _).map_injective hg)).congr fun _ => rfl)
  have : IsIso ((toHomotopy _).map (Mod.suspensionMap a')) := by
    have : IsIso ((toHomotopy _).map a') := ha'.symm ▸ inferInstance
    exact inferInstanceAs
      (IsIso ((HomotopyCategory.suspension _).map ((toHomotopy _).map a')))
  refine w_ne_neg k p δ hp ((cancel_mono ((toHomotopy _).map (Mod.suspensionMap a'))).1 ?_)
  rw [← Functor.map_comp, hh', Functor.map_comp, ← hcm1, ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg _ (Mod.hom_ext fun z =>
    Prod.ext (Subsingleton.elim (α := (Mod.zero (K k p δ)).carrier) _ _) (funext fun i => ?_))
  exact hcm2 _ i

end FurtherTheory.PDGTriangle.TwoStep
