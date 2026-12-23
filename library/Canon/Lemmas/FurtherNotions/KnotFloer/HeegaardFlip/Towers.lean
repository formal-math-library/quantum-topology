/-
Homotopy equivalences from `C{j ≥ 0}` to `C{i ≥ 0}` are graded up to homotopy.
-/
import Canon.Lemmas.FloerTheory.ConjugationDegree.Algebra
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereFlip

/-!
# Graded homotopy equivalences from homotopy equivalences

Over the three-sphere an equivariant homotopy equivalence from `C{j ≥ 0}` to `C{i ≥ 0}` that is
homotopic to a homogeneous map is homotopic to a graded chain homotopy equivalence: it carries the
class of one tower to that of the other, so that its degree is zero.

## Main results

* `FurtherNotions.KnotFloer.exists_homotopic_isFlipEquivalence`: the graded chain homotopy equivalence.
-/

open FloerAnalysis FloerTheory.ConjugationDegree KnotFloer KnotFloer.SurgeryFormula

noncomputable section

namespace FurtherNotions.KnotFloer

section Towers

variable {B B' : Type*} {T : Tower B} {T' : Tower B'} {c : B →₀ ZMod 2} {c' : B' →₀ ZMod 2}
  {k : ℤ} {f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
  {g : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)}

/-- **A homotopy equivalence of towers over the sphere has degree zero** when it has a degree. -/
theorem degree_eq_zero (hc : T.IsSphereClass c) (hc' : T'.IsSphereClass c')
    (hf : T.IsChainMap T' k f) (hg : ∀ v, g (T'.d v) = T.d (g v))
    (hgf : ∃ v, g (f c) - c = T.d v) : k = 0 := by
  by_contra hk
  obtain ⟨v, hv⟩ := hgf
  obtain ⟨w, -, -, hw⟩ := Tower.exists_boundary_of_ne_zero hc' (e := 0 + k) (by omega)
    (apply_mem_supported hf.hom hc.mem_deg) (by rw [← hf.map_U, hc.U_eq, map_zero])
    (by rw [← hf.map_d, hc.d_eq, map_zero])
  exact hc.ne_boundary (g w - v) (by rw [map_sub, ← hg, hw, ← hv, sub_sub_cancel])

end Towers

variable {G : Type*} {C : KnotComplex G}
  {f : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex C).Chain}
  {g : (bComplex C).Chain →ₗ[ZMod 2] (bComplex' C).Chain}

/-- Equivariant homotopy of maps from `C{j ≥ 0}` to `C{i ≥ 0}`. -/
abbrev AreHomotopicFlips (C : KnotComplex G)
    (f g : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex C).Chain) : Prop :=
  AreEquivariantlyHomotopic (bComplex' C).U (bComplex' C).differential (bComplex C).U
    (bComplex C).differential f g

/-- Any two graded chain homotopy equivalences from `C{j ≥ 0}` to `C{i ≥ 0}` over the three-sphere
are homotopic. -/
theorem areHomotopicFlips (hcol : HasSphereColumn C) (hrow : HasSphereRow C)
    {e e' : (bComplex' C).Chain →ₗ[ZMod 2] (bComplex C).Chain}
    (he : IsHomotopyEquiv (bComplex' C) (bComplex C) e)
    (he' : IsHomotopyEquiv (bComplex' C) (bComplex C) e') : AreHomotopicFlips C e e' := by
  obtain ⟨H, hU, -, hH⟩ := flip_homotopic hcol hrow he he'
  exact ⟨⟨he.1.2.1, he.1.1⟩, ⟨he'.1.2.1, he'.1.1⟩, H, hU,
    (ZModModule.sub_eq_add e e').trans (hH.trans (add_comm _ _))⟩

/-- **A homotopy equivalence that is homotopic to a homogeneous map is homotopic to a graded chain
homotopy equivalence.** -/
theorem exists_homotopic_isFlipEquivalence (hcol : HasSphereColumn C) (hrow : HasSphereRow C)
    (hfg : IsEquivariantHomotopyInverse (bComplex' C).U (bComplex' C).differential (bComplex C).U
      (bComplex C).differential f g)
    (h : IsHomotopicToHomogeneous (bComplex' C).grading (bComplex C).grading (bComplex' C).U
      (bComplex' C).differential (bComplex C).U (bComplex C).differential f) :
    ∃ e, IsHomotopyEquiv (bComplex' C) (bComplex C) e ∧ AreHomotopicFlips C f e := by
  obtain ⟨c, hc⟩ := hcol
  obtain ⟨r, hr⟩ := hrow
  obtain ⟨l, g', hg', eg⟩ := h.homotopyInverse (bComplex' C).U_homogeneous
    (bComplex C).U_homogeneous (bComplex' C).differential_homogeneous
    (bComplex C).differential_homogeneous hfg
  obtain ⟨k, f', hf', ef⟩ := h
  have h1 : AreEquivariantlyHomotopic (bComplex' C).U (bComplex' C).differential (bComplex' C).U
      (bComplex' C).differential (g' ∘ₗ f') LinearMap.id := (eg.symm.comp ef.symm).trans hfg.2.2.1
  have h2 : AreEquivariantlyHomotopic (bComplex C).U (bComplex C).differential (bComplex C).U
      (bComplex C).differential (f' ∘ₗ g') LinearMap.id := (ef.symm.comp eg.symm).trans hfg.2.2.2
  have hf : (rowTower C).IsChainMap (columnTower C) k f' :=
    ⟨LinearMap.congr_fun ef.2.1.2, LinearMap.congr_fun ef.2.1.1, hf'⟩
  have hg : (columnTower C).IsChainMap (rowTower C) l g' :=
    ⟨LinearMap.congr_fun eg.2.1.2, LinearMap.congr_fun eg.2.1.1, hg'⟩
  obtain ⟨-, -, H, hHU, hH⟩ := h1
  obtain ⟨-, -, H', hHU', hH'⟩ := h2
  have a1 : g' (f' r) - r = (rowTower C).d (H r) :=
    (LinearMap.congr_fun hH r).trans ((congrArg ((rowTower C).d (H r) + ·)
      ((congrArg H hr.d_eq).trans (map_zero _))).trans (add_zero _))
  have a2 : f' (g' c) - c = (columnTower C).d (H' c) :=
    (LinearMap.congr_fun hH' c).trans ((congrArg ((columnTower C).d (H' c) + ·)
      ((congrArg H' hc.d_eq).trans (map_zero _))).trans (add_zero _))
  obtain rfl := degree_eq_zero hr hc hf hg.map_d ⟨_, a1⟩
  obtain rfl := degree_eq_zero hc hr hg hf.map_d ⟨_, a2⟩
  refine ⟨f', ⟨isGradedChainMap_of_towerMap hf, g',
    ⟨LinearMap.ext hg.map_d, LinearMap.ext hg.map_U, hg.hom⟩, ?_, ?_⟩, ef⟩
  · exact Tower.exists_homotopy hc hc (hf.comp hg) Tower.isChainMap_id ⟨H' c,
      (LinearMap.congr_fun hHU' c).symm.trans ((congrArg H' hc.U_eq).trans (map_zero _)),
      (ZModModule.sub_eq_add _ _).symm.trans a2⟩
  · exact Tower.exists_homotopy hr hr (hg.comp hf) Tower.isChainMap_id ⟨H r,
      (LinearMap.congr_fun hHU r).symm.trans ((congrArg H hr.U_eq).trans (map_zero _)),
      (ZModModule.sub_eq_add _ _).symm.trans a1⟩

end FurtherNotions.KnotFloer

end
