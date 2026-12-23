import Canon.Lemmas.ClassicalLanglands.DModule.StructureEndomorphisms
import Canon.Lemmas.LanglandsSatake.Fibre.ClassesBound
import Canon.Lemmas.LanglandsSatake.Fibre.JetInvarianceClasses
import Canon.Lemmas.LanglandsSatake.Fibre.MatrixGraph
import Canon.Lemmas.LanglandsSatake.TorusHorizontal
import Canon.Lemmas.LanglandsStatement.Satake.AmbientProjection

/-!
# Cohomology of jets in degree zero

On a connected smooth scheme the endomorphisms of `O` are the scalars, so the classes out of `O`
into `O` of the jets of a connected smooth group are scalars in degree zero; they are bounded.

## Main results

* `LanglandsSatake.exists_smul_eq_of_connected`: endomorphisms of `O` are scalars.
* `LanglandsSatake.exists_classPart_zero_eq_smul_jets`, `LanglandsSatake.exists_bound_jets`:
  the jets.
-/

noncomputable section

universe u w

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands TopologicalSpace Opposite LanglandsStatement

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- An endomorphism of `O` sends `1` to a horizontal function. -/
theorem app_top_one_mem_horizontalFunctions (f : structureModule X ⟶ structureModule X) :
    @id Γ(X.left, ⊤) ((f.val.app (op ⊤)).hom (1 : Γ(X.left, ⊤))) ∈ horizontalFunctions X := by
  simp only [horizontalFunctions, Submodule.mem_iInf, LinearMap.mem_ker]
  intro U θ
  change vectorFieldApply θ (restrictSections X (le_top : U ≤ ⊤) _) = 0
  have hn := PresheafOfModules.naturality_apply f.val (homOfLE (le_top : U ≤ ⊤)).op
    (1 : Γ(X.left, ⊤))
  refine (congrArg (vectorFieldApply θ) (hn.symm.trans
    (congrArg (f.val.app (op U)).hom (map_one (restrictSections X (le_top : U ≤ ⊤)))))).trans ?_
  refine ((f.val.app (op U)).hom.map_smul θ.1 (1 : Γ(X.left, U))).symm.trans ?_
  refine (congrArg (f.val.app (op U)).hom ?_).trans (f.val.app (op U)).hom.map_zero
  change vectorFieldApply θ 1 = 0
  have h := vectorFieldApply_mul θ (1 : Γ(X.left, U)) 1
  rwa [one_mul, one_mul, left_eq_add] at h

variable [IsAlgClosed k] [CharZero k] [Smooth X.hom]

/-- **Endomorphisms of `O` are scalars** on a connected smooth scheme. -/
theorem exists_smul_eq_of_connected [ConnectedSpace X.left]
    (f : structureModule X ⟶ structureModule X) : ∃ c : k, f = c • 𝟙 (structureModule X) := by
  obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_mem_horizontalFunctions
    (app_top_one_mem_horizontalFunctions f)
  refine ⟨c, ?_⟩
  ext U s
  let ev (g : structureModule X ⟶ structureModule X) (U : (Opens X.left)ᵒᵖ) :
      Γ(X.left, U.unop) → Γ(X.left, U.unop) := fun t => g.val.app U t
  have hs (g : structureModule X ⟶ structureModule X) (t : Γ(X.left, U.unop)) :
      ev g U t = t * ev g U 1 := by
    let m : (differentialOperatorSheaf X).obj.obj U := mulOn X U.unop t
    have hm (z : Γ(X.left, U.unop)) :
        @HSMul.hSMul _ ((structureModule X).val.obj U) _ _ m z = (t * z : Γ(X.left, U.unop)) :=
      congrArg (fun w : Γ(X.left, U.unop) => w * z) (restrictSections_self X U.unop t)
    refine Eq.trans (congrArg (g.val.app U) ?_)
      (((g.val.app U).hom.map_smul m _).trans (hm (ev g U 1)))
    exact ((hm 1).trans (mul_one t)).symm
  have hone : ev (c • 𝟙 (structureModule X)) U 1 = algebraMap k Γ(X.left, U.unop) c :=
    (constantSmul_app c (𝟙 (structureModule X)) U _).trans
      (Algebra.algebraMap_eq_smul_one (A := Γ(X.left, U.unop)) c).symm
  have h₁ : ev f U 1 = algebraMap k Γ(X.left, U.unop) c := by
    refine Eq.trans (congrArg (ev f U)
      (map_one (restrictSections X (le_top : U.unop ≤ ⊤))).symm) ?_
    refine (PresheafOfModules.naturality_apply f.val (homOfLE (le_top : U.unop ≤ ⊤)).op
      (1 : Γ(X.left, ⊤))).trans ?_
    exact (congrArg (restrictSections X (le_top : U.unop ≤ ⊤)) hc).trans
      ((restrictSections X (le_top : U.unop ≤ ⊤)).commutes c)
  change ev f U s = ev _ U s
  exact ((hs _ s).trans (congrArg (fun z : Γ(X.left, U.unop) => @id Γ(X.left, U.unop) s * z)
    (h₁.trans hone.symm))).trans (hs _ s).symm

variable [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **Classes in degree zero are scalars** on a connected smooth scheme, for any module isomorphic
to `O`. -/
theorem exists_classPart_zero_eq_smul [ConnectedSpace X.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (i : M ≅ structureModule X)
    (a : ∀ n, Ext.{w} M M n) :
    ∃ c : k, classPart k M M (· = 0) a = c • gradedOf (𝟙 M) := by
  obtain ⟨c, hc⟩ := exists_smul_eq_of_connected (i.inv ≫ Ext.homEquiv₀ (a 0) ≫ i.hom)
  refine ⟨c, funext fun n => ?_⟩
  have h : Ext.homEquiv₀ (a 0) = c • 𝟙 M := by
    have := congrArg (fun g => i.hom ≫ g ≫ i.inv) hc
    simpa [Linear.smul_comp, Linear.comp_smul] using this
  rcases n with _ | n
  · rw [classPart_apply, if_pos rfl, Pi.smul_apply]
    change a 0 = c • Ext.mk₀ (𝟙 M)
    rw [← Ext.mk₀_smul, ← h, Ext.mk₀_homEquiv₀_apply]
  · rw [classPart_apply, if_neg n.succ_ne_zero, Pi.smul_apply]
    exact (smul_zero c).symm

section Jets

variable {H : Type u} [CommRing H] [IsDomain H] [Algebra k H] [Algebra.Smooth k H] (n : ℕ)
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf (baseOver k (JetAlgebra k H n))))]
  [Smooth (baseOver k (JetAlgebra k H n)).hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf (baseOver k (JetAlgebra k H n)))}

/-- **The classes of the jets in degree zero are scalars.** -/
theorem exists_classPart_zero_eq_smul_jets
    (i : M ≅ structureModule (baseOver k (JetAlgebra k H n))) (a : ∀ m, Ext.{w} M M m) :
    ∃ c : k, classPart k M M (· = 0) a = c • gradedOf (𝟙 M) :=
  have := JetAlgebra.isDomain_of_smooth k H n
  have : ConnectedSpace (baseOver k (JetAlgebra k H n)).left :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum (JetAlgebra k H n)))
  exists_classPart_zero_eq_smul i a

omit [IsAlgClosed k] [IsDomain H] [Algebra.Smooth k H] in
/-- **The classes of the jets are bounded.** -/
theorem exists_bound_jets (i : M ≅ structureModule (baseOver k (JetAlgebra k H n))) :
    ∃ bound : ℕ, ∀ m, bound ≤ m → ∀ x : Ext.{w} M M m, x = 0 := by
  have : IsAffine (baseOver k (JetAlgebra k H n)).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (JetAlgebra k H n))))
  obtain ⟨N, hN⟩ := exists_bound_ext_structureModule.{w} (A := M)
    ((isQuasicoherentDModule _).prop_of_iso i.symm (DModule.structureSheaf _).property)
  refine ⟨N, fun m hm x => ?_⟩
  have h := congrArg (fun z => (Ext.mk₀ i.hom).comp z (zero_add m))
    (hN m hm ((Ext.mk₀ i.inv).comp x (zero_add m)))
  simpa [Ext.mk₀_comp_mk₀_assoc] using h

end Jets

end LanglandsSatake
