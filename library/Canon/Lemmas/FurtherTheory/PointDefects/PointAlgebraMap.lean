import Canon.Lemmas.ComplementaryLemmas.PointDefects.Shells
import Canon.Lemmas.FurtherTheory.PointDefects.PointAlgebra

/-!
# Point insertions and maps of defect data

A map of defect data that is injective on labels pulls a theory back to the smaller data.  The
algebra of point insertions on a stratum is the same for both theories.

* `FurtherTheory.DefectMap.pointSphere h S`: the sphere with its labels changed.
* `FurtherTheory.IsPointAlgebra.comp`: the algebra of the restricted theory.
* `FurtherTheory.IsPointAlgebra.of_iso`: isomorphic theories have the same algebra.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.StratifiedComplex
  FurtherTheory.PointDefects
open Functor.LaxMonoidal
open scoped TensorProduct

noncomputable section

universe u v w

namespace FurtherTheory

variable {n : ℕ} {D D' : DefectTQFT.DefectData.{u} (n + 1)}

/-- A decorated sphere with its labels changed. -/
def DefectMap.pointSphere (h : DefectMap D D') (S : PointSphere D) : PointSphere D' :=
  ⟨h.obj S.1, S.2.mapLabel h.label h.mk_mapLabel⟩

/-- The image of a filled morphism under a monoidal functor. -/
theorem map_fill (F : DefectObj D ⥤ DefectObj D') [F.LaxMonoidal] {M N S : DefectObj D}
    (β : 𝟙_ (DefectObj D) ⟶ S) (v : M ⊗ S ⟶ N) :
    F.map (fill β v) = fill (ε F ≫ F.map β) (μ F M S ≫ F.map v) := by
  rw [fill, fill, Functor.map_comp, ← right_unitality_inv]
  simp only [Functor.map_comp, Category.assoc, whiskerLeft_comp, μ_natural_right_assoc]

section

variable (h : DefectMap D D') {S : DefectObj D} (B : DefectBordism (DefectObj.empty D) S)

theorem ε_comp_map_toHom : ε h.functor ≫ h.functor.map B.toHom = (h.bordism B).toHom :=
  (congrArg (· ≫ h.functor.map B.toHom) (DefectMap.objIso_self_hom rfl)).trans (Category.id_comp _)

variable {B} in
/-- The image of a ball without two smaller balls. -/
theorem IsTwicePunctured.map {W : S ⊗ S ⟶ S} (hW : IsTwicePunctured B.toHom W) :
    IsTwicePunctured (S := h.functor.obj S) (h.bordism B).toHom
      (μ h.functor S S ≫ h.functor.map W) := by
  have e := ε_comp_map_toHom h B
  have hf : fill (h.bordism B).toHom (μ h.functor S S ≫ h.functor.map W) =
      h.functor.map (fill B.toHom W) := e ▸ (map_fill h.functor B.toHom W).symm
  refine Eq.trans (congrArg₂ (· ≫ ·) e.symm hf) (Eq.trans ?_ e)
  rw [Category.assoc, ← Functor.map_comp]
  exact congrArg (fun φ => ε h.functor ≫ h.functor.map φ) hW

variable {k : Type w} [Field k] (Z : DefectObj D' ⥤ ModuleCat.{w} k) [Z.LaxMonoidal]

/-- The state of a ball in the restricted theory. -/
theorem stateOf_comp :
    stateOf (h.functor ⋙ Z) B = stateOf (S := h.functor.obj S) Z (h.bordism B) := by
  refine congrArg (fun φ : 𝟙_ (ModuleCat.{w} k) ⟶ _ => φ.hom (1 : k)) ?_
  refine Eq.trans ?_ (congrArg (fun φ => ε Z ≫ Z.map φ) (ε_comp_map_toHom h B))
  rw [Z.map_comp, Functor.LaxMonoidal.comp_ε, Category.assoc]
  rfl

end

/-- The image of the ball around a point of a stratum. -/
theorem IsStratumBall.map {S : DefectObj D} {B : DefectBordism (DefectObj.empty D) S} {i}
    {x : D.Label i} (hB : IsStratumBall B ⟨i, x⟩) (h : DefectMap D D') :
    IsStratumBall (S := h.obj S) (h.bordism B) ⟨i, h.label i x⟩ := by
  obtain ⟨a, ha, hc, hl, hb⟩ := hB
  have hf {c} (K : StratifiedComplex D.Label c) : (K.mapLabel h.label).faces = K.faces :=
    faces_mapLabel h.label K
  refine ⟨a, fun h' => ha ?_, ⟨(hf _).ge hc.apex, fun s hs => (hf _).ge ?_, fun s hs hsa => ?_⟩,
    congrArg (Option.map _) hl, fun s hs hsa => ?_⟩
  · exact (congrArg (B.outMap '' ·) (vertices_mapLabel h.label S.complex)).subset h'
  · exact hc.insert_mem s ((hf _).le hs)
  · exact congrArg (Option.map _) (hc.label_insert s ((hf _).le hs) hsa)
  · exact (hb s ((hf _).le hs) hsa).imp fun t ht => ⟨(hf _).ge ht.1, ht.2⟩

variable [IsEmpty (D.Label 0)] [IsEmpty (D'.Label 0)] {k : Type w} [Field k]

omit [IsEmpty (D'.Label 0)] in
/-- Isomorphic theories have the same algebra of point insertions. -/
theorem IsPointAlgebra.of_iso {Z Z' : DefectObj D ⥤ ModuleCat.{w} k} [Z.LaxMonoidal]
    [Z'.LaxMonoidal] (e : Z ≅ Z') [NatTrans.IsMonoidal e.hom] {S : PointSphere D}
    {B : DefectBordism (DefectObj.empty D) S.1} {A : Type v} [Ring A] [Algebra k A]
    {f : A →ₗ[k] Z.obj S.1} (hf : IsPointAlgebra Z B f) :
    IsPointAlgebra Z' B ((e.hom.app S.1).hom ∘ₗ f) := by
  have hbij := ConcreteCategory.bijective_of_isIso (e.hom.app S.1)
  have hnat : ∀ {X Y : DefectObj D} (φ : X ⟶ Y) ψ,
      (Z'.map φ).hom ((e.hom.app X).hom ψ) = (e.hom.app Y).hom ((Z.map φ).hom ψ) := fun φ ψ =>
    (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (e.hom.naturality φ)) ψ).symm
  refine ⟨hbij.1.comp hf.injective, ?_, ?_, fun W hW a b => ?_⟩
  · refine (LinearMap.range_comp _ _).trans ((congrArg _ hf.range_eq).trans ?_)
    refine Submodule.ext fun ψ => ⟨?_, fun hψ => ?_⟩
    · rintro ⟨φ, hφ, rfl⟩ H hH
      exact (hnat H φ).trans (congrArg _ (hφ H hH))
    · obtain ⟨φ, rfl⟩ := hbij.2 ψ
      exact ⟨φ, fun H hH => hbij.1 ((hnat H φ).symm.trans (hψ H hH)), rfl⟩
  · refine (congrArg (e.hom.app S.1).hom hf.map_one).trans ((hnat _ _).symm.trans ?_)
    exact congrArg (fun φ : 𝟙_ (ModuleCat.{w} k) ⟶ _ => (Z'.map B.toHom).hom (φ.hom (1 : k)))
      (NatTrans.IsMonoidal.unit (τ := e.hom))
  · refine (congrArg (e.hom.app S.1).hom (hf.map_mul W hW a b)).trans ((hnat _ _).symm.trans ?_)
    exact congrArg (fun φ : Z.obj S.1 ⊗ Z.obj S.1 ⟶ _ => (Z'.map W).hom (φ.hom (f a ⊗ₜ[k] f b)))
      (NatTrans.IsMonoidal.tensor (τ := e.hom) S.1 S.1)

/-- The algebra of point insertions on a stratum is the same for the theory on smaller data. -/
theorem IsPointAlgebra.comp {h : DefectMap D D'} (hinj : ∀ i, Function.Injective (h.label i))
    {Z : DefectObj D' ⥤ ModuleCat.{w} k} [Z.LaxMonoidal] {S : PointSphere D}
    {B : DefectBordism (DefectObj.empty D) S.1} {A : Type v} [Ring A] [Algebra k A]
    {f : A →ₗ[k] Z.obj (h.pointSphere S).1}
    (hf : IsPointAlgebra (S := h.pointSphere S) Z (h.bordism B) f) :
    IsPointAlgebra (h.functor ⋙ Z) B f := by
  refine ⟨hf.injective, hf.range_eq.trans (Submodule.ext fun ψ => ?_),
    hf.map_one.trans (stateOf_comp h B Z).symm, fun W hW a b => (hf.map_mul _ (hW.map h) a b).trans
      (congrArg (fun φ : Z.obj (h.functor.obj S.1) ⊗ Z.obj (h.functor.obj S.1) ⟶ _ =>
        φ.hom (f a ⊗ₜ[k] f b)) ?_)⟩
  · refine ComplementaryLemmas.PointDefects.mem_invariantStates_iff.trans (Iff.trans ⟨fun H e => ?_,
      fun H e => ?_⟩ ComplementaryLemmas.PointDefects.mem_invariantStates_iff.symm)
    · exact (congrArg (fun φ => (Z.map φ).hom ψ) (h.map_isoHom e)).trans (H _)
    · obtain ⟨e', he'⟩ := h.exists_map_isoHom_eq hinj e
      exact (congrArg (fun φ => (Z.map φ).hom ψ) he'.symm).trans (H e')
  · exact (congrArg (μ Z _ _ ≫ ·) (Z.map_comp _ _)).trans (Category.assoc _ _ _).symm

end FurtherTheory
