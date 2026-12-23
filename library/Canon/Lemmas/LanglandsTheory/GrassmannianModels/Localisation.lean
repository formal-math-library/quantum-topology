import Canon.Lemmas.LanglandsTheory.PointsDescend.FullNodes
import Canon.Lemmas.LanglandsSpectral.HK.ChainPointPush
import Mathlib.RingTheory.PicardGroup

/-!
# Trivialisations along morphisms of chains

A section of a bundle of a chain that comes from the source of a composite of morphisms comes from
the source of the second one, and it gives a section at every node equal to the lifted one.  Over a
domain an invertible module is moved into the multiples of one element by a nonzero element.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Theorem 3.1.3.

## Main results

* `LanglandsTheory.GrassmannianModels.frameDescends_of_comp`
* `LanglandsTheory.GrassmannianModels.exists_section_of_frameDescends`
* `LanglandsTheory.GrassmannianModels.exists_push_section`
* `LanglandsTheory.GrassmannianModels.exists_smul_mem_span`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation LanglandsTheory.PointsDescend

namespace LanglandsTheory.GrassmannianModels

/-- Some nonzero element moves an invertible module over a domain into the multiples of one
element. -/
theorem exists_smul_mem_span (R M : Type*) [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Module.Invertible R M] : ∃ f : R, f ≠ 0 ∧ ∃ m : M, ∀ x : M, f • x ∈ Submodule.span R {m} := by
  by_cases h : ∀ x : M, x = 0
  · exact ⟨1, one_ne_zero, 0, fun x => by rw [h x, smul_zero]; exact zero_mem _⟩
  obtain ⟨m, hm⟩ := not_forall.1 h
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual R M, φ m ≠ 0 := by
    by_contra! h'
    exact hm ((Module.forall_dual_apply_eq_zero_iff R m).1 h')
  refine ⟨φ m, hφ, m, fun x => Submodule.mem_span_singleton.2 ⟨φ x, ?_⟩⟩
  have := congrArg (fun t => TensorProduct.lid R M (TensorProduct.map φ LinearMap.id t))
    (Module.Invertible.tmul_comm (R := R) (m₁ := x) (m₂ := m))
  simpa using this

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- A section that comes along a composite of maps of torsors comes along the first. -/
theorem exists_section_lift {Y Y' Y'' : Over (Spec (CommRingCat.of k))} {Q : SchemeTorsor G Y}
    {Q' : SchemeTorsor G Y'} {Q'' : SchemeTorsor G Y''} {d : Y' ⟶ Y} {d' : Y'' ⟶ Y'}
    {d'' : Y'' ⟶ Y} (hd : d' ≫ d = d'') (p : SchemeTorsor.MapOver d Q' Q)
    (p' : SchemeTorsor.MapOver d' Q'' Q') (t : Y'' ⟶ Q''.tot) (ht : t ≫ Q''.proj = 𝟙 Y'')
    (s₀ : Y ⟶ Q.tot) (hs₀ : s₀ ≫ Q.proj = 𝟙 Y) (h : t ≫ p'.hom ≫ p.hom = d'' ≫ s₀) :
    ∃ s : Y' ⟶ Q'.tot, s ≫ Q'.proj = 𝟙 Y' ∧ t ≫ p'.hom = d' ≫ s := by
  refine ⟨p.isPullback.lift (d ≫ s₀) (𝟙 Y') (by
      rw [Category.assoc, hs₀, Category.comp_id, Category.id_comp]),
    IsPullback.lift_snd _ _ _ _, p.isPullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, h, Category.assoc, IsPullback.lift_fst, ← Category.assoc, hd]
  · rw [Category.assoc, p'.isPullback.w, Category.assoc, IsPullback.lift_snd, ← Category.assoc, ht,
      Category.id_comp, Category.comp_id]

variable [IsProper X.hom]

/-- **What comes from the source of a composite comes from that of the second morphism.** -/
theorem frameDescends_of_comp {C C' D : ChainPoint.{u, w} X G} (m : ChainPoint.Hom C C')
    (F : ChainPoint.Hom C' D) {F₀ : ChainPoint.Hom C D} (e : ChainPoint.Hom.comp m F = F₀)
    {N : ChainNode D.operation}
    {t : testScheme (PuncturedDiscData.functionsFunctor.obj (N.disc D.points)) ⟶ (D.torsor N).tot}
    (ht : t ≫ (D.torsor N).proj = 𝟙 _) (h : FrameDescends F₀ N t) :
    FrameDescends F N t := by
  subst e
  obtain ⟨s₀, hs₀, hs₀'⟩ := h
  let d := ChainNode.discHom C.disjoint (ChainNode.lift_comp_le m.operation F.operation N).1 ≫
    ChainPoint.liftDiscHom m.operation m.map m.points_eq (N.lift F.operation)
  exact exists_section_lift
    (ChainPoint.functionsTestHom_comp d
      (ChainPoint.liftDiscHom F.operation F.map F.points_eq N)
      (ChainPoint.liftDiscHom (m.operation ≫ F.operation) (m.map ≫ F.map)
        (ChainPoint.Hom.comp m F).points_eq N)
      ((Category.assoc _ _ _).trans (Category.id_comp _)))
    ((m.torsor (N.lift F.operation)).compOver
      (C.restrict (ChainNode.lift_comp_le m.operation F.operation N).1)
      (ChainPoint.functionsTestHom_comp _ _ d rfl))
    (F.torsor N) t ht s₀ hs₀
    ((congrArg (t ≫ ·) (Category.assoc _ _ _).symm).trans hs₀')

/-- **A section that comes from the source gives one at every node equal to the lifted one.** -/
theorem exists_section_of_frameDescends {C D : ChainPoint.{u, w} X G} (F : ChainPoint.Hom C D)
    {N : ChainNode D.operation}
    {t : testScheme (PuncturedDiscData.functionsFunctor.obj (N.disc D.points)) ⟶ (D.torsor N).tot}
    (h : FrameDescends F N t) {M : ChainNode C.operation} (hM : M = N.lift F.operation) :
    ∃ s : testScheme (PuncturedDiscData.functionsFunctor.obj (M.disc C.points)) ⟶ (C.torsor M).tot,
      s ≫ (C.torsor M).proj = 𝟙 _ ∧ ∀ (hle : M ≤ N.lift F.operation) (d : M.disc C.points ⟶
          N.disc D.points), d.map = F.map →
        t ≫ (F.torsor N).hom ≫ (C.restrict hle).hom = functionsTestHom X d ≫ s := by
  subst hM
  obtain ⟨s, hs, hs'⟩ := h
  refine ⟨s, hs, fun hle d hd => ?_⟩
  rw [C.restrict_refl, Category.comp_id, hs']
  exact congrArg (· ≫ s) (ChainPoint.functionsTestHom_congr hd.symm)

/-- **A section that comes from a chain comes from its image over every intermediate algebra.** -/
theorem exists_push_section {C D : ChainPoint.{u, w} X G} (F : ChainPoint.Hom C D)
    {R : CommAlgCat.{u} k} (ι : C.algebra ⟶ R) (ψ : R ⟶ D.algebra) (hψ : ι ≫ ψ = F.map)
    {N : ChainNode D.operation}
    {t : testScheme (PuncturedDiscData.functionsFunctor.obj (N.disc D.points)) ⟶ (D.torsor N).tot}
    (ht : t ≫ (D.torsor N).proj = 𝟙 _) (h : FrameDescends F N t) :
    ∃ F' : ChainPoint.Hom (LanglandsSpectral.ChainPoint.push C F.operation ι) D,
      F'.operation = 𝟙 _ ∧ F'.map = ψ ∧ FrameDescends F' N t := by
  obtain ⟨F', ⟨hg, hm, hcomp⟩, -⟩ := LanglandsSpectral.ChainPoint.existsUnique_factor
    (LanglandsSpectral.ChainPoint.toPush C F.operation ι) F (𝟙 _) ψ (Category.comp_id _) hψ
  exact ⟨F', hg, hm, frameDescends_of_comp _ F' hcomp ht h⟩

end LanglandsTheory.GrassmannianModels
