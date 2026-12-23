import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.KanExtension.DualFamily
import Canon.Lemmas.InfinityCat.LeftModuleFamily.ModuleEnrichment
import Canon.Lemmas.InfinityCat.LeftModuleFamily.Sides
import Canon.Lemmas.InfinityCat.LeftModuleFamily.StepSections
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal

/-!
# Left modules in a module are coCartesian over marked sets

For a module `(s, r)` over a symmetric monoidal infinity-category and an algebra `A`, the left
`A`-modules in the module are coCartesian fibred over marked sets, their map to the algebra
preserves coCartesian edges, and their map to the fibre product of the bases is an isofibration.
A coCartesian edge has coCartesian values at every `[k]`; as composites and cancellations of
coCartesian edges are coCartesian, its end again sends the inclusions of intervals that keep the
last vertex to coCartesian edges.

## Main results

* `InfinityCat.leftModuleFamily.exists_coCartesianLift`
* `InfinityCat.leftModuleFamily.isCoCartesianFibration_toBase`
* `InfinityCat.leftModuleFamily.isCoCartesianEdge_toAlgebra`
* `InfinityCat.leftModuleFamily.isIsofibration_toProduct`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite Limits

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  (A : (algebraObjects (associativeMonoidal q)) _⦋0⦌)

/-- A vertex of the data is a left module if its family sends the inclusions of intervals that
keep the last vertex to coCartesian edges. -/
theorem mem_leftModuleVertices_iff (x : (leftModuleData q s r A) _⦋0⦌) :
    x ∈ (leftModuleVertices q s r A).obj (op ⦋0⦌) ↔
      IsWeakEnrichment q s r ∧ ∀ ε, NDelta.IsLastVertexEdge ε → IsCoCartesianEdge s
        (((ihom.ev (NDelta.{u} 1)).app M).app _
          (ε, ((ihom (NDelta.{u} 1)).obj M).σ 0
            ((leftModuleData.sections q s r A).app _ x))) := by
  have h : ∀ ε, ((homVertexEquiv (NDelta.{u} 1) M).symm
      ((leftModuleData.sections q s r A).app _ x)).app _ ε =
        ((ihom.ev (NDelta.{u} 1)).app M).app _ (ε, ((ihom (NDelta.{u} 1)).obj M).σ 0
          ((leftModuleData.sections q s r A).app _ x)) := fun ε => by
    rw [KanExtension.homVertexEquiv_symm_app, uncurry_eq]
    change ((ihom.ev (NDelta.{u} 1)).app M).app _ (ε, (leftModuleData.sections q s r A).app _
      ((SSet.const x : NDelta.{u} 1 ⟶ _).app _ ε)) = _
    refine congrArg (((ihom.ev (NDelta.{u} 1)).app M).app _) (Prod.ext rfl ?_)
    refine Eq.trans ?_ (σ_naturality_apply (leftModuleData.sections q s r A) 0 x)
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => (leftModuleData.sections q s r A).app _
      ((leftModuleData q s r A).map g.op x)) (Subsingleton.elim _ _)
  rw [leftModuleVertices, vertex_mem_fullSubcomplex_iff]
  exact and_congr_right fun _ => forall_congr' fun ε => imp_congr_right fun _ => by rw [h]

/-- If the values of an edge of families are coCartesian and its start sends the inclusions of
intervals that keep the last vertex to coCartesian edges, then so does its end. -/
theorem isCoCartesianEdge_ev_tgt [InnerFibration s] {K : SSet.{u}}
    (G : ((ihom K).obj M) _⦋1⦌)
    (hG : ∀ k, IsCoCartesianEdge s (((ihom.ev K).app M).app _ (K.σ 0 k, G))) (ε : K _⦋1⦌)
    (h₀ : IsCoCartesianEdge s
      (((ihom.ev K).app M).app _ (ε, ((ihom K).obj M).σ 0 (((ihom K).obj M).δ 1 G)))) :
    IsCoCartesianEdge s
      (((ihom.ev K).app M).app _ (ε, ((ihom K).obj M).σ 0 (((ihom K).obj M).δ 0 G))) := by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  let W := (ihom K).obj M
  let ev := ((ihom.ev K).app M).app (op ⦋2⦌)
  have hδ : ∀ (i : Fin 3) (a : K _⦋2⦌) (b : W _⦋2⦌), M.δ i (ev (a, b)) =
      ((ihom.ev K).app M).app _ (K.δ i a, W.δ i b) := fun i a b =>
    (δ_naturality_apply ((ihom.ev K).app M) i (a, b)).symm
  have f₁ : ∀ {X : SSet.{u}} (x : X _⦋1⦌), X.δ 2 (X.σ 1 x) = x := fun x =>
    δ_comp_σ_succ_apply (1 : Fin 2) x
  have f₂ : ∀ {X : SSet.{u}} (x : X _⦋1⦌), X.δ 1 (X.σ 1 x) = x := fun x =>
    δ_comp_σ_self_apply (1 : Fin 2) x
  have f₃ : ∀ {X : SSet.{u}} (x : X _⦋1⦌), X.δ 0 (X.σ 1 x) = X.σ 0 (X.δ 0 x) := fun x =>
    δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl x
  have f₄ : ∀ {X : SSet.{u}} (x : X _⦋1⦌), X.δ 2 (X.σ 0 x) = X.σ 0 (X.δ 1 x) := fun x =>
    δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) x
  have f₅ : ∀ {X : SSet.{u}} (x : X _⦋1⦌), X.δ 1 (X.σ 0 x) = x := fun x =>
    δ_comp_σ_succ_apply (0 : Fin 2) x
  have f₆ : ∀ {X : SSet.{u}} (x : X _⦋1⦌), X.δ 0 (X.σ 0 x) = x := fun x =>
    δ_comp_σ_self_apply (0 : Fin 2) x
  have hd : IsCoCartesianEdge s (((ihom.ev K).app M).app _ (ε, G)) := by
    have h := IsCoCartesianEdge.long_of_triangle (p := s) inferInstance
      (ev (K.σ 1 ε, W.σ 0 G)) (by rw [hδ, f₁, f₄]; exact h₀) (by rw [hδ, f₃, f₆]; exact hG _)
    rwa [hδ, f₂, f₅] at h
  have h := IsCoCartesianEdge.second_of_triangle (p := s) inferInstance
    (ev (K.σ 0 ε, W.σ 1 G)) (by rw [hδ, f₄, f₁]; exact hG _) (by rw [hδ, f₅, f₂]; exact hd)
  rwa [hδ, f₆, f₃] at h

namespace leftModuleData

variable [InnerFibration q] (hcomp : r ≫ q = s ≫ NMarked.collapse)
  (hr : ∀ e : M _⦋1⦌, IsCoCartesianEdge s e → IsCoCartesianEdge q (r.app _ e))

include hcomp hr

/-- An edge of families with coCartesian values lifts to data of left modules. -/
theorem exists_lift (x : (leftModuleData q s r A) _⦋0⦌) (e₀ : (stepSections q s) _⦋1⦌)
    (h₀ : (stepSections q s).δ 1 e₀ = (toSections q s r A).app _ x)
    (hG : ∀ k, IsCoCartesianEdge s (((ihom.ev (NDelta.{u} 1)).app M).app _
      ((NDelta.{u} 1).σ 0 k, (stepSections.sections q s).app _ e₀)))
    (hc : IsCoCartesianEdge q ((stepSections.coefficient q s).app _ e₀)) :
    ∃ e : (leftModuleData q s r A) _⦋1⦌, (leftModuleData q s r A).δ 1 e = x ∧
      (toSections q s r A).app _ e = e₀ ∧ IsCoCartesianEdge (toSections q s r A) e := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have sq := leftModuleData.isPullback A hcomp
  let β := (curry (leftModuleSides A hcomp)).app _ e₀
  have hco : ∀ k, IsCoCartesianEdge q (r.app _ (((ihom.ev (NDelta.{u} 1)).app M).app _
      ((NDelta.{u} 1).σ 0 k, (stepSections.sections q s).app _ e₀))) := fun k => hr _ (hG k)
  have hA : ∀ k : (NDelta.{u} 1) _⦋0⦌, IsCoCartesianEdge q
      ((algebraFamily q A).app _ ((NDelta.{u} 1).σ 0 k)) := fun k => by
    rw [σ_naturality_apply]
    exact isCoCartesianEdge_σ inferInstance _
  obtain ⟨e', he'₁, he'₂, he'₃⟩ := exists_lift_pairSides ((edges q s r A).app _ x) β
    (by
      rw [← δ_naturality_apply, h₀]
      exact (congrArg (fun φ => φ.app _ x) sq.w).symm)
    (fun k => by
      let z : (NDelta.{u} 1 ⊗ stepSections q s) _⦋1⦌ := ((NDelta.{u} 1).σ 0 k, e₀)
      let u₀ := uncurry (stepSections.sections q s) ≫ r
      have hG' : IsCoCartesianEdge q (u₀.app _ z) := by
        simp only [u₀, uncurry_eq]
        exact hco k
      have h₁ : (pullback.fst (q ⊗ₘ q) _).app _ ((leftModuleSides A hcomp).app _ z).1 =
          (lift u₀ (fst _ _ ≫ algebraFamily q A)).app _ z :=
        congrArg (fun φ : _ ⟶ V ⊗ V => φ.app _ z) (pullback.lift_fst _ _ _)
      have h₂ : (pullback.fst (q ⊗ₘ q) _).app _ ((leftModuleSides A hcomp).app _ z).2 =
          (lift u₀ (snd _ _ ≫ stepSections.coefficient q s)).app _ z :=
        congrArg (fun φ : _ ⟶ V ⊗ V => φ.app _ z) (pullback.lift_fst _ _ _)
      simp only [β, ev_app_curry]
      rw [h₁, h₂]
      exact ⟨⟨hG', hA k⟩, hG', hc⟩)
  obtain ⟨e, he₁, he₂⟩ := exists_app_of_isPullback sq e' e₀ he'₂
  refine ⟨e, app_ext_of_isPullback sq ?_ ?_, he₂,
    IsCoCartesianEdge.of_isPullback sq (by rw [he₁]; exact he'₃)⟩
  · rw [δ_naturality_apply, he₁, he'₁]
  · rw [δ_naturality_apply, he₂, h₀]

end leftModuleData

namespace leftModuleFamily

variable (h : IsCommutativeModule q s r)

include h

/-- An edge of families with coCartesian values lifts to a coCartesian edge of left modules,
with a given start. -/
theorem exists_coCartesianLift (x : (leftModuleFamily q s r A : SSet.{u}) _⦋0⦌)
    (e₀ : (stepSections q s) _⦋1⦌)
    (h₀ : (stepSections q s).δ 1 e₀ = (leftModuleData.toSections q s r A).app _ x.1)
    (hG : ∀ k, IsCoCartesianEdge s (((ihom.ev (NDelta.{u} 1)).app M).app _
      ((NDelta.{u} 1).σ 0 k, (stepSections.sections q s).app _ e₀)))
    (hc : IsCoCartesianEdge q ((stepSections.coefficient q s).app _ e₀)) :
    ∃ e : (leftModuleFamily q s r A : SSet.{u}) _⦋1⦌,
      (leftModuleFamily q s r A : SSet.{u}).δ 1 e = x ∧
      (leftModuleData.toSections q s r A).app _ e.1 = e₀ ∧
      IsCoCartesianEdge (toBase q s r A) e := by
  have := h.isCoCartesianFibration.1
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  obtain ⟨e, he₁, he₂, he₃⟩ := leftModuleData.exists_lift A h.comp_eq h.isCoCartesianEdge_map
    x.1 e₀ h₀ hG hc
  have hx := ((mem_leftModuleVertices_iff A _).1 x.2).2
  have hy : (leftModuleData q s r A).δ 0 e ∈ (leftModuleVertices q s r A).obj (op ⦋0⦌) := by
    rw [mem_leftModuleVertices_iff]
    refine ⟨h.isWeakEnrichment, fun ε hε => ?_⟩
    rw [δ_naturality_apply]
    refine isCoCartesianEdge_ev_tgt _ (fun k => ?_) ε ?_
    · rw [leftModuleData.sections, NatTrans.comp_app_apply, he₂]
      exact hG k
    · rw [← δ_naturality_apply, he₁]
      exact hx ε hε
  have hmem : e ∈ (leftModuleVertices q s r A).obj (op ⦋1⦌) := by
    intro v
    have hj : ∀ (j : Fin 2) (k : Fin 1), j = Fin.succAbove j.rev k := by decide
    obtain ⟨i, rfl⟩ : ∃ i, v = SimplexCategory.δ i :=
      ⟨(v.toOrderHom 0).rev, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k => by
        obtain rfl : k = 0 := Fin.eq_zero k
        exact hj (v.toOrderHom 0) 0))⟩
    fin_cases i
    · exact (vertex_mem_fullSubcomplex_iff _).1 hy
    · exact (vertex_mem_fullSubcomplex_iff _).1 (he₁ ▸ x.2 :)
  refine ⟨⟨e, hmem⟩, Subtype.ext he₁, he₂, ?_⟩
  refine isCoCartesianEdge_fullSubcomplex_ι_comp
    (leftModuleData.toSections q s r A ≫ stepSections.set q s) _ ⟨e, hmem⟩ (he₃.comp_of_app ?_)
  rw [he₂]
  exact stepSections.isCoCartesianEdge_set e₀ hG hc

/-- The left modules are inner fibred over the families. -/
theorem innerFibration_toSections :
    InnerFibration ((leftModuleVertices q s r A).ι ≫ leftModuleData.toSections q s r A) :=
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have := innerFibration_pairSides q
  ⟨innerFibrations.comp_mem _ _ (innerFibration_ι_fullSubcomplex _).mem
    (MorphismProperty.of_isPullback (leftModuleData.isPullback A h.comp_eq)
      (inferInstance : InnerFibration ((ihom (NDelta.{u} 1)).map (pairSides q))).mem)⟩

/-- **The left modules in a module are coCartesian fibred over marked sets.** -/
theorem isCoCartesianFibration_toBase : IsCoCartesianFibration (toBase q s r A) := by
  have hs := h.isCoCartesianFibration
  refine ⟨⟨?_⟩, fun x f hf => ?_⟩
  · rw [toBase, ← Category.assoc]
    exact innerFibrations.comp_mem _ _ (innerFibration_toSections A h).mem
      (innerFibrations.comp_mem _ _
        (h.isSymmetricMonoidal.isCoCartesianFibration.of_isPullback
          (IsPullback.of_hasPullback _ _).flip).1.mem
        (stepFamilies.isCoCartesianFibration_set hs).1.mem)
  · let y := (leftModuleData.toSections q s r A).app _ x.1
    obtain ⟨c, hc₁, hc₂, hc₃⟩ := h.isSymmetricMonoidal.isCoCartesianFibration.2
      ((stepSections.coefficient q s).app _ y) (NMarked.collapse.app _ f)
      (by
        rw [← δ_naturality_apply, hf]
        exact (congrArg (fun φ => φ.app _ x) (toAlgebra_comp q s r A)).symm)
    obtain ⟨e₀, he₁, he₂, he₃, he₄⟩ := stepSections.exists_lift hs y f hf c hc₁ hc₂
    obtain ⟨e, h₁, h₂, h₃⟩ := exists_coCartesianLift A h x e₀ he₁ he₄
      (by rw [he₃]; exact hc₃)
    refine ⟨e, h₁, ?_, h₃⟩
    exact (congrArg (fun z => (stepSections.set q s).app _ z) h₂).trans he₂

/-- The left modules in a module form an infinity-category. -/
theorem quasicategory : Quasicategory (leftModuleFamily q s r A : SSet.{u}) :=
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := (isCoCartesianFibration_toBase A h).1
  quasicategory_of_innerFibration (toBase q s r A)

/-- **The map of left modules in a module to the algebra preserves coCartesian edges.** -/
theorem isCoCartesianEdge_toAlgebra (e : (leftModuleFamily q s r A : SSet.{u}) _⦋1⦌)
    (he : IsCoCartesianEdge (toBase q s r A) e) :
    IsCoCartesianEdge q ((toAlgebra q s r A).app _ e) := by
  have hq := h.isSymmetricMonoidal.isCoCartesianFibration
  have hb := isCoCartesianFibration_toBase A h
  have := hb.1
  have := hq.1
  have := quasicategory A h
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  let N := (leftModuleFamily q s r A : SSet.{u})
  let f := (toBase q s r A).app _ e
  let x := N.δ 1 e
  let y := (leftModuleData.toSections q s r A).app _ x.1
  have hf : (NMarked.{u} Unit).δ 1 f = (toBase q s r A).app _ x := (δ_naturality_apply _ _ _).symm
  obtain ⟨c, hc₁, hc₂, hc₃⟩ := hq.2 ((stepSections.coefficient q s).app _ y)
    (NMarked.collapse.app _ f) (by
      rw [← δ_naturality_apply, hf]
      exact (congrArg (fun φ => φ.app _ x) (toAlgebra_comp q s r A)).symm)
  obtain ⟨e₀, he₁, he₂, he₃, he₄⟩ := stepSections.exists_lift h.isCoCartesianFibration y f hf c
    hc₁ hc₂
  obtain ⟨u, hu₁, hu₂, hu₃⟩ := exists_coCartesianLift A h x e₀ he₁ he₄
    (by rw [he₃]; exact hc₃)
  have hu : (toBase q s r A).app _ u = f :=
    (congrArg (fun z => (stepSections.set q s).app _ z) hu₂).trans he₂
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := hu₃.exists_two_simplex e hu₁.symm
    ((NMarked.{u} Unit).σ 1 f) ((δ_comp_σ_succ_apply 1 _).trans hu.symm)
    (δ_comp_σ_self_apply 1 _)
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have hγ := IsCoCartesianEdge.second_of_triangle hb.1 σ (hσ₂ ▸ hu₃) (hσ₁ ▸ he)
  obtain ⟨I⟩ := hγ.invStruct_of_degenerate (s := (NMarked.{u} Unit).δ 0 f) (by
    rw [δ_naturality_apply, hσ]
    exact δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _)
  rw [← hσ₁, δ_naturality_apply]
  refine IsCoCartesianEdge.long_of_triangle hq.1 _ ?_ ?_
  · rw [← δ_naturality_apply, hσ₂]
    change IsCoCartesianEdge q ((stepSections.coefficient q s).app _
      ((leftModuleData.toSections q s r A).app _ u.1))
    rw [hu₂, he₃]
    exact hc₃
  · rw [← δ_naturality_apply]
    exact isCoCartesianEdge_of_isInvertibleEdge hq.1 ((Edge.mk' _).map (toAlgebra q s r A))
      ⟨(I.map _).ofEq rfl⟩

/-- **The map of left modules in a module to the fibre product of the bases is an
isofibration.** -/
theorem isIsofibration_toProduct :
    IsIsofibration (pullback.lift (toAlgebra q s r A) (toBase q s r A) (toAlgebra_comp q s r A) :
      (leftModuleFamily q s r A : SSet.{u}) ⟶ pullback q NMarked.collapse) := by
  have hq := h.isSymmetricMonoidal.isCoCartesianFibration
  have hs := h.isCoCartesianFibration
  have hQ := quasicategory A h
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := hq.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hb : InnerFibration (pullback.snd q (NMarked.collapse : NMarked.{u} Unit ⟶ _)) :=
    ⟨MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) hq.1.mem⟩
  refine ⟨hQ, quasicategory_of_innerFibration (pullback.snd q _), ⟨?_⟩, fun x y f ⟨I⟩ => ?_⟩
  · rw [show pullback.lift _ _ (toAlgebra_comp q s r A) =
        ((leftModuleVertices q s r A).ι ≫ leftModuleData.toSections q s r A) ≫
          stepSections.toProduct q s by
      refine pullback.hom_ext ?_ ?_ <;> rw [Category.assoc] <;>
        [erw [pullback.lift_fst, pullback.lift_fst]; erw [pullback.lift_snd, pullback.lift_snd]] <;>
        simp [toAlgebra, toBase]]
    exact innerFibrations.comp_mem _ _ (innerFibration_toSections A h).mem
      (stepSections.innerFibration_toProduct hs).mem
  let P := pullback q (NMarked.collapse : NMarked.{u} Unit ⟶ _)
  let fV := f.map (pullback.fst q NMarked.collapse)
  let fM := f.map (pullback.snd q NMarked.collapse)
  have hx₁ : (pullback.fst q _).app _ ((pullback.lift _ _ (toAlgebra_comp q s r A)).app _ x) =
      (toAlgebra q s r A).app _ x :=
    congrArg (fun φ => φ.app _ x) (pullback.lift_fst _ _ (toAlgebra_comp q s r A))
  have hx₂ : (pullback.snd q _).app _ ((pullback.lift _ _ (toAlgebra_comp q s r A)).app _ x) =
      (toBase q s r A).app _ x :=
    congrArg (fun φ => φ.app _ x) (pullback.lift_snd _ _ (toAlgebra_comp q s r A))
  obtain ⟨e₀, he₁, he₂, he₃, he₄⟩ := stepSections.exists_lift (q := q) hs
    ((leftModuleData.toSections q s r A).app _ x.1) fM.edge
    (by rw [fM.src_eq, hx₂]; rfl) fV.edge (by rw [fV.src_eq, hx₁]; rfl)
    (congrArg (fun φ : P ⟶ NFin.{u} => φ.app _ f.edge) pullback.condition)
  obtain ⟨e, he, heS, hec⟩ := exists_coCartesianLift A h x e₀ he₁ he₄ (by
    rw [he₃]
    exact isCoCartesianEdge_of_isInvertibleEdge hq.1 fV ⟨(I.map _).ofEq rfl⟩)
  let E : Edge x ((leftModuleFamily q s r A : SSet.{u}).δ 0 e) := Edge.mk e he rfl
  have hf₂ : (toBase q s r A).app _ e = fM.edge :=
    (congrArg (fun z => (stepSections.set q s).app _ z) heS).trans he₂
  obtain ⟨J⟩ := hec.isInvertibleEdge_of_base (isCoCartesianFibration_toBase A h).1 E
    (hf₂.symm ▸ ⟨(I.map (pullback.snd q NMarked.collapse)).ofEq rfl⟩)
  refine ⟨_, E, ⟨J.ofEq rfl⟩, ?_⟩
  refine app_ext_of_isPullback (IsPullback.of_hasPullback q NMarked.collapse) ?_ ?_
  · rw [← NatTrans.comp_app_apply, pullback.lift_fst]
    exact (congrArg (fun z => (stepSections.coefficient q s).app _ z) heS).trans he₃
  · rw [← NatTrans.comp_app_apply, pullback.lift_snd]
    exact hf₂

end leftModuleFamily

end InfinityCat
