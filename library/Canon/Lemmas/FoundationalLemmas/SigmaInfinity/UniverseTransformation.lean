import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.UniverseClassify
import Canon.Lemmas.InfinityCat.LeftStraighten.BoundaryFill
import Mathlib.Logic.Small.Basic

/-!
# Transformations of the identity of the universe

A map of the tautological family of left families over an endomorphism `g` of the universe has a
cylinder, a left family over the product of the universe with an interval whose members are
small.  Its classifying map is a transformation from the identity to `g`, whose component at a
family moves each member to its image.

## Main results

* `FoundationalLemmas.SigmaInfinity.exists_transformation`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat InfinityCat.LeftStraighten Family

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

variable (g : leftUniverse.{u} ⟶ leftUniverse.{u})
  {f : spaceFamily.{u}.total ⟶ spaceFamily.{u}.total}
  (hf : f ≫ spaceFamily.proj = spaceFamily.proj ≫ g)

/-- The part of the cylinder of the universe over the start of the interval. -/
abbrev cylinderStart : (leftUniverse.{u} ⊗ (Δ[1] : SSet.{u + 1})).Subcomplex :=
  zeroPart (snd leftUniverse.{u} (Δ[1] : SSet.{u + 1}))

/-- The source of the cylinder of a map of the tautological family. -/
abbrev transformationSource : Family.{u + 1} (cylinderStart.{u} : SSet.{u + 1}) :=
  spaceFamily.pull (cylinderStart.ι ≫ fst _ _)

/-- The target of the cylinder of a map of the tautological family. -/
abbrev transformationTarget : Family.{u + 1} (leftUniverse.{u} ⊗ (Δ[1] : SSet.{u + 1})) :=
  spaceFamily.pull (fst _ _ ≫ g)

include hf in
/-- A map of the tautological family as a map from the source to the target. -/
theorem exists_transformationHom :
    ∃ h : Family.Hom transformationSource.{u}
        ((transformationTarget g).pull cylinderStart.ι),
      h.totalMap ≫ (transformationTarget g).pullMap _ ≫ spaceFamily.pullMap (fst _ _ ≫ g) =
        spaceFamily.pullMap (cylinderStart.ι ≫ fst _ _) ≫ f := by
  let l : transformationSource.{u}.total ⟶ (transformationTarget g).total :=
    spaceFamily.pullLift (fst _ _ ≫ g) (transformationSource.proj ≫ cylinderStart.ι)
      (spaceFamily.pullMap _ ≫ f)
      (by rw [Category.assoc, hf, Family.pullMap_proj_assoc]; rfl)
  refine ⟨Family.Hom.ofTotalMap ((transformationTarget g).pullLift _ transformationSource.proj l
    (Family.pullLift_proj _ _ _ _ _)) (Family.pullLift_proj _ _ _ _ _), ?_⟩
  rw [Family.Hom.totalMap_ofTotalMap, Family.pullLift_pullMap_assoc, Family.pullLift_pullMap]

variable {g} (h : Family.Hom transformationSource.{u}
  ((transformationTarget g).pull cylinderStart.ι))

/-- The members of the cylinder are small. -/
theorem small_cylinder_fibre {d : SimplexCategoryᵒᵖ}
    (t : (leftUniverse.{u} ⊗ (Δ[1] : SSet.{u + 1})).obj d) :
    Small.{u} ((Family.cylinder h).Fibre t) := by
  let S := fun (p : Σ d' : SimplexCategoryᵒᵖ, {θ : d ⟶ d' //
      (leftUniverse.{u} ⊗ (Δ[1] : SSet.{u + 1})).map θ t ∈ cylinderStart.{u}.obj d'}) =>
    (((leftUniverse.{u} ⊗ (Δ[1] : SSet.{u + 1})).map p.2.1 t).1).1.Fibre (tautSimplex p.1)
  let F : (Family.cylinder h).Fibre t →
      ((fst _ _ ≫ g).app d t).1.Fibre (tautSimplex d) × (∀ p, S p) := fun v =>
    (v.top.down, fun p => (v.base p.2.1 ⟨_, p.2.2⟩ rfl).down)
  refine small_of_injective (f := F) fun v v' hv => CylinderFibre.ext
    (ULift.ext _ _ (congrArg Prod.fst hv)) (funext fun d' => funext fun θ => funext fun w =>
      funext fun hw => ULift.ext _ _ ?_)
  obtain ⟨w, hw'⟩ := w
  change _ = w at hw
  subst hw
  exact congrFun (congrArg Prod.snd hv) ⟨d', θ, hw'⟩

open Classical in
/-- The labels of the cylinder: the members of the family at the start, those of its image at the
end. -/
def transformationLabelling : SmallLabelling (Family.cylinder h) := fun d t =>
  if ht : t ∈ cylinderStart.{u}.obj d then
    ⟨t.1.1.Fibre (tautSimplex d),
      Equiv.ulift.symm.trans ((cylinderZeroIso h).equiv ⟨t, ht⟩).symm⟩
  else if ht' :
      stdSimplex.asOrderHom ((snd leftUniverse.{u} (Δ[1] : SSet.{u + 1})).app d t) 0 ≠ 0 then
    ⟨((fst _ _ ≫ g).app d t).1.Fibre (tautSimplex d),
      Equiv.ulift.symm.trans (Equiv.ofBijective _ (cylinderTargetBijective h t ht')).symm⟩
  else
    haveI := small_cylinder_fibre h t
    ⟨Shrink.{u} ((Family.cylinder h).Fibre t), (equivShrink _).symm⟩

variable {h}

/-- At the start the labels of a member are its member of the source. -/
theorem transformationLabelling_start {d : SimplexCategoryᵒᵖ}
    (x : (Family.cylinder h).total.obj d) (hx : x ∈ (cylinderZero h).obj d) :
    HEq ((transformationLabelling h d x.1).2.symm x.2)
      ((cylinderBase h).app d ⟨x, hx⟩).2.down := by
  obtain ⟨t, v⟩ := x
  have ht : t ∈ cylinderStart.{u}.obj d := hx
  have e : transformationLabelling h d t = ⟨t.1.1.Fibre (tautSimplex d),
      Equiv.ulift.symm.trans ((cylinderZeroIso h).equiv ⟨t, ht⟩).symm⟩ := by
    rw [transformationLabelling, dif_pos ht]
  change HEq ((transformationLabelling h d t).2.symm v) _
  rw [e]
  refine heq_of_eq (congrArg ULift.down (congrArg ((cylinderZeroIso h).equiv ⟨t, ht⟩) ?_))
  exact ((Family.cylinder h).transport_self rfl v).symm

/-- At the end the labels of a member are its member of the target. -/
theorem transformationLabelling_end {d : SimplexCategoryᵒᵖ}
    (x : (Family.cylinder h).total.obj d)
    (hx : stdSimplex.asOrderHom ((snd leftUniverse.{u} (Δ[1] : SSet.{u + 1})).app d x.1) 0 ≠ 0) :
    HEq ((transformationLabelling h d x.1).2.symm x.2) x.2.top.down := by
  obtain ⟨t, v⟩ := x
  have ht : t ∉ cylinderStart.{u}.obj d := fun ht => hx (ht 0)
  have e : transformationLabelling h d t = ⟨((fst _ _ ≫ g).app d t).1.Fibre (tautSimplex d),
      Equiv.ulift.symm.trans (Equiv.ofBijective _ (cylinderTargetBijective h t hx)).symm⟩ := by
    rw [transformationLabelling, dif_neg ht, dif_pos hx]
  change HEq ((transformationLabelling h d t).2.symm v) _
  rw [e]
  exact HEq.rfl

include hf in
/-- **A map of the tautological family over an endomorphism of the universe gives a transformation
from the identity to it**, along which each member moves to its image. -/
theorem exists_transformation :
    ∃ T : leftUniverse.{u} ⊗ Δ[1] ⟶ leftUniverse.{u}, ι₀ ≫ T = 𝟙 _ ∧ ι₁ ≫ T = g ∧
      ∀ t : spaceFamily.{u}.total _⦋0⦌, ∃ l : (Δ[1] : SSet.{u + 1}) ⟶ spaceFamily.{u}.total,
        l ≫ spaceFamily.proj = lift (SSet.const (spaceFamily.proj.app _ t)) (𝟙 _) ≫ T ∧
        l.app _ (stdSimplex.obj₀Equiv.symm 0) = t ∧
        l.app _ (stdSimplex.obj₀Equiv.symm 1) = f.app _ t := by
  obtain ⟨h, hh⟩ := exists_transformationHom g hf
  have hU : spaceFamily.{u}.IsLeft := leftFibrations_universalFamily
  have hC : (Family.cylinder h).IsLeft := (hU.pull _).cylinder (hU.pull _) h
  let P := transformationLabelling h
  let T := classifyLabelled (Family.cylinder h) P hC
  let j : leftUniverse.{u} ⟶ (cylinderStart.{u} : SSet.{u + 1}) :=
    Subcomplex.lift ι₀ (by rintro d _ ⟨w, rfl⟩; exact fun _ => rfl)
  let ψ₀ : Family.Iso spaceFamily.{u} ((Family.cylinder h).pull ι₀) :=
    (cylinderZeroIso h).symm.pull j
  have hend : ∀ {d} (w : leftUniverse.{u}.obj d),
      stdSimplex.asOrderHom ((snd leftUniverse.{u} (Δ[1] : SSet.{u + 1})).app d (ι₁.app d w)) 0 ≠
        0 := fun w => show (1 : Fin 2) ≠ 0 from Fin.zero_ne_one.symm
  let φ₁ : Family.Iso ((Family.cylinder h).pull ι₁) (spaceFamily.{u}.pull g) :=
    { equiv := fun {d} w => Equiv.ofBijective _
        (cylinderTargetBijective h (ι₁.app d w) (hend w))
      equiv_act := fun θ hw v => (cylinderToTarget h).app_act θ
        ((NatTrans.naturality_apply ι₁ θ _).symm.trans (congrArg (ι₁.app _) hw)) v }
  have hT₀ : ι₀ ≫ T = 𝟙 _ := by
    refine (comp_classifyLabelled _ P hC ι₀).trans ((classifyLabelled_congr _ _ ψ₀
      universalLabelling (fun d w => dif_pos fun _ => rfl) _ hU).trans ?_)
    exact classifyLabelled_universalFamily
  have hT₁ : ι₁ ≫ T = g := by
    refine (comp_classifyLabelled _ P hC ι₁).trans ((classifyLabelled_congr _ _ φ₁.symm
      (fun d w => universalLabelling d (g.app d w))
      (fun d w => (dif_neg fun hw => hend w (hw 0)).trans (dif_pos (hend w))) _
        (hU.pull g)).trans ?_)
    rw [← comp_classifyLabelled _ universalLabelling hU g, classifyLabelled_universalFamily,
      Category.comp_id]
  refine ⟨T, hT₀, hT₁, fun t => ?_⟩
  let π₁ : (Δ[1] : SSet.{u + 1}) ⟶ leftUniverse.{u} ⊗ Δ[1] :=
    lift (SSet.const (spaceFamily.proj.app _ t)) (𝟙 _)
  let a : (Δ[1] : SSet.{u + 1}) ⟶ (transformationTarget g).total :=
    spaceFamily.pullLift (fst _ _ ≫ g) π₁ (SSet.const (f.app _ t)) (by
      rw [const_comp, ← Category.assoc, lift_fst, const_comp]
      exact congrArg (fun φ : _ ⟶ leftUniverse.{u} => SSet.const (φ.app _ t)) hf)
  let b : (cylinderStart.{u}.preimage π₁ : SSet.{u + 1}) ⟶ transformationSource.{u}.total :=
    spaceFamily.pullLift (cylinderStart.ι ≫ fst _ _) (cylinderStart.fromPreimage π₁)
      (SSet.const t) (by
        rw [const_comp, Subcomplex.fromPreimage_ι_assoc, lift_fst, comp_const])
  obtain ⟨φ, hφ, hφa, hφb⟩ := exists_cylinderMap h π₁ a (Family.pullLift_proj _ _ _ _ _) b
    (by rw [Family.pullLift_proj_assoc, Subcomplex.fromPreimage_ι]) (by
      apply spaceFamily.pull_hom_ext
      · rw [Category.assoc, Category.assoc, Category.assoc, Family.pullLift_proj]
        exact Subcomplex.fromPreimage_ι _ _
      · rw [Category.assoc, Category.assoc, Category.assoc, hh, Family.pullLift_pullMap,
          Family.pullLift_pullMap_assoc, const_comp, comp_const])
  let φ' : SSet.uliftFunctor.{u + 1, u}.obj (Δ[1] : SSet.{u}) ⟶
      leftUniverse.{u} ⊗ (Δ[1] : SSet.{u + 1}) := (uliftStdSimplexIso ⦋1⦌).hom ≫ π₁
  obtain ⟨l', hl', hm⟩ := exists_lift_classifyLabelled (Family.cylinder h) P hC φ'
    ((uliftStdSimplexIso ⦋1⦌).hom ≫ φ) (by rw [Category.assoc, hφ])
  let l : (Δ[1] : SSet.{u + 1}) ⟶ spaceFamily.{u}.total := (uliftStdSimplexIso ⦋1⦌).inv ≫ l'
  have hl : l ≫ spaceFamily.proj = π₁ ≫ T := by
    rw [Category.assoc, hl', Category.assoc, Iso.inv_hom_id_assoc]
  have hmem : ∀ i : Fin 2, HEq (l.app _ (stdSimplex.obj₀Equiv.symm i)).2.down
      ((P _ (φ.app _ (stdSimplex.obj₀Equiv.symm i)).1).2.symm
        (φ.app _ (stdSimplex.obj₀Equiv.symm i)).2) := fun i => by
    let z : (Δ[1] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
    have hz : (φ.app _ z).1 = π₁.app _ z :=
      congrArg (fun ψ : (Δ[1] : SSet.{u + 1}) ⟶ leftUniverse.{u} ⊗ Δ[1] => ψ.app _ z) hφ
    let k := ((uliftStdSimplexIso ⦋1⦌).inv.app _ z).down
    refine (hm k ((P _ _).2.symm ((Family.cylinder h).ofTotal (φ.app _ z) hz)) ?_).trans ?_
    · exact ((Family.cylinder h).mk_transport hz _).symm.trans (congrArg
        (fun v => (⟨π₁.app _ z, v⟩ : (Family.cylinder h).total.obj (op ⦋0⦌)))
          ((P _ _).2.apply_symm_apply _).symm)
    · have key : ∀ (x : (Family.cylinder h).total.obj (op ⦋0⦌)) c (hc : x.1 = c),
          HEq ((P _ c).2.symm ((Family.cylinder h).ofTotal x hc)) ((P _ x.1).2.symm x.2) := by
        rintro x _ rfl
        rw [ofTotal, transport_self]
      exact key _ _ hz
  refine ⟨l, hl, ?_, ?_⟩
  · let z : (Δ[1] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have hk : z ∈ (cylinderStart.{u}.preimage π₁).obj (op ⦋0⦌) := fun _ => rfl
    have hx : φ.app _ z ∈ (cylinderZero h).obj (op ⦋0⦌) := by
      change (φ ≫ (Family.cylinder h).proj).app _ z ∈ cylinderStart.{u}.obj _
      rw [hφ]
      exact hk
    refine universalFamily_total_eq_iff.2 ⟨?_, ?_⟩
    · refine (congrArg (fun ψ : (Δ[1] : SSet.{u + 1}) ⟶ leftUniverse.{u} => ψ.app _ z) hl).trans ?_
      refine (congrArg (T.app _) (Prod.ext ?_ ?_)).trans
        (congrArg (fun ψ : leftUniverse.{u} ⟶ leftUniverse.{u} =>
          ψ.app _ (spaceFamily.proj.app _ t)) hT₀)
      · exact InfinityCat.const_app_vertex (spaceFamily.proj.app _ t) z
      · exact out.stdSimplex_ext fun _ => rfl
    · refine ((hmem 0).trans (transformationLabelling_start (φ.app _ z) hx)).trans ?_
      rw [hφb z hk hx]
      refine (universalFamily_total_eq_iff.1 ((congrArg (fun ψ => ψ.app _ ⟨z, hk⟩)
        (spaceFamily.pullLift_pullMap (cylinderStart.ι ≫ fst _ _)
          (cylinderStart.fromPreimage π₁) (SSet.const t) _)).trans
            (InfinityCat.const_app_vertex _ _))).2
  · let z : (Δ[1] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
    have hx : stdSimplex.asOrderHom
        ((snd leftUniverse.{u} (Δ[1] : SSet.{u + 1})).app _ (φ.app _ z).1) 0 ≠ 0 := by
      change stdSimplex.asOrderHom ((φ ≫ (Family.cylinder h).proj ≫ snd _ _).app _ z) 0 ≠ 0
      rw [reassoc_of% hφ, lift_snd]
      exact Fin.zero_ne_one.symm
    refine universalFamily_total_eq_iff.2 ⟨?_, ?_⟩
    · refine (congrArg (fun ψ : (Δ[1] : SSet.{u + 1}) ⟶ leftUniverse.{u} => ψ.app _ z) hl).trans ?_
      refine (congrArg (T.app _) (Prod.ext ?_ ?_)).trans
        ((congrArg (fun ψ : leftUniverse.{u} ⟶ leftUniverse.{u} =>
          ψ.app _ (spaceFamily.proj.app _ t)) hT₁).trans
            (congrArg (fun ψ : _ ⟶ leftUniverse.{u} => ψ.app _ t) hf).symm)
      · exact InfinityCat.const_app_vertex (spaceFamily.proj.app _ t) z
      · exact out.stdSimplex_ext fun _ => rfl
    · refine ((hmem 1).trans (transformationLabelling_end (φ.app _ z) hx)).trans ?_
      refine (universalFamily_total_eq_iff.1 (((congrArg (fun ψ => ψ.app _ z) hφa).trans rfl :
        (cylinderToTarget h).totalMap.app _ (φ.app _ z) = a.app _ z) |>
          congrArg ((spaceFamily.pullMap (fst _ _ ≫ g)).app _))).2.trans ?_
      exact (universalFamily_total_eq_iff.1 ((congrArg (fun ψ => ψ.app _ z)
        (spaceFamily.pullLift_pullMap (fst _ _ ≫ g) π₁ (SSet.const (f.app _ t)) _)).trans
          (InfinityCat.const_app_vertex _ _))).2

end FoundationalLemmas.SigmaInfinity
