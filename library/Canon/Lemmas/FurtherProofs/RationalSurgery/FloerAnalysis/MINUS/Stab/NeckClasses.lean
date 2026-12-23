/-
The classes of the images of old discs on the model of a long neck.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.WindingMap
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckCollapse
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.ModelGradings

/-!
# Classes on a long neck

An old disc with the crossing of the torus added and carried by `Θ` is a disc of the model.
After the collapse of the model it is the squashed old disc with the centre added, so at the
points outside `‖ζ‖ ≤ 2` it has the multiplicities of the old one.  So the two classes
correspond up to the constant by which classes of the model differ from old ones: they have
equal indices and equal multiplicities at the basepoints.

## Main definitions

* `FloerAnalysis.Stab.neckImage`: the disc of the model of an old disc.

## Main results

* `FloerAnalysis.Stab.IsNeckModel.isWhitneyDisk_neckImage`: it joins corresponding generators.
* `FloerAnalysis.Stab.IsNeckModel.index_and_multiplicity_neckImage`: its index and its
  multiplicities at the basepoints.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery

section Image

variable {X : Type*} [TopologicalSpace X] [Nonempty X] {Y : Type*} [TopologicalSpace Y] {d : ℕ}

omit [Nonempty X] in
/-- The piece of the surface in the disjoint union is all of it. -/
theorem mem_sumOld_source [Nonempty X] (x : X) : x ∈ (sumOld X).source := by
  rw [sumOld, IsOpenEmbedding.toOpenPartialHomeomorph_source]
  exact mem_univ x

/-- An old disc with the crossing of the torus added, as a disc of the disjoint union. -/
@[reducible] def crossDisc (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d)) :
    C(closedBall (0 : ℂ) 1, SymmetricProductSpace (X ⊕ AngleTorus) (d + 1)) :=
  glueDisk (sumOld X) (Sum.inr (AngleTorus.mk 1 1)) v

/-- The values of the disc of the disjoint union. -/
theorem crossDisc_apply (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d))
    (z : closedBall (0 : ℂ) 1) : crossDisc v z = sumTuple (v z) (AngleTorus.mk 1 1) :=
  glueDisk_apply (fun _ _ _ => mem_sumOld_source _) z

open Classical in
/-- An old disc with the crossing of the torus added, carried by a map defined near its values;
it is constant with no significance when a value is outside the domain of the map. -/
def neckImage (Θ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1)) Y)
    (v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d)) : C(closedBall (0 : ℂ) 1, Y) :=
  if h : ∀ z, crossDisc v z ∈ Θ.source then
    ⟨fun z => Θ (crossDisc v z), Θ.continuousOn.comp_continuous (crossDisc v).continuous h⟩
  else ContinuousMap.const _ (Θ (crossDisc v ⟨0, mem_closedBall_self zero_le_one⟩))

variable {Θ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1)) Y}
  {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d)}

/-- The values of the disc of the model. -/
theorem neckImage_apply (hv : ∀ z, sumTuple (v z) (AngleTorus.mk 1 1) ∈ Θ.source)
    (z : closedBall (0 : ℂ) 1) : neckImage Θ v z = Θ (sumTuple (v z) (AngleTorus.mk 1 1)) := by
  rw [neckImage, dif_pos fun z => by rw [crossDisc_apply]; exact hv z]
  exact congrArg Θ (crossDisc_apply v z)

end Image

variable {D : PointedDiagram}

/-- A tuple of a torus with a point of a circle is in the torus of the disjoint union. -/
theorem mem_torus_sumCurves {γ : Fin D.d → Circle → D.Surface}
    {δ : Circle → AngleTorus} {x : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ torus (range ∘ γ)) {e : AngleTorus} (he : e ∈ range δ) :
    sumTuple x e ∈ torus (sumCurves D γ δ) := by
  rw [show sumCurves D γ δ = Fin.cons (Sum.inr '' range δ)
    fun i => sumOld D.Surface '' (range ∘ γ) i from rfl, torus_cons]
  exact ⟨(x, Sum.inr e), ⟨hx, mem_image_of_mem _ he⟩, rfl⟩

variable {A : AnalyticData D} {J : MinusContinuation.DiagramPath D} {S : StabSetup D A J}
  {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {t : ℝ}
  {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {β : ℂ → ℝ} {A' : AnalyticData (modelDiagram D c hc hdis)}
  {J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hM : IsNeckModel S B K χ O t c hc hdis β A' J' Θ)

include hM

variable {v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hv : ∀ z, sumTuple (v z) (AngleTorus.mk 1 1) ∈ Θ.source) {x y : D.Generator}
  (hW : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 v)

include hv hW

/-- **It joins the corresponding generators.** -/
theorem IsNeckModel.isWhitneyDisk_neckImage :
    IsWhitneyDisk (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1 (neckImage Θ v) := by
  refine ⟨fun z hz => (neckImage_apply hv z).trans ?_, fun z hz => (neckImage_apply hv z).trans ?_,
    fun z hz hre => ?_, fun z hz hre => ?_⟩
  · rw [hW.1 z hz]
    exact hM.map_generator x
  · rw [hW.2.1 z hz]
    exact hM.map_generator y
  · exact Eq.mpr (congrArg (· ∈ _) (neckImage_apply hv z))
      ((hM.lower_iff _ (hv z)).2 (mem_torus_sumCurves (hW.2.2.1 z hz hre) ⟨1, rfl⟩))
  · exact Eq.mpr (congrArg (· ∈ _) (neckImage_apply hv z))
      ((hM.upper_iff _ (hv z)).2 (mem_torus_sumCurves (hW.2.2.2 z hz hre) ⟨1, rfl⟩))

/-- **The multiplicities outside `‖ζ‖ ≤ 2`** are those of the old disc. -/
theorem IsNeckModel.domain_neckImage_oldMap {f : D.Surface → ℤ}
    (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper)
      (Quot.mk _ ⟨v, hW⟩ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1) f) {g : ModelSurface c → ℤ}
    (hg : FloerAnalysis.IsDomain (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper)
      (Quot.mk _ ⟨neckImage Θ v, hM.isWhitneyDisk_neckImage hv hW⟩ :
        WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper))
          (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1) g)
    {q : D.Surface} (hq : q ∉ (S.coord.coord 0).symm '' closedBall 0 2)
    (hqc : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
    g (oldMap c q) = f q := by
  have hl := hM.four_mul_le_one
  have hqs : q ∉ (c.coord 0).source := fun hs => by
    obtain ⟨hs₀, hlt⟩ := (hM.shrunk.mem_source q).1 hs
    exact hq ⟨_, mem_closedBall_zero_iff.2 (by linarith), (S.coord.coord 0).left_inv hs₀⟩
  obtain ⟨hqo, hqoff⟩ := oldMap_mem_offCurves_model (hc := hc) (hdis := hdis) hqs hqc
  obtain ⟨hqa, hqb⟩ := notMem_of_mem_offCurves hqc
  obtain ⟨hqa', hqb'⟩ := notMem_of_mem_offCurves hqoff
  have hwf := (CLS.hasClassMultiplicity_iff_hasWindingAt hqa hqb hW).1 ((hf q hqc _).2 rfl)
  have hwg := (CLS.hasClassMultiplicity_iff_hasWindingAt (S :=
      (modelDiagram D c hc hdis).Surface) hqa' hqb'
    (hM.isWhitneyDisk_neckImage hv hW)).1 ((hg _ hqoff _).2 rfl)
  have hqp : q ≠ S.coord.point 0 := fun h => hq ⟨0, mem_closedBall_self zero_le_two, by
    rw [h, ← S.coord.coord_point 0, (S.coord.coord 0).left_inv (S.coord.point_mem 0)]⟩
  have hKn : ((S.coord.coord 0).symm '' closedBall 0 2)ᶜ ∈ 𝓝 q :=
    (isClosed_disc S.target (by norm_num)).isOpen_compl.mem_nhds hq
  have hbd : ∀ {X : Type} [TopologicalSpace X] {d : ℕ} {a b : Fin d → Set X}
      {x y : SymmetricProductSpace X d} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace X d)}
      {p : X}, (∀ i, p ∉ a i) → (∀ i, p ∉ b i) → IsWhitneyDisk (torus a) (torus b) x y u →
      ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → p ∉ points (u z) := by
    intro X _ d a b x y u p ha hb hu z hz
    rcases le_total 0 (z : ℂ).re with hre | hre
    exacts [notMem_points_of_mem_torus ha (hu.2.2.1 z hz hre),
      notMem_points_of_mem_torus hb (hu.2.2.2 z hz hre)]
  -- the collapse of the model
  let F : C(SymmetricProductSpace (ModelSurface c) (D.d + 1),
      SymmetricProductSpace D.Surface (D.d + 1)) :=
    ⟨SymmetricProductSpace.map (modelCollapse c S.coord), continuousOn_univ.1
      ((continuousOn_map isOpen_univ
        (continuous_modelCollapse hM.shrunk hl).continuousOn).mono fun _ _ _ _ => mem_univ _)⟩
  -- the squashed surface with the centre added
  let F' : C(SymmetricProductSpace D.Surface D.d,
      SymmetricProductSpace D.Surface (D.d + 1)) :=
    ⟨fun x => appendPoint (SymmetricProductSpace.map (squashDisc S.coord) x, S.coord.point 0),
      continuous_appendPoint.comp ((continuousOn_univ.1 ((continuousOn_map isOpen_univ
        (continuous_squashDisc S.target).continuousOn).mono fun _ _ _ _ => mem_univ _)).prodMk
        continuous_const)⟩
  have h₁ := hasWindingAt_comp (F := F) (f := modelCollapse c S.coord) (R := 0)
    (fun s => by simp [F, points_map]) (Multiset.notMem_zero q)
    (fun a => modelCollapse_eq_iff hM.shrunk hl hq)
    (continuous_modelCollapse hM.shrunk hl).continuousAt (by
      filter_upwards [((oldMap c).isOpen_image_of_subset_source
        ((oldMap c).open_source.inter (isClosed_disc S.target (by norm_num)).isOpen_compl)
        inter_subset_left).mem_nhds ⟨q, ⟨hqo, hq⟩, rfl⟩] with a ⟨p, ⟨hp, hpK⟩, hpa⟩
      rw [← hpa, modelCollapse_oldMap hp, (squashDisc_eq_iff hpK).2 rfl, chartAt_oldMap c hqo,
        OpenPartialHomeomorph.trans_apply, (oldMap c).left_inv hp])
    (hbd hqa' hqb' (hM.isWhitneyDisk_neckImage hv hW)) hwg
  have h₂ := hasWindingAt_comp (F := F') (f := squashDisc S.coord) (R := {S.coord.point 0})
    (fun s => by simp [F', points_appendPoint, points_map]) (by simpa using hqp)
    (fun a => squashDisc_eq_iff hq) (continuous_squashDisc S.target).continuousAt (by
      filter_upwards [hKn] with a ha
      rw [(squashDisc_eq_iff ha).2 rfl])
    (hbd hqa hqb hW) hwf
  have heq : F.comp (neckImage Θ v) = F'.comp v := by
    ext1 z
    rw [ContinuousMap.comp_apply, neckImage_apply hv]
    refine SymmetricProductSpace.ext ?_
    show points (SymmetricProductSpace.map _ (Θ _)) = points (appendPoint _)
    rw [hM.map_modelCollapse (hv z), points_appendPoint, points_map, points_map, sumTuple,
      points_gluePoint, Multiset.map_cons, Multiset.map_map]
    rfl
  exact (heq ▸ h₁).unique h₂

/-- **The old class up to a constant.**  The two classes have equal indices and equal
multiplicities at the basepoints. -/
theorem IsNeckModel.index_and_multiplicity_neckImage {μ ν : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper)
      (Quot.mk _ ⟨v, hW⟩ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1) μ)
    (hν : IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper)
      (Quot.mk _ ⟨neckImage Θ v, hM.isWhitneyDisk_neckImage hv hW⟩ :
        WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper))
          (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1) ν) :
    ν = μ ∧ ∀ i n, (IsClassMultiplicity (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper)
      (oldMap c (D.w i))
      (Quot.mk _ ⟨neckImage Θ v, hM.isWhitneyDisk_neckImage hv hW⟩ :
        WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
          (torus (range ∘ (modelDiagram D c hc hdis).upper))
          (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1) n ↔
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i)
        (Quot.mk _ ⟨v, hW⟩ : WhitneyClass (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1) n) := by
  obtain ⟨f, hf⟩ := exists_isDomain (Quot.mk _ ⟨v, hW⟩ :
    WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
  obtain ⟨g, hg⟩ := exists_isDomain (Quot.mk _ ⟨neckImage Θ v, hM.isWhitneyDisk_neckImage hv hW⟩ :
    WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
      (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (modelGenerator hc hdis x).1 (modelGenerator hc hdis y).1)
  obtain ⟨φ, f₀, n₀, hf₀, hold, hnew⟩ := exists_class_of_model hg
  obtain ⟨-, -, hwsrc⟩ := notMem_coord_source D c hdis
  have hwoff : ∀ i, D.w i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun i => D.w_notMem i
  have hwK : ∀ i, D.w i ∉ (S.coord.coord 0).symm '' closedBall 0 2 := fun i =>
    notMem_disc S.target (by norm_num) fun h =>
      Set.disjoint_left.1 S.disjoint h (Or.inr ⟨i, rfl⟩)
  have hcl := fun i => (D.isClosed_circles i).1
  have hcu := fun i => (D.isClosed_circles i).2
  have hout : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      q ∉ (S.coord.coord 0).symm '' closedBall 0 2 → f q = f₀ q + n₀ := fun q hq hqK => by
    have hqs : q ∉ (c.coord 0).source := fun hs => by
      obtain ⟨hs₀, hlt⟩ := (hM.shrunk.mem_source q).1 hs
      exact hqK ⟨_, mem_closedBall_zero_iff.2 (by linarith [hM.four_mul_le_one]),
        (S.coord.coord 0).left_inv hs₀⟩
    rw [← hM.domain_neckImage_oldMap hv hW hf hg hqK hq]
    exact hold q (oldMap_mem_offCurves_model (hc := hc) (hdis := hdis) hqs hq).1 hq
  have hall : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f q = f₀ q + n₀ := by
    intro q hq
    by_cases hqK : q ∈ (S.coord.coord 0).symm '' closedBall 0 2
    · obtain ⟨ζ, hζ, rfl⟩ := hqK
      have hqR := S.source_subset ((S.coord.coord 0).map_target
        (S.target.symm ▸ closedBall_subset_ball (by norm_num) hζ))
      rw [hf.eq_of_mem_connectedComponentIn hcl hcu (hwoff _) hqR,
        hf₀.eq_of_mem_connectedComponentIn hcl hcu (hwoff _) hqR]
      exact hout _ (hwoff _) (hwK _)
    · exact hout q hq hqK
  refine ⟨?_, fun i n => ?_⟩
  · obtain ⟨μ₀, hμ₀, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
      D.isCurveFamily_lower D.isCurveFamily_upper D.crosses φ
    obtain ⟨ψ, g₀, hg₀, hold₀, hnew₀⟩ := exists_class_model (hc := hc) (hdis := hdis) hf₀
    obtain ⟨ν₀, hν₀, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
      (modelDiagram D c hc hdis).isCurveFamily_lower
      (modelDiagram D c hc hdis).isCurveFamily_upper (modelDiagram D c hc hdis).crosses ψ
    have h₁ : ν₀ = μ₀ := maslovIndex_model_eq x y φ ψ f₀ g₀ μ₀ ν₀ hold₀ hnew₀ hf₀ hg₀ hμ₀ hν₀
    have h₂ : μ = μ₀ + 2 * n₀ * D.k :=
      D.isMaslovIndex_eq_add (μ := μ₀) (μ' := μ) hμ₀ hμ hf₀ hf hall
    have h₃ : ν = ν₀ + 2 * n₀ * D.k :=
      (modelDiagram D c hc hdis).isMaslovIndex_eq_add (μ := ν₀) (μ' := ν) hν₀ hν hg₀ hg
        (eqOn_model_of_translate (hc := hc) (hdis := hdis) hold₀ hnew₀ hold hnew)
    omega
  · obtain ⟨hwo, hwo'⟩ := oldMap_mem_offCurves_model (hc := hc) (hdis := hdis) (hwsrc i) (hwoff i)
    rw [hf _ (hwoff i) n, ← hM.domain_neckImage_oldMap hv hW hf hg (hwK i) (hwoff i)]
    exact hg _ hwo' n

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
