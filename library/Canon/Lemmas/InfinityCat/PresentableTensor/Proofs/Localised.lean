import Canon.InfinityCat.CocontinuousFunctors
import Canon.Lemmas.InfinityCat.Multilinear.Basic
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.PresentableTensor.Presented
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows

/-!
# Presentations from localisations

Let `y : J ⟶ P` be free and let `L : P ⟶ C` be a colimit preserving map along which restriction
identifies, for cocomplete targets, the colimit preserving maps out of `C` with those out of `P`
that invert a class `S` of edges.  Then `y ≫ L` is presented by `y` and `S`.  An equivalence
`C ⟶ C'` carries presentations of `C` to presentations of `C'`.

See more: Lurie, *Higher topos theory*, Theorem 5.1.5.6 and Proposition 5.5.4.20.

## Main results

* `InfinityCat.isPresentedBy_of_localisation`: the presentation.
* `InfinityCat.IsEquivalence.restrictsToEquivalence_cocontinuousMaps`,
  `InfinityCat.IsPresentedBy.comp_isEquivalence`: transport along equivalences.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open CobordismGeneral.Localisation
open InfinityCat.LocalizationExistence (InvertsEdges)

noncomputable section

namespace InfinityCat

variable {C C' E J P : SSet.{u}}

/-- The colimit preserving maps that invert the edges in `S`. -/
def invertingCocontinuousMaps (S : P _⦋1⦌ → Prop) (E : SSet.{u}) :
    Set (((ihom P).obj E) _⦋0⦌) :=
  {v | v ∈ cocontinuousMaps.{w} P E ∧ InvertsEdges S (homOfVertex v)}

variable [Quasicategory P]

omit [Quasicategory P] in
/-- Part of a class determined on `J` is determined on `J`. -/
theorem IsDeterminedOn.mono [Quasicategory E] {y : J ⟶ P}
    {A B : Set (((ihom P).obj E) _⦋0⦌)} (hB : IsDeterminedOn y B) (hAB : A ⊆ B)
    (hA : ∀ a b, ((ihom P).obj E).VertexIso a b → a ∈ A → b ∈ A) : IsDeterminedOn y A := by
  let A' : SSet.{u} := (fullSubcomplex _ A : SSet.{u})
  let B' : SSet.{u} := (fullSubcomplex _ B : SSet.{u})
  let j : A' ⟶ B' := Subcomplex.lift (fullSubcomplex _ A).ι
    (range_le_fullSubcomplex _ fun a => hAB ((vertex_mem_fullSubcomplex_iff _).1 a.2))
  let Q : Set (B' _⦋0⦌) := {b | b.1 ∈ A}
  let r : A' ⟶ (fullSubcomplex B' Q : SSet.{u}) :=
    Subcomplex.lift j (range_le_fullSubcomplex _ fun a => (vertex_mem_fullSubcomplex_iff _).1 a.2)
  let k : (fullSubcomplex B' Q : SSet.{u}) ⟶ A' :=
    Subcomplex.lift ((fullSubcomplex B' Q).ι ≫ (fullSubcomplex _ B).ι)
      (range_le_fullSubcomplex _ fun b => (vertex_mem_fullSubcomplex_iff (X := B') _).1 b.2)
  have hj : j ≫ (fullSubcomplex _ B).ι = (fullSubcomplex _ A).ι := Subcomplex.lift_ι _ _
  have hr : r ≫ (fullSubcomplex B' Q).ι = j := Subcomplex.lift_ι _ _
  have hk : k ≫ (fullSubcomplex _ A).ι = (fullSubcomplex B' Q).ι ≫ (fullSubcomplex _ B).ι :=
    Subcomplex.lift_ι _ _
  have : IsIso r := ⟨k, by
    rw [← cancel_mono (fullSubcomplex _ A).ι, Category.assoc, hk, ← Category.assoc, hr, hj,
      Category.id_comp], by
    rw [← cancel_mono (fullSubcomplex B' Q).ι, ← cancel_mono (fullSubcomplex _ B).ι,
      Category.assoc, Category.assoc, ← Category.assoc r, hr, hj, hk, Category.id_comp]⟩
  have hQ : ∀ a b, B'.VertexIso a b → a ∈ Q → b ∈ Q := fun a b hab ha =>
    hA _ _ (nonempty_hoIso_map (fullSubcomplex _ B).ι hab) ha
  have hj' : IsFullEmbedding j := (isFullEmbedding_of_lift hQ hr
    (isEquivalence_of_isIso r)).1
  have e : j ≫ restrictionOn y B = restrictionOn y A := by
    rw [restrictionOn, ← Category.assoc, hj]
    rfl
  rw [IsDeterminedOn, ← e]
  exact hj'.comp hB

/-- **Presentations from localisations.** -/
theorem isPresentedBy_of_localisation {y : J ⟶ P} (hy : IsGenerating.{w} y)
    (hext : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        ∀ f : J ⟶ E, ∃ F : P ⟶ E, PreservesSmallColimits.{w} F ∧ NatEquiv (y ≫ F) f)
    {L : P ⟶ C} {S : P _⦋1⦌ → Prop}
    (hL : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
        RestrictsToEquivalence L (cocontinuousMaps.{w} C E)
          (invertingCocontinuousMaps.{w} S E)) :
    IsPresentedBy.{w} (y ≫ L) y S := by
  have hclosed : ∀ (E : SSet.{u}) [Quasicategory E],
      (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) →
      ∀ a b, ((ihom P).obj E).VertexIso a b → a ∈ invertingCocontinuousMaps.{w} S E →
        b ∈ invertingCocontinuousMaps.{w} S E := fun E _ hE a b hab ha => by
    have e : NatEquiv (homOfVertex a) (homOfVertex b) := by
      rwa [natEquiv_iff_vertexIso, diagramVertex_homOfVertex_eq, diagramVertex_homOfVertex_eq]
    refine ⟨(preservesSmallColimits_iff (homOfVertex b)).2 fun K hK h x hh => ?_,
      invertsEdges_of_natEquiv e ha.2⟩
    exact (IsColimitCocone.comp_iff_of_areNaturallyEquivalent
      (areNaturallyEquivalent_of_natEquiv e) hh.1).1
        ((preservesSmallColimits_iff (homOfVertex a)).1 ha.1 K hK h x hh)
  refine ⟨fun E _ hE => ?_, hy, hext, fun E _ hE f => ⟨fun hf F hF hFf => ?_, fun hf => ?_⟩⟩
  · obtain ⟨R, hR, hRe⟩ := hL E hE
    have hdet : IsDeterminedOn y (invertingCocontinuousMaps.{w} S E) :=
      (hy E hE).mono (fun v hv => hv.1) (hclosed E hE)
    have e : R ≫ restrictionOn y (invertingCocontinuousMaps.{w} S E) =
        restrictionOn (y ≫ L) (cocontinuousMaps.{w} C E) := by
      rw [restrictionOn, restrictionOn, ← Category.assoc, hR, Category.assoc,
        MonoidalClosed.pre_map]
      rfl
    rw [IsDeterminedOn, ← e]
    exact hRe.isFullEmbedding.1.comp hdet
  · obtain ⟨R, hR, -⟩ := hL E hE
    obtain ⟨x, hx, hxf⟩ := mem_extendableMaps_iff.1 hf
    rw [SSet.homOfVertex_diagramVertex_eq, Category.assoc] at hxf
    let x' : (fullSubcomplex _ (cocontinuousMaps.{w} C E) : SSet.{u}) _⦋0⦌ :=
      ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩
    have hmem := (vertex_mem_fullSubcomplex_iff _).1 (R.app _ x').2
    have e : (R.app _ x').1 = ((pre L).app E).app _ x :=
      congrArg (fun φ : _ ⟶ (ihom P).obj E => φ.app _ x') hR
    rw [e] at hmem
    obtain ⟨hc, hi⟩ := hmem
    change PreservesSmallColimits.{w} (homOfVertex _) at hc
    rw [homOfVertex_pre] at hc hi
    exact invertsEdges_of_natEquiv (hy.natEquiv_of_comp hE hc hF
      (natEquiv_trans hxf (natEquiv_symm hFf))) hi
  · obtain ⟨F, hF, hFf⟩ := hext E hE f
    obtain ⟨R, hR, hRe⟩ := hL E hE
    obtain ⟨_, _, G, -, hG⟩ := hRe
    let v : (fullSubcomplex _ (invertingCocontinuousMaps.{w} S E) : SSet.{u}) _⦋0⦌ :=
      ⟨diagramVertex F, (vertex_mem_fullSubcomplex_iff _).2 ⟨by
        change PreservesSmallColimits.{w} (homOfVertex _)
        rwa [SSet.homOfVertex_diagramVertex_eq], by
        rw [SSet.homOfVertex_diagramVertex_eq]
        exact hf F hF hFf⟩⟩
    have hv : ((ihom P).obj E).VertexIso ((R.app _ (G.app _ v)).1) (diagramVertex F) :=
      nonempty_hoIso_map (fullSubcomplex _ (invertingCocontinuousMaps.{w} S E)).ι
        (vertexIso_app_of_areNaturallyEquivalent hG v)
    have e : (R.app _ (G.app _ v)).1 = ((pre L).app E).app _ (G.app _ v).1 :=
      congrArg (fun φ : _ ⟶ (ihom P).obj E => φ.app _ (G.app _ v)) hR
    rw [e, ← diagramVertex_homOfVertex_eq (((pre L).app E).app _ (G.app _ v).1),
      ← natEquiv_iff_vertexIso, homOfVertex_pre] at hv
    refine mem_extendableMaps_iff.2
      ⟨(G.app _ v).1, (vertex_mem_fullSubcomplex_iff _).1 (G.app _ v).2, ?_⟩
    rw [SSet.homOfVertex_diagramVertex_eq, Category.assoc]
    exact natEquiv_trans (natEquiv_comp_left y hv) hFf

/-- Restriction along an equivalence identifies the colimit preserving maps. -/
theorem IsEquivalence.restrictsToEquivalence_cocontinuousMaps [Quasicategory C']
    [Quasicategory C] [Quasicategory E] {e : C ⟶ C'} (he : IsEquivalence e) :
    RestrictsToEquivalence e (cocontinuousMaps.{w} C' E) (cocontinuousMaps.{w} C E) := by
  obtain ⟨_, _, g, h₁, h₂⟩ := id he
  have hg : IsEquivalence g := ⟨inferInstance, inferInstance, e, h₂.symm, h₁.symm⟩
  have hmem : ∀ {A B : SSet.{u}} [Quasicategory A] [Quasicategory B] {k : A ⟶ B},
      IsEquivalence k → ∀ v ∈ cocontinuousMaps.{w} B E,
        ((pre k).app E).app _ v ∈ cocontinuousMaps.{w} A E := fun hk v hv => by
    change PreservesSmallColimits.{w} (homOfVertex _)
    rw [homOfVertex_pre]
    exact PresentableObj.preservesSmallColimits_comp (IsEquivalence.preservesSmallColimits hk) hv
  let R : (fullSubcomplex _ (cocontinuousMaps.{w} C' E) : SSet.{u}) ⟶
      (fullSubcomplex _ (cocontinuousMaps.{w} C E) : SSet.{u}) :=
    Subcomplex.lift ((fullSubcomplex _ _).ι ≫ (pre e).app E)
      (range_le_fullSubcomplex _ fun v => hmem he _ ((vertex_mem_fullSubcomplex_iff _).1 v.2))
  let R' : (fullSubcomplex _ (cocontinuousMaps.{w} C E) : SSet.{u}) ⟶
      (fullSubcomplex _ (cocontinuousMaps.{w} C' E) : SSet.{u}) :=
    Subcomplex.lift ((fullSubcomplex _ _).ι ≫ (pre g).app E)
      (range_le_fullSubcomplex _ fun v => hmem hg _ ((vertex_mem_fullSubcomplex_iff _).1 v.2))
  have hR : R ≫ (fullSubcomplex _ _).ι = (fullSubcomplex _ _).ι ≫ (pre e).app E :=
    Subcomplex.lift_ι _ _
  have hR' : R' ≫ (fullSubcomplex _ _).ι = (fullSubcomplex _ _).ι ≫ (pre g).app E :=
    Subcomplex.lift_ι _ _
  refine ⟨R, hR, inferInstance, inferInstance, R', areNaturallyEquivalent_of_comp_ι ?_,
    areNaturallyEquivalent_of_comp_ι ?_⟩
  · rw [Category.id_comp, Category.assoc, hR', ← Category.assoc, hR, Category.assoc,
      ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    have h := natEquiv_pre (natEquiv_of_areNaturallyEquivalent h₂) E
    rw [MonoidalClosed.pre_id, NatTrans.id_app] at h
    have := areNaturallyEquivalent_of_natEquiv (natEquiv_symm (natEquiv_comp_left
      (fullSubcomplex _ (cocontinuousMaps.{w} C' E)).ι h))
    rwa [Category.comp_id] at this
  · rw [Category.id_comp, Category.assoc, hR, ← Category.assoc, hR', Category.assoc,
      ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    have h := natEquiv_pre (natEquiv_of_areNaturallyEquivalent h₁) E
    rw [MonoidalClosed.pre_id, NatTrans.id_app] at h
    have := areNaturallyEquivalent_of_natEquiv (natEquiv_symm (natEquiv_comp_left
      (fullSubcomplex _ (cocontinuousMaps.{w} C E)).ι h))
    rwa [Category.comp_id] at this

omit [Quasicategory P] in
/-- Restriction along an equivalence carries presentations to presentations. -/
theorem IsPresentedBy.comp_isEquivalence [Quasicategory C] [Quasicategory C'] {i : J ⟶ C}
    {y : J ⟶ P} {S : P _⦋1⦌ → Prop} (h : IsPresentedBy.{w} i y S) {e : C ⟶ C'}
    (he : IsEquivalence e) : IsPresentedBy.{w} (i ≫ e) y S := by
  have key : ∀ (E : SSet.{u}) [Quasicategory E], ∃ R :
      (fullSubcomplex _ (cocontinuousMaps.{w} C' E) : SSet.{u}) ⟶
        (fullSubcomplex _ (cocontinuousMaps.{w} C E) : SSet.{u}),
      R ≫ restrictionOn i (cocontinuousMaps.{w} C E) =
        restrictionOn (i ≫ e) (cocontinuousMaps.{w} C' E) ∧ IsEquivalence R := fun E _ => by
    obtain ⟨R, hR, hRe⟩ := he.restrictsToEquivalence_cocontinuousMaps.{w} (E := E)
    refine ⟨R, ?_, hRe⟩
    rw [restrictionOn, restrictionOn, ← Category.assoc, hR, Category.assoc,
      MonoidalClosed.pre_map]
    rfl
  refine ⟨fun E _ hE => ?_, h.free, h.extends_, fun E _ hE f => ?_⟩
  · obtain ⟨R, hR, hRe⟩ := key E
    rw [IsDeterminedOn, ← hR]
    exact hRe.isFullEmbedding.1.comp (h.generating E hE)
  · obtain ⟨R, hR, hRe⟩ := key E
    rw [← h.mem_iff E hE]
    obtain ⟨_, _, G, -, hG⟩ := hRe
    rw [extendableMaps, ← hR]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨R.app _ a, ha⟩
    · rintro ⟨b, ⟨m⟩⟩
      exact ⟨G.app _ b, ⟨(nonempty_hoIso_map (restrictionOn i (cocontinuousMaps.{w} C E))
        (vertexIso_app_of_areNaturallyEquivalent hG b)).some ≪≫ m⟩⟩

end InfinityCat
