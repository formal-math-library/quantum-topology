import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.OperadicNerveMemberEdge
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal
import Canon.Lemmas.InfinityCat.OperadicNerveSingle
import Canon.Lemmas.InfinityCat.TruthValuesValuation

/-!
# Symmetric monoidal functors to truth values

A symmetric monoidal functor from an operadic nerve, or from the families of the objects with some
property, to truth values is given by a property of the objects.

## Main results

* `FurtherTheory.GluedHomology.exists_valOf_iff`
* `FurtherTheory.GluedHomology.exists_eq_ofInvariant`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

namespace FurtherTheory.GluedHomology

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- A functor to truth values from the families of the objects with a property `R`, which keeps
coCartesian edges, sends a family to the truth values of its members, which pass along morphisms. If
an edge is coCartesian, then a true member of its target comes from a true member that is sent
there. -/
theorem exists_valOf_iff
    (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f)) {R : C → Prop}
    {G : (memberSubcomplex U hC R : SSet.{u + 1}) ⟶ nerve PropFam.{u + 1}}
    (h₁ : G ≫ PropFam.proj = (memberSubcomplex U hC R).ι ≫ proj U hC)
    (h₂ : ∀ e, IsCoCartesianEdge (proj U hC) e.1 → IsCoCartesianEdge PropFam.proj (G.app _ e)) :
    ∃ w : C → Prop,
      (∀ v a, PropFam.valOf G v a ↔ ∃ h : a < (family v.1).1, w ((family v.1).2 ⟨a, h⟩)) ∧
        (∀ M N, R M → R N → (M ⟶ N) → w M → w N) ∧
          ∀ {X Y : Fam U hC} (f : X ⟶ Y), (∀ i, R (X.2 i)) → (∀ i, R (Y.2 i)) →
            IsCoCartesianEdge (proj U hC) (edge f) → ∀ c, w (Y.2 c) →
              ∃ a, Fam.Hom.index f a = some c ∧ w (X.2 a) := by
  let W (X : Fam U hC) (a : ℕ) : Prop :=
    ∃ hX : vertex X ∈ (memberSubcomplex U hC R).obj (op ⦋0⦌), PropFam.valOf G ⟨vertex X, hX⟩ a
  have hW : ∀ (v : (memberSubcomplex U hC R : SSet.{u + 1}) _⦋0⦌) (X : Fam U hC),
      v.1 = vertex X → ∀ a, PropFam.valOf G v a ↔ W X a := by
    rintro ⟨_, hv⟩ X rfl a
    exact ⟨fun h => ⟨hv, h⟩, fun ⟨_, h⟩ => h⟩
  have hE {X Y : Fam U hC} (f : X ⟶ Y) (hX : ∀ i, R (X.2 i)) (hY : ∀ i, R (Y.2 i)) :
      ∃ e : (memberSubcomplex U hC R : SSet.{u + 1}) _⦋1⦌, e.1 = edge f ∧
        (∀ a, PropFam.valOf G ((memberSubcomplex U hC R : SSet.{u + 1}).δ 1 e) a ↔ W X a) ∧
          ∀ a, PropFam.valOf G ((memberSubcomplex U hC R : SSet.{u + 1}).δ 0 e) a ↔ W Y a :=
    ⟨⟨_, mem_fullSubcomplex_of_edge (.mk _ (δ_one_edge f) (δ_zero_edge f)) hX hY⟩, rfl,
      hW _ X (δ_one_edge f), hW _ Y (δ_zero_edge f)⟩
  have hS {X Y : Fam U hC} (f : X ⟶ Y) (e : (memberSubcomplex U hC R : SSet.{u + 1}) _⦋1⦌)
      (he : e.1 = edge f) (a c : ℕ) :
      PropFam.Sends (((memberSubcomplex U hC R).ι ≫ proj U hC).app _ e) 0 1 a c ↔
        ∃ (ha : a < X.1) (hc : c < Y.1), Fam.Hom.index f ⟨a, ha⟩ = some ⟨c, hc⟩ := by
    rw [show ((memberSubcomplex U hC R).ι ≫ proj U hC).app _ e = _ from
      (congrArg _ he).trans (proj_app_edge f)]
    exact ⟨fun ⟨ha, hc, _, h⟩ => ⟨ha, hc, h⟩, fun ⟨ha, hc, h⟩ => ⟨ha, hc, Fin.zero_le _, h⟩⟩
  have hmono {X Y : Fam U hC} (f : X ⟶ Y) (hX : ∀ i, R (X.2 i)) (hY : ∀ i, R (Y.2 i))
      {a : Fin X.1} {c : Fin Y.1} (h : Fam.Hom.index f a = some c) : W X a → W Y c := by
    obtain ⟨e, he, hs, ht⟩ := hE f hX hY
    rw [← hs, ← ht]
    exact PropFam.isMonotoneValuation_valOf G h₁ e a c ((hS f e he a c).2 ⟨a.2, c.2, h⟩)
  have hco {X Y : Fam U hC} (f : X ⟶ Y) (hX : ∀ i, R (X.2 i)) (hY : ∀ i, R (Y.2 i))
      (hf : IsCoCartesianEdge (proj U hC) (edge f)) {c : Fin Y.1} (h : W Y c) :
      ∃ a, Fam.Hom.index f a = some c ∧ W X a := by
    obtain ⟨e, he, hs, ht⟩ := hE f hX hY
    rw [← he] at hf
    obtain ⟨a, ha, h'⟩ := (PropFam.isCoCartesianEdge_app_iff G h₁ e).1 (h₂ e hf) c ((ht c).2 h)
    obtain ⟨ha, _, hac⟩ := (hS f e he a c).1 ha
    exact ⟨⟨a, ha⟩, hac, (hs a).1 h'⟩
  let w (M : C) : Prop := W (Fam.singleObj _ _ M) 0
  have hmem (X : Fam U hC) (hX : ∀ i, R (X.2 i)) (i : Fin X.1) : W X i ↔ w (X.2 i) := by
    refine ⟨hmono (c := (0 : Fin 1)) (Fam.memberHom X i) hX (fun _ => hX i)
      ((Fam.index_memberHom X i i).trans (if_pos rfl)), fun h => ?_⟩
    obtain ⟨a, ha, h⟩ := hco (c := (0 : Fin 1)) (Fam.memberHom X i) hX (fun _ => hX i)
      (CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ _ (Fam.isConstantOnEdges_indexFunctor _ _)
        _ (fun _ _ => rfl) _ (Fam.isStrictlyCoCartesian_memberHom _ _)) h
    by_cases hai : a = i
    · rwa [hai] at h
    · rw [Fam.index_memberHom, if_neg hai] at ha
      cases ha
  refine ⟨w, fun v a => ?_, fun M N hM hN g => hmono (a := (0 : Fin 1)) (c := (0 : Fin 1))
    ((Fam.single hinj).map g) (fun _ => hM) (fun _ => hN) rfl, fun {X Y} f hX hY hf c h => ?_⟩
  · have hv := (vertex_mem_fullSubcomplex_iff _).1 v.2
    have h' (ha : a < (family v.1).1) :=
      (hW v _ (vertex_family v.1).symm a).trans (hmem _ hv ⟨a, ha⟩)
    refine ⟨fun h => ?_, fun ⟨ha, h⟩ => (h' ha).2 h⟩
    have ha : a < (family v.1).1 := h.1.trans_eq (congrArg
      (fun T : ComposableArrows FinPtd.{u + 1} 0 => (T.obj 0).card)
        ((congrArg (fun φ => φ.app (op ⦋0⦌) v) h₁).trans
          ((congrArg _ (vertex_family v.1).symm).trans (proj_app_vertex (family v.1)))))
    exact ⟨ha, (h' ha).1 h⟩
  · obtain ⟨a, ha, h⟩ := hco f hX hY hf ((hmem Y hY c).2 h)
    exact ⟨a, ha, (hmem X hX a).1 h⟩

/-- The truth values that the map of a property takes at the members of a family. -/
theorem valOf_ofInvariant_iff {Q : C → Prop} (hQ : ∀ ⦃M N⦄, (M ⟶ N) → Q M → Q N)
    (v : (OperadicNerve U hC) _⦋0⦌) (a : ℕ) :
    PropFam.valOf (ofInvariant Q hQ) v a ↔ ∃ h : a < (family v).1, Q ((family v).2 ⟨a, h⟩) := by
  unfold PropFam.valOf
  rw [show (ofInvariant Q hQ).app _ v = _ from
    (congrArg _ (vertex_family v).symm).trans (ofInvariant_app_vertex Q hQ _)]
  exact Iff.rfl

/-- **Symmetric monoidal functors to truth values.**  A symmetric monoidal functor from an operadic
nerve to truth values is given by a property of the objects that is inherited along morphisms. -/
theorem exists_eq_ofInvariant (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f))
    {F : OperadicNerve U hC ⟶ nerve PropFam.{u + 1}}
    (hF : IsSymMonFunctor (proj U hC) PropFam.proj F) :
    ∃ (Q : C → Prop) (hQ : ∀ ⦃M N⦄, (M ⟶ N) → Q M → Q N), F = ofInvariant Q hQ := by
  obtain ⟨w, hw, hmono, -⟩ := exists_valOf_iff (R := fun _ => True) hinj
    (G := (memberSubcomplex U hC _).ι ≫ F) ((Category.assoc _ _ _).trans (congrArg _ hF.1))
      fun e he => hF.2 _ he
  refine ⟨w, fun M N => hmono M N trivial trivial,
    PropFam.hom_ext_valOf (hF.1.trans (ofInvariant_comp_proj _ _).symm) fun v a => ?_⟩
  exact (hw ⟨v, (vertex_mem_fullSubcomplex_iff _).2 fun _ => trivial⟩ a).trans
    (valOf_ofInvariant_iff _ v a).symm

end FurtherTheory.GluedHomology
