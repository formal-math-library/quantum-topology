import Canon.ClassicalLanglands.Curve
import Canon.ClassicalLanglands.GraphsComplement
import Canon.ClassicalLanglands.TorsorMap
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.TwoChartTorsor
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.MultiplicativePoints
import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# A torsor that is trivial off one point

Near a point of a smooth projective curve there is a function that vanishes at the point alone.
It is the transition function of a torsor of the multiplicative group that is trivial off the point.
This torsor has no section, as the global functions of the curve form a field.

## Main results

* `LanglandsStatement.exists_insert_basicOpen`: the function near a point.
* `LanglandsStatement.exists_torsor_forall_section_ne`: torsors without sections.
* `LanglandsStatement.exists_pointTwist`: a torsor that agrees with the trivial one off a point and
  has no map to it.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace
open Limits BeilinsonDrinfeldGrassmannian ClassicalLanglands
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace LanglandsStatement

/-- A function on one piece of an open pair that agrees on the intersection with a function on the
other piece comes from a global function. -/
theorem exists_appTop_eq {B : Scheme.{u}} {X V U : Over B} {j : V ⟶ X} {j' : U ⟶ X}
    (h : IsOpenPair j j') {a : Γ(V.left, ⊤)} {b : Γ(U.left, ⊤)}
    (w : (pullback.fst j j').left.appTop a = (pullback.snd j j').left.appTop b) :
    ∃ c, j.left.appTop c = a := by
  let p (Y : Over B) (a : Γ(Y.left, ⊤)) : Y ⟶ Over.mk (𝔸(PUnit; B) ↘ B) :=
    Over.homMk (AffineSpace.homOfVector Y.hom fun _ => a)
  have hp {Y Y' : Over B} (g : Y' ⟶ Y) (a) : g ≫ p Y a = p Y' (g.left.appTop a) := by
    ext1
    exact (AffineSpace.comp_homOfVector _ _ _).trans (by rw [Over.w]; rfl)
  obtain ⟨f, hf, -⟩ := h.exists_desc (.of_hasPullback j j') (p V a) (p U b) (by rw [hp, hp, w])
  refine ⟨f.left.appTop (AffineSpace.coord B ⟨⟩), ?_⟩
  exact congr(Scheme.Hom.appTop (Over.Hom.left $hf) _).trans
    (AffineSpace.homOfVector_appTop_coord _ _ _)

variable {k : Type u} [Field k] {X V U S : Over (Spec (CommRingCat.of k))}

open MultiplicativePoint in
/-- **A torsor without sections.** On a proper integral scheme a function on an open piece that is
neither zero nor invertible, but is invertible on the intersection with a second piece, is the
transition function of a torsor that has a section on the second piece and no global one. -/
theorem exists_torsor_forall_section_ne [IsIntegral X.left] [UniversallyClosed X.hom] {j : V ⟶ X}
    {j' : U ⟶ X} (h : IsOpenPair j j') {t : Γ(V.left, ⊤)} (h₀ : t ≠ 0) (h₁ : ¬ IsUnit t)
    (ht : ∀ v, j.left v ∈ Set.range j'.left → v ∈ V.left.basicOpen t) :
    ∃ P : SchemeTorsor (multiplicativeGroup k) X,
      (∀ s, s ≫ P.proj ≠ 𝟙 X) ∧ ∃ e : U ⟶ P.tot, e ≫ P.proj = j' := by
  have hD := IsPullback.of_hasPullback j j'
  have hu : IsUnit ((pullback.fst j j').left.appTop t) :=
    RingedSpace.isUnit_of_isUnit_germ _ _ _ fun d hd => by
      refine (Scheme.mem_basicOpen _ _ d hd).1 ?_
      rw [← Scheme.preimage_basicOpen_top]
      exact ht _ ⟨(pullback.snd j j').left d, congr(Over.Hom.left $(hD.w.symm) d)⟩
  obtain ⟨γ, hγ⟩ := exists_coordinate_eq hu.unit
  obtain ⟨P, e, e', he, he', w⟩ := SchemeTorsor.exists_transition hD h γ
  refine ⟨P, fun s hs => ?_, e', he'⟩
  obtain ⟨g, rfl, -⟩ := P.existsUnique_translation (j ≫ s) e (by simp [hs, he])
  obtain ⟨g', rfl, -⟩ := P.existsUnique_translation (j' ≫ s) e' (by simp [hs, he'])
  have hg : (pullback.fst j j' ≫ g) * γ = pullback.snd j j' ≫ g' :=
    (P.existsUnique_translation (pullback.fst j j' ≫ j ≫ s)
      (pullback.snd j j' ≫ lift (j' ≫ s) g' ≫ P.act)
      (by rw [Category.assoc] at he'; simp [hs, he', hD.w])).unique
      (by rw [w, comp_lift_assoc, ← P.action.act_mul]) (by rw [comp_lift_assoc, hD.w_assoc])
  obtain ⟨c, hc⟩ := exists_appTop_eq h (a := coordinate g * t) (b := coordinate g') (by
    rw [map_mul, ← coordinate_comp, ← coordinate_comp, ← hg, coordinate_mul, hγ]
    rfl)
  obtain ⟨d, hd⟩ := (isField_of_universallyClosed k X.hom).mul_inv_cancel (a := c) fun h =>
    h₀ ((isUnit_coordinate g).mul_right_eq_zero.1 (by rw [← hc, h, map_zero]))
  exact h₁ (isUnit_of_mul_isUnit_right (hc ▸ (IsUnit.of_mul_eq_one d hd).map j.left.appTop.hom))

section Curve

variable [IsAlgClosed k]

/-- Near a closed point of a smooth projective curve there is a function that vanishes at this point
alone. -/
theorem exists_insert_basicOpen {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsSmoothProjectiveCurve f] {x : X} (hx : IsClosed {x}) :
    ∃ (V : X.Opens) (t : Γ(X, V)), (V : Set X) = insert x (X.basicOpen t : Set X) ∧
      (X.basicOpen t : Set X).Nonempty ∧ x ∉ X.basicOpen t := by
  have := IsSmoothProjectiveCurve.connectedSpace f
  have := CurveBridge.isIntegral_of_connected f
  have := CurveBridge.isDiscreteValuationRing_stalk f hx
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk x)
  obtain ⟨W, hxW, t, rfl⟩ := X.presheaf.exists_germ_eq ϖ
  have hg : genericPoint X ∈ X.basicOpen t := by
    refine ((genericPoint_spec X).mem_open_set_iff (X.basicOpen t).isOpen).2 ?_
    rw [Set.univ_inter]
    refine Set.nonempty_iff_ne_empty.2 fun h => hϖ.ne_zero ?_
    rw [(basicOpen_eq_bot_iff t).1 (Opens.ext h), map_zero]
  have hZ : IsClosed (insert x (X.basicOpen t : Set X))ᶜ := by
    rw [← Set.biUnion_of_singleton (insert x (X.basicOpen t : Set X))ᶜ]
    refine Set.Finite.isClosed_biUnion ((CurveBridge.finite_compl_of_nonempty f _ ⟨_, hg⟩).subset
      fun y hy => ⟨trivial, fun h => hy (.inr h)⟩) fun y hy => ?_
    exact (CurveBridge.eq_genericPoint_or_isClosed f y).resolve_left fun h => hy (.inr (h ▸ hg))
  have hV : insert x (X.basicOpen t : Set X) ⊆ W := Set.insert_subset hxW (X.basicOpen_le t)
  let V : X.Opens := ⟨_, isClosed_compl_iff.1 hZ⟩
  have e : X.basicOpen (X.presheaf.map (homOfLE hV : V ⟶ W).op t) = X.basicOpen t :=
    (X.basicOpen_res t _).trans (inf_eq_right.2 (Set.subset_insert _ _))
  exact ⟨V, X.presheaf.map (homOfLE hV : V ⟶ W).op t, by rw [e]; rfl, e ▸ ⟨_, hg⟩,
    e ▸ fun h => hϖ.not_isUnit ((X.mem_basicOpen t x hxW).1 h)⟩

variable [IsSmoothProjectiveCurve X.hom]

/-- On a smooth projective curve there is a torsor that has a section off a given point and no
global one. -/
theorem exists_torsor_of_range_eq (j : U ⟶ X) [IsOpenImmersion j.left] {x : X.left}
    (hj : Set.range j.left = {x}ᶜ) : ∃ P : SchemeTorsor (multiplicativeGroup k) X,
      (∀ s, s ≫ P.proj ≠ 𝟙 X) ∧ ∃ e : U ⟶ P.tot, e ≫ P.proj = j := by
  have := IsSmoothProjectiveCurve.connectedSpace X.hom
  have := CurveBridge.isIntegral_of_connected X.hom
  obtain ⟨V, t, hV, ⟨y, hy⟩, hx⟩ := exists_insert_basicOpen X.hom
    (isOpen_compl_iff.1 (hj ▸ j.left.isOpenEmbedding.isOpen_range))
  have ht (v : V) : v ∈ V.toScheme.basicOpen (V.ι.appLE V ⊤ (by simp) t) ↔
      v.1 ∈ X.left.basicOpen t := by
    rw [Scheme.basicOpen_appLE]
    exact and_iff_right trivial
  have hxV : x ∈ (V : Set X.left) := hV ▸ .inl rfl
  let i : Over.mk (V.ι ≫ X.hom) ⟶ X := Over.homMk V.ι
  refine exists_torsor_forall_section_ne (j := i) ⟨inferInstanceAs (IsOpenImmersion V.ι),
    inferInstance, fun z => ?_⟩ (t := V.ι.appLE V ⊤ (by simp) t) (fun h => ?_) (fun h => ?_)
    fun v hv => (ht v).2 ((hV.le v.2).resolve_left (hj.le hv))
  · by_cases hz : z = x
    exacts [.inl ⟨⟨x, hxV⟩, hz.symm⟩, .inr (hj.ge hz)]
  · have := (ht ⟨y, X.left.basicOpen_le t hy⟩).2 hy
    rw [h, Scheme.basicOpen_zero] at this
    exact this
  · refine hx ((ht ⟨x, hxV⟩).1 ?_)
    rw [Scheme.basicOpen_of_isUnit _ h]
    trivial

/-- **On a smooth projective curve there is a torsor that agrees with the trivial one off a given
point and has no map to it.** -/
theorem exists_pointTwist [IsIso S.hom] (x : PUnit.{u + 1} → (S ⟶ X)) :
    ∃ P : SchemeTorsor (multiplicativeGroup k) (X ⊗ S),
      (∀ f, IsEmpty (SchemeTorsor.MapOver f P (.trivial (multiplicativeGroup k) (X ⊗ S)))) ∧
        Nonempty ((SchemeTorsor.trivial _ _).pullback (graphsComplementι x) ≅
          P.pullback (graphsComplementι x)) := by
  have : IsSmoothProjectiveCurve (X ⊗ S).hom := by
    let q := pullback.fst X.hom S.hom
    have : SmoothOfRelativeDimension 1 (q ≫ X.hom) :=
      inferInstanceAs (SmoothOfRelativeDimension (0 + 1) _)
    have := IsSmoothProjectiveCurve.connectedSpace X.hom
    rw [Over.tensorObj_hom]
    exact ⟨(inv q).surjective.connectedSpace (inv q).continuous⟩
  have : Subsingleton S.left := S.hom.homeomorph.injective.subsingleton
  let s : S.left := inv S.hom (default : PrimeSpectrum k)
  obtain ⟨P, hP, e, he⟩ := exists_torsor_of_range_eq (graphsComplementι x)
    (x := (lift (x ⟨⟩) (𝟙 S)).left s) (by
      refine (Scheme.Opens.range_ι (graphsComplementOpens x)).trans (Set.ext fun y => ?_)
      refine (mem_graphsComplementOpens x y).trans ⟨fun h hy => h ⟨⟩ ⟨s, hy.symm⟩, ?_⟩
      rintro h ⟨⟩ ⟨s', rfl⟩
      exact h (congrArg _ (Subsingleton.elim s' s)))
  have triv (Q : SchemeTorsor (multiplicativeGroup k) (X ⊗ S)) (e : graphsComplement x ⟶ Q.tot)
      (he : e ≫ Q.proj = graphsComplementι x) :
      Nonempty (SchemeTorsor.trivial _ (graphsComplement x) ≅ Q.pullback (graphsComplementι x)) :=
    have h := isBaseChange_section Q e
    ⟨((SchemeTorsor.MapOver.ofPullback Q _).lift ⟨_, h.isPullback, h.act⟩ (𝟙 _)
      (by rw [he, Category.id_comp])).toIso rfl⟩
  obtain ⟨α⟩ := triv P e he
  obtain ⟨β⟩ := triv (.trivial _ _) (lift (graphsComplementι x) 1) (lift_fst _ _)
  refine ⟨P, fun f => ⟨fun m => ?_⟩, ⟨β.symm ≪≫ α⟩⟩
  exact hP (m.isPullback.lift (lift f 1) (𝟙 _) ((lift_fst _ _).trans (Category.id_comp _).symm))
    (m.isPullback.lift_snd _ _ _)

end Curve

end LanglandsStatement

end
