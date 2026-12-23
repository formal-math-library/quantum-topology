import Canon.HigherCat.KMonoidal
import Canon.Lemmas.AlgebraicTopology.KanRealization.Cells
import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.LevelwiseEquivalence
import Canon.Lemmas.HigherCat.HybridDiscrete
import Canon.Lemmas.HigherCat.InftyNCat
import Canon.Lemmas.HigherCat.LeftProper
import Canon.Lemmas.HigherCat.ToComponents
import Canon.Lemmas.InfinityCat.CoherentDiscrete

/-!
# Strict models of k-monoidal Segal spaces

In a k-monoidal Segal space the levels with an entry `0` in one of the first places are weakly
equivalent to discrete simplicial sets.  It has a levelwise weak homotopy equivalence to one in
which they are discrete.  For one place after the other the levels with a `0` there, which lie in
all the others, are collapsed to their connected components; then every level is replaced by a Kan
complex.

## Main results

* `HigherCat.isHybrid_iff_of_levelwise`, `HigherCat.isJConnected_iff_of_levelwise`: invariance under
  levelwise weak homotopy equivalences.
* `HigherCat.exists_collapse`: the collapse of some levels to their components.
* `HigherCat.IsKMonoidal.exists_discrete`, `HigherCat.exists_isKMonoidal_of_isHybrid`: the strict
  model.
-/

universe u

open CategoryTheory Limits Simplicial Opposite CartesianMonoidalCategory

namespace HigherCat

variable {n : ℕ}

/-! ### Invariance -/

section Invariance

variable {X Y : NUpleSimplicialSpace.{u} n} (f : X ⟶ Y)

include f

/-- Being m-hybrid is invariant under levelwise weak homotopy equivalences between diagrams of Kan
complexes. -/
theorem isHybrid_iff_of_levelwise {m : ℕ} (kX : ∀ K, SSet.KanComplex (X.obj K))
    (kY : ∀ K, SSet.KanComplex (Y.obj K)) (hf : ∀ K, IsWeakEquivalence (f.app K)) :
    IsHybrid m X ↔ IsHybrid m Y :=
  and_congr (FurtherTheory.FusionLoops.HigherCat.isNFoldSegal_iff_of_levelwise f kX kY hf) <|
    and_congr (iff_of_true (fun _ => kX _) fun _ => kY _) <| and_congr
      (forall₃_congr fun i _ k =>
        FurtherTheory.FusionLoops.HigherCat.isCompleteSegalSpace_iff_of_levelwise
          (Functor.whiskerLeft (sliceFunctor i (zeroAfter i k)).op f) (fun _ => kX _)
          (fun _ => kY _) fun _ => hf _)
      (forall₂_congr fun j _ => satisfiesSC_iff_of_isWeakEquivalence j f hf)

/-- Connectedness is invariant under levelwise weak homotopy equivalences. -/
theorem isJConnected_iff_of_levelwise {j : ℕ} (hf : ∀ K, IsWeakEquivalence (f.app K)) :
    IsJConnected j X ↔ IsJConnected j Y :=
  forall₃_congr fun _ _ _ => isWeakEquivalence_toUnit_iff (hf _)

end Invariance

/-! ### Collapsing levels to their components -/

/-- A simplicial set all of whose simplices are degenerate at a vertex is discrete. -/
theorem exists_iso_discrete_of_forall_exists_map {K : SSet.{u}}
    (h : ∀ (d : SimplexCategoryᵒᵖ) (s : K.obj d),
      ∃ x : K _⦋0⦌, s = K.map (d.unop.const ⦋0⦌ 0).op x) :
    ∃ T : Type u, Nonempty (K ≅ discrete.obj T) := by
  let a : discrete.obj (K _⦋0⦌) ⟶ K :=
    { app := fun d => K.map (d.unop.const ⦋0⦌ 0).op
      naturality := fun d d' f => by
        refine (Category.id_comp _).trans ?_
        rw [← K.map_comp]
        exact congrArg K.map (Quiver.Hom.unop_inj (Subsingleton.elim (α := _ ⟶ ⦋0⦌) _ _)) }
  have : IsIso a := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ a fun d => (isIso_iff_bijective _).2
      ⟨Function.LeftInverse.injective (g := K.map (SimplexCategory.const ⦋0⦌ d.unop 0).op)
        fun x => ?_, fun s => ?_⟩
    · change K.map _ (K.map _ x) = x
      rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) (_ ≫ _) (𝟙 _)]
      simp
    · obtain ⟨x, hx⟩ := h d s
      exact ⟨x, hx.symm⟩
  exact ⟨_, ⟨(asIso a).symm⟩⟩

/-- The singular complex of the realisation of a discrete simplicial set is discrete. -/
theorem exists_iso_discrete_toSSet_toTop {K : SSet.{u}} {S : Type u} (e : K ≅ discrete.obj S) :
    ∃ T : Type u, Nonempty ((SSet.toTop ⋙ TopCat.toSSet).obj K ≅ discrete.obj T) := by
  have : DiscreteTopology (SSet.toTop.obj (discrete.obj S)) := by
    refine discreteTopology_iff_forall_isOpen.2 fun U => SSet.isOpen_iff_simplexMap.2 fun m σ => ?_
    have h (t) : SSet.simplexMap σ.1 t =
        SSet.simplexMap (X := discrete.obj S) (n := 0) σ.1 default :=
      (SSet.simplexMap_map (X := discrete.obj S) (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0) σ.1 t).trans
        (congrArg _ (Subsingleton.elim _ _))
    simp_rw [Set.preimage, h]
    exact isOpen_const
  obtain ⟨T, ⟨e'⟩⟩ := exists_iso_discrete_of_forall_exists_map fun d s =>
    (TopCat.toSSet_simplex_eq_const (SSet.toTop.obj (discrete.obj S)) d s).imp' _ fun _ => id
  exact ⟨T, ⟨(SSet.toTop ⋙ TopCat.toSSet).mapIso e ≪≫ e'⟩⟩

/-- **Collapsing levels to their components.**  Let `t` be a natural map from the identity of an
index category to a functor `T`, with sections, and let the levels of a diagram `X` at the indices
`T K` be weakly equivalent to discrete simplicial sets.  Then `X` has a levelwise weak homotopy
equivalence to a diagram whose level at `K` is discrete when `t` is an isomorphism at `K`, and the
level of `X` when `X` is discrete at `T K`. -/
theorem exists_collapse {J : Type*} [Category* J] {T : J ⥤ J} (t : 𝟭 J ⟶ T)
    (ht : ∀ K, IsSplitEpi (t.app K)) (X : Jᵒᵖ ⥤ SSet.{u})
    (hX : ∀ K, IsWeakEquivalence (toComponentsSSet.app (X.obj (op (T.obj K))))) :
    ∃ (Y : Jᵒᵖ ⥤ SSet.{u}) (φ : X ⟶ Y), ∀ K, IsWeakEquivalence (φ.app (op K)) ∧
      (IsIso (t.app K) → ∃ S : Type u, Nonempty (Y.obj (op K) ≅ discrete.obj S)) ∧
      ∀ S : Type u, (X.obj (op (T.obj K)) ≅ discrete.obj S) → IsIso (φ.app (op K)) := by
  let δ : T.op ⋙ X ⟶ X := Functor.whiskerRight (NatTrans.op t) X
  let c := Functor.whiskerLeft (T.op ⋙ X) toComponentsSSet
  refine ⟨pushout δ c, pushout.inl δ c, fun K => ?_⟩
  have sq := (IsPushout.of_hasPushout δ c).map ((evaluation _ _).obj (op K))
  have := ht K
  have : Mono (((evaluation _ _).obj (op K)).map δ) := inferInstanceAs (Mono (X.map (t.app K).op))
  refine ⟨(hX K).of_isPushout_of_mono sq, fun h => ?_, fun S e => ?_⟩
  · have : IsIso (((evaluation _ _).obj (op K)).map δ) :=
      inferInstanceAs (IsIso (X.map (t.app K).op))
    have := sq.isIso_inr_of_isIso
    exact ⟨_, ⟨(asIso (((evaluation _ _).obj (op K)).map (pushout.inr δ c))).symm⟩⟩
  · have : IsIso (((evaluation _ _).obj (op K)).map c) :=
      isIso_of_isWeakEquivalence_of_iso_discrete e (Iso.refl _) (hX K)
    exact sq.isIso_inl_of_isIso

/-- Putting a `0` at the place `j` of a multi-index is a functor, with a natural map from the
multi-index that has sections and is an isomorphism where the entry is `0` already. -/
theorem exists_zeroAt (j : Fin n) :
    ∃ (T : (Fin n → SimplexCategory) ⥤ (Fin n → SimplexCategory)) (t : 𝟭 _ ⟶ T),
      ∀ K, IsSplitEpi (t.app K) ∧ T.obj K j = ⦋0⦌ ∧
        ∀ i, K i = ⦋0⦌ → T.obj K i = ⦋0⦌ ∧ (i = j → IsIso (t.app K)) := by
  -- at each place: the point for `true`, the identity for `false`
  let F (b : Bool) : SimplexCategory ⥤ SimplexCategory := cond b ((Functor.const _).obj ⦋0⦌) (𝟭 _)
  let f (b : Bool) : 𝟭 SimplexCategory ⟶ F b := b.rec (𝟙 _) { app := fun x => x.const ⦋0⦌ 0 }
  have hs (b x) : IsSplitEpi ((f b).app x) := by
    cases b
    · exact inferInstanceAs (IsSplitEpi (𝟙 x))
    · exact ⟨⟨⟨⦋0⦌.const x 0, Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _⟩⟩⟩
  have hi (b x) (h : b = true → x = ⦋0⦌) : IsIso ((f b).app x) := by
    cases b
    · exact inferInstanceAs (IsIso (𝟙 x))
    · obtain rfl := h rfl
      exact ⟨𝟙 _, Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _, Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _⟩
  have h0 (b) : (F b).obj ⦋0⦌ = ⦋0⦌ := by cases b <;> rfl
  refine ⟨Functor.pi fun i => F (i = j), NatTrans.pi fun i => f (i = j),
    fun K => ⟨?_, by simp [F], fun i hK => ⟨?_, ?_⟩⟩⟩
  · exact ⟨⟨⟨fun i => (hs _ (K i)).exists_splitEpi.some.section_,
      funext fun i => (hs _ (K i)).exists_splitEpi.some.id⟩⟩⟩
  · exact (congrArg (F _).obj hK).trans (h0 _)
  · rintro rfl
    exact (isIso_pi_iff _).2 fun l => hi _ _ fun h => of_decide_eq_true h ▸ hK

/-- An n-uple simplicial space that satisfies the discreteness condition at the places of a finite
set has a levelwise weak homotopy equivalence to one whose levels with a `0` at one of these places
are discrete simplicial sets. -/
theorem exists_discrete_levels {X : NUpleSimplicialSpace.{u} n} {s : Finset (Fin n)}
    (h : ∀ j ∈ s, SatisfiesSC X j) :
    ∃ (Y : NUpleSimplicialSpace.{u} n) (φ : X ⟶ Y), (∀ K, IsWeakEquivalence (φ.app K)) ∧
      ∀ j ∈ s, ∀ K : Fin n → SimplexCategory, K j = ⦋0⦌ →
        ∃ S : Type u, Nonempty (Y.obj (op K) ≅ discrete.obj S) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨X, 𝟙 X, fun K => isWeakEquivalence_id _, by simp⟩
  | insert j s _ ih =>
    obtain ⟨Y, φ, hφ, hY⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hj := (satisfiesSC_iff_of_isWeakEquivalence j φ hφ).1 (h j (Finset.mem_insert_self j s))
    obtain ⟨T, t, hT⟩ := exists_zeroAt j
    obtain ⟨Z, ψ, hψ⟩ := exists_collapse t (fun K => (hT K).1) Y fun K => by
      obtain ⟨S, α, hα⟩ := hj (T.obj K)
      have e : (freezeFunctor j (T.obj K)).obj (T.obj K) = T.obj K := by
        funext i
        rw [freezeFunctor_obj_apply]
        split_ifs with _ h
        exacts [rfl, h ▸ (hT K).2.1.symm, rfl]
      exact (isWeakEquivalence_toComponents_iff_exists _).2 (e ▸ ⟨S, _, hα (op (T.obj K))⟩)
    refine ⟨Z, φ ≫ ψ, fun K => (hφ K).comp (hψ K.unop).1, fun i hi K hK => ?_⟩
    obtain rfl | hi := Finset.mem_insert.1 hi
    · exact (hψ K).2.1 (((hT K).2.2 i hK).2 rfl)
    · obtain ⟨S, ⟨e⟩⟩ := hY i hi _ ((hT K).2.2 i hK).1
      have := (hψ K).2.2 S e
      obtain ⟨S', ⟨e'⟩⟩ := hY i hi K hK
      exact ⟨S', ⟨(asIso (ψ.app (op K))).symm ≪≫ e'⟩⟩

/-- **Strict models**: a k-monoidal m-hybrid Segal space has a levelwise weak homotopy equivalence
to one whose levels with an entry `0` at one of the first `m + k` places are discrete simplicial
sets. -/
theorem IsKMonoidal.exists_discrete {k m : ℕ} {X : NUpleSimplicialSpace.{u} n}
    (h : IsKMonoidal k m X) :
    ∃ (Y : NUpleSimplicialSpace.{u} n) (φ : X ⟶ Y), (∀ K, IsWeakEquivalence (φ.app K)) ∧
      IsKMonoidal k m Y ∧ ∀ (K : Fin n → SimplexCategory) (j : Fin n), (j : ℕ) < m + k →
        K j = ⦋0⦌ → ∃ S : Type u, Nonempty (Y.obj (op K) ≅ discrete.obj S) := by
  obtain ⟨hX, hc⟩ := h
  obtain ⟨Z, ψ, hψ, hZ⟩ := exists_discrete_levels
    (s := Finset.univ.filter fun j : Fin n => (j : ℕ) < m + k)
    fun j hj => hX.2.2.2 j (Finset.mem_filter.1 hj).2
  let φ : X ⟶ Z ⋙ SSet.toTop ⋙ TopCat.toSSet := ψ ≫ Functor.whiskerLeft Z sSetTopAdj.unit
  have hφ (K) : IsWeakEquivalence (φ.app K) :=
    (hψ K).comp (CobordismProgram.Realization.isWeakEquivalence_sSetTopAdj_unit (Z.obj K))
  refine ⟨_, φ, hφ, ⟨(isHybrid_iff_of_levelwise φ (fun K => hX.2.1 K.unop) (fun K => ?_) hφ).1 hX,
    fun j hj => (isJConnected_iff_of_levelwise φ hφ).1 (hc j hj)⟩, fun K j hj hK => ?_⟩
  · exact inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj (SSet.toTop.obj (Z.obj K))))
  · obtain ⟨S, ⟨e⟩⟩ := hZ j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩) K hK
    exact exists_iso_discrete_toSSet_toTop e

/-- A hybrid n-fold Segal space that is connected has a levelwise weak homotopy equivalence to a
k-monoidal one. -/
theorem exists_isKMonoidal_of_isHybrid {k m : ℕ} {X : NUpleSimplicialSpace.{u} n}
    (hX : IsHybrid (m + k) X) (hc : ∀ j : ℕ, j + 1 = k → IsJConnected j X) :
    ∃ (Y : NUpleSimplicialSpace.{u} n) (φ : X ⟶ Y), (∀ K, IsWeakEquivalence (φ.app K)) ∧
      IsKMonoidal k m Y :=
  let ⟨Y, φ, hφ, hY, _⟩ := IsKMonoidal.exists_discrete (k := k) ⟨hX, hc⟩
  ⟨Y, φ, hφ, hY⟩

end HigherCat
