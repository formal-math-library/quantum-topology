/-
The spaces over a space form a right fibration.
-/
import Canon.Lemmas.FurtherTheory.LinkManifold.SpacesHomotopy
import Canon.Lemmas.InfinityCat.TopologicalCartesian
import Canon.Lemmas.StableMappingClass.Recon.Transfer.SingularFibration

/-!
# The right fibration of spaces over a space

The functor that forgets the map to `L` and the homotopies is a right fibration from the
infinity-category of locally compact spaces over `L` to that of locally compact spaces.

## Main results

* `FurtherTheory.OverLink.LCOver.isSerreFibration_forget`: a path of maps lifts to a path of maps
  with homotopies, by joining the homotopies along the path.
-/

open CategoryTheory Topology Simplicial InfinityCat InfinityCat.OperadicNerve CoherentNerve
open HomotopicalAlgebra SSet.modelCategoryQuillen
open scoped NNReal unitInterval

noncomputable section

namespace FurtherTheory.OverLink

namespace LCOver

variable {L : Type} [TopologicalSpace L] {M N : LCOver L}

/-- The time `t`, but at most `s`. -/
def upTo (s : I) (t : ℝ≥0) : I := ⟨min t s, le_min t.2 s.2.1, (min_le_right _ _).trans s.2.2⟩

theorem upTo_zero (s : I) : upTo s 0 = 0 := Subtype.ext (min_eq_left s.2.1)

theorem zero_upTo (t : ℝ≥0) : upTo 0 t = 0 := Subtype.ext (min_eq_right t.2)

theorem upTo_of_le {s : I} {t : ℝ≥0} (h : unitInterval.toNNReal s ≤ t) : upTo s t = s :=
  Subtype.ext (min_eq_right h)

theorem continuous_upTo : Continuous fun q : I × ℝ≥0 => upTo q.1 q.2 :=
  Continuous.subtype_mk ((NNReal.continuous_coe.comp continuous_snd).min
    (continuous_subtype_val.comp continuous_fst)) _

section Extend

variable {A : Type} [TopologicalSpace A] (g : C(A, M ⟶ N))
  (H : C(A × I, C(M.space.carrier, N.space.carrier))) (h : ∀ a, H (a, 0) = Hom.map (g a))

/-- The homotopy of a morphism, followed by the values of a path of maps up to a time. -/
def extendFun (q : (A × I) × (ℝ≥0 × M.space.carrier)) : L :=
  if q.2.1 ≤ Hom.length (g q.1.1) q.2.2 then Hom.path (g q.1.1) q.2 else
    N.toBase (H (q.1.1, upTo q.1.2 (q.2.1 - Hom.length (g q.1.1) q.2.2)) q.2.2)

include h in
theorem continuous_extendFun : Continuous (extendFun g H) := by
  have hg : Continuous fun q : (A × I) × (ℝ≥0 × M.space.carrier) => (g q.1.1).1 :=
    continuous_subtype_val.comp (g.continuous.comp continuous_fst.fst)
  have hl : Continuous fun q : (A × I) × (ℝ≥0 × M.space.carrier) => Hom.length (g q.1.1) q.2.2 :=
    continuous_eval.comp (hg.snd.fst.prodMk continuous_snd.snd)
  refine Continuous.if_le (continuous_eval.comp (hg.snd.snd.prodMk continuous_snd))
    (N.toBase.continuous.comp (continuous_eval.comp ((H.continuous.comp
      (continuous_fst.fst.prodMk (continuous_upTo.comp (continuous_fst.snd.prodMk
        (continuous_snd.fst.sub hl))))).prodMk continuous_snd.snd)))
    continuous_snd.fst hl fun q hq => ?_
  rw [hq, tsub_self, upTo_zero, h]
  exact Hom.path_of_le _ _ _ hq.ge

include h in
/-- Once the homotopy has ended, the values of the path of maps follow. -/
theorem extendFun_of_le {q : A × I} {t : ℝ≥0} {p : M.space.carrier}
    (ht : Hom.length (g q.1) p ≤ t) : extendFun g H (q, (t, p)) =
      N.toBase (H (q.1, upTo q.2 (t - Hom.length (g q.1) p)) p) := by
  rcases ht.eq_or_lt with h' | h'
  · refine (if_pos h'.ge).trans ((Hom.path_of_le _ _ _ ht).trans ?_)
    rw [← h', tsub_self, upTo_zero, h]
  · exact if_neg h'.not_ge

/-- A family of morphisms, continued along a family of paths of maps. -/
def extend (q : A × I) : M ⟶ N :=
  ⟨(H q, Hom.length (g q.1) + .const _ (unitInterval.toNNReal q.2),
    ⟨fun r => extendFun g H (q, r), (continuous_extendFun g H h).comp (.prodMk_right q)⟩),
      fun p => (if_pos zero_le).trans (Hom.path_zero (g q.1) p), fun t p ht => by
    refine (extendFun_of_le g H h ((le_self_add).trans ht)).trans ?_
    rw [upTo_of_le (le_tsub_of_add_le_left ht)]⟩

/-- The continued family is continuous. -/
theorem continuous_extend : Continuous (extend g H h) := by
  have hg : Continuous fun q : A × I => (g q.1).1 :=
    continuous_subtype_val.comp (g.continuous.comp continuous_fst)
  refine Continuous.subtype_mk (H.continuous.prodMk (Continuous.prodMk ?_ ?_)) _
  · exact hg.snd.fst.add (ContinuousMap.continuous_const'.comp
      (unitInterval.toNNReal_continuous.comp continuous_snd))
  · exact ContinuousMap.continuous_of_continuous_uncurry _ (continuous_extendFun g H h)

/-- At the time `0` the continued family is the given one. -/
theorem extend_zero (a : A) : extend g H h (a, 0) = g a := by
  refine Hom.ext (h a) ?_ (ContinuousMap.ext fun ⟨t, p⟩ => ?_)
  · refine ContinuousMap.ext fun p => ?_
    change Hom.length (g a) p + unitInterval.toNNReal 0 = _
    simp
  · change extendFun g H ((a, 0), (t, p)) = _
    rcases le_total t (Hom.length (g a) p) with ht | ht
    · exact if_pos ht
    · rw [extendFun_of_le g H h ht, zero_upTo, h]
      exact (Hom.path_of_le _ _ _ ht).symm

end Extend

/-- **A path of maps lifts to morphisms**: the homotopy is continued along the path. -/
theorem isSerreFibration_map (M N : LCOver L) : DeltaGeneratedQuillen.IsSerreFibration
    (⟨fun f => Hom.map f, continuous_fst.comp continuous_subtype_val⟩ :
      C(M ⟶ N, C(M.space.carrier, N.space.carrier))) := by
  intro n g H h
  exact ⟨⟨extend g H h, continuous_extend g H h⟩, extend_zero g H h, rfl⟩

variable (L) in
/-- The functor that forgets the maps to `L` and the homotopies. -/
def forget : Obj L ⥤ LCObj where
  obj M := M.over.space
  map f := Hom.map f

/-- To forget the homotopies is continuous. -/
theorem continuous_forget (M N : Obj L) : Continuous fun f : M ⟶ N => (forget L).map f :=
  continuous_fst.comp continuous_subtype_val

variable (L) in
/-- The simplicial functor that forgets the maps to `L` and the homotopies. -/
abbrev forgetFunctor : EnrichedFunctor SSet.{0} (Obj L) LCObj :=
  Objects.functor (forget L) continuous_forget

/-- To forget the homotopies is a Kan fibration on mapping objects. -/
theorem fibration_forgetFunctor_map (M N : Obj L) : Fibration ((forgetFunctor L).map M N) :=
  StableMappingClass.FibreTransfer.fibration_toSSet_map _ (isSerreFibration_map M.over N.over)

section Strict

variable {Z : LCOver L} (e : C(M.space.carrier, N.space.carrier))
  (h : ∀ p, N.toBase (e p) = M.toBase p)

/-- After a map with the constant homotopy a morphism has the same length. -/
theorem length_comp_ofStrict (g : Z ⟶ M) :
    Hom.length (g ≫ (Hom.ofStrict e h : M ⟶ N)) = Hom.length g :=
  add_zero _

/-- After a map with the constant homotopy a morphism has the same homotopy. -/
theorem path_comp_ofStrict (g : Z ⟶ M) :
    Hom.path (g ≫ (Hom.ofStrict e h : M ⟶ N)) = Hom.path g := by
  refine ContinuousMap.ext fun ⟨t, p⟩ => ?_
  change Hom.compFun g (Hom.ofStrict e h) (t, p) = _
  rcases le_total t (Hom.length g p) with h' | h'
  · exact if_pos h'
  · exact (Hom.compFun_of_le _ _ h').trans (Hom.path_of_le g t p h').symm

include h in
/-- A morphism to the target whose map factors, as a morphism to the source. -/
def factor (f : Z ⟶ N) (u : C(Z.space.carrier, M.space.carrier)) (hu : Hom.map f = e.comp u) :
    Z ⟶ M :=
  ⟨(u, Hom.length f, Hom.path f), Hom.path_zero f, fun t p ht => by
    rw [Hom.path_of_le f t p ht, hu]
    exact h (u p)⟩

end Strict

/-- A map that commutes with the maps to `L` has a Cartesian edge. -/
theorem isCartesianEdge_ofStrict {M N : Obj L} (e : C(M.over.space.carrier, N.over.space.carrier))
    (h : ∀ p, N.over.toBase (e p) = M.over.toBase p) :
    SSet.IsCartesianEdge (mapOfEnriched (forgetFunctor L))
      (nerveEdge (C := Obj L) (Hom.ofStrict e h : M.over ⟶ N.over)).edge := by
  refine Objects.isCartesianEdge_nerveEdge _ _ fibration_forgetFunctor_map _
    (fun Z y y' h₁ h₂ => Hom.ext h₁ ?_ ?_) fun Z => ⟨fun q =>
      factor (Z := Z) e h q.1.1 q.1.2 q.2, ?_, fun q => ⟨rfl, ?_⟩⟩
  · exact (length_comp_ofStrict e h y).symm.trans
      ((congrArg Hom.length h₂).trans (length_comp_ofStrict e h y'))
  · exact (path_comp_ofStrict e h y).symm.trans
      ((congrArg Hom.path h₂).trans (path_comp_ofStrict e h y'))
  · have hq := (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val) :
      Continuous fun q : {q : (Z ⟶ N) × ((forget L).obj Z ⟶ (forget L).obj M) //
        (forget L).map q.1 = q.2 ≫ (forget L).map (Hom.ofStrict e h : M.over ⟶ N.over)} => q.1.1.1)
    exact Continuous.subtype_mk ((continuous_snd.comp continuous_subtype_val).prodMk hq.snd) _
  · exact Hom.ext q.2.symm (length_comp_ofStrict e h _) (path_comp_ofStrict e h _)

/-- All morphisms have Cartesian edges. -/
theorem isCartesianEdge {M N : Obj L} (e : M ⟶ N) :
    SSet.IsCartesianEdge (mapOfEnriched (forgetFunctor L)) (nerveEdge e).edge := by
  have hG := fibration_forgetFunctor_map (L := L)
  let u : C(M.over.space.carrier, N.over.space.carrier) := Hom.map e
  let K : Obj L := (⟨M.over.space, N.over.toBase.comp u⟩ : LCOver L)
  let i : M.over ⟶ K.over := ⟨(.id M.over.space.carrier, Hom.length e, Hom.path e),
    Hom.path_zero e, Hom.path_of_le e⟩
  let s : K.over ⟶ N.over := Hom.ofStrict u fun _ => rfl
  have he : i ≫ s = e := Hom.ext rfl (length_comp_ofStrict (M := K.over) u (fun _ => rfl) i)
    (path_comp_ofStrict (M := K.over) u (fun _ => rfl) i)
  rw [← he]
  refine isCartesianEdge_nerveEdge_comp (X := M) (Y := K) (Z := N) hG i s ?_
    (isCartesianEdge_ofStrict (M := K) (N := N) u fun _ => rfl)
  refine InfinityCat.isCartesianEdge_of_isInvertibleEdge (innerFibration_mapOfEnriched _ hG) _ ?_
  refine Objects.isInvertibleEdge_nerveEdge _ (reverse i rfl) (joined_comp_reverse i rfl) ?_
  exact (congrArg (fun k => Joined (𝟙 K.over) (reverse i rfl ≫ k)) (reverse_reverse i rfl)).mp
    (joined_comp_reverse (reverse i rfl) rfl)

variable (L) in
/-- **Locally compact spaces over `L` form a right fibration** over locally compact spaces. -/
theorem isRightFibration_forget : IsRightFibration (mapOfEnriched (forgetFunctor L)) :=
  isRightFibration_mapOfEnriched fibration_forgetFunctor_map
    (fun N Z φ => ⟨(⟨LCObj.space Z, N.over.toBase.comp φ⟩ : LCOver L),
      Hom.ofStrict (N := N) φ fun _ => rfl, rfl,
      (Objects.underlying_functor_map _ _ _).trans (Category.id_comp φ).symm⟩)
    fun _ _ => isCartesianEdge

end LCOver

end FurtherTheory.OverLink
